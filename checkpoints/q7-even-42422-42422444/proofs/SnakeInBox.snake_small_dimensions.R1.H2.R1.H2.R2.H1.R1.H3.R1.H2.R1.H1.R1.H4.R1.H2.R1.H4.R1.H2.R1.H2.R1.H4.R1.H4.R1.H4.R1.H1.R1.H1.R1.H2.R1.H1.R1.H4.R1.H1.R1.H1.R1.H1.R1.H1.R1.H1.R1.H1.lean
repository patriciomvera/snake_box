import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s35915 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3359103) (lf 1044957169407737878) (lf 57349)) (node (lf 15369281669) (lf 1026943870812586012) (lf 15369281669) (lf 15369281669)) (node (lf 119860392116362) (lf 116561118134336) (lf 119860392116362) (lf 119860392116362)) (node (lf 958563) (lf 16844980256) (lf 958563) (lf 958563))) (node (node (lf 13490069641) (lf 94567328989228) (lf 15570763808) (lf 13490069641)) (node (lf 3288719399) (lf 1117019159478976552) (lf 3288719399) (lf 3288719399)) (node (lf 103367511405016791359471638) (lf 9150566955237920948296) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 140754267504860) (lf 138003609010270) (lf 140754267504860) (lf 140754267504860))) (node (node (lf 12013707411) (lf 123159530528852) (lf 909828291207708714) (lf 12013707411)) (node (lf 1515703) (lf 9150611975841031946284) (lf 1515703) (lf 1515703)) (node (lf 1004422578034032798) (lf 1080987070099226708) (lf 1004422578034032798) (lf 1004422578034032798)) (node (lf 3277089) (lf 1044943974328483848) (lf 3277089) (lf 3277089))) (node (node (lf 18143888236565) (lf 100066027552796) (lf 1071978769453793374) (lf 18143888236565)) (node (lf 11953940559313576148996) (lf 963875879145439290) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 136904835915977) (lf 138004279656456) (lf 136904835915977) (lf 136904835915977)) (node (lf 3424597) (lf 81369229426708) (lf 3424597) (lf 3424597)))) (node (node (node (lf 1597573) (lf 819740903416971292) (lf 828755800259641370) (lf 1597573)) (node (lf 126456052375686) (lf 123156845396008) (lf 126456052375686) (lf 126456052375686)) (node (lf 14966972615) (lf 8043744292016778559552) (lf 14966972615) (lf 14966972615)) (node (lf 1859763) (lf 1130496976098770982) (lf 1859763) (lf 1859763))) (node (node (lf 9887652997286160605188) (lf 1138746) (lf 130849266335776) (lf 9887652997286160605188)) (node (lf 91882494649641645491191824) (lf 981879282807029804) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 66526426882121) (lf 117661971955796) (lf 66526426882121) (lf 66526426882121)) (node (lf 3227907) (lf 138004280361054) (lf 3227907) (lf 3227907))) (node (node (lf 1286293) (lf 119856096428122) (lf 101166881570864) (lf 1286293)) (node (lf 4362575931) (lf 7822284278442500816950) (lf 4362575931) (lf 4362575931)) (node (lf 15504007331) (lf 1117015867252473942) (lf 15504007331) (lf 15504007331)) (node (lf 3309867) (lf 675616915825278988) (lf 3309867) (lf 3309867))) (node (node (lf 990878240020267148) (lf 1080949679992553500) (lf 8781541999571487998020) (lf 990878240020267148)) (node (lf 56630687899719) (lf 1080973869248479290) (lf 56630687899719) (lf 56630687899719)) (node (lf 13355938164705535279146) (lf 1130525561656688652) (lf 13355938164705535279146) (lf 13355938164705535279146)) (node (lf 3277151) (lf 855768601662275606) (lf 3277151) (lf 3277151)))) (node (node (node (lf 1409392645) (lf 85769020735499) (lf 104463940124698) (lf 1409392645)) (node (lf 90068884532267569981440010) (lf 1116998268757737512) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 14698586323) (lf 9150611986836148224064) (lf 14698586323) (lf 14698586323)) (node (lf 16712130791) (lf 1130514568553513002) (lf 16712130791) (lf 16712130791))) (node (node (lf 1187979) (lf 963875879145439243) (lf 90165859713060) (lf 1187979)) (node (lf 1466515) (lf 9150449846254446313516) (lf 1466515) (lf 1466515)) (node (lf 122610245066955) (lf 125358956118106) (lf 122610245066955) (lf 122610245066955)) (node (lf 3326217) (lf 6494001586253917896712) (lf 3326217) (lf 3326217))) (node (node (lf 14429708439) (lf 131948912394251) (lf 107764891713604) (lf 14429708439)) (node (lf 1441187618913386528) (lf 119858981978166) (lf 1441187618913386528) (lf 1441187618913386528)) (node (lf 1062977070777794724) (lf 126458870448230) (lf 1062977070777794724) (lf 1062977070777794724)) (node (lf 3506491) (lf 7231871351402665394188) (lf 3506491) (lf 3506491))) (node (node (lf 35736342749213) (lf 1008916278163341340) (lf 1071965570347958342) (lf 35736342749213)) (node (lf 8486466154191170060422) (lf 981902372551442490) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7584211047) (lf 138001058545686) (lf 7584211047) (lf 7584211047)) (node (lf 3457387) (lf 7231916392896497319958) (lf 3457387) (lf 3457387)))) (node (node (node (lf 1105927) (lf 125351036780555) (lf 1071941381092147226) (lf 1105927)) (node (lf 90673421238057828838834188) (lf 981902372551442472) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 102762974726246480931749908) (lf 8412670170690432434248) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 1153058410315186360) (lf 12752191605) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 3288473609) (lf 14228185172) (lf 1071957877524906022) (lf 3288473609)) (node (lf 11437512780695877238806) (lf 1008922876306948140) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 15101305045) (lf 16643981418) (lf 15101305045) (lf 15101305045)) (node (lf 3211543) (lf 882806691161735176) (lf 3211543) (lf 3211543))) (node (node (lf 32437539397651) (lf 774704901707366428) (lf 108863999836230) (lf 32437539397651)) (node (lf 13356277955) (lf 9150548930943806783542) (lf 13356277955) (lf 13356277955)) (node (lf 131407143526567) (lf 1130485978969063432) (lf 131407143526567) (lf 131407143526567)) (node (lf 3293511) (lf 1044942875085275148) (lf 3293511) (lf 3293511))) (node (node (lf 12013838499) (lf 1008922875233206300) (lf 130857453863000) (lf 12013838499)) (node (lf 128106595147913) (lf 1117018059967332410) (lf 128106595147913) (lf 128106595147913)) (node (lf 1974385) (lf 1130511268944838682) (lf 1974385) (lf 1974385)) (node (lf 3375481) (lf 7305793441184017317910) (lf 3375481) (lf 3375481))))) (node (node (node (node (lf 548869) (lf 3473791) (lf 101165404782618) (lf 548869)) (node (lf 30239724216359) (lf 8486529180390187106332) (lf 30239724216359) (lf 30239724216359)) (node (lf 5436465223) (lf 125357211287616) (lf 5436465223) (lf 5436465223)) (node (lf 811091) (lf 1130494776941264932) (lf 811091) (lf 811091))) (node (node (lf 221195) (lf 900819990092513334) (lf 107757508788256) (lf 221195)) (node (lf 7449468967) (lf 819749694074175532) (lf 7449468967) (lf 7449468967)) (node (lf 135804653068487) (lf 1080987069293920328) (lf 135804653068487) (lf 135804653068487)) (node (lf 25636487262) (lf 138001997496390) (lf 25636487262) (lf 25636487262))) (node (node (lf 14161207443) (lf 1117009263874179083) (lf 104465013866538) (lf 14161207443)) (node (lf 16711622839) (lf 1116987273641803820) (lf 16711622839) (lf 16711622839)) (node (lf 140752589668572) (lf 9150611997831264501844) (lf 140752589668572) (lf 140752589668572)) (node (lf 3162407) (lf 127552476282888) (lf 3162407) (lf 3162407))) (node (node (lf 33537051025429) (lf 1008906382558543900) (lf 108864402489414) (lf 33537051025429)) (node (lf 125908377215173) (lf 1035933474257109050) (lf 125908377215173) (lf 125908377215173)) (node (lf 136905372803273) (lf 1130488178260787212) (lf 136905372803273) (lf 136905372803273)) (node (lf 3408215) (lf 101165002522644) (lf 3408215) (lf 3408215)))) (node (node (node (lf 1204363) (lf 10469212167) (lf 765696604954247194) (lf 1204363)) (node (lf 26940786663433) (lf 1116992771199516712) (lf 26940786663433) (lf 26940786663433)) (node (lf 62127843434569) (lf 8855401031261475225664) (lf 62127843434569) (lf 62127843434569)) (node (lf 958565) (lf 138001461329958) (lf 958565) (lf 958565))) (node (node (lf 702640716170477700) (lf 9329000506) (lf 828753601907441700) (lf 702640716170477700)) (node (lf 132504104607917) (lf 94565114003500) (lf 132504104607917) (lf 132504104607917)) (node (lf 1794139) (lf 126458065109076) (lf 1794139) (lf 1794139)) (node (lf 3326211) (lf 666607517010395144) (lf 3326211) (lf 3326211))) (node (node (lf 1745045) (lf 15033524330) (lf 1071961176730878000) (lf 1745045)) (node (lf 4362575901) (lf 9150449851752004452406) (lf 4362575901) (lf 4362575901)) (node (lf 13134604257418382426180) (lf 123159932911706) (lf 13134604257418382426180) (lf 13134604257418382426180)) (node (lf 3178801) (lf 828747003226963980) (lf 3178801) (lf 3178801))) (node (node (lf 2214846487) (lf 7822284264148849655836) (lf 127556502814788) (lf 2214846487)) (node (lf 98531217821735768226848774) (lf 14630469690) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 7584194667) (lf 1130494775867523092) (lf 7584194667) (lf 7584194667)) (node (lf 3375461) (lf 8781343815899115896854) (lf 3375461) (lf 3375461)))) (node (node (node (lf 4630814725) (lf 1080949681804935196) (lf 7305793443383040573466) (lf 4630814725)) (node (lf 11476942986) (lf 14227767336) (lf 11476942986) (lf 11476942986)) (node (lf 14430134467) (lf 9150666030031676768320) (lf 14430134467) (lf 14430134467)) (node (lf 16577781943) (lf 1130534359763107882) (lf 16577781943) (lf 16577781943))) (node (node (lf 1302667) (lf 1080969473014235200) (lf 855780697364103206) (lf 1302667)) (node (lf 12416606357) (lf 900814490588217388) (lf 12416606357) (lf 12416606357)) (node (lf 9224371956933029675162) (lf 136354072559706) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3260685) (lf 7453232278088559411208) (lf 3260685) (lf 3260685))) (node (node (lf 10134659209) (lf 1117024657037197323) (lf 12752191576) (lf 10134659209)) (node (lf 106115624272048) (lf 131953610063926) (lf 106115624272048) (lf 106115624272048)) (node (lf 13208400242012121219110) (lf 136354475212906) (lf 13208400242012121219110) (lf 13208400242012121219110)) (node (lf 3408193) (lf 1044928581433901068) (lf 3408193) (lf 3408193))) (node (node (lf 1297071879269629980) (lf 8855337961075482624028) (lf 111056580640842) (lf 1297071879269629980)) (node (lf 44535120453701) (lf 1117010363385823290) (lf 44535120453701) (lf 44535120453701)) (node (lf 7449960551) (lf 1130514567211335702) (lf 7449960551) (lf 7449960551)) (node (lf 3375473) (lf 8781442895090918227990) (lf 3375473) (lf 3375473)))) (node (node (node (lf 581639) (lf 136348502523944) (lf 101166210138144) (lf 581639)) (node (lf 95119232770189) (lf 123159932780584) (lf 95119232770189) (lf 95119232770189)) (node (lf 120960574963860) (lf 9150539933640156676168) (lf 120960574963860) (lf 120960574963860)) (node (lf 2056411) (lf 16845832272) (lf 2056411) (lf 2056411))) (node (node (lf 5436219409) (lf 15301959780) (lf 891803991590617126) (lf 5436219409)) (node (lf 101717107859607) (lf 9150539918246993887276) (lf 101717107859607) (lf 101717107859607)) (node (lf 1826911) (lf 8412679184486756958292) (lf 1826911) (lf 1826911)) (node (lf 3326231) (lf 999900281473581064) (lf 3326231) (lf 3326231))) (node (node (lf 50031738740763) (lf 7822194192156302082076) (lf 1071965575314260038) (lf 50031738740763)) (node (lf 13624729795) (lf 8855419040162426601526) (lf 13624729795) (lf 13624729795)) (node (lf 135805189808295) (lf 1130494775062216712) (lf 135805189808295) (lf 135805189808295)) (node (lf 3244363) (lf 8781541968785162420236) (lf 3244363) (lf 3244363))) (node (node (lf 15235080355) (lf 9150539909450900865052) (lf 15235080355) (lf 15235080355)) (node (lf 1044945627757707400) (lf 131948912394298) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 1657386792527724592) (lf 137999044771866) (lf 1657386792527724592) (lf 1657386792527724592)) (node (lf 3473785) (lf 1044942875756363798) (lf 3473785) (lf 3473785))))) (node (node (node (node (lf 286739) (lf 9329000455) (lf 999883785980084250) (lf 286739)) (node (lf 88859811084653856798556166) (lf 8855473069064303984668) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 6375989323) (lf 136352327729216) (lf 6375989323) (lf 6375989323)) (node (lf 2056439) (lf 138001058660388) (lf 2056439) (lf 2056439))) (node (node (lf 1269899) (lf 954863185889493046) (lf 108857557303328) (lf 1269899)) (node (lf 62126769446959) (lf 8043600165833586163756) (lf 62126769446959) (lf 62126769446959)) (node (lf 1108007568553951430) (lf 8855464086054305038408) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 17248952545) (lf 138002265931850) (lf 17248952545) (lf 17248952545))) (node (node (lf 1220629) (lf 123159664312331) (lf 1044943976610185258) (lf 1220629)) (node (lf 16711688377) (lf 12214288438) (lf 16711688377) (lf 16711688377)) (node (lf 6913040483) (lf 9150666041026793046100) (lf 6913040483) (lf 6913040483)) (node (lf 3309863) (lf 1071984263790706696) (lf 3309863) (lf 3309863))) (node (node (lf 85837127663781805736280084) (lf 10469457948) (lf 111063425810506) (lf 85837127663781805736280084)) (node (lf 1026937276696404162) (lf 13422362682) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 1117024664621449416) (lf 1130496974353940492) (lf 1117024664621449416) (lf 1117024664621449416)) (node (lf 3342681) (lf 7305793440084505690132) (lf 3342681) (lf 3342681)))) (node (node (node (lf 1597587) (lf 963856091224653852) (lf 792718202181648410) (lf 1597587)) (node (lf 1400875) (lf 7114014760) (lf 1400875) (lf 1400875)) (node (lf 1513271052884099088) (lf 8486484164185122619456) (lf 1513271052884099088) (lf 1513271052884099088)) (node (lf 8121147495) (lf 1130525563401519142) (lf 8121147495) (lf 8121147495))) (node (node (lf 253969) (lf 136348770959418) (lf 828759099465662500) (lf 253969)) (node (lf 131954281685164) (lf 105564659515436) (lf 131954281685164) (lf 131954281685164)) (node (lf 52232909840411) (lf 119861129461846) (lf 52232909840411) (lf 52232909840411)) (node (lf 3514795) (lf 828747002958528520) (lf 3514795) (lf 3514795))) (node (node (lf 1237015) (lf 136354475368568) (lf 8781541988576371720240) (lf 1237015)) (node (lf 12886466742) (lf 8043681236124437119030) (lf 12886466742) (lf 12886466742)) (node (lf 128108474425541) (lf 8855473103149164445786) (lf 128108474425541) (lf 128108474425541)) (node (lf 3359031) (lf 8781343810401557757964) (lf 3359031) (lf 3359031))) (node (node (lf 6375596055) (lf 8412580074508629049372) (lf 1071984267817238596) (lf 6375596055)) (node (lf 127007083520195) (lf 868410) (lf 127007083520195) (lf 127007083520195)) (node (lf 7584194605) (lf 1130514567077117972) (lf 7584194605) (lf 7584194605)) (node (lf 3506533) (lf 999881586956828694) (lf 3506533) (lf 3506533)))) (node (node (node (lf 13221568645) (lf 1116978478823964700) (lf 7453376403172240179226) (lf 13221568645)) (node (lf 59926672416811) (lf 15301640232) (lf 59926672416811) (lf 59926672416811)) (node (lf 8043744303020015894674) (lf 15034024008) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 1693419988264583256) (lf 138001461411888) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 1695903) (lf 123158724673543) (lf 104465954029606) (lf 1695903)) (node (lf 12349489300) (lf 119858310889516) (lf 12349489300) (lf 12349489300)) (node (lf 1810525) (lf 16107962480) (lf 1810525) (lf 1810525)) (node (lf 3244303) (lf 8781397851398063046664) (lf 3244303) (lf 3244303))) (node (node (lf 101165137297544) (lf 10469310492) (lf 891820490707484740) (lf 101165137297544)) (node (lf 140750441873584) (lf 1008922876978036790) (lf 140750441873584) (lf 140750441873584)) (node (lf 128108608643239) (lf 1080990361923174502) (lf 128108608643239) (lf 128108608643239)) (node (lf 3547567) (lf 882806691430170636) (lf 3547567) (lf 3547567))) (node (node (lf 1335331) (lf 119857237147676) (lf 127556905533514) (lf 1335331)) (node (lf 44535120453641) (lf 119853881704506) (lf 44535120453641) (lf 44535120453641)) (node (lf 7449960495) (lf 1130534358420930582) (lf 7449960495) (lf 7449960495)) (node (lf 3482023) (lf 127555698081814) (lf 3482023) (lf 3482023)))) (node (node (node (lf 1630343) (lf 900814492534374444) (lf 127554489204768) (lf 1630343)) (node (lf 130304007577741) (lf 1080983764853276712) (lf 130304007577741) (lf 130304007577741)) (node (lf 1761367) (lf 963880278534307912) (lf 1761367) (lf 1761367)) (node (lf 761917) (lf 16846225592) (lf 761917) (lf 761917))) (node (node (lf 96766755176584) (lf 16107044871) (lf 127554489548838) (lf 96766755176584)) (node (lf 105015642742935) (lf 1008926174841880620) (lf 105015642742935) (lf 105015642742935)) (node (lf 12913148743045081579550) (lf 1008926177526235220) (lf 12913148743045081579550) (lf 12913148743045081579550)) (node (lf 3277083) (lf 104462732099592) (lf 3277083) (lf 3277083))) (node (node (lf 120407194837147) (lf 8412490002516081475612) (lf 127556906319946) (lf 120407194837147)) (node (lf 15235375299) (lf 1117015865104990262) (lf 15235375299) (lf 15235375299)) (node (lf 9076843046387410583718) (lf 138001461084168) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3178833) (lf 1071933684510818316) (lf 3178833) (lf 3178833))) (node (node (lf 55528357437477) (lf 963856089278496796) (lf 55528357437477) (lf 55528357437477)) (node (lf 58829979639883) (lf 7822320312737077985344) (lf 58829979639883) (lf 58829979639883)) (node (lf 132507057856689) (lf 137999715434528) (lf 132507057856689) (lf 132507057856689)) (node (lf 3219847) (lf 8781541974282720559126) (lf 3219847) (lf 3219847))))) (node (node (node (node (lf 1106053) (lf 85764591550475) (lf 828753601236353050) (lf 1106053)) (node (lf 127005875298467) (lf 864785690750451752) (lf 127005875298467) (lf 127005875298467)) (node (lf 7449862223) (lf 8486457142587358347328) (lf 7449862223) (lf 7449862223)) (node (lf 2056419) (lf 1130514568150859812) (lf 2056419) (lf 2056419))) (node (node (lf 80999653353768227677749252) (lf 100062672109579) (lf 1071967769371164704) (lf 80999653353768227677749252)) (node (lf 35737416572945) (lf 864785690750566444) (lf 35737416572945) (lf 35737416572945)) (node (lf 1108007568553853078) (lf 9150620998433449492552) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 3162371) (lf 138003608223824) (lf 3162371) (lf 3162371))) (node (node (lf 14295408787) (lf 123159932780555) (lf 127554757984298) (lf 14295408787)) (node (lf 1414163272303001626) (lf 1080963973643714614) (lf 1414163272303001626) (lf 1414163272303001626)) (node (lf 15504023779) (lf 1026943874704900182) (lf 15504023779) (lf 15504023779)) (node (lf 3162411) (lf 6493929530858903093260) (lf 3162411) (lf 3162411))) (node (node (lf 121506572181645) (lf 123155771768860) (lf 130857454518382) (lf 121506572181645)) (node (lf 1026937276495052932) (lf 123158724673594) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 61030076604459) (lf 138001461116940) (lf 61030076604459) (lf 61030076604459)) (node (lf 3490139) (lf 8781541973183208931348) (lf 3490139) (lf 3490139)))) (node (node (node (lf 872488965) (lf 123155771523083) (lf 882806692369694746) (lf 872488965)) (node (lf 58827831861283) (lf 963875879145439272) (lf 58827831861283) (lf 58827831861283)) (node (lf 6107603027) (lf 1035951072483262528) (lf 6107603027) (lf 6107603027)) (node (lf 974935) (lf 138001058709546) (lf 974935) (lf 974935))) (node (node (lf 385055) (lf 12886040640) (lf 127555698196516) (lf 385055)) (node (lf 3959873587) (lf 8412580083304722071596) (lf 3959873587) (lf 3959873587)) (node (lf 12765561280206010400794) (lf 14362165334) (lf 12765561280206010400794) (lf 12765561280206010400794)) (node (lf 3211529) (lf 738665111048454152) (lf 3211529) (lf 3211529))) (node (node (lf 84023517546408279781031942) (lf 1080989264223535204) (lf 1071953475720052784) (lf 84023517546408279781031942)) (node (lf 1581121) (lf 8855337975369133785142) (lf 1581121) (lf 1581121)) (node (lf 1062977070778040516) (lf 1035953273654001764) (lf 1062977070778040516) (lf 1062977070778040516)) (node (lf 3359035) (lf 891789696731185164) (lf 3359035) (lf 3359035))) (node (node (lf 12819095703) (lf 109961632350236) (lf 8781560015069509140550) (lf 12819095703)) (node (lf 127008023044291) (lf 123159530078266) (lf 127008023044291) (lf 127008023044291)) (node (lf 15906676909) (lf 1130493676490096662) (lf 15906676909) (lf 15906676909)) (node (lf 3457383) (lf 828753600967917590) (lf 3457383) (lf 3457383)))) (node (node (node (lf 11074183301) (lf 116553870016523) (lf 909811792493494298) (lf 11074183301)) (node (lf 90671650296583557193433100) (lf 981901273039798312) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 51133264076821) (lf 131954818023496) (lf 51133264076821) (lf 51133264076821)) (node (lf 141303956300009) (lf 138000521166896) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 2214731789) (lf 109960223342664) (lf 101166210482214) (lf 2214731789)) (node (lf 1499191) (lf 11543593004) (lf 1499191) (lf 1499191)) (node (lf 1567303803656110108) (lf 136354743648356) (lf 1567303803656110108) (lf 1567303803656110108)) (node (lf 3178773) (lf 792708306576998408) (lf 3178773) (lf 3178773))) (node (node (lf 12349259912) (lf 123155771621404) (lf 999906881764573252) (lf 12349259912)) (node (lf 5570601027) (lf 8043744286519220420662) (lf 5570601027) (lf 5570601027)) (node (lf 135805324288199) (lf 137998776573974) (lf 135805324288199) (lf 135805324288199)) (node (lf 3162439) (lf 127555697999884) (lf 3162439) (lf 3162439))) (node (node (lf 2886000675) (lf 10469851164) (lf 15569977424) (lf 2886000675)) (node (lf 48933166948361) (lf 126458870415418) (lf 48933166948361) (lf 48933166948361)) (node (lf 131957436235982) (lf 1130496975293464602) (lf 131957436235982) (lf 131957436235982)) (node (lf 3473779) (lf 104463671623702) (lf 3473779) (lf 3473779)))) (node (node (node (lf 79791760605864921497911300) (lf 963864884028997643) (lf 1071953475719790624) (lf 79791760605864921497911300)) (node (lf 1062946280693907596) (lf 136354475212840) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 65426915254343) (lf 8412697192288196706376) (lf 65426915254343) (lf 65426915254343)) (node (lf 2056413) (lf 138001998397510) (lf 2056413) (lf 2056413))) (node (node (lf 1812127763) (lf 16643981323) (lf 792726998811541546) (lf 1812127763)) (node (lf 9076653869361651925142) (lf 1035951071141085228) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1008928926708973774) (lf 9150566961834990714964) (lf 1008928926708973774) (lf 1008928926708973774)) (node (lf 3522845) (lf 882780299661443080) (lf 3522845) (lf 3522845))) (node (node (lf 981871590655615114) (lf 9150359765465805717532) (lf 122058139484248) (lf 981871590655615114)) (node (lf 55531042021443) (lf 9150666024534118629430) (lf 55531042021443) (lf 55531042021443)) (node (lf 136904835916005) (lf 1130514566271811592) (lf 136904835916005) (lf 136904835916005)) (node (lf 3342673) (lf 855768601528057876) (lf 3342673) (lf 3342673))) (node (node (lf 15369281699) (lf 8486484144393913319452) (lf 15369281699) (lf 15369281699)) (node (lf 99740291233317385788735498) (lf 8412616123096857378880) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1085498367919587504) (lf 16845832224) (lf 1085498367919587504) (lf 1085498367919587504)) (node (lf 3441021) (lf 127553415806998) (lf 3441021) (lf 3441021)))))) (node (node (node (node (node (lf 90117) (lf 3383707) (lf 8781650060673777647638) (lf 90117)) (node (lf 1026915284114751620) (lf 1035951070067343388) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 981897982089117834) (lf 117660629778496) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 958515) (lf 138003608223776) (lf 958515) (lf 958515))) (node (node (lf 900799099506311300) (lf 1080958477897957420) (lf 108864402407456) (lf 900799099506311300)) (node (lf 7449485359) (lf 131948912394280) (lf 7449485359) (lf 7449485359)) (node (lf 122609976631495) (lf 1026943873765376072) (lf 122609976631495) (lf 122609976631495)) (node (lf 210014640652382) (lf 16846225598) (lf 210014640652382) (lf 210014640652382))) (node (node (lf 14161191059) (lf 116555346771979) (lf 101166478917674) (lf 14161191059)) (node (lf 16711622839) (lf 8855473077860397006892) (lf 16711622839) (lf 16711622839)) (node (lf 140752589668572) (lf 1117015867118256212) (lf 140752589668572) (lf 140752589668572)) (node (lf 3293473) (lf 8781541966586139164680) (lf 3293473) (lf 3293473))) (node (node (lf 18143888236557) (lf 7822239228152575868956) (lf 130857454469230) (lf 18143888236557)) (node (lf 117111478853827) (lf 981890277923356730) (lf 117111478853827) (lf 117111478853827)) (node (lf 136905372803301) (lf 1130534357481406472) (lf 136905372803301) (lf 136905372803301)) (node (lf 3473749) (lf 828753600833699860) (lf 3473749) (lf 3473749)))) (node (node (node (lf 1204359) (lf 85765799510027) (lf 855777398023864346) (lf 1204359)) (node (lf 1035927981061849222) (lf 94565113888808) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 16040714439) (lf 1008923977160769600) (lf 16040714439) (lf 16040714439)) (node (lf 1728691) (lf 1130500274633703462) (lf 1728691) (lf 1728691))) (node (node (lf 95118293082253) (lf 15033524282) (lf 15569977376) (lf 95118293082253)) (node (lf 91882494649641645491159056) (lf 123156845510700) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 66526426865737) (lf 119860995244116) (lf 66526426865737) (lf 66526426865737)) (node (lf 3252619) (lf 1130534363252768862) (lf 3252619) (lf 3252619))) (node (node (lf 14295474325) (lf 1117012562409111563) (lf 101166881636400) (lf 14295474325)) (node (lf 4094124077) (lf 8043645207327418089526) (lf 4094124077) (lf 4094124077)) (node (lf 1035953273856082082) (lf 1117010363385987158) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3391789) (lf 1044917586317459468) (lf 3391789) (lf 3391789))) (node (node (lf 120956816359564) (lf 1116978477548388380) (lf 909834882774548548) (lf 120956816359564)) (node (lf 98530627489893313900199942) (lf 1117002666804314170) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 13355929156955920744490) (lf 1130534357749841932) (lf 13355929156955920744490) (lf 13355929156955920744490)) (node (lf 3318163) (lf 693636811356061718) (lf 3318163) (lf 3318163)))) (node (node (node (lf 2483134469) (lf 85771235967004) (lf 999903581216423962) (lf 2483134469)) (node (lf 94569476931722) (lf 13422362664) (lf 94569476931722) (lf 94569476931722)) (node (lf 14295916739) (lf 1035933474525855808) (lf 14295916739) (lf 14295916739)) (node (lf 16712130775) (lf 138000118448170) (lf 16712130775) (lf 16712130775))) (node (node (lf 1187975) (lf 123158187737099) (lf 1071984265669754916) (lf 1187975)) (node (lf 12282388643) (lf 109962706092076) (lf 12282388643) (lf 12282388643)) (node (lf 122610245066907) (lf 126458467762266) (lf 122610245066907) (lf 122610245066907)) (node (lf 3178765) (lf 828753600028393480) (lf 3178765) (lf 3178765))) (node (node (lf 14429905047) (lf 131950724382826) (lf 108864403341382) (lf 14429905047)) (node (lf 106115691389105) (lf 15033876534) (lf 106115691389105) (lf 106115691389105)) (node (lf 1892455) (lf 1080990369439416422) (lf 1892455) (lf 1892455)) (node (lf 3522875) (lf 828755799320117260) (lf 3522875) (lf 3522875))) (node (node (lf 35736342732817) (lf 8412616103305648078876) (lf 127556637098054) (lf 35736342732817)) (node (lf 8486466157489772093574) (lf 123159664312378) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 62129856897103) (lf 138001461198870) (lf 62129856897103) (lf 62129856897103)) (node (lf 3506539) (lf 792716003158392854) (lf 3506539) (lf 3506539)))) (node (node (node (lf 73735) (lf 125353654517800) (lf 127553684307994) (lf 73735)) (node (lf 90673421238059478307602444) (lf 123159664312360) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 117112149942421) (lf 8486457146985404858440) (lf 117112149942421) (lf 117112149942421)) (node (lf 140754200477880) (lf 16845881528) (lf 140754200477880) (lf 140754200477880))) (node (node (lf 5435957257) (lf 14630469643) (lf 891817190964641830) (lf 5435957257)) (node (lf 101717107957927) (lf 8412670155297269645356) (lf 101717107957927) (lf 101717107957927)) (node (lf 15101304989) (lf 136355548954736) (lf 15101304989) (lf 15101304989)) (node (lf 3227927) (lf 891813890416492552) (lf 3227927) (lf 3227927))) (node (node (lf 50029725442067) (lf 7084324429206577840156) (lf 108863999901766) (lf 50029725442067)) (node (lf 13624713411) (lf 1008926175512969270) (lf 13624713411) (lf 13624713411)) (node (lf 127008828350631) (lf 1130488177992351752) (lf 127008828350631) (lf 127008828350631)) (node (lf 3342663) (lf 891789697402585100) (lf 3342663) (lf 3342663))) (node (node (lf 15235063971) (lf 8412670146501176623132) (lf 15235063971) (lf 15235063971)) (node (lf 128106595131529) (lf 126450951569466) (lf 128106595131529) (lf 128106595131529)) (node (lf 62129856716849) (lf 1130512368456482842) (lf 62129856716849) (lf 62129856716849)) (node (lf 3408249) (lf 882787995705966614) (lf 3408249) (lf 3408249))))) (node (node (node (node (lf 548871) (lf 3539327) (lf 104463939665946) (lf 548871)) (node (lf 56628003282983) (lf 1026906484061798428) (lf 56628003282983) (lf 56628003282983)) (node (lf 6376005711) (lf 126456722931776) (lf 6376005711) (lf 6376005711)) (node (lf 811059) (lf 1130496975964553252) (lf 811059) (lf 811059))) (node (node (lf 352267) (lf 12214919222) (lf 107758045659168) (lf 352267)) (node (lf 1450033) (lf 7084369473998944649260) (lf 1450033) (lf 1450033)) (node (lf 122609976533143) (lf 1117015866312949832) (lf 122609976533143) (lf 122609976533143)) (node (lf 17249018097) (lf 1130525565549002822) (lf 17249018097) (lf 17249018097))) (node (node (lf 12013756563) (lf 1117009265149542484) (lf 7305793452179133595690) (lf 12013756563)) (node (lf 1581241) (lf 9150666019036560490540) (lf 1581241) (lf 1581241)) (node (lf 17181712606) (lf 9150621005030519259220) (lf 17181712606) (lf 17181712606)) (node (lf 3211559) (lf 1071931485487497224) (lf 3211559) (lf 3211559))) (node (node (lf 18143888187405) (lf 8486322014807327686684) (lf 108864402554950) (lf 18143888187405)) (node (lf 117111478853765) (lf 105560230330426) (lf 117111478853765) (lf 117111478853765)) (node (lf 1080992019110461640) (lf 137998104789004) (lf 1080992019110461640) (lf 1080992019110461640)) (node (lf 3178841) (lf 127555698065428) (lf 3178841) (lf 3178841)))) (node (node (node (lf 1335435) (lf 10470121500) (lf 1044928582373425178) (lf 1335435)) (node (lf 26940786647049) (lf 105557411708968) (lf 26940786647049) (lf 26940786647049)) (node (lf 1513271052884099144) (lf 9150548936441364922432) (lf 1513271052884099144) (lf 1513271052884099144)) (node (lf 958549) (lf 1130512369261789222) (lf 958549) (lf 958549))) (node (node (lf 774698310208405636) (lf 131948912001035) (lf 855775199671664676) (lf 774698310208405636)) (node (lf 132503030833297) (lf 1080958476085575724) (lf 132503030833297) (lf 132503030833297)) (node (lf 52233044189211) (lf 14227947604) (lf 52233044189211) (lf 52233044189211)) (node (lf 3350935) (lf 666607517547266056) (lf 3350935) (lf 3350935))) (node (node (lf 10537312389) (lf 131956428636171) (lf 891809488611885104) (lf 10537312389)) (node (lf 4094009373) (lf 109963377180726) (lf 4094009373) (lf 4094009373)) (node (lf 13134604257418382426148) (lf 1080987070501879898) (lf 13134604257418382426148) (lf 13134604257418382426148)) (node (lf 3244337) (lf 855768600991186956) (lf 3244337) (lf 3244337))) (node (node (lf 6375612447) (lf 7896071240443822080028) (lf 1071964470836330564) (lf 6375612447)) (node (lf 98531217821735768159698950) (lf 1835066) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 7315742821) (lf 1130496974890811412) (lf 7315742821) (lf 7315742821)) (node (lf 3391845) (lf 882787994900365334) (lf 3391845) (lf 3391845)))) (node (node (node (lf 9463472261) (lf 1116978477548142599) (lf 882790194729222170) (lf 9463472261)) (node (lf 1417261) (lf 14362001448) (lf 1417261) (lf 1417261)) (node (lf 14430134419) (lf 116561655005256) (lf 14430134419) (lf 14430134419)) (node (lf 16577650871) (lf 101166881873968) (lf 16577650871) (lf 16577650871))) (node (node (lf 1695883) (lf 1116998268757737483) (lf 7305703377987562766374) (lf 1695883)) (node (lf 12013838485) (lf 9150485875051465343020) (lf 12013838485) (lf 12013838485)) (node (lf 9224371956933029609626) (lf 15302656100) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3326221) (lf 747672310303211528) (lf 3326221) (lf 3326221))) (node (node (lf 12416376981) (lf 774704900767809564) (lf 122058542874718) (lf 12416376981)) (node (lf 1153027620231119024) (lf 136351656640566) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 13208400238163494748198) (lf 1117024664016584816) (lf 13208400238163494748198) (lf 13208400238163494748198)) (node (lf 3440961) (lf 7305703363693911605260) (lf 3440961) (lf 3440961))) (node (node (lf 10625612834976808796176) (lf 9150485866255372320796) (lf 999910174259544138) (lf 10625612834976808796176)) (node (lf 48933166964805) (lf 123159932780602) (lf 48933166964805) (lf 48933166964805)) (node (lf 61030076833871) (lf 137998776270870) (lf 61030076833871) (lf 61030076833871)) (node (lf 3408241) (lf 104465953898518) (lf 3408241) (lf 3408241)))) (node (node (node (lf 1122439) (lf 136347495235595) (lf 882796790993436704) (lf 1122439)) (node (lf 130303739125925) (lf 1026940568519524392) (lf 130303739125925) (lf 130303739125925)) (node (lf 117112082825364) (lf 8043744296414825070664) (lf 117112082825364) (lf 117112082825364)) (node (lf 958525) (lf 16845832280) (lf 958525) (lf 958525))) (node (node (lf 9731940489) (lf 15435874315) (lf 8781541983078813581350) (lf 9731940489)) (node (lf 135802102669479) (lf 1008923975818592300) (lf 135802102669479) (lf 135802102669479)) (node (lf 6376087639) (lf 963886875604074580) (lf 6376087639) (lf 6376087639)) (node (lf 3162395) (lf 127555697967112) (lf 3162395) (lf 3162395))) (node (node (lf 50031738707987) (lf 7895981168451274506268) (lf 111063023091786) (lf 50031738707987)) (node (lf 14161600707) (lf 1026943872557416502) (lf 14161600707) (lf 14161600707)) (node (lf 9076870068535266394310) (lf 1130496974085505032) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3260747) (lf 999876089399083020) (lf 3260747) (lf 3260747))) (node (node (lf 12013887651) (lf 1008923974744850460) (lf 12013887651) (lf 12013887651)) (node (lf 127556839325832) (lf 136347495776314) (lf 127556839325832) (lf 127556839325832)) (node (lf 141303419363561) (lf 1130525562596212762) (lf 141303419363561) (lf 141303419363561)) (node (lf 3506553) (lf 8781532967083465801750) (lf 3506553) (lf 3506553))))) (node (node (node (node (lf 548883) (lf 131950455947275) (lf 127553683849242) (lf 548883)) (node (lf 88859811120682653817520134) (lf 1080949679992946716) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 7449731147) (lf 7896161332227578953792) (lf 7449731147) (lf 7449731147)) (node (lf 2023651) (lf 138001461313572) (lf 2023651) (lf 2023651))) (node (node (lf 1400971) (lf 123157516566539) (lf 999907975236206624) (lf 1400971)) (node (lf 35737416605737) (lf 1008906383632285740) (lf 35737416605737) (lf 35737416605737)) (node (lf 999917328870719638) (lf 9150611991234194735176) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 17248952513) (lf 1130525565817438282) (lf 17248952513) (lf 17248952513))) (node (node (lf 1243008891726479364) (lf 123159664746582) (lf 8781541985277836836906) (lf 1243008891726479364)) (node (lf 33539064487979) (lf 954863182198292534) (lf 33539064487979) (lf 33539064487979)) (node (lf 7181475939) (lf 1008926177660452950) (lf 7181475939) (lf 7181475939)) (node (lf 3408169) (lf 828743704692031500) (lf 3408169) (lf 3408169))) (node (node (lf 85837127663780156267462668) (lf 954848888547131420) (lf 12751405136) (lf 85837127663780156267462668)) (node (lf 954873085387358340) (lf 954873077803057210) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 61030211084331) (lf 792710508083281932) (lf 61030211084331) (lf 61030211084331)) (node (lf 3359067) (lf 882786896731209748) (lf 3359067) (lf 3359067)))) (node (node (node (lf 1597603) (lf 963856087935844363) (lf 792718202718519322) (lf 1597603)) (node (lf 58827026571307) (lf 131948912001064) (lf 58827026571307) (lf 58827026571307)) (node (lf 12396716465226540187664) (lf 981890278997311552) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 8121147479) (lf 138004279902246) (lf 8121147479) (lf 8121147479))) (node (node (lf 385041) (lf 900825487919087680) (lf 855780697229885476) (lf 385041)) (node (lf 131953275011216) (lf 7822284272944942678060) (lf 131953275011216) (lf 131953275011216)) (node (lf 12765570287955625001034) (lf 15034138710) (lf 12765570287955625001034) (lf 12765570287955625001034)) (node (lf 3547567) (lf 74772696530952) (lf 3547567) (lf 3547567))) (node (node (lf 10256632915856606773254) (lf 125351439925259) (lf 1044946176036126768) (lf 10256632915856606773254)) (node (lf 12886466718) (lf 1008916279908171830) (lf 12886466718) (lf 12886466718)) (node (lf 128108474425509) (lf 1080983764853407834) (lf 128108474425509) (lf 128108474425509)) (node (lf 3408183) (lf 747674506507845644) (lf 3408183) (lf 3408183))) (node (node (lf 10671579287) (lf 8486367050803601473564) (lf 909835981749305414) (lf 10671579287)) (node (lf 118211393167559) (lf 16107044922) (lf 118211393167559) (lf 118211393167559)) (node (lf 7315693613) (lf 1130525562193559572) (lf 7315693613) (lf 7315693613)) (node (lf 3539301) (lf 127553415413782) (lf 3539301) (lf 3539301)))) (node (node (node (lf 10000375941) (lf 3892641803) (lf 891797393983979546) (lf 10000375941)) (node (lf 24741897609229) (lf 868392) (lf 24741897609229) (lf 24741897609229)) (node (lf 1744981) (lf 125357748158536) (lf 1744981) (lf 1744981)) (node (lf 206716307161204) (lf 1130512369932877872) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 927828394321723526) (lf 123158725189704) (lf 882806693175001126) (lf 927828394321723526)) (node (lf 101167016476820) (lf 15033794604) (lf 101167016476820) (lf 101167016476820)) (node (lf 6241869909) (lf 16644833400) (lf 6241869909) (lf 6241869909)) (node (lf 3260687) (lf 765686709349597192) (lf 3260687) (lf 3260687))) (node (node (lf 10067542152) (lf 954848888546983964) (lf 909834889216999492) (lf 10067542152)) (node (lf 1597507) (lf 8412670160794827784246) (lf 1597507) (lf 1597507)) (node (lf 135805726957799) (lf 1117019159479009382) (lf 135805726957799) (lf 135805726957799)) (node (lf 3178821) (lf 909828289194442764) (lf 3178821) (lf 3178821))) (node (node (lf 2617548835) (lf 15033663516) (lf 1071967769371279434) (lf 2617548835)) (node (lf 48933166964745) (lf 1080983764853276730) (lf 48933166964745) (lf 48933166964745)) (node (lf 7449927759) (lf 137999044313114) (lf 7449927759) (lf 7449927759)) (node (lf 3359091) (lf 1071957876451164182) (lf 3359091) (lf 3359091)))) (node (node (node (lf 1122313) (lf 900814492802809900) (lf 1071947978161569824) (lf 1122313)) (node (lf 130303739076749) (lf 1117012562409111592) (lf 130303739076749) (lf 130303739076749)) (node (lf 48934106587207) (lf 8855401035659521736776) (lf 48934106587207) (lf 48934106587207)) (node (lf 1711431637323710524) (lf 130854232694894) (lf 1711431637323710524) (lf 1711431637323710524))) (node (node (lf 1204243) (lf 16107044875) (lf 1071984265803972646) (lf 1204243)) (node (lf 135802505322663) (lf 8412697176895033917484) (lf 135802505322663) (lf 135802505322663)) (node (lf 123710025195735) (lf 8412697198885266473044) (lf 123710025195735) (lf 123710025195735)) (node (lf 3326235) (lf 104462732165128) (lf 3326235) (lf 3326235))) (node (node (lf 120407060603027) (lf 8486276978811053899804) (lf 12348751952) (lf 120407060603027)) (node (lf 8338874188302428700867) (lf 9150611981338590085174) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 9076870068535266164902) (lf 1130511267736879112) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3211601) (lf 1071984264059142156) (lf 3211601) (lf 3211601))) (node (node (lf 10773096719422698307588) (lf 8855401011470265925660) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 12175256455500754599946) (lf 7896107289032050409536) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 141303419314353) (lf 137999849668640) (lf 141303419314353) (lf 141303419314353)) (node (lf 3375485) (lf 1044946174291296278) (lf 3375485) (lf 3375485))))) (node (node (node (node (lf 1138821) (lf 774704900767711243) (lf 7453232287984164061210) (lf 1138821)) (node (lf 100066766635142) (lf 11543085096) (lf 100066766635142) (lf 100066766635142)) (node (lf 13893198023) (lf 954868681233039424) (lf 13893198023) (lf 13893198023)) (node (lf 2056403) (lf 1130525563267301412) (lf 2056403) (lf 2056403))) (node (node (lf 9887580933094851559428) (lf 105557411708939) (lf 5906235424) (lf 9887580933094851559428)) (node (lf 62126769446953) (lf 900814488306401324) (lf 62126769446953) (lf 62126769446953)) (node (lf 9076798001593970114710) (lf 1080973869248757832) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3187075) (lf 16846225488) (lf 3187075) (lf 3187075))) (node (node (lf 10537312403) (lf 123159933182042) (lf 1071950177185234986) (lf 10537312403)) (node (lf 1414163272302936090) (lf 1116992771199549494) (lf 1414163272302936090) (lf 1414163272302936090)) (node (lf 15369789635) (lf 1035951073959657558) (lf 15369789635) (lf 15369789635)) (node (lf 3195179) (lf 7231799293808627335180) (lf 3195179) (lf 3195179))) (node (node (lf 86321998758028) (lf 1026906483658801180) (lf 891820483728162884) (lf 86321998758028)) (node (lf 1026937276696404100) (lf 1026930672914726970) (lf 1026937276696404100) (lf 1026937276696404100)) (node (lf 58830516477995) (lf 1130512367516958732) (lf 58830516477995) (lf 58830516477995)) (node (lf 3539291) (lf 81369766690836) (lf 3539291) (lf 3539291)))) (node (node (node (lf 1409359877) (lf 123155772432412) (lf 909828290133966874) (lf 1409359877)) (node (lf 90067113590792198824411146) (lf 981890277923356712) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 6107619411) (lf 1117015865776078912) (lf 6107619411) (lf 6107619411)) (node (lf 974903) (lf 138001461362730) (lf 974903) (lf 974903))) (node (node (lf 647199) (lf 954868679756480523) (lf 104464611213348) (lf 647199)) (node (lf 3959840787) (lf 8486367059599694495788) (lf 3959840787) (lf 3959840787)) (node (lf 12765570287405265141786) (lf 131955757547606) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 3227913) (lf 738665111585325064) (lf 3227913) (lf 3227913))) (node (node (lf 12282159251) (lf 1117018060974129252) (lf 127555160703024) (lf 12282159251)) (node (lf 35738221944865) (lf 9150485880549023481910) (lf 35738221944865) (lf 35738221944865)) (node (lf 1062977070778040484) (lf 125359358820452) (lf 1062977070778040484) (lf 1062977070778040484)) (node (lf 3391803) (lf 76971182915596) (lf 3391803) (lf 3391803))) (node (node (lf 14966579351) (lf 7822320292945868685340) (lf 108857557385286) (lf 14966579351)) (node (lf 127008023109831) (lf 1026937269984591930) (lf 127008023109831) (lf 127008023109831)) (node (lf 1957999) (lf 1130494776001740822) (lf 1957999) (lf 1957999)) (node (lf 3359083) (lf 6494019608349008805910) (lf 3359083) (lf 3359083)))) (node (node (node (lf 13221666949) (lf 117656804573224) (lf 84668301574170) (lf 13221666949)) (node (lf 90673421238059478307651620) (lf 123159530078248) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 48933972254741) (lf 136352864600136) (lf 48933972254741) (lf 48933972254741)) (node (lf 141303956299961) (lf 1130525564072607792) (lf 141303956299961) (lf 141303956299961))) (node (node (lf 3288473613) (lf 109960491778120) (lf 101166210547750) (lf 3288473613)) (node (lf 30239992635415) (lf 131952938975276) (lf 30239992635415) (lf 30239992635415)) (node (lf 15101305051) (lf 15435907174) (lf 15101305051) (lf 15101305051)) (node (lf 3195157) (lf 792708307113869320) (lf 3195157) (lf 3195157))) (node (node (lf 12349243528) (lf 1026906483658653724) (lf 127556503666756) (lf 12349243528)) (node (lf 5033746499) (lf 1008923976489680950) (lf 5033746499) (lf 5033746499)) (node (lf 135805324288167) (lf 16845881461) (lf 135805324288167) (lf 135805324288167)) (node (lf 3211591) (lf 909831587729326092) (lf 3211591) (lf 3211591))) (node (node (lf 3422904355) (lf 131951865233436) (lf 130849266401360) (lf 3422904355)) (node (lf 48933703852041) (lf 15033253946) (lf 48933703852041) (lf 48933703852041)) (node (lf 16108085454) (lf 1130500273828397082) (lf 16108085454) (lf 16108085454)) (node (lf 3506547) (lf 104463671689238) (lf 3506547) (lf 3506547)))) (node (node (node (lf 9740205152083120300038) (lf 981879282806915083) (lf 12752191520) (lf 9740205152083120300038)) (node (lf 1062944631225090188) (lf 1117018059967332392) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 48934106488855) (lf 8486484168583169130568) (lf 48934106488855) (lf 48934106488855)) (node (lf 2105581) (lf 138002266832970) (lf 2105581) (lf 2105581))) (node (node (lf 5570256915) (lf 16644137080) (lf 1044931881982099498) (lf 5570256915)) (node (lf 9076626847213796245654) (lf 123156845903916) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1008928926708973726) (lf 1026943874570682452) (lf 1008928926708973726) (lf 1008928926708973726)) (node (lf 3178785) (lf 1044942874816839688) (lf 3178785) (lf 3178785))) (node (node (lf 981870491076804746) (lf 819740897981153308) (lf 15570763864) (lf 981870491076804746)) (node (lf 55531042054213) (lf 900825483422728250) (lf 55531042054213) (lf 55531042054213)) (node (lf 128108608659657) (lf 137997836746760) (lf 128108608659657) (lf 128108608659657)) (node (lf 3342675) (lf 101165002129428) (lf 3342675) (lf 3342675))) (node (node (lf 11611185285) (lf 981870487788011548) (lf 11611185285) (lf 11611185285)) (node (lf 120410416439491) (lf 900825485704495168) (lf 120410416439491) (lf 120410416439491)) (node (lf 1153054011731837104) (lf 16845881376) (lf 1153054011731837104) (lf 1153054011731837104)) (node (lf 3473789) (lf 1071939182068891670) (lf 3473789) (lf 3473789)))))) (node (node (node (node (node (lf 155653) (lf 3408255) (lf 1071984264730230806) (lf 155653)) (node (lf 1368103) (lf 123155772162076) (lf 1368103) (lf 1368103)) (node (lf 1695823) (lf 119859653066816) (lf 1695823) (lf 1695823)) (node (lf 974947) (lf 16846225440) (lf 974947) (lf 974947))) (node (node (lf 1138699) (lf 1116987273641295883) (lf 12751339552) (lf 1138699)) (node (lf 3154468903) (lf 136347495776296) (lf 3154468903) (lf 3154468903)) (node (lf 122609976631447) (lf 1035951073020133448) (lf 122609976631447) (lf 122609976631447)) (node (lf 25636552814) (lf 138004682752110) (lf 25636552814) (lf 25636552814))) (node (node (lf 10403111059) (lf 116557561544788) (lf 999900283755282474) (lf 10403111059)) (node (lf 12953526455) (lf 9150620983040286703660) (lf 12953526455) (lf 12953526455)) (node (lf 15101313244) (lf 1026937270387376212) (lf 15101313244) (lf 15101313244)) (node (lf 3326241) (lf 909801897425715208) (lf 3326241) (lf 3326241))) (node (node (lf 51129505521691) (lf 7896026204447548293148) (lf 107764890927172) (lf 51129505521691)) (node (lf 125907571876035) (lf 123158187737146) (lf 125907571876035) (lf 125907571876035)) (node (lf 132506789388489) (lf 1130484879725854732) (lf 132506789388489) (lf 132506789388489)) (node (lf 3490133) (lf 7305676346494193844244) (lf 3490133) (lf 3490133)))) (node (node (node (lf 1335431) (lf 864776894657298443) (lf 7305676349792728727578) (lf 1335431)) (node (lf 26940786663461) (lf 1080958476085461032) (lf 26940786663461) (lf 26940786663461)) (node (lf 16040845519) (lf 8486466149786613104704) (lf 16040845519) (lf 16040845519)) (node (lf 1126035161941164210) (lf 101166210785318) (lf 1126035161941164210) (lf 1126035161941164210))) (node (node (lf 95118293049477) (lf 125351036928011) (lf 130857453862944) (lf 95118293049477)) (node (lf 91882494649641645356941328) (lf 1026915279751823404) (lf 91882494649641645356941328) (lf 91882494649641645356941328)) (node (lf 1549287205854937160) (lf 15034122324) (lf 1549287205854937160) (lf 1549287205854937160)) (node (lf 3285391) (lf 138004683096174) (lf 3285391) (lf 3285391))) (node (node (lf 1220741) (lf 125359358771211) (lf 127555698294832) (lf 1220741)) (node (lf 4094124061) (lf 8486367065097252634678) (lf 4094124061) (lf 4094124061)) (node (lf 1876069) (lf 9150666042126304673878) (lf 1876069) (lf 1876069)) (node (lf 3457325) (lf 8781325796003048243212) (lf 3457325) (lf 3457325))) (node (node (lf 1302559) (lf 7379562406379015110684) (lf 107758045757508) (lf 1302559)) (node (lf 98531217785703672605851654) (lf 14227767354) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 13355938164155175485482) (lf 1130488178797658132) (lf 13355938164155175485482) (lf 13355938164155175485482)) (node (lf 3342687) (lf 693636811892932630) (lf 3342687) (lf 3342687)))) (node (node (node (lf 4630618117) (lf 1080949681536499740) (lf 127556100767770) (lf 4630618117)) (node (lf 11544125578) (lf 109958276907048) (lf 11544125578) (lf 11544125578)) (node (lf 14295916691) (lf 1080969471202246720) (lf 14295916691) (lf 14295916691)) (node (lf 16712130743) (lf 1130525563669954602) (lf 16712130743) (lf 16712130743))) (node (node (lf 1302673) (lf 105560230330379) (lf 828755801064947750) (lf 1302673)) (node (lf 12282388627) (lf 7822320301741961707564) (lf 12282388627) (lf 12282388627)) (node (lf 122610245001371) (lf 14630600794) (lf 122610245001371) (lf 122610245001371)) (node (lf 3195149) (lf 855775197792616456) (lf 3195149) (lf 3195149))) (node (node (lf 118209782145171) (lf 136348770959466) (lf 111063426596938) (lf 118209782145171)) (node (lf 141300197744817) (lf 125356540198966) (lf 141300197744817) (lf 141300197744817)) (node (lf 61029808136231) (lf 1117019166458445926) (lf 61029808136231) (lf 61029808136231)) (node (lf 3350935) (lf 855777397084340236) (lf 3350935) (lf 3350935))) (node (node (lf 10625612834976808796176) (lf 8486403079600620503068) (lf 1071965570348023878) (lf 10625612834976808796176)) (node (lf 8486466157489704943750) (lf 117654858416186) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 7584211023) (lf 1130511268676403222) (lf 7584211023) (lf 7584211023)) (node (lf 3539307) (lf 792716003695263766) (lf 3539307) (lf 3539307)))) (node (node (node (lf 188423) (lf 131950455947304) (lf 765703198936973344) (lf 188423)) (node (lf 97318390292645) (lf 1026938369496236072) (lf 97318390292645) (lf 97318390292645)) (node (lf 121510330671253) (lf 954873079279550536) (lf 121510330671253) (lf 121510330671253)) (node (lf 136905708339384) (lf 138001998348358) (lf 136905708339384) (lf 136905708339384))) (node (node (lf 3288604689) (lf 1835147) (lf 909831589474156582) (lf 3288604689)) (node (lf 105015777091751) (lf 954857686116761644) (lf 105015777091751) (lf 105015777091751)) (node (lf 14832803997) (lf 8043744303011894837332) (lf 14832803997) (lf 14832803997)) (node (lf 3277079) (lf 101164197216264) (lf 3277079) (lf 3277079))) (node (node (lf 50031738724379) (lf 7379472334386467536924) (lf 999907981276201030) (lf 50031738724379)) (node (lf 14161584323) (lf 8486484158687564480566) (lf 14161584323) (lf 14161584323)) (node (lf 135805726941383) (lf 137997836353544) (lf 135805726941383) (lf 135805726941383)) (node (lf 3162443) (lf 891789697939456012) (lf 3162443) (lf 3162443))) (node (node (lf 11476983971) (lf 8486457122796149047324) (lf 11476983971) (lf 11476983971)) (node (lf 127556839325892) (lf 1080990361923141690) (lf 127556839325892) (lf 127556839325892)) (node (lf 1657386792662171728) (lf 1130514567479771162) (lf 1657386792662171728) (lf 1657386792662171728)) (node (lf 3424633) (lf 882787996242837526) (lf 3424633) (lf 3424633))))) (node (node (node (node (lf 155659) (lf 117656804573195) (lf 891797393312579610) (lf 155659)) (node (lf 56628540153895) (lf 8855464061865049227292) (lf 56628540153895) (lf 56628540153895)) (node (lf 7449747535) (lf 12885770304) (lf 7449747535) (lf 7449747535)) (node (lf 679987) (lf 792723702222815268) (lf 679987) (lf 679987))) (node (node (lf 614411) (lf 12214255627) (lf 127556502716448) (lf 614411)) (node (lf 35737416622121) (lf 7379517379178834346028) (lf 35737416622121) (lf 35737416622121)) (node (lf 135804653068439) (lf 8486529204579442917448) (lf 135804653068439) (lf 135804653068439)) (node (lf 17249018081) (lf 138004280164422) (lf 17249018081) (lf 17249018081))) (node (node (lf 14161240211) (lf 981902375571374166) (lf 891806190077001770) (lf 14161240211)) (node (lf 16711688377) (lf 864791188308705334) (lf 16711688377) (lf 16711688377)) (node (lf 17181712604) (lf 1080980466318524500) (lf 17181712604) (lf 17181712604)) (node (lf 3227943) (lf 127552476348424) (lf 3227943) (lf 3227943))) (node (node (lf 51129505521677) (lf 864776894657544220) (lf 999907981678854214) (lf 51129505521677)) (node (lf 125907571875973) (lf 1080969471201902650) (lf 125907571875973) (lf 125907571875973)) (node (lf 1117020816129425608) (lf 1130493675819008012) (lf 1117020816129425608) (lf 1117020816129425608)) (node (lf 3227993) (lf 882809990501924884) (lf 3227993) (lf 3227993)))) (node (node (node (lf 1597579) (lf 954848888546885643) (lf 8781415875692177211418) (lf 1597579)) (node (lf 1333091880732508196) (lf 119852807700520) (lf 1333091880732508196) (lf 1333091880732508196)) (node (lf 1513254010252492816) (lf 1008926176184057920) (lf 1513254010252492816) (lf 1513254010252492816)) (node (lf 2023543) (lf 1130514568285077542) (lf 2023543) (lf 2023543))) (node (node (lf 774704907479523466) (lf 131950724382778) (lf 1044926384021225508) (lf 774704907479523466)) (node (lf 132504104607889) (lf 1116987273641410604) (lf 132504104607889) (lf 132504104607889)) (node (lf 51133398278171) (lf 131955623329876) (lf 51133398278171) (lf 51133398278171)) (node (lf 3449251) (lf 7305586267904576503816) (lf 3449251) (lf 3449251))) (node (node (lf 14295474325) (lf 136354475335800) (lf 891809489148756016) (lf 14295474325)) (node (lf 106115691372703) (lf 7822320307239519846454) (lf 106115691372703) (lf 106115691372703)) (node (lf 107598678076771388835266596) (lf 1117015867520909402) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3260721) (lf 7453178237092054122508) (lf 3260721) (lf 3260721))) (node (node (lf 2080595991) (lf 8043645193033766928412) (lf 127556502880324) (lf 2080595991)) (node (lf 113812943986883) (lf 15301640250) (lf 113812943986883) (lf 113812943986883)) (node (lf 7315742765) (lf 138001461182484) (lf 7315742765) (lf 7315742765)) (node (lf 3424613) (lf 82468741054486) (lf 3424613) (lf 3424613)))) (node (node (node (lf 10000343173) (lf 1116978478555529244) (lf 1044942876024799258) (lf 10000343173)) (node (lf 26941055131685) (lf 14630469672) (lf 26941055131685) (lf 26941055131685)) (node (lf 14698569923) (lf 117661166649416) (lf 14698569923) (lf 14698569923)) (node (lf 1117028512710705334) (lf 138001058758704) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 1302663) (lf 1116998270033264704) (lf 792724799788285990) (lf 1302663)) (node (lf 12416491669) (lf 116559775957036) (lf 12416491669) (lf 12416491669)) (node (lf 9224362949183415074970) (lf 15436873830) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3162383) (lf 747672310840082440) (lf 3162383) (lf 3162383))) (node (node (lf 12416376969) (lf 85765799608348) (lf 15570813112) (lf 12416376969)) (node (lf 140750441922744) (lf 7896161326730020814902) (lf 140750441922744) (lf 140750441922744)) (node (lf 131407277777123) (lf 1117018059967381604) (lf 131407277777123) (lf 131407277777123)) (node (lf 3473729) (lf 1044931879968833548) (lf 3473729) (lf 3473729))) (node (node (lf 1297071879269629968) (lf 116558702215196) (lf 127556905467978) (lf 1297071879269629968)) (node (lf 40136939708425) (lf 1026940568519524410) (lf 40136939708425) (lf 40136939708425)) (node (lf 61030076833839) (lf 1130525562327777302) (lf 61030076833839) (lf 61030076833839)) (node (lf 3441009) (lf 891813891356016662) (lf 3441009) (lf 3441009)))) (node (node (node (lf 1237127) (lf 136348770959400) (lf 909818389160312864) (lf 1237127)) (node (lf 97318390243469) (lf 1035947767908483112) (lf 97318390243469) (lf 97318390243469)) (node (lf 990909030104334484) (lf 1008923977697640520) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 893021) (lf 138003608961118) (lf 893021) (lf 893021))) (node (node (lf 11879456909) (lf 868363) (lf 1044946175365038118) (lf 11879456909)) (node (lf 105015642841255) (lf 963864885371519020) (lf 105015642841255) (lf 105015642841255)) (node (lf 6376087631) (lf 8855401042256591503444) (lf 6376087631) (lf 6376087631)) (node (lf 3195163) (lf 1071957875511640072) (lf 3195163) (lf 3195163))) (node (node (lf 85231410240267290920763402) (lf 8043555121041219354652) (lf 111063023157322) (lf 85231410240267290920763402)) (node (lf 15235342531) (lf 1035951071812173878) (lf 15235342531) (lf 15235342531)) (node (lf 9076870068535266394278) (lf 1130500272620437512) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3293515) (lf 127552744718348) (lf 3293515) (lf 3293515))) (node (node (lf 15235113123) (lf 8412679153700431380508) (lf 15235113123) (lf 15235113123)) (node (lf 127556839309448) (lf 1117024657037197370) (lf 127556839309448) (lf 127556839309448)) (node (lf 132507192074417) (lf 138004279803930) (lf 132507192074417) (lf 132507192074417)) (node (lf 3539321) (lf 891795194960723990) (lf 3539321) (lf 3539321))))) (node (node (node (node (lf 548899) (lf 136348502523915) (lf 1071941381091754010) (lf 548899)) (node (lf 88859811120685952419553286) (lf 9150666010240467468316) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 6375989319) (lf 8043735284817523802176) (lf 6375989319) (lf 6375989319)) (node (lf 2023635) (lf 1130511269615927332) (lf 2023635) (lf 2023635))) (node (node (lf 1663115) (lf 123157517262902) (lf 127556636950560) (lf 1663115)) (node (lf 62125695672361) (lf 819749697295401004) (lf 62125695672361) (lf 62125695672361)) (node (lf 1108007568553951382) (lf 1035937872572366920) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 17248821441) (lf 1130534361910591562) (lf 17248821441) (lf 17248821441))) (node (node (lf 10182981046450943836164) (lf 117657073172566) (lf 909820588586516522) (lf 10182981046450943836164)) (node (lf 32439015923739) (lf 981884780365168694) (lf 32439015923739) (lf 32439015923739)) (node (lf 6778806339) (lf 8412697199984778100822) (lf 6778806339) (lf 6778806339)) (node (lf 3457321) (lf 855765302456254476) (lf 3457321) (lf 3457321))) (node (node (lf 86322065875085) (lf 963856087936090140) (lf 122058542137432) (lf 86322065875085)) (node (lf 1026930679425286276) (lf 963880277192015930) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 59930565173291) (lf 1130500272888872972) (lf 59930565173291) (lf 59930565173291)) (node (lf 3391835) (lf 891794095449096212) (lf 3391835) (lf 3391835)))) (node (node (node (lf 7158066364012550996100) (lf 981870486713761803) (lf 1044931880908357658) (lf 7158066364012550996100)) (node (lf 58827831877675) (lf 12885426216) (lf 58827831877675) (lf 58827831877675)) (node (lf 1728595) (lf 8855419045659984740416) (lf 1728595) (lf 1728595)) (node (lf 8121147447) (lf 1130534359494672422) (lf 8121147447) (lf 8121147447))) (node (node (lf 647185) (lf 12886007872) (lf 1044931881579446308) (lf 647185)) (node (lf 131954281685136) (lf 7896071249239915102252) (lf 131954281685136) (lf 131954281685136)) (node (lf 12765570287955625000986) (lf 125358687682646) (lf 12765570287955625000986) (lf 12765570287955625000986)) (node (lf 3383707) (lf 828752500516749320) (lf 3383707) (lf 3383707))) (node (node (lf 10256777031044682629126) (lf 125353654567012) (lf 96762929479728) (lf 10256777031044682629126)) (node (lf 105565935550622) (lf 8412616117599299239990) (lf 105565935550622) (lf 105565935550622)) (node (lf 128108474179749) (lf 1117012562409242714) (lf 128108474179749) (lf 128108474179749)) (node (lf 3424567) (lf 101164465258508) (lf 3424567) (lf 3424567))) (node (node (lf 12819095707) (lf 8855301932278463594524) (lf 8191264204709729747014) (lf 12819095707)) (node (lf 127007486189767) (lf 16643981370) (lf 127007486189767) (lf 127007486189767)) (node (lf 16175177957) (lf 1130488178931875862) (lf 16175177957) (lf 16175177957)) (node (lf 3359079) (lf 1071939182068498454) (lf 3359079) (lf 3359079)))) (node (node (node (lf 11074117765) (lf 109960223064104) (lf 1044943975536443418) (lf 11074117765)) (node (lf 26941055082509) (lf 16107044904) (lf 26941055082509) (lf 26941055082509)) (node (lf 51132995625029) (lf 126457259802696) (lf 51132995625029) (lf 51132995625029)) (node (lf 1693419988264583256) (lf 1130514568956166192) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 1187857) (lf 123158725222472) (lf 891813892429758502) (lf 1187857)) (node (lf 11946721428) (lf 125355869110316) (lf 11946721428) (lf 11946721428)) (node (lf 6241869853) (lf 15301689444) (lf 6241869853) (lf 6241869853)) (node (lf 3293455) (lf 828759097586614280) (lf 3293455) (lf 3293455))) (node (node (lf 12349259924) (lf 963856087935942684) (lf 107764488208452) (lf 12349259924)) (node (lf 4765294659) (lf 8855392018564662329398) (lf 4765294659) (lf 4765294659)) (node (lf 131407277777095) (lf 9150666050922397696102) (lf 131407277777095) (lf 131407277777095)) (node (lf 3227973) (lf 101164465651724) (lf 3227973) (lf 3227973))) (node (node (lf 2885984291) (lf 125354795368476) (lf 1071984268219891786) (lf 2885984291)) (node (lf 48933703852101) (lf 1117012562409111610) (lf 48933703852101) (lf 48933703852101)) (node (lf 132507192058063) (lf 1130493676758532122) (lf 132507192058063) (lf 132507192058063)) (node (lf 3391859) (lf 882809990636142614) (lf 3391859) (lf 3391859)))) (node (node (node (lf 9740061023700435124228) (lf 11543085067) (lf 891809487940616224) (lf 9740061023700435124228)) (node (lf 792728653582860428) (lf 125359358771240) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 52232775721031) (lf 9150548940839411433544) (lf 52232775721031) (lf 52232775721031)) (node (lf 2105595) (lf 138004682702958) (lf 2105595) (lf 2105595))) (node (node (lf 1543675923) (lf 16107266160) (lf 855780697632538666) (lf 1543675923)) (node (lf 135802505322647) (lf 981879283881033772) (lf 135802505322647) (lf 135802505322647)) (node (lf 123710025162959) (lf 8486484175180238897236) (lf 123710025162959) (lf 123710025162959)) (node (lf 3473693) (lf 7305793433487435923464) (lf 3473693) (lf 3473693))) (node (node (lf 711654513434574986) (lf 774704904928591900) (lf 15570763856) (lf 711654513434574986)) (node (lf 1613893) (lf 9150620988537844842550) (lf 1613893) (lf 1613893)) (node (lf 9076870067985174806694) (lf 891787500862357512) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3244369) (lf 1044917586854330388) (lf 3244369) (lf 3244369))) (node (node (lf 11611185315) (lf 1008926173768138780) (lf 11611185315) (lf 11611185315)) (node (lf 12175328513094792527882) (lf 8043681241621995257920) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 1153054011731837160) (lf 138000118136864) (lf 1153054011731837160) (lf 1153054011731837160)) (node (lf 3391869) (lf 82469278318614) (lf 3391869) (lf 3391869))))) (node (node (node (node (lf 1204357) (lf 774704907143184412) (lf 747682205907861530) (lf 1204357)) (node (lf 126455045701766) (lf 963864884028997672) (lf 126455045701766) (lf 126455045701766)) (node (lf 14966972619) (lf 8855392024062220468288) (lf 14966972619) (lf 14966972619)) (node (lf 2056371) (lf 138004279885860) (lf 2056371) (lf 2056371))) (node (node (lf 9887652990688889487364) (lf 109960223064122) (lf 122052099571744) (lf 9887652990688889487364)) (node (lf 91880723694654925561987088) (lf 11543199788) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 48934106603593) (lf 1117002666804592712) (lf 48934106603593) (lf 48934106603593)) (node (lf 3195139) (lf 138004682096720) (lf 3195139) (lf 3195139))) (node (node (lf 117108525670547) (lf 119853881704455) (lf 104465954111536) (lf 117108525670547)) (node (lf 11584825526706189451290) (lf 7379562420672666271798) (lf 11584825526706189451290) (lf 11584825526706189451290)) (node (lf 15369789603) (lf 123159664476246) (lf 15369789603) (lf 15369789603)) (node (lf 3244331) (lf 7305586270103599759372) (lf 3244331) (lf 3244331))) (node (node (lf 120956816408724) (lf 1035913683047759900) (lf 891820484265033796) (lf 120956816408724)) (node (lf 1630279) (lf 1035937872303685690) (lf 1630279) (lf 1630279)) (node (lf 13355938164705535475786) (lf 1130514566540247052) (lf 13355938164705535475786) (lf 13355938164705535475786)) (node (lf 3178845) (lf 127553281654804) (lf 3178845) (lf 3178845)))) (node (node (node (lf 2483101701) (lf 1026906483658555403) (lf 127555698114586) (lf 2483101701)) (node (lf 90068884478223274941366282) (lf 105560230330408) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 102157552558725185994768402) (lf 1026926275271098432) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 7986798679) (lf 1130511270018580522) (lf 7986798679) (lf 7986798679))) (node (node (lf 647215) (lf 954868683447631936) (lf 891802891542118436) (lf 647215)) (node (lf 1499315) (lf 864785693569187884) (lf 1499315) (lf 1499315)) (node (lf 122610379350219) (lf 136353804124246) (lf 122610379350219) (lf 122610379350219)) (node (lf 3260681) (lf 1044925282630533128) (lf 3260681) (lf 3260681))) (node (node (lf 14429642899) (lf 1117018059967332363) (lf 1071953475720118320) (lf 14429642899)) (node (lf 175926223011888) (lf 116560447045686) (lf 175926223011888) (lf 175926223011888)) (node (lf 1044961022799544484) (lf 1080989269927788644) (lf 1044961022799544484) (lf 1044961022799544484)) (node (lf 3440955) (lf 1044925282898968588) (lf 3440955) (lf 3440955))) (node (node (lf 14966841503) (lf 7896107269240841109532) (lf 999907975236288582) (lf 14966841503)) (node (lf 7896134315035445444742) (lf 1080980466318344250) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 62129856929895) (lf 1130496975025029142) (lf 62129856929895) (lf 62129856929895)) (node (lf 3391851) (lf 1044928582104989718) (lf 3391851) (lf 3391851)))) (node (node (node (lf 13221798021) (lf 15033491496) (lf 999883785980477466) (lf 13221798021)) (node (lf 90673421184014633310388236) (lf 1026937269984591912) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 102762974726248130400632900) (lf 8043735289215570313288) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 141303956185273) (lf 138004279984176) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 5435957261) (lf 1080973870792310856) (lf 999900283486847014) (lf 5435957261)) (node (lf 1396180759362289702) (lf 136350985551916) (lf 1396180759362289702) (lf 1396180759362289702)) (node (lf 14832853205) (lf 136354877866086) (lf 14832853205) (lf 14832853205)) (node (lf 3227925) (lf 1044931879700398088) (lf 3227925) (lf 3227925))) (node (node (lf 1269787) (lf 1080949679992406044) (lf 1071964475802632260) (lf 1269787)) (node (lf 5570650179) (lf 8486466144289054965814) (lf 5570650179) (lf 5570650179)) (node (lf 128108608413863) (lf 1130480481410842632) (lf 128108608413863) (lf 128108608413863)) (node (lf 3227975) (lf 127556100653068) (lf 3227975) (lf 3227975))) (node (node (lf 11208532131) (lf 136349911810076) (lf 1071978764487606352) (lf 11208532131)) (node (lf 128106595147973) (lf 131956428636218) (lf 128106595147973) (lf 128106595147973)) (node (lf 131957436235982) (lf 138001058578458) (lf 131957436235982) (lf 131957436235982)) (node (lf 3539315) (lf 999903580947988502) (lf 3539315) (lf 3539315)))) (node (node (node (lf 9731907717) (lf 981879286095626284) (lf 108863999754272) (lf 9731907717)) (node (lf 1062946280693858444) (lf 126450951569448) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 52232641372183) (lf 981894677043822664) (lf 52232641372183) (lf 52232641372183)) (node (lf 2105565) (lf 16845881424) (lf 2105565) (lf 2105565))) (node (node (lf 10134659219) (lf 963886877550231636) (lf 104465954062378) (lf 10134659219)) (node (lf 9076653868811560468630) (lf 1080987067414872108) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1008928926708908190) (lf 1035951073825439828) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3211553) (lf 891787498379329544) (lf 3211553) (lf 3211553))) (node (node (lf 981871590588432522) (lf 7084369465202851627036) (lf 130854232637528) (lf 981871590588432522)) (node (lf 55531042021381) (lf 12885426234) (lf 55531042021381) (lf 55531042021381)) (node (lf 136905372803303) (lf 137997836812296) (lf 136905372803303) (lf 136905372803303)) (node (lf 3375445) (lf 104463537012756) (lf 3375445) (lf 3375445))) (node (node (lf 15369347237) (lf 8855419025868775440412) (lf 15369347237) (lf 15369347237)) (node (lf 113263322349706) (lf 8855337980866691924032) (lf 113263322349706) (lf 113263322349706)) (node (lf 1153054011731804336) (lf 138001997414432) (lf 1153054011731804336) (lf 1153054011731804336)) (node (lf 3506557) (lf 999881586957287446) (lf 3506557) (lf 3506557)))))) (node (node (node (node (node (lf 286725) (lf 3441023) (lf 792718200034033690) (lf 286725)) (node (lf 30239321546787) (lf 1117015863360159772) (lf 30239321546787) (lf 30239321546787)) (node (lf 5436465227) (lf 15033958464) (lf 5436465227) (lf 5436465227)) (node (lf 974931) (lf 138004682096672) (lf 974931) (lf 974931))) (node (node (lf 106507) (lf 1116987274916986924) (lf 891820483057057824) (lf 106507)) (node (lf 7449468971) (lf 1117024657037197352) (lf 7449468971) (lf 7449468971)) (node (lf 118211661586583) (lf 123158724952136) (lf 118211661586583) (lf 118211661586583)) (node (lf 25636552798) (lf 1130514570432561222) (lf 25636552798) (lf 25636552798))) (node (node (lf 12013723795) (lf 1080980468130512980) (lf 127555698245674) (lf 12013723795)) (node (lf 136902151184567) (lf 1080958476085968940) (lf 136902151184567) (lf 136902151184567)) (node (lf 140752589668572) (lf 8855464092651374805076) (lf 140752589668572) (lf 140752589668572)) (node (lf 3178789) (lf 74772696924168) (lf 3178789) (lf 3178789))) (node (node (lf 15944730714125) (lf 8043600157037493141532) (lf 127556503715908) (lf 15944730714125)) (node (lf 125908377182403) (lf 1026926274868150330) (lf 125908377182403) (lf 125908377182403)) (node (lf 136904835899593) (lf 1130485979237498892) (lf 136904835899593) (lf 136904835899593)) (node (lf 3359063) (lf 7305703368091958116372) (lf 3359063) (lf 3359063)))) (node (node (node (lf 1597575) (lf 864776899690758172) (lf 765696604417376282) (lf 1597575)) (node (lf 22542605918217) (lf 1116987273641295912) (lf 22542605918217) (lf 22542605918217)) (node (lf 1071978770998051014) (lf 963875880487796800) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 991349) (lf 138001058676774) (lf 991349) (lf 991349))) (node (node (lf 6346382602072256233604) (lf 7114014731) (lf 6494001601647080685604) (lf 6346382602072256233604)) (node (lf 106114751766673) (lf 1035922479140782124) (lf 106114751766673) (lf 106114751766673)) (node (lf 1549304248486510664) (lf 125358553464916) (lf 1549304248486510664) (lf 1549304248486510664)) (node (lf 3318163) (lf 7305577260705321746440) (lf 3318163) (lf 3318163))) (node (node (lf 14295408773) (lf 15033253899) (lf 104465416519728) (lf 14295408773)) (node (lf 4362575917) (lf 864791191127326774) (lf 4362575917) (lf 4362575917)) (node (lf 59930162520133) (lf 1026943874973335642) (lf 59930162520133) (lf 59930162520133)) (node (lf 3522861) (lf 6272586616372495335436) (lf 3522861) (lf 3522861))) (node (node (lf 2214846491) (lf 105563585773596) (lf 999906875724660804) (lf 2214846491)) (node (lf 98531217821732469624815622) (lf 14362001466) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1941613) (lf 137998641659924) (lf 1941613) (lf 1941613)) (node (lf 3514795) (lf 1044919786011836438) (lf 3514795) (lf 3514795)))) (node (node (node (lf 4630683653) (lf 1080949679992307723) (lf 1071961175254482970) (lf 4630683653)) (node (lf 94569476931722) (lf 1117002666804314152) (lf 94569476931722) (lf 94569476931722)) (node (lf 14698602707) (lf 1116998268758081600) (lf 14698602707) (lf 14698602707)) (node (lf 16577781975) (lf 138004279935018) (lf 16577781975) (lf 16577781975))) (node (node (lf 1695889) (lf 1080969471201902603) (lf 828759099599880230) (lf 1695889)) (node (lf 12416606373) (lf 1008916279237083180) (lf 12416606373) (lf 12416606373)) (node (lf 9224371956933029675210) (lf 131956025983066) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3244301) (lf 7305658325498614562824) (lf 3244301) (lf 3244301))) (node (node (lf 7896026205551422750854) (lf 1117024658043895920) (lf 12752191568) (lf 7896026205551422750854)) (node (lf 141300197695665) (lf 12214681654) (lf 141300197695665) (lf 141300197695665)) (node (lf 13208400242012121219142) (lf 131956428636266) (lf 13208400242012121219142) (lf 13208400242012121219142)) (node (lf 3375425) (lf 7305676342096147333132) (lf 3375425) (lf 3375425))) (node (node (lf 1297054836638056464) (lf 900805694495195164) (lf 1071984267951456326) (lf 1297054836638056464)) (node (lf 1646665) (lf 1080981565829988410) (lf 1646665) (lf 1646665)) (node (lf 7584210991) (lf 1130512368188047382) (lf 7584210991) (lf 7584210991)) (node (lf 3285391) (lf 8191147084731138834454) (lf 3285391) (lf 3285391)))) (node (node (node (lf 319495) (lf 131950724382760) (lf 792724797103849504) (lf 319495)) (node (lf 97318390292621) (lf 1117010363385823272) (lf 97318390292621) (lf 97318390292621)) (node (lf 120960574963908) (lf 8855392028460266979400) (lf 120960574963908) (lf 120960574963908)) (node (lf 140754200363192) (lf 138002266783818) (lf 140754200363192) (lf 140754200363192))) (node (node (lf 5436088337) (lf 15301640203) (lf 891803991053746214) (lf 5436088337)) (node (lf 105015777091735) (lf 8855392013067104190508) (lf 105015777091735) (lf 105015777091735)) (node (lf 1008927827197329564) (lf 1008923978502946900) (lf 1008927827197329564) (lf 1008927827197329564)) (node (lf 3293463) (lf 101164197281800) (lf 3293463) (lf 3293463))) (node (node (lf 50029859659795) (lf 94568469331996) (lf 127556637884486) (lf 50029859659795)) (node (lf 15235326147) (lf 981884781439172662) (lf 15235326147) (lf 15235326147)) (node (lf 131407143297191) (lf 1130493675550572552) (lf 131407143297191) (lf 131407143297191)) (node (lf 3195211) (lf 1044943974596919308) (lf 3195211) (lf 3195211))) (node (node (lf 12013854883) (lf 8855392004271011168284) (lf 12013854883) (lf 12013854883)) (node (lf 110514207752328) (lf 1117019159478976570) (lf 110514207752328) (lf 110514207752328)) (node (lf 1657386792662171696) (lf 137999044706330) (lf 1657386792662171696) (lf 1657386792662171696)) (node (lf 3449251) (lf 8191237156723686408214) (lf 3449251) (lf 3449251))))) (node (node (node (node (lf 548875) (lf 15033491467) (lf 84667764310042) (lf 548875)) (node (lf 88858040197222780681601030) (lf 1035913683316555804) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 5302214727) (lf 131954281152576) (lf 5302214727) (lf 5302214727)) (node (lf 13651122103079349665842) (lf 1130500274499485732) (lf 13651122103079349665842) (lf 13651122103079349665842))) (node (node (lf 1155211) (lf 12214951990) (lf 108857020432416) (lf 1155211)) (node (lf 62125695688745) (lf 100067101294636) (lf 62125695688745) (lf 62125695688745)) (node (lf 135804116066455) (lf 1026930673317609544) (lf 135804116066455) (lf 135804116066455)) (node (lf 17249018049) (lf 1130534361642156102) (lf 17249018049) (lf 17249018049))) (node (node (lf 7748434236364146507923) (lf 123159664713814) (lf 891806190613872682) (lf 7748434236364146507923)) (node (lf 2039993) (lf 900819985864540214) (lf 2039993) (lf 2039993)) (node (lf 1859683) (lf 1117009263874359380) (lf 1859683) (lf 1859683)) (node (lf 3260711) (lf 1071931485487562760) (lf 3260711) (lf 3260711))) (node (node (lf 33537050976269) (lf 900805692213379100) (lf 127556637933638) (lf 33537050976269)) (node (lf 125908377182341) (lf 1116998268757737530) (lf 125908377182341) (lf 125908377182341)) (node (lf 1117024664621465800) (lf 1130494775330652172) (lf 1117024664621465800) (lf 1117024664621465800)) (node (lf 3277145) (lf 127556100718612) (lf 3277145) (lf 3277145)))) (node (node (node (lf 1335443) (lf 954848892238331932) (lf 7305703371390492999706) (lf 1335443)) (node (lf 1333091880732491784) (lf 15032860712) (lf 1333091880732491784) (lf 1333091880732491784)) (node (lf 12396716465226540187664) (lf 8412697187890150195264) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 991351) (lf 137999850012710) (lf 991351) (lf 991351))) (node (node (lf 774704907278172292) (lf 136347495383051) (lf 1044928583044513828) (lf 774704907278172292)) (node (lf 105564995944592) (lf 7379562415175108132908) (lf 105564995944592) (lf 105564995944592)) (node (lf 52232909905947) (lf 136353669906516) (lf 52232909905947) (lf 52232909905947)) (node (lf 3482023) (lf 675614716802023432) (lf 3482023) (lf 3482023))) (node (node (lf 14295408773) (lf 136354475212811) (lf 1044943977012838448) (lf 14295408773)) (node (lf 105565935550622) (lf 7896107283534492270646) (lf 105565935550622) (lf 105565935550622)) (node (lf 13134604257418382180388) (lf 1035947768177016922) (lf 13134604257418382180388) (lf 13134604257418382180388)) (node (lf 3309873) (lf 693631313797922828) (lf 3309873) (lf 3309873))) (node (node (lf 6375596059) (lf 1008911880116764700) (lf 1071964470836396100) (lf 6375596059)) (node (lf 118210990497987) (lf 15435874362) (lf 118210990497987) (lf 118210990497987)) (node (lf 7584194661) (lf 1130512368053829652) (lf 7584194661) (lf 7584194661)) (node (lf 3457381) (lf 82469277925398) (lf 3457381) (lf 3457381)))) (node (node (node (lf 11074084997) (lf 1116978477548142603) (lf 8781532969282489057306) (lf 11074084997)) (node (lf 26941055131661) (lf 1835048) (lf 26941055131661) (lf 26941055131661)) (node (lf 14698569875) (lf 119860189937736) (lf 14698569875) (lf 14698569875)) (node (lf 2039929) (lf 104465416757296) (lf 2039929) (lf 2039929))) (node (node (lf 1695879) (lf 13422911560) (lf 1044931881713664038) (lf 1695879)) (node (lf 12349489316) (lf 117659287601196) (lf 12349489316) (lf 12349489316)) (node (lf 9224371956382669815962) (lf 1835114) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3211535) (lf 1044926382142177288) (lf 3211535) (lf 3211535))) (node (node (lf 12416360585) (lf 864776894657396764) (lf 130854635896942) (lf 12416360585)) (node (lf 140750441922736) (lf 8043735279319965663286) (lf 140750441922736) (lf 140750441922736)) (node (lf 128108608643271) (lf 9150666049822886068324) (lf 128108608643271) (lf 128108608643271)) (node (lf 3522881) (lf 104465953816588) (lf 3522881) (lf 3522881))) (node (node (lf 1297071879269613584) (lf 117658213859356) (lf 1071967769371213898) (lf 1297071879269613584)) (node (lf 48933703852103) (lf 1035947767908483130) (lf 48933703852103) (lf 48933703852103)) (node (lf 7449960527) (lf 138004279771158) (lf 7449960527) (lf 7449960527)) (node (lf 3457393) (lf 101165136805910) (lf 3457393) (lf 3457393)))) (node (node (node (lf 1368199) (lf 819749693805658123) (lf 91264834125856) (lf 1368199)) (node (lf 130304007577765) (lf 119853881704488) (lf 130304007577765) (lf 130304007577765)) (node (lf 120960574849172) (lf 8412679177889687191624) (lf 120960574849172) (lf 120960574849172)) (node (lf 892989) (lf 15570763893) (lf 892989) (lf 892989))) (node (node (lf 11879456905) (lf 1138794) (lf 91265371340838) (lf 11879456905)) (node (lf 105015642841239) (lf 9150548925446248644652) (lf 105015642841239) (lf 105015642841239)) (node (lf 6376087583) (lf 9150548947436481200212) (lf 6376087583) (lf 6376087583)) (node (lf 3244315) (lf 891817188951375880) (lf 3244315) (lf 3244315))) (node (node (lf 85232590831888008332066826) (lf 1008900885000323100) (lf 999910180299456586) (lf 85232590831888008332066826)) (node (lf 14161633475) (lf 123157516992566) (lf 14161633475) (lf 14161633475)) (node (lf 8781695141208057757862) (lf 138001058430984) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3342667) (lf 127552744783884) (lf 3342667) (lf 3342667))) (node (node (lf 1351717) (lf 8486466129995403804700) (lf 1351717) (lf 1351717)) (node (lf 1663051) (lf 109964048269376) (lf 1663051) (lf 1663051)) (node (lf 141303419363505) (lf 1130534358689366042) (lf 141303419363505) (lf 141303419363505)) (node (lf 3187075) (lf 891795195497594902) (lf 3187075) (lf 3187075))))) (node (node (node (node (lf 77978150488493595035746308) (lf 85770966990876) (lf 6272640667264605274138) (lf 77978150488493595035746308)) (node (lf 88859811120685952352403462) (lf 94561892663336) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 7449731143) (lf 1008922877649125440) (lf 7449731143) (lf 7449731143)) (node (lf 2023603) (lf 1130512369127571492) (lf 2023603) (lf 2023603))) (node (node (lf 1155085) (lf 1026920777309929483) (lf 1071965570347876384) (lf 1155085)) (node (lf 62126769446957) (lf 9150404810258172526636) (lf 62126769446957) (lf 62126769446957)) (node (lf 1108003719927611542) (lf 8855473093253559795784) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 1157561459784024256) (lf 16845045840) (lf 1157561459784024256) (lf 1157561459784024256))) (node (node (lf 1220755) (lf 1080981567373705302) (lf 93464394596394) (lf 1220755)) (node (lf 1414163272303001642) (lf 1026920777309962294) (lf 1414163272303001642) (lf 1414163272303001642)) (node (lf 7181492323) (lf 981902373625217110) (lf 7181492323) (lf 7181492323)) (node (lf 3522857) (lf 675616912067182604) (lf 3522857) (lf 3522857))) (node (node (lf 121506572230797) (lf 981870486714007580) (lf 15570813016) (lf 121506572230797)) (node (lf 8412670170696942895236) (lf 981894675969933370) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 59930564976683) (lf 138001058463756) (lf 59930564976683) (lf 59930564976683)) (node (lf 3440987) (lf 891794095985967124) (lf 3440987) (lf 3440987)))) (node (node (node (lf 1089541) (lf 981870490002604060) (lf 104465953931290) (lf 1089541)) (node (lf 58827831894059) (lf 954868679756480552) (lf 58827831894059) (lf 58827831894059)) (node (lf 5839167571) (lf 9150566950839874437184) (lf 5839167571) (lf 5839167571)) (node (lf 974951) (lf 1130500274902138922) (lf 974951) (lf 974951))) (node (node (lf 385035) (lf 12885426187) (lf 104465954013220) (lf 385035)) (node (lf 1466419) (lf 8043645201829859950636) (lf 1466419) (lf 1466419)) (node (lf 12765570287955624935450) (lf 126458199326806) (lf 12765570287955624935450) (lf 12765570287955624935450)) (node (lf 3178761) (lf 7305649318299359805448) (lf 3178761) (lf 3178761))) (node (node (lf 10256777044239291965446) (lf 1080989262411497483) (lf 127555160637488) (lf 10256777044239291965446)) (node (lf 12819284126) (lf 900819988146356278) (lf 12819284126) (lf 12819284126)) (node (lf 130307497435301) (lf 9150666044325327929434) (lf 130307497435301) (lf 130307497435301)) (node (lf 3522871) (lf 104463000141836) (lf 3522871) (lf 3522871))) (node (node (lf 14966579355) (lf 9150449837458353291292) (lf 1044946177512521798) (lf 14966579355)) (node (lf 127008023060679) (lf 981901273039798330) (lf 127008023060679) (lf 127008023060679)) (node (lf 16175177901) (lf 137998775877654) (lf 16175177901) (lf 16175177901)) (node (lf 3424615) (lf 6494001593950499291158) (lf 3424615) (lf 3424615)))) (node (node (node (lf 13221601413) (lf 327691) (lf 8781541976481743814682) (lf 13221601413)) (node (lf 59926672416781) (lf 16643981352) (lf 59926672416781) (lf 59926672416781)) (node (lf 51133264076869) (lf 13422641224) (lf 51133264076869) (lf 51133264076869)) (node (lf 206716307144792) (lf 138000521101360) (lf 206716307144792) (lf 206716307144792))) (node (node (lf 1140957193) (lf 1026930675263766600) (lf 909828290939273254) (lf 1140957193)) (node (lf 12349374612) (lf 126455380754476) (lf 12349374612) (lf 12349374612)) (node (lf 6241820701) (lf 131956697071716) (lf 6241820701) (lf 6241820701)) (node (lf 3326223) (lf 7305703361494888349704) (lf 3326223) (lf 3326223))) (node (node (lf 101165137297544) (lf 981870486713860124) (lf 107764488273988) (lf 101165137297544)) (node (lf 5033730115) (lf 9150539923744552026166) (lf 5033730115) (lf 5033730115)) (node (lf 131407277777063) (lf 1117024657037197418) (lf 131407277777063) (lf 131407277777063)) (node (lf 3342661) (lf 101164465717260) (lf 3342661) (lf 3342661))) (node (node (lf 3422855203) (lf 126454307012636) (lf 122052099637328) (lf 3422855203)) (node (lf 44535120437257) (lf 125359358771258) (lf 44535120437257) (lf 44535120437257)) (node (lf 16108085478) (lf 1130494776270176282) (lf 16108085478) (lf 16108085478)) (node (lf 3424627) (lf 891817189890899990) (lf 3424627) (lf 3424627)))) (node (node (node (lf 9740205138888510980100) (lf 11543863340) (lf 127555160375328) (lf 9740205138888510980100)) (node (lf 1062946280693907620) (lf 126458870415400) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 52232775720983) (lf 1008926176720928840) (lf 52232775720983) (lf 52232775720983)) (node (lf 2056429) (lf 138001864179780) (lf 2056429) (lf 2056429))) (node (node (lf 1812111379) (lf 16643981319) (lf 7305703380186586021930) (lf 1812111379)) (node (lf 9076653869361651925158) (lf 8855419034664868462636) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 123710025162911) (lf 981901274113589332) (lf 123710025162911) (lf 123710025162911)) (node (lf 3490077) (lf 882780299124572168) (lf 3490077) (lf 3490077))) (node (node (lf 8043492070650799079562) (lf 8855211860285916020764) (lf 130854232637520) (lf 8043492070650799079562)) (node (lf 55530236715075) (lf 1116992771199942710) (lf 55530236715075) (lf 55530236715075)) (node (lf 132506789404901) (lf 1130512367248523272) (lf 132506789404901) (lf 132506789404901)) (node (lf 3260753) (lf 828747003763834900) (lf 3260753) (lf 3260753))) (node (node (lf 125905692565667) (lf 8412697168098940895260) (lf 125905692565667) (lf 125905692565667)) (node (lf 12175328519692063694858) (lf 1008916280579260480) (lf 12175328519692063694858) (lf 12175328519692063694858)) (node (lf 9445818464107210014896) (lf 138000520839200) (lf 9445818464107210014896) (lf 9445818464107210014896)) (node (lf 3416479) (lf 999881586957221910) (lf 3416479) (lf 3416479))))) (node (node (node (node (lf 1335429) (lf 819740897712504843) (lf 8781397861293667696666) (lf 1335429)) (node (lf 1035927981061849222) (lf 981879282806915112) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 16040714443) (lf 9150539929242110165056) (lf 16040714443) (lf 16040714443)) (node (lf 1859795) (lf 1130534359360454692) (lf 1859795) (lf 1859795))) (node (node (lf 9887652997286160605194) (lf 475147) (lf 15569911840) (lf 9887652997286160605194)) (node (lf 91882494582086001678942224) (lf 954857684640153644) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 66526426882133) (lf 9150666034429723279432) (lf 66526426882133) (lf 66526426882133)) (node (lf 3219847) (lf 138004682096728) (lf 3219847) (lf 3219847))) (node (node (lf 14295408787) (lf 119853881704459) (lf 882806693846089776) (lf 14295408787)) (node (lf 1414162721943142426) (lf 105565330604086) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 15504007363) (lf 1080987070233444438) (lf 15504007363) (lf 15504007363)) (node (lf 3260715) (lf 675616915288408076) (lf 3260715) (lf 3260715))) (node (node (lf 120956816408716) (lf 85769020981276) (lf 1044943978355015748) (lf 120956816408716)) (node (lf 47834058006599) (lf 109958276907066) (lf 47834058006599) (lf 47834058006599)) (node (lf 13355938164705535475754) (lf 137998105182220) (lf 13355938164705535475754) (lf 13355938164705535475754)) (node (lf 3211615) (lf 1071984264596013076) (lf 3211615) (lf 3211615)))) (node (node (node (lf 4630585349) (lf 1035913685262712860) (lf 909831588668850202) (lf 4630585349)) (node (lf 90068884532267570048622602) (lf 1080969471201902632) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 14430150867) (lf 8855464081656258527296) (lf 14430150867) (lf 14430150867)) (node (lf 7986798647) (lf 1130512369530224682) (lf 7986798647) (lf 7986798647))) (node (node (lf 81605370723245044590002182) (lf 963875882433953856) (lf 891802892078989348) (lf 81605370723245044590002182)) (node (lf 1466531) (lf 8855301941074556616748) (lf 1466531) (lf 1466531)) (node (lf 122610379350171) (lf 15034171482) (lf 122610379350171) (lf 122610379350171)) (node (lf 3293449) (lf 6272640657369000624136) (lf 3293449) (lf 3293449))) (node (node (lf 12282224791) (lf 1117019160485757030) (lf 1071984266475061296) (lf 12282224791)) (node (lf 175926223011872) (lf 117659958689846) (lf 175926223011872) (lf 175926223011872)) (node (lf 1062975421309026468) (lf 1117018066946818148) (lf 1062975421309026468) (lf 1062975421309026468)) (node (lf 3473723) (lf 828753600296828940) (lf 3473723) (lf 3473723))) (node (node (lf 999903581552459926) (lf 8043681221830785957916) (lf 127556637032518) (lf 999903581552459926)) (node (lf 8486430125394151096454) (lf 1117009263874179130) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 7584211051) (lf 1130500273559961622) (lf 7584211051) (lf 7584211051)) (node (lf 3441003) (lf 8781415873493153955862) (lf 3441003) (lf 3441003)))) (node (node (node (lf 7231862348606289805445) (lf 15032713227) (lf 127553684242458) (lf 7231862348606289805445)) (node (lf 90673421238059478307651596) (lf 1117009263874179112) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 102762974726248130400632852) (lf 1008922878185996360) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 140754200477928) (lf 1130534360165761072) (lf 140754200477928) (lf 140754200477928))) (node (node (lf 2214731785) (lf 1117002667811340360) (lf 127555698212902) (lf 2214731785)) (node (lf 1396180759362289686) (lf 8043735273822407524396) (lf 1396180759362289686) (lf 1396180759362289686)) (node (lf 14832853149) (lf 16107044970) (lf 14832853149) (lf 14832853149)) (node (lf 3162391) (lf 104465953783816) (lf 3162391) (lf 3162391))) (node (node (lf 50029859676187) (lf 6715389547731715719196) (lf 909835988728627270) (lf 50029859676187)) (node (lf 6644392003) (lf 963870382929657910) (lf 6644392003) (lf 6644392003)) (node (lf 131407143526599) (lf 1130484879457419272) (lf 131407143526599) (lf 131407143526599)) (node (lf 3260743) (lf 7305793435686459179020) (lf 3260743) (lf 3260743))) (node (node (lf 11476967587) (lf 7896161312436369653788) (lf 130857453862992) (lf 11476967587)) (node (lf 110514274869385) (lf 136354475212858) (lf 110514274869385) (lf 110514274869385)) (node (lf 16040902862) (lf 138001461231642) (lf 16040902862) (lf 16040902862)) (node (lf 3252619) (lf 127556100734998) (lf 3252619) (lf 3252619)))) (node (node (node (lf 13490004101) (lf 123156845395979) (lf 122058139484192) (lf 13490004101)) (node (lf 3288719403) (lf 1080990361923141672) (lf 3288719403) (lf 3288719403)) (node (lf 103367511432038939215151174) (lf 8855419050058031251528) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 1941725) (lf 16845881432) (lf 1941725) (lf 1941725))) (node (node (lf 10403094675) (lf 123159530496084) (lf 882806693443436586) (lf 10403094675)) (node (lf 12953526455) (lf 1117015864433901612) (lf 12953526455) (lf 12953526455)) (node (lf 1008928926440472734) (lf 123159530258516) (lf 1008928926440472734) (lf 1008928926440472734)) (node (lf 3244321) (lf 891787498916200456) (lf 3244321) (lf 3244321))) (node (node (lf 1286173) (lf 7379517370382741323804) (lf 127558248497246) (lf 1286173)) (node (lf 11953868501719538221060) (lf 954868679756480570) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 132506789404873) (lf 1130525561388253192) (lf 132506789404873) (lf 132506789404873)) (node (lf 3391829) (lf 891794094777696276) (lf 3391829) (lf 3391829))) (node (node (lf 125905692565637) (lf 9150566931048665137180) (lf 125905692565637) (lf 125905692565637)) (node (lf 119860593516682) (lf 9150485886046581620800) (lf 119860593516682) (lf 119860593516682)) (node (lf 1153054011597586608) (lf 138002265882656) (lf 1153054011597586608) (lf 1153054011597586608)) (node (lf 3539325) (lf 127553415872534) (lf 3539325) (lf 3539325)))))))
set_option maxRecDepth 524288 in
private def p35915 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xea41ad84711d221074280533583a20922999c1d904214cc633483fea65f19d430e861105f60d44198532d86b64cae23e83aaa65319a498e5327a5164c960178248a647019c10792a903a2092471b531d8916140297cc6690826105c72a92471ca54a9e2cc835b09620fe2583c091254d2c0e58185c9160d2bd69238e8a8d3f2bd497192b71cea1a7c97c8e38a60303cc07c92ad1bb14be673a8af50d3e19d404592f906a20cc419982d905e206940de81b526014c5e07c86a494672a0c11a8a32a62b01d40028132a5fb4c5405f52f99cea2bd4726869fa5c64adc03786790cd20b9419b821b019203440d281bd036a00cc0e881dd033e100c97c869f1bee376c6ca8e0f1c6e396c72a81830962094c4b6469f80ca4c3c97e93170d3e09341278d8ca62f0a0c6ff8d9d1bca3a4c072818308324c2297ec679033e19a46c88e0b1bb237d47208e4504aa060c258896ca5f306e406492b725fa36f257ac06f25f2077457a8e750cea4c5c0d281bd037206d41a8833105b24c72990d31b017d1a9635280bea63f1f7c371531d811e4bdc98793011c9928fe23e8dc0947b28f42df8a3ea6030a0c6e08df91bba019407c80e502664c0498dc6e326331f7c36846a58d4a1b4a98bc67525194c5636a82a10e5f1a9c3975313835a06bc6e6531180120e92987c08901163762986c0e901c235ea985cddb035a36fa97dc7ef0dbd4be697c806f0c3a4bec10d530980ca4b32983c065007a037c03a9305817e4a8695086b6a60711f409c53019b8239b40328419017d4bfe0378af585ca086a378c7c70de11a7e143808b0cd2104c2cc8af5047a1c6c34f86cf017e03946e984b11c054bf601792ad006619a406881bd0372100c6df8db91b6a37246e6824d0b3212c457a52f98c3a4be497dc2e5059d385670a8d67079a385a97cc01f0cee023c97b8277252e02aa97bc1e504914bd619c81c4a5e70d0c17283308d4b1a943728132a5e30a0403380bf254a1b4419c86a306621c3416c820ea5df0ce416c8330a57f4afc38452ed835a04ca975c29d2486083a974c7ef0e114b9e3f886eca5cb03e4258816ea5c719dc13c827d25bf024c96f52e184fa4b7e0ef8248a5bb1fbc3ac476b8fe21b3a005c16f0dda1bc434f86a50d9e1dac05f800b07e54a3e33a928ea5b7071405f92d9a5421bea96bc66925ab02440bc52d38c3a1844036806f05f64a62968c0c5055d4b3e34d86b700e94b3605f92cb8d9a1a6c964c6fb038d4ab60da928a885308a407292ad00ce071437d86ff0e021a6c35186a50d9a1aec39680bf00f60a8c2148e9ca58f019c1148133041e1b94962c7c70e1d4b0e099807525831b7c95fc7ef0d6d4af61858330a5771bf436dc7f10db539d695d830b1ce94aee19883011ce94ae640187d2a56f024c12252b583062072959c6a70e214ac640287bd8fee1ef2957c711017e1a9c36a52a78cd24a9a956c1a50cd2069c0d48def1ba24aae04892a6a553076410752a7820a05f2952c29d254702fc39492a18fde1b3294fc053014d4a76334841508224a6e74792471d294a660668336a52f031419b529580de4a4e0ee821aa52301bc0ee821c8f9f20242f386af8d5e1f3a947c0ef251b0d4419951f98c5e1a148fc8650a51719a4944c09102f947ee31791faa50f177c39bc0d106651ace3598736a50b079c0f48624a507160432f46b18d621faa940c14305f506460b28190a4bb18bc34346ada4ba1ce231ec7e50d5a1d2c19e447f8c7a0e8423f527f857a0b428f9c64523e549f6322868f060e198a92dc68b24b549ee0a18496a4f3078c01a46b58d6a1d1a93bc1df00aa080a93ac63b0d0d49ce3a3873190061cc2938c1bd066949be18782d0a4db048c0ce526b887e49a6272812308d1499e185812905a1499632192638d1e498618686628faf1f5c30747818fce1e0292fc05904051d063cc87a70e811e4e4018792a4bb200c3f0525b8afa197a92cc5890cbd495e356873505bd1e1e4018786a4ab0ab406952538d1a197a928c539249f19fc233524d8c760b72925c62b093a10dc22e5249803a00c41c942438126077c1215247812a106c1b48402a48b1a3433352438e121fbc3945241818a031c27e523f879e3c0291ec071077e191c1de4001801200140008409079e11ec1d1813524771d7c91cc7c70dc948de038841b246b0efc2a7c54f0ab21892919c0cb019e00d2918c6290a5e48be33987ad0fce1fe20f1c1e103c61892249c647092601c420d83bea45b01c420d83bca45717d4914c42501a5489e0818450a44b184c30f8494a4471a3c33352218c82199290fc407086148761b283670596189290dc06b01de020a90cc06b07c6020a90bc42d242b1d64909c7ef0ee1484608b81f50069483e30884951789126624c86150925483633a86790a1913ee6bc84b11afd13e627d80d109f1482e224844b0c46481c16752098ce60cf43fa87f70e91481e10081f90069481625986730f26480e40187f2a403189c329852b23ff1f8c3d5c7f70f5547f63118615036606d417c51fb8ca61a148fcc7e123ef200c40051f58d1a47ce1848662a3e304340bb51ef9a02127c68f46558c4e18d432a51eda3da0c8419489a0a3db26d41928b8ca3d70ca41958abea3d326d41938976a3cf110c2228034a3cb0ae419083168447079411151e3841a08b2328c6270ca1) (ReplayFast.packedGroup 6 0x10449988e7aa5eb0694062867704f637c497a82aea7df0a140ec808b0da61c3c05f82170a86172c2ef929d1d451dae00b80bf0ed61a729f6c7a30e41383e70792df1c6d0b9e1738898a7b3077c9ec53eb880639523aac7df0ea91d8e3a28762a7d303b49f38e21050e38a471a83430bda0ad29f3c08f04ce09129f2c5ed0bb54d2e9a580bea7c71b3c05f5213817e484c21653e1817e10cc909d2130d994e1e334938702660244079817aa7bf024c97b53dd81da0aba9edc17f03064d446cb53d98126099412353d7a6ca07129eac1dd25fd4f4e03180d7013201dc9e8d3270d8d4f3e07c81328e2b06d4199422da75a08b438a87e8a75b189c9d64179812219e433482af018a03b40bc928b01fe068a1a0c32705260d029e6c293052a31129e5c32106794f2633b824904f54f1e0ed93b700e60c04583861d0c22054494f82f8a78b20149e1c7f70e754f0603180df03520714099931f0dfd4efe33c86690cea143427c53bd8ef21d1436553bb9baa4ee6076826d055d4ede0ed83011bb94d4604780ed04da4d429dac7e50e951aae3558778a76307bc16a53af8ca64af633987e30fee1fd238ac7d10e294a8605f92a100ed483e00e804b034605ea613c14b06991ac635887848e73089470941db83b61ce244cc3430661076e33481db17a2186c95e93a91ab604c41878beb275a1f84401880124ba13a4275920e83b7076c6138899164d4eb63178652984f076c44c83311cc64ea40988d5b0c760c3c6238c2709d249749d78800984f19a461986110c363a042758495184d4e2630e9388a74336a47114d3586160b3a5afc8050f2b1fdc3ca489986161ce630e93a11cc5076e19c832106624ea46ad81311cc6076c15c83190e721d0c40187510fc2202c44c830f16bd2d9e14d833c96bf49d43348d350c22186c27484eb092a348a44cc6350ca5076e3348b671132294c19c8331275204c419086110c364eb45bb93b106320c6c0ed82bb276a1d3c3a8880b24ba13a4275849516bd4ed6032833d067e0a4c14681a9047a04cc9d9d31f0e394ec631783390662356c39c93af90061f8432953ad86720cc41878e628fcb1f9c3f253ab8daa02fa9d4cddf274f2c1c6e153a5960e37723bfc7f70efd4e8e09082d0a7430b4494f8ddca73f0c2c1a6539d880639ea9cdc2491c751ad619e86b50e714e662f085d6a72f4dac73d53959cf6104c7425393812209129c8c1b5066d4e3e0e88246960f06cc583538b812219a49c5538d812219a401c803b1b3236b49c5c0ff032a05ea581c2b906312896401880124b90a6614586750cee0a6473a8b03144616fc2fd8a24a7134a7c168528f9bb216646f24b0385160a6434f8e75257a4b4c7138225045238446b78e7116064a36062928e9607013c14586190c2219d433b80830bf639a41f085e30aea2c0a14cd2bd051619d414c928c89f713ec6b14a1d82d213bc6f54299a57a4adc14586690c2219d430d80d1034a06d40dc81bd0bbe4c3c1a8932f0ace0cc424d82d9271239947368299143e13ac50e4299882a0a3414c8dc11bba11f407c9374a71319a455b8ab509d639b2981c27f05023882980c0651c8a38fc98081b126054dde20a841126ed4d260759348a53f03fc9564da5818a032494f4d85a71236946c281811b1136960c581831b494e266d38dd3030e362a97ec5d70bbe178420292fca7074e0c19b5367a6ce36d40d38db6a70f04cc07c80f51b49174e03386d30e1e02fc2e98216a70b08f405f876b0e351c663f78718a57b0c0495e538385fe0cca351c6691c82491c71f469b80ce0a0c05f86d10d461c34366869b0e524ccc95482d906620ce42e082a2a5e3024c122824904960744978538183b2151410b537f817e4df698c92a8a6f71f7c386537984aa093c705536f83720b9c19b53658dfe4c9e3ef86baa5b7019c11493649b5339d4141869f26f24dec993936f03722c1c1738dd7066237cc19c81a7029a052c6b48da900c6060496d536f8d3e4c9c9bd8dbb26de06a46f95327810a02240458dd71c4206d4993537b81ca37ca9b7c69f1b76019473a9379050602fc36686d10d361a8c37d86e31be64dbc032813305b20cc419c81cca6f319a4209841726ef38b49238e2aa6eb019405f931b02714dbe07980f926dd4dce07480bea6e3200c39c536fa55a375a9b6c0d1066d4dae3349369812a0ffa9b3c1a9035a374a9b2c03b00e94d8e71685451d0d4d863f886c4a5474a8c14f535f8cd2375c6f28545248e378a901c60f0ce6480c3e9535d8d9a1c6405f816904814d6e9ab8686a6b3189c92e93578ce6480c4005355a3ee1ea29a9ce8926523a6295cc52b0c1e4ae43d4535180aa029a385c08b00ce0764999823d0e164d3e3f8871aa6334c64386532988424ca29a6c1a7030602fc04d934b8d9a1fbc3615349811e012c05353478b7e2f8a9a2c67902920672988c413082e3a1a3b0c7630d5702fc35586d68d4f1c24388869b0d4e1adc3b09310a6871a8c9a0c6d1017d4cfe98682830cd24c3c6ec8e3f1c8635ac20b85e31a622f940b480bf0d9a1b4434d86a30d6e1d74988d31100f14cf605f83a50da24cee3ef875ca67309a4122533780ce01a47154d5181160a0c3349337081a178c6a88d3117ca08d414f87290d361b3438480bf266605a46eb53378cd238bc7449333082e1c443538761074a)) (q (ReplayFast.packedGroup 6 0x6fc27480df00c601dc03d803d04524e9c7284d958dda1fc437e81c68e3f0ce437382d9066238a2373c33901be02dc0d280c500c61b9c2e58dd701124f3c36f86e50fde1f1c36186b70da605e405f871f1c1200f403a822b1c66388c71382af27d2092c94e8d8e8e3f037c06280c900c61c7c03a80370072363c9a880a71c4609a4981471f816e375c044833901be03141468e2326a20abc6c7824b0d7f00e494e4179a6ee05e22e5c0b7034a034406280c90cd2174c2e58ddb278e1afc6ea93d9056a37b42f68def07fe4a3a35fc0df016e06940688063044e074c96186bf05121e8c6f787111c39172e0d285d31c16037c0318089279e1b7c37287ef0f8e1adc369870f0b9636547528039044e01d22e9c0df04520a0496145cb80c606949e786e50f8e1c3c36f87ef0d6e1b0c70580df01a2172c2e992c300ea0a24003803d0e3e387610985430bbd174e06f80c500c6089c15782b504964be42e982890e3e17b472393d91c394be604480c903a2001c1248d91253b060c04c45d38112069438780d1042e150c2ef85d30e3f39249ec8e1e8b97018c0d293cf0dca1f1c38f870f0da6022406f80d1018a076414280bf042e150c15785df049608f49f785cb037a3a12705c0df034a0314031929d01124f3c36f86e50fde1f1c35b86d30e1e1c7c9c58229044e3a949f382af056a4ee41258e0b1c3a076414285ed047a02fc10b85cb1c3d3a960d280d11c1e076414280bf042e4be42a185df1cbd1b9e19c80b70cf2067c373929d011219e405b819f00c6069494e93cf0dbe1fbc35b86e50f8e1c3c9c5822704521b8c3ef86ef01f205fc752816f09624e9c72d81bd1ca14e9e9dc8e1b037a384a9c5c0df034a034403192c300ea0a041428289000e00f4707821327ce150c2ef8e48a53b037c05b81a5253a4b0c14082851bb64f9c6ec529d816e08a4113938a9d4b05fc06f81a51d4a1f1c38081c69d4b037c35e929d1d494e2e9dd8ddaa53b1c3c33c80b7033e0344064866907fe00f40038e19271608a494e538b81be069406880632586084c14485431cf6177c73a4ea58cf202dc0cf806300ea08a41138ea51c324a769dc8e549d4b034406493308dcf02dc0bf81a501a2032403186691bae022407c93cf0dc61f7c377816f0dce0ffc71646e7896205e671881bd1c5102de0da80b71c524e9c0db8b0701a2032433493df280208cc94e8178846719e433486110cea186c045808d1c821a8c923847d093614244884179a7be06d471d81b5271a4fcca008ea5274e06d40d280d1019a0324031866902f205ec017803101e6100c09986e50f8e1b4c3af80bf050e087473d8e850a86159c9968e7882f301cc0bc86e7036a05e497a817f034a018c05f86cd04661fbc9e986fb049e071c6fb52f584fe39420bcc17f28024e9c0ae93c7036e06d458381a501a2018c33c86110cea186c0bc93f3046602fc14382371d0a177c2b38509093639e423e8bc284673a949d381a500c61b3436887ef0fbe1bec371813301ea071c1194da786020be2119cd8b2716369a0bcc17f27be05749e381b5034a018c33c8675012e035c0d193d3049608cc12980bf0d9a1fbc37d817925ea500e166834ca7a7035ca008ea5274e06d40d280d1019a018c04c93d30d8e1b141e387df0fe21b8c3678137017e11c423e82871cf23a142b383c2a80306dc0da8e80a7ff034420784131d163a8c9f8c5670bbd3a9675281b705b202dc71893df1c8a05749e380d1019a0324334821b1d4200cc99584031d4616647494ea5816e06d47528e28a6ef19a49bb4ea581a203243348ea5253b104420c8415253a177c2b383ff1d0d3a969ef93a7036a3a943ae875f0fbe1f1c36886e51c764fc41438e8526563a0a70ac0d10192018c03986691c32491c2018e1706a60d8c23e8e1507453a9675282d9036a034406680c90cd2086c019939c9d4b4f7c16c93a702ba4f1c06680631d4a16641108e470a8615749968e3ea52703349494ea585b24e9c06680630442150c99693ff1d1e157475253ff8ace4cac74653fd879a0e929fdc54304394cd619c82b4a65703442ab85de816f06d458380b71b851b9e06f930d1bed02de37381b5016e08a47285315a66a37d2961c0630d7e1e8c388820f0022001c96146e7a65602da35fc0630d7e1b9c98a53f988324a7298cd31904294cae0ae93c7036a089c9958e1327ea3a0a702ce050bda381a9fbcdff248e37f2995c22706724caa6f8cdf527b237c29f9c0df01c63802995d32b02ba4f1c0db81b5034a034406480630cd237ec70980df27b238ec9f787c70dca1c0409981c501e64fca995c15d278e06dc0da81a501a203240318669274e02dc6fd8e810452089c104820d01be39447098e8327b238ec04593f506724fdc2ed8e850832166405f8e7b0da2491c20187df1cf20d4c3ae932aa7ef17b4742841925b302fc96c81cca7eb4f6471d80d1018a032433482b50bda3a142cc83ff1cf54e9e0da93a6a72719a420884151b92491c6e340b7836a03240318669271a37ec06f80750d6e1ae43f787f10d9a1b7c36293f1016e0a041428e511c764e4c9f3824904963664017809927e705fc0bd53f1836a37ec06f81b71d020694031866927e236b407a813508fa39e49238e7b011a104405f53f1836a37ec06f81b71d02069406880c900c64e2c6cc8087017e) (q (ReplayFast.packedGroup 6 0x1a7c6dc80d11d0a38cc20993969c6702dc6ef829d27be4c3c0d28063254602fc6eac22b0da2384c6ea87df2526370c37182d9279d376e33a86771bb617ea70ed3111d1e103c74a4da99b523a02702d3df1c7537ce36680be9bb719d433b829d265617fa6eace131cc60ba49494db9a5ea38ea14ecdb903720a747144d95a59e1b3214fce5d0aaa394a14ecd9501a20a7c2ef85431b7206e46ed829d034a018c9d48dfb25f23a0404480df1be208441148dd49be319a420884151cf6491c73c4d95853e36e40dc8d9505023756728872d8e5a3a0a6cacdb9037238a214fcdb903720a7c57ace85051238a214fcdb903723a146dc81b91bb60a7c74046bf95ea3a4a14fce051b7206e435f8d951baa38a46f8829f0452089c7074df183724be214fc419034a018c04480bf0d9a1fbc39481b90422032471d8e51048a092c2e0829e9bab36e40dc80b71bbd36566dc81b9016e38746ef46bf8832381405b81a501a2032403186690d7e4f1c6eb8d95261e376494780bf0b32491c20186d126be378c1a983630fbe37843ae93fc9b2b02dc0d280d1019a0324031824927ce4f6401981d11b1237540438039044e02fc10886cd0a8615143f78de30e1f1adc38746bf883238140d28063011202fc36687ef0d6e387435f8df31b2a37c235fc4191c0a06940318089017e387436687ef0d8636e40dc8089019238ec12293e704961afc6cc4e1d883238140d28063011202fc36787f10ece36e40dc80d1019219a41ff8089083239ec25883f78b320fda702cdb9037237b606f8dfa9b730a7405b8db51bb6373406480d10cd237b46de82490066100c6e484b11b76077c6dc82270cf219d42848a6884234abc1084ded853a376c6e693931b76172c05b8db5011206940688063050a38146e885df0a86387410887110f461b546f64e1d845236fc3968dce9c0b0a746dd82851bb637349c980b71b6a02240d280631c0a372425885991b6e037c05f86cf0fe21d9c1fb4e05816e36d404481a501a203240318669248e100c6e3835306c615146e283cd074a1d743ef86d11bdb02fc06f8db69bb70a740de8da98376370a396c0d127c9172e06481d103b209246de439f8cd2104c20b93f6842b172c10a429d853a0e7c6fd45cba4860a8a1cfc29d1b2e380c396839f016e03446e98da90b96376c1408285051237dc6fa8e07256e0aa42ed4ddb816e374c04481a501a203240318df9068637dc0708ddb1c0e177c2ed85430bc20a8c39587df0e1a084499993149bb737dc20c92f10d3637d26d4c0b71ba602240d280c500c608a41138df91bee37c444c83431b511cb614e80b71b2e1cb46e94d97837a37ea396c08906720e7c14e81a5018a018c701872d0452089c6cb83311bee37c46d4c2d9056a4fcc1428e0508324c5a6cbc1a5018a018c97c8e511c263a0c15782b527b24ee42f693f5049638ec6cc8e85050a035c20c93848e5b0a7470183390b9637ea387c3bf078e01e2373c7f70faa183a2e5c0f9073e0a74031866906620b642e58dff096229322e5c1a501a203243349247080637f4019847d049204e46fa86e5050a4b149544429849608ea1cfcdf3053b1b9c1cf829d0852172c16c88991c4d172e373839f053a02dc6eb80df034a018c9e785c38dbe1fbc37d81cc88530e7c0de86e7053a04c40688e23265e36a42ef85db1c6638c409886790c2219d430d85550afe38bc2848e2b093611f41e88c6c853b06f406f80b7034a034406480630cd2172c3878d971bda1bfc38087df0f8e1a8435d86e30e1a1b4c396829d00ea08a410482071bb6396c04480f9017e005c208835327d50a7606f81a501a2018c0018005026a0a7411482091cb602fc208936b1ca90a7623880df01a20334031807b078e0a747078e5b050a4ccc23e85430786394a14ec039000e000c01b80df034a03440318281053a0a8c05f821102fe17842e185db085137b606f81a503990a760d280d1018a0324140829d054602fc108824b0bc2170c05385db1b45365e06f81a51b2a1c7e35d87df0dfe0732387c5cb05b206f406f80b7034a018c44c8ddd1cda03e43878e111b2a1adc3f786df026a11dc735470f816e377404480df034a0344064806327b24f6c71c92cb050a02fc20893311ccd172e05b81a50ba61c3c6ed8ddd0686172a387c1a50ba6037c031808901f24f3c9e086df0dca05fc0c187ef0f8e172c35b86d30e1e365475283430e3d36560318227007a01d238fcd9726a238421cfc6e701be02dc0d28063073e38a42e98ddf1ca203e49e793c10dbe05fc0c187ef2586366435b807726a200f4709439f8dce0e7c714416d81f202246ca816c873f02dc06f81a501a2033403186790cea377c97c808901f238740bf819d033e37b40e28053069e1bfc38093e70fbe1f1c71d86a10d761b8c3698285026a02fc238871f00ee005c1e3839f06a60ef473c471f818a032401e8e1304da02aa373c3390dce0b64198871f1bda38769618e1d018a032401b80390152366270ec0b71bbe037c0d2806300ee1aec3ef86ff1c3a071a97cc0c903a207649cd52c39cfa4a761ed8e7e9c3b03140648e0b8302060c6d68d9900a602a26f6c0b705b20cc46ef80f901be069406880cd00c605fc0e386ff0fbe1aec3718ded026a0f1c2388e7f08f60f6473c8e7706c20ef26f6c679016e067c16c83310262) (ReplayFast.packedGroup 6 0x3992376c29d0daf4f7c71c46a38d9e1fc43b386ed261e069433486a302de004c71d8e791d0a491c9628e7a8d470314064817f1c1637ea1f8c6d7017d0e7e6e684b11b9108ee0b0829d01a219a46d081bd048208ec1cf924727e24e521cfc1bd02c239e2120ce05050e39e49f88e84847702dc14e93df261e069403180bf1b4208ec36687ef0df60694977423b9b4206ec1208c4504760e7c703423b853a4f7c0b08429017a058c0b2817f144602dc98781a501a20334031818103060fc4209936b1b9236c46ce8e8726a2369470c824b007a075411d871d0fbe1a8435d86e3002e01dc9978353078e11c41de43f182ca37141f88bb088531a8c2098e48848336840de829d27be31149cd8da1037631140b28161144602dc14e93df261e06940318669017e1b3436787ef0fe21adc38d8db30852491c0b281bd1d0a2f4c05b829d27be4c3c0318241000e4b0c03b442982fe37f40c081831b5e366c9a88da50852385a6d9c0b7053a4f7c98781a500c602fc36887df0dc605840668e3f1b7a4f3c16c82210aba391a6d0c161016e0a749ef930f034a018c0b68a3d1b6606fc6ed8e75050e02fc36686d10fde1f7c37d86e31b42371c6e692431c05371e6d0829d27be05840b680b71b6606fc6ed8e75050e28f498781a50cd212c46e392471bfe4c246e44dc782c202dc14e93df261e06946fe93091b8d368605b829d27be4c3c0b08a3d034a018c0b68db3037e376c73a8287017e1b3c3f8871b0cd205fc0b28de11b423a2a6f0c16502fe02dc14e93df261e288c0b08a3d034a018c0b68db3037e376c73a8287017e1b443ef86e30eba1b3c3f8871b0cd212c46f092471bfe37240c081831b6236749a88da5049638526f0c163034a371c275932e9bb7288c14e80b7037e4bcc0b080d127e239926d9c161037228ca51ec0d10cd236cc9fc8e8b27fe28f26d9d3f11d16102c7444da19c06491c0c081831d2636cc6d085991b4a092c11f4dc58cd24a6a622c161053a034499593f11d1928ce3348e791d02491c2588e7a82db1a8c2588e4482c302dc14e93df261e06940318c451cd605846f78dd91bc20a1c05f4161988a0a749ef866902c205b45e88a33037a38ec742938b17a7166473d4a338cd205840b68bd1254e39ac622839d016e0a749ef930f034a018c30c8611037e4ccc73a80bf0b9216fc6ed8bcf17a64d7c2b5857f01f22e5c1e88dca82db058495381a5146637140de8d9702da370a6e2d2a71cd6311405b829d27be4c3c0d28063037e39d46e280bf050e38f407c8dbc9b8b3714519d2a71cd631140b18a33037a38f4998416182c24a9c7358c45016e0a749ef930f034a018c9c98ddb017e4e74999c39d0cd2184430d849b037e4ccc73a4ddba54e288c05b829d27be4c3c0d286cf0fe21bb40b780f91bb6370a9c9c161254e39ac62280b7053a4f7c98781a500c605ac9c980bf1c7a4e760de939b9c760a1c7424e3d853a4f7c05b81a501a203240318669037e39d41438dbd1c8a11f4258932f1c821b9420187c706a60d8c3af83a3079a38f29c9c1a50d9a1fbc37d8dc525df071c6cb4dc58da21f7c37186cd0fde1bec9538a23053a02dc0d28063037e4bcc6fc8dc52487071497793ce9b8b4a9c735829d01a2033406486691b9a12c46e4840324860d8c6e252a79cd6311405b829d27be4c3c0d28063026206e46d48e3b1d0a0a1c05f86cf0fe21d9c9c592a71cf54e2e05b829d27be4c3c73581a500c631147428e3b050e02fc06880cd019219a49bbc40324860d8c73b416182ca05849afca33037a31145198e7503720e7414e93df0cd2184430d849b26624cce1438dbd1c8a11f42e88d16a66328cc0dc8a23053a4bcc73580b727be4c3c0d28063017e1b443ef86e31b824cbc23e8e6c946705fc7358c45144602dc14e93df261e06940318e3b1d0a37ec1438181030602fc6d68d990d9e4d446d287f11c26092c34e871b1465385605b829d27be4c3c11d823f03aa387c70d85991c2937867358c45053a02dc06880cd019219a4967840324860d8c6f04dab9bea06046d5442983aa10a2997c06302694c5606880c5019219a41ff80a91b3a12c46d0531188fa3722967c29d27be02dc9e3928fa51e37ba962c59907f14a4e06280c90151490e36887df0eba0d4c0198063079a4fec1d24ea585b2086a735cc45082e373e73a8e84988b03440648669188a103c20483ff1d213116511829d016e31146ef92f31bb9311606885df0a860a7499581a51d063a6c0dc81bd07a2373c6228ea09cbb365c7014e33a5e639b2622c0f91889376e9798dc09bab4c9c3ba4c4580c63112511c29d1446394434f932b1cb9311623e813524760ea25c6d36b1d0d28f69238e9294670a749ef8e3b016e4c3c06880c900c619a401e81d5002e08f41a985992739288e14e93df01a2032433486750cee376c2ed869f069e36e45198a3d171a0a6c7428e3b1cc63a0c622803303ba100c13b8e7b0b32288a622c29d016e377c9ef930f034a0334031821d0436157416c82e91cf2370c20b9316971b376c14e80d10bb61a7c33a834f146628f49ef8db9016e0a749ef930f034a018c6ef8e850b8a02fc6ea92a4947b03442ed8297052a28f47424a338cea0a740688ddb0bb61a7c1a793df1c6628cc5c68c45046a38ea519d3df052628cc71d4e33853a4f7c0688ddb0bb6)))) (q (q (ReplayFast.packedGroup 6 0x38b46c7835b02c51c3e0318545044e084234dc6cf0fe21a7436687ef0d8602240318e191b1a0d6c01c816382c602622e8c5d107a63a7a2e8c09300c601e401c803d1b464ce470f41678cea19dc2ed85df0aaa17fa0afc66902be059c34d92471d1617443888e811b621b56751870f050e105c044806303b21b542a288a30421287633a86770bc617ec2e48be88ba3057c0b38ea30cd21a6c9238e8b082e391462285d11d01228e1148e5a8d37059c34d871181be380a34dc15f02ce3a8c74984131d02174472285990d361c3e7188e330d3d1a6e0af81671d461744722808902ba1b5472d82290d36287451846d5816e376c19945d1811202dc031809325ee38c41248337051207440ef82d91c36089c10787110f461b546d880be82c7058c00b4167a7e617440af81671146373c14393f9035e022403180bf0da21f7c3ae8e150d3e28cc3878e7c9c2b057c9fc8089035e17440b388a31b9e0a1c03180bf0da21f7c3ae8e151cfa37d69798e68978b031c15a48a3a7e617440af8dcf050e19a40b3924727f206bc0448063017e1b443ef8df5178a228a70bd3a11c4d2f16386875d0e1e2f12451cdcf1cf238ac4518e529beb057c9fc8089035e17446e7828700c602fc36887df0e1a1d743348167248e37d470ac669248e02dc3878e0b9cf20ccc703c3431cc937d65e28e889bc302dc6e3ce291b8e0cca6cac2d9066d2f1614380b700c638bc73e81d90a8a0cdc16c82168e1f018c1e880950cd213ac1d18353080117463348167248e057c9fc81af011202dc308861b1b9e1c3c9ef816d1c760cdc1998c4505b20bc419c8dbd093637d407c847d27824dd40b285d117891c3e6ca870f02cd371e1a18e268e1f19a404a870e9b3b16fc2e0934702ca283a6cac66902ce491c0af93f9035e02240318e491c4238ec1448c4526861b8c05b833705b24c046de936f1c71311607080d701c6390c72b93e71b3d2f4e01c809c8e1f0924019840082cf057c2588e9502ce390414393f9035e0224031870f017e037c6ff470f82be12c474a81671c820a1c0d780b700c61b443ef86e30e1a39ec19b833305b20a745e98e2c82cf057c2588e9527f206bc0448c4502ce1c3a622c0e101ae39549f38d9c914708a434d470f80c6024c97b82491c5a009401981d103be0a2470c80bf044e00f436682110fde150c3879362853b018c95482291cce0d0c72a41678196057c2588e9527f206bc044806325ee092471681df0512386405f8227007a36520afc669053a228c7498e99080e059c0af8e45188a36c60d38e02988b177c2a188a31d2602dc74083371b623114394c40700c60d6c3944c459d1615547504a3d80c61ca61e883a482bf176c2f088a31d32038c51e8089016e018c33b809325ee09141248e31049600940ef80d31c360aac1138e5b04fa0a0495180a302be25320b3c8a31d263a6406584231d160d6c1e88e8102ce39146e38c4526251c2695487090d4e0a8e3f785430e520a8c2eb4dc7816e0ccc19b83d111463a4c1ad840701c602240318db1074a150c2eb85e11b8e09fc72d8ddb868639b26e3c40727c136863f78da09b630b64749840701c60224031875d0ebe1f7c3e386d10dca02fc1428e3117a70bc49e7839e82cf02dc19b82d91d32038c044806325ee092471881d103be386c113803d00f21adc3f78699002e059c0b18bd2847708ec05f4da18ee210ba511c2290421228e3348db126d236c42ef85db147a368425881af016e19e433a8e7b14460ccc1cf80f91b8e36cc28488a29b8f02dc19b82d90cea19dc2ff8e550aae09fc71681d9258d36ce92a834325a536c651e84b10cf2184433a861b0846107c7438a2309360e7c23e85091785368625881af011219a46d085db26d202dc73d8e911c820ccc071840b01264bdc1228e2d0552395411492f09b4302240ae86790196101420f8e7b1d22390407192f7049238b40ef8e19044e4bc472a93e71b3a37fc0cf8183129928f60b2816b147a36846e680b71d020cdc19982d906724f0470142a38bc20a8a6d0c669053a36826d7c24d053136862588a3d02d6059405b839f1cf60cdc19982d906724f046ff4a3d947a3a04622d36f1cd92f4e74c8089080e2f4c722828526fd2f4e74c84070112057433c92f11cb64f9c0cf8950947b12c4334829d144739ec9b78e668d47024c12480330cd2107c201429d812a107c1ff423b8da24c9c03c4161a7e23a2205bc0b701c2037c14e8df702c24bcc6fc41619bda02de14e80b701a219a40b0823b1bc6491c9f892ce885339e49238e3b1d0a0fdc73d423b988a1a8c0de80d10cd208ec2149247272910a69b58e1c847710a462280d1053a058435181bd048208ec05b93df261e06940318669017e1b3436787ef0fe21adc3b38e851cf2491c73d92c3258a002403b4429988a034414e81610d4606f412081bb27be10a46d946a3853a4f7c3518c4501a205841208e75050e288c376d2f31c711a8e622829d1446058451e823b016e4f7c98781a500c602fc35192f3037239d405b829d27be4c3c0d28063017e1b3c3f88767047619a43768bd3248e368400980f9258a37226d0cbd30dda19a492380b7053a4f7c98781a500c602fc36887df0dc61b3c3f887670d9a1fbc35b823b1b824cbc2388da1258a399a6d0c0d1019a018c1a98009077a0f1c03b4bd382c2) (ReplayFast.packedGroup 6 0x2fc717c669179634a411b8e3a9c230f446d8c6cd0fde1dc474a8db09bc34f3c6e64db18da21f7c3ae87291cf5005605b861d0c223784199833706860bec00a84051b62384462293291c5d384673a93f9082e4d4a6d8c4050812371c35f4015802a378405b833302be19e433486751b8e1424694891b1b66176c69585bf1ce928f631391fa802b02dc6d88015034e28f44518dfc802b378400a8e75016e0ccc1a18e271bf202dc19983391c2137e605b8333068637e2708c08900c60a2496c4db19bc202dc19983431b62069c6fc4db1802a378473a80b706660d0c71380b71bc20cdc16c833306860ce404480630512151405f8db10d9a089c3f78df91c221bec9ed81c4802b02dc6f08333068600547344db1a63202fa00acde1084a28f421180b706660d0c00a8e64947b06bc6d840159bc202dc19983431c4e378420f80cb016e0ccc1a18089002a0a147238e6706b628f43944e478a86175c2f682a9048a391a51ec15f0112386a00ac3d1016e0cdc16c8063017e1b3436887ef0fbe1dc43ae870d1d2a28f400a82169d2b150c2eb85e1086537866f08e7c9c5f10143348c45248e3a642088e909bc338bc74a84051bc13a567148e2f1bc2057c0448421084a107473c8dcf1cf615141ad8e1b0e513a4e3ad8e3d8fe21d9a719c09301a538be0af808900c619a47178e3d0d7e3a047148e79035e491c73d8e8515ea02fc36686cf0fde1fc435b876707e64a747194e859c3e176a35fc6690816101c35f4e7780c602fc36687ef0d6e01e400382109cd7024c1228e578556034a71ece2f02be02240318669019610147408e79035e491c2118e7b15ea373c05f86cd0d9e1fbc3f886c30ece0fcc0048e3d07ee38ea71ed3e7048a3664125809c9c6719a49238e7b00c60d4c004835700f239dc1138e831c260f7429a805d072938be0af808900c619a430c8611073a10241e88e2f188a2bd42ba8e811c52373c0d78e329c5f0f44204839d02be022403186690c3218447408e29035e38bc6e78af50aea38ce2a280bf1a5e1b342df8da09c5f10240af8089083e39ec1ad8e1b0e52150c2eb8e1f8bda3a0a70dc75b0fe21d9c1f94e199b324f9c71d4d8d80c636320afd3f302bd385605b83330cea4e0c1a84e07816e19d433b93f10bb6177c73c85570666381c2ff4e0b8cea19dc2fd86190c2238ac72985750452178c0b54dc78cd2371a14fc0bf263604d210ac0b700c619d433b8333066e176c2ef833905b217842ff85430aaa0a7c71582290429378633480b71b8d363603b80090745058e33a86771b19057e334815f016e058c6e3d20d09f936560ae81a726ce37ec6c7c2f1066d35463b8842c97cb10242ed85df0bc205a62a1816894ff19a434dc095080505a61d492150865058e0af86190c2219d433b8421084a373c0b18e791c2a05a472985fb0d3e178c7158575045205ae53f85c9150505a605b815f0842382c0b1c15f084a373c21086190c2219d433b81631cfa05a472b85fb0d3e38bc2ba8545045229f42df8a7e82d302dc0b18e7d06660d0c734416382be10946e7841d080a022403186750cee0f440b1828702d617ec34d869f1cf639442cc85e317d205a49f0469b82be109433a867702d617ec6e78163050e0f4420e8421080a02240ae80630c3218442ba8a1d0b321a6c05f81691447288c2e08be8943b02dc0318e551c5a4d8c1148d508d371b443ef875d0d9a1fbc3b883d10e521514711823f8bc610ca0b5c15f083a28740b58e7b25e6399a0b5c16b143a057c2128dcf02c60a1c1e88421080a031c067808900c6166411f8be30b8208740e88da126b908fe1e88b9f0c3218442a1856b0e5215fc3ad82b30fe2092c38d823e82d728740af841d016e05940b5869b1cf60cdc19982d905e20ce46ff93c11b911a6e202808902be10946e78163050e018c0b480bf0da21f7c3ae86cd0fde1dc41e8869a943b057c0b1841d016e28745f28e7b06660d0c7334be582be109430884210c3215d46e780b70b322f8c2a28dc6943b057c2128dcf02c60a1c20e8405011202dc0318169017e1b443ef875d0e1a37840ec85450e52085c6ca8e7a82c7057c2128163143a4f7c34f8e3a943b057c21286750cee058c2fd83d11b9e107421084050196057430c86110aea1b14122824b03e605a45118545143a388a511d34717c907ce376808900c607cc72a8e2d0452178c95146ed85060a2471146c580c601cc71b8e210452151499f416382c64f7c3768e3a82c7057c2128dcf08421864308857502c62ec42e48bae82c7101404480b702d20594362816327ce38ec19983431c71058e0af84251b9e10742028d911b1e0a240b146c58072026c36287f10ee6288a70ac4211d11311630c86111889380e33a8677081a37146c6cd8d0bb5376e1eb842c9b474fc42ed85ed1d1936362ef85570bfd31162ed85df0bda15c2511c3d108590ffe04a83fe8e0f025433483ff883a0ffa34dc7290b8210ca0f9c08900c602fc34d8e2301261b343f78707048a092412581d103be382401e822b03e51a6e0498063017e1b443ef875d0a8a1ca41248e5703a2288a0b1c0930112018c05f815f016e4f649f382450492092c0e881630d36228e33c86690cea1084388c50d09f91a6e36687ef0d8602245e98d9a82c7022403180bf0d9e1fc434e86cd0fde1b0c34d803d0e1e)) (q (ReplayFast.packedGroup 6 0x18c21284231c563a2c1148281035e4bc405f937d1c7d0a76729842302cd08ee98e8dc282d305840b4801502ce39e20b4c4231cf1058600a815f0cd2186430886750cee0e7414e85fb02c21a7c73a857508520a8c71185450b7e34ba0b0c0150cea19dc14e85fb02c20f440af80b700c619a4728823b1c8e373c28085e3085211c40b4423b853a17449ef939b002a08ec72845d1802a19d433b829d0bf60e740af86190c2215d46e78e510853178c151429d82c20f4400a815f0cd219d433b85bb0bb6177c2ff857f0aee15f463c8c810c5247ea0f9c0151ca1058600a815f0cd219d433b81f327be058434f85fb1ca20a747238dcf1c7610742f182a59cf61664699429d802a07cc9ef81610d3e39449cd823b87a2022403180bf0d9a1fbc3b8823f1b9d05860f980b7084a05847238d8f2625058620f842503e64f7c1e8839d002a057c05b80630cd2184430d8161066e0b6417282f1093608ec152827f053a345c11b8bc0854b0f440448063017e1b443ef875d0dc6372473682a526210a7672d847d1b7d08ee1ce8e451c8236f41ad930108fa1ba43b183a282c3107c1e880150112018c0b08e0503e70f441ce801502be057433486190c2219d433b823b0bf615d412081f3035e373c15185e31ca2388c72d829d0a8a1074697859914390a8e3348d330b9234c214ec0631c46383c1518545044e1a9a0f9c0150476090404480b700c602fc0f986d10fbe1c3414e83371cea0b649c08e16853b005411d824107a239447148089045239dc2a28dce84832bd43768e7483e70054065815d07a208ec14e82450492092c019808900c602fc36687ef0d6e090421481f31c6a08a42e844298cd2100214ec39d0c2218642ba86750cee17ec3628e488483388c7078e5f03a61c3a11dc3d1002a02dc0318425047602e40d78e471c62396c199833704520ce416c82410e123912120c0cb049209140e8824b25d508ee2128015011202dc031823b066e0b641208e311cb608a414080bf26fa10a2120c015048208c414e9303050a388a14ec241016e08ec19b82d90666107c0448063017e1b443ef870d054a0a7471642a58112018c05f86d10fbe1d7436687ef0ee20f4474a8728848302dc11d83330672107c06583d1002a02240318241049209140ef824b08521b541408e2d1c1200f411580790d6e1aec3f787df0eb21cac39482a50a864e6236ac01500c6388c72a8e0f06b600f411380790d6e1fbc3ac83a308ea3962214c0cb07a202dc199833904820914125841f00c602fc36887df0eba1c3415192fd254a150c11487291c590a8e05b833705b2032c7118e0f044e4c8a120c0631c6e38841408229017e39dc15186cc8477032c1e880150112018c1208e3b0492077c7148e511c260a04114803d0475090620f83d1002a02240318161a5ea36c405f4015802a090420282e90daa05846e7841308511b561748405081e10a69b58e9085d31014204840d080e37149f88b8c8483090400a8df51cfa090600a80b71b2a0ba400a93df016e19e4334867504820cdc16c82f10daa10a47038e750e2202240318e451bc20a1c99046d58482005405b833705e20ba433486110c360e7436b842910fa1b5424b850090fb4bcc7088e6c8853090436b8015016e0cdc17882d906664bcc17493df02be19e4334867509d237042848dcf1d3e176c6d982a9124208d443e42418112018c1748015147e090405f86cf0fe21d9c9ef815f0cd210a41748da3002928fe174801527be057c0448063147e39949cd80bf0d9e1fc43b38e3b1b9e3a849cb4e659d0238461e880b700c619a4280847117c928fe174801527be01bc0af808900c619a451f939b017e1b3c3f887671c76373c7508e7b012a4dda51fc3d105d200549ef815f0112018c2ed85e109d238bc9f042e9802a4f7c05b82e9066e4bcc6ca82d905e228fc6ff8dc11ce937860318de09b8302240318e39050e02fc36887df0dc64f3c6e04dff8846399251fc2e9002a02dc19b82f106660ce46ca92f327be057c04480631d3239d451f8e11083a1b5c14380bf0d9a1b3c3f787f10df61d9c75081cd1bfd3a861ad92c49b930e8c009835b0272372236bc01525e61b5a708c6d51c8928fe1e8839d02be022403186110c3613a4708849b050e02fc36887df0eba28fc734c6691cd13a66174801525e6109473682e9002a02dc19b82f1084a19d433c85091b2a4f7c0af808900c619a47088e99017e3a7c11b8d289d3f19a45e54e99883e0ba400a80b7066e0bc46ca80630da21f7c3718e991b9203e423e81349d331b3c3f8876702be022474f4e118c3618441ce849b0cea19e428486691b7a11f468942e985d2384472384211cf13846174801527be38449cd815f0112018c33480bf0d9e1fc43b3842885d300540af8089016e018c1e88e99035a391c6e1841d1cf60d6c1f987690fbe1d741744e99802a4f7c708939b02be022403180bf1d321b3c3f887671d02107473d8e9f86b60fca74cc3d11c2200540af8089016e018c05f86d10fbe1d746e78e9905d30ba47314e9989d20e7433486110c36126c6e1847d1cd3345c2e483a885d301bc174821b044200bc2a1814708e20ea2708c4250846391c7088e789c8f06bc7404e2f8cf219d42848e2e9c23107c2128e109c3f387c15a4e11802a4f7c0af808900c619e433a85091c22) (q (ReplayFast.packedGroup 6 0x166411e93cd150502867318e2901420cea0afc06b02bd136621285da82bf013c04140a1884a39446fd80e5034e19d4714828100ce00546b8806b011219dc73e815f0d9a1fbc3618dc7018a177c2ed85ff0d8a1aec6cc8037009e060c05086d526f10cee6fd81a701123944072806705023a0420880bf0da61f1c3d086cd0fde1e7425885bb0cea0d3c6ad86790cd214243538c2d179613c419d86390d0a200440288030fee1fcc39d87d509b247941808b6289b3165c2cd83150ce6183c0c2843709b11b56049867725c20912362c04b0d7715fc041469d8da602fa17ec14d05f906fe203937282bf101c05f80e901ce37da05bcddf016e032400a815f1ae206fc71d86bb049106fe05b815f1c5239ec34e8dcf0b321b140df8d97272a2bd497c8067002a35c404481a5018a032415280bf0d9e1fc438d823d04961b5402580aa8dab19e46cc819f03062762362c1bb08051a7639680b685cb012c949416d8cea19e4284866902da32fa0afc089016e06940689337188a387457a8e7b1c52373c73c92f906b615141728dc301f2057c2cc8e3b1c324f647098043002e1a743f886cf0eb602fc99680d91cb9057e3088e2901a231146e78e790a8a00546b886190aea19e40af8be302ca283c73186bf829e0672172ce2901a231146e78e790a8a184430c85750cf219a40988da91bf612c40af85991c7638649f38183033e27e205bcddf016e024c12480151ae20b9435dc6bb1d050b9605b82311c324f6470980431c52019c17293951cf6022457a80930492074473c835b0d7e370c07c81ad002e1a743f886cf017e03646fd46bf9c520b946e78e790a8a184430c8575002a35c405b93e70cf205240d08d8513ad1aee0778025003e10a61f0808285cb377c05b8429084610940498249002a19a4308861b1ae239ec7408e7905ca12c46e1849b08fa32c2214c0930492009473585da85cb00bc012861d0c22186c0a682f70922051a11dd34b013902de33c86690cea08ec2148e3b016e39ec6e7859905ca1c44201c39d14661a9a172c421080502de71d823b0852184405b861b1cf6373c2cc815f09623a0424b93be8477377c05b823b0846177c2aa8e828477187430882fd261e19a430d9337188a08ec202849b1cf638a473c8e811b860d6c23e84b116b229841068e1b075502de05b82e508511a9e33c86690cea17462848d2888534a3c9db42e585ca10a40a68e668853184405b86191c760b9420193290aea38a473c8dcf0a8a16640af8be302ca4d1450744039cf619d433c85091d0219a42588dcf0b3234a2172c0151ae102de03680150cf219d41728d6301de02dc62280d32652142447242e5816e3114994839d146619d433c93290a1201b400a86691ae203bc48d80d2854b39f40738dfa853b00546b280e71af505a671d82851c5102de05b816882fb12c47364169818e387a05bc675069a00540a68d70802b05a40be80b7066e0b949c4801484771094622401582d205f405b833705ca00546ee42118e2a4e441a182fa82fb05f470a816882fb05a400a80b70c3a1844199833706864e9417d4169802a02dc3348ddf012205f40188169080239ea0b4c0152752377c3348091016e05f40798023005e05a410893c7011a08ec71493df1c7636e42cc8dcf07ee0a7403182a5017d0fde202840f27e239e2152c0630da21f7c3718ea5026508ee00a93a904760a760d48dfa847705a472880152752377c3348091016e05f407f8dad04224b6c35b87ef0dbe1b34140808d01e6018c05f8135080a104423885011d01085610a8dd08423037c0708df682d300549e380b700c619a41088ddf2752373c048817d271a00c40b4808b050e166473d9247080639e4202841d27e639f474083d103624a8210ac5991b79084600a80b70cf219a49f98ddf1cfa024496b817d004603fc10a80152752377c9c68063080a107c21284231cf63a0473c835b0421085606980ed034508461e8847d00ee0e8c0f9d2dd0d6d05a600a80b70cd2377c71d816781224c940be416180c602343b08728802b005406f80e11bee058400a80df1bf105866f6801482bf38a46e786690c3218442ba8e790a8a34ba00ac0151c2a39f400a866902be101405e8409081a101c6e28e03042a05849238e7a82c3102420386bf0e0e3a1a0afc01502be19a433a867702ce17ec0b4869f1cea05842f18a710452385a0b0c161002a059c0b4869f1cea382c120808902ba02dc0318e2303e602fc0d7930b2652396a0f9c0b700c61b3c36887f10fbe1d9c38681f31c6e024c12483371c1e074416c8227041d07ce33492471caa057c04483f682d3005433a867702ce17ec0b0815f03e6174414e81f3002a19d433b81670bf605840af80b70cd205a410881ad0476391a108c16715ea07cc00a86750cee17ec0b0815f0112018c6e78e29054a178c21482290126150c951821104964e3a14ec1f3002a19d433b81670bf605840af829d0ba34f7c152c6691b9e39e471d85e3248e0a9214ec1f3002a19d433b81670bf605840af81690842391c334815f02c2059c00a86750cee17ec0f98169248e2bd4065808900c6373c7148e7b0bc608a469992a30b32092c1228e3a82d318643088e8f0aea10a20b3c161002a02dc0b4833702ce058c1728dfe82cf005414e85d1042a0a040b38e2a8ba302dc19b82d90112) (ReplayFast.packedGroup 6 0x23c05740ab811e02aa10dc06f04350ff604a83fc88030254200421f80de087a10ec06f043908860378220848f024c12344c98cd21322265c6690995133633484cc898f19a426343bf80e20efa0a3c06d028d02a604780a8814f023c05340ad811e02b2041c06b0105166e04891f082ef02440bb4175812205d20bdc09102f5133e33484ce878301c41e043c380e20f0a1dec0710779002e1f7800a8493024c12445978c82496a214c36924590fe6027921a844701bc11143f7802a360a1e2c0151afd0e7e00a8d7c86bf00546bd435d802a35e219dc0151aed0c5600a8d7285cf00546b642e5802a35aa152c0151ad10a8e00a8d66853b00546b24245802a358210ac0151abd084600a8d5c837f00546b14075a7ae01d20bec7d10e4902fe321865e816f01c41e2400b81421874308800b160e0842005c0a1011a19e40058337252e4a6419880c901a206940dc81bd02fa4f649f392b70492067c12582a9003e176c73a81bf048a02dc10a93b6816f0284005929725320cdc068833102fa4adc15485db0192092400f808d034a06e40de93d927ce092c0df82451cea02dc05f41bf802a06fc6b040b78142002c19b81bd113202da122c6190c2215b4214857482fb09149db80a100160cdc0de88990cf219a433a85d101420cdc0de817c848b028400588991bba002c33c80a1048a226419b81bd01a20cc433a8e390b3239d42ed8509055219a474f823515e109160508337037a22640be40b782fa3772005c0b70c221874005824505f508563348215144605946ce8a12848b187411bc14905a1085615185c11a5d05a63a2876e817f16fc15140b78d9a002e16c80a1011a19e41a182e706664d9c0de8169001602dc9ec93e7256e067c1258215037d02de16c800b01420d0c19980c5019219e405f82370096053c05b42378cf2067c10ac14f1b0a276205fc2d9001602841a18333037a0314173936707ee023400a8d691afe35ac208828503b20abc125823d0e361fc4367829d017d002e0b480a106860ccc0de80c905ce4d9c1fb808d0cf2002c9ec93e7256e09240cf824b003e06fc0a793871b0a1b7c37187ef0fbe1b0c37782151ba64b9472e42158496023411b82151b1108de04680f902de4c5410ac0d9013d06fe00a8d631aca13ec6b38d5d01f2010c0c180d9013205bc0bcc6c302db1fbc375400b81420d0c19981bd0cf219d4005816d050a08dc6eb8e310962142474f416d81420d0c19981bd01a2376471082891cea31141ce816c801702841a1833305ce4d9c06481bf02d206f40468215048a166c0bc8dd31cba053c07c841109623614005424581420d0c19986790d7e0b920bcc0d126ce0fdc33c819f0b2e053c9c386e50f8e1b4c9f78179017d085633c86690cea376472284b1029e141c0ce8dab13e906fe00a8d691ad60a142cc833b1b0505a60508343066606f406880c505ce4d9c1fb828b011a19a46dd8db51b6e35642e58dcd073e1044157824b037e36f40b48285186608f45e883210e3a1c8418a833d0fbe1e8c3a4870d0eda1fdc10b83f90faa18dc1ae835f0c1d06fe05082e706860ccc0de8db5073e36dc33c866927ce067c6c3818313a105a60468dbd042a0a142ef8dcb0a86039c95782168143398c0b480a102ba005412293df1b724ea46b88e7b1bf6394403281a9029e02340728dad01ea39fc0df81b71d021b4415241bf814205749d48dfb02d2394473d81a900ca4f7c6dc81bf25ad1b4620893fe848b05a40508b0702ba00541fb93a91ae239ec7148dfb1ca206a40a7808d01ca0a046d680f51cfe091496b81b71d0237c4152c477053d09166fd8e29050206a41fb81bf82fe39f4072808d259606fa0edc0f5026505a60b480a11cf6398c0ae93a9002a35c4368806f01de053c6d680f501060f1c6fd81a900ca4f7c71d8e7d054a101c36b81db043616640178dcf2516091406881b71cf23a0423e8be48daf019416c830502660ad436f85e11b411b3600a8d6e82d3028473d80151ae2024433c866902d24f9c124802f02f6068c0a78e6282d300546b886d100d603bc04183c7011a37ec0ae93a903522c1c1fb81691cfa0a9420380bf0d9a1fbc3b886d5880e10b2368c04d012219e4334920e87ef01940338dba8677023403380151af60a7420380bf0da21f7c386833b042e07440ec82491ad50cee00a85430bae17b46c040a19bbe39ec05093df1c764c3c19d83f71b9e166472880151ae219d433c86690cee17ec73e85e317d234cc0b28e630d7e284a1fbc3f71bf6069c72880e527be36e41228e7900d202fc36787f10ece0d6c0b184251d0212c41f946c583ba080a19dce7b01424f7c71d833b1b9e166433c86750a1a333a353c3b7092d0cee19d84251d09166e2cb8e0101ba362a2cbc0e701b2367a201c0151b010cee05093df261e01bc00a86690c22186c7238d711cf638ec6fd8e8101de1044258833b1b9e4e6c2cc891d080639e475087690ece1f7c3f8875d0d9e02fc06c8d990096020c1e38e7f092211d4734433b9d0210449ef8245054a39e47178069017e1b4c3e387a109e211d473f424588464fc205bc19d015102866ef80b71cf602246fd81a701424e547288dfb01ca38a403382811b9e19d41a786770bf639f42f1833b01260914124824b03be1ce4951433b81ca019c14080bf0d9e1fc438d8e3b03b2))))) (q (q (q (ReplayFast.packedGroup 6 0xc9c4b081f5129a087c10690d0941307bc187866f06520cac5868b81170a2a6492281fd14562e1c1068511130a1ea4388854b0a920e842e08b7b0b1247b2500c99306522dfa4c2c5110a5525be31686450da20c3c30b82cf03de1a3c4b78325065628040fe8a090c822612504c66f162e14441a8852b05521ea458c91f70b821a12500c68f15460d344f6c337133306f4285498583ea087c347834d06a20aa419b80d1037a17742858a2f17ba08342e090e092df1a3c30b830f059e07bc0948dff0da21914321866f0c5a0d341a88337037a142c4cc8323130a27844c4896f086e0ae40fe866b140126160f7898512d607f4154895513da27cc10685110b8214ac2a487110f5119ae337866b1317144495c46d18c8a190c320862d0c2e380c190832506460c3c6ff8129059e262c4b989b313de279415c868f086e07f4504866f0cd60d4414582a91422283c2df85130da2179a702c4e30a0d380e3208bae9bff0c3c9d14dfb89c21a026fcc4e11ae137de27084669beb19142c1868b0cc137ce22384c89be303fc0ba4ded8b7e1a126f0c61724dd377e233861f0a71377622084669bb70c8418d4dd386d20efa6e8c68b0d010e6e2da85fe87230e44010839a9b9f1b7c35785e89b97015c1b183929b93188429f4dc78e561baa6e2c68d0d01370e26e844108d137063f193ac9ae716ac6b94dbf8efe1eac294860908b912ee27584ba9b2f16a46cb4dbb83fa0b526dcc5850a7136de18582d69b67050c325849a9b63192c17c4dad887e11aa6d5c38908dd36a6348850c8b471b7c39285a29b47187c29d853900ba0d941c94da1887e11a26cfc2bd05a53676325814305f1366627484c89b2f16fc2d04d958d221a026c7c6950699362e1c492509b131cac3f586508f031e0422f4d878c5e19443f08d85a3ee1a1a6c1c6930d01360628e851b006935be2698d6e9aff4ed419f4d7d825a0b526bdc29704bd35e618583508df31be43394d77a57a19426b9c08d011635ca3dfc7e50f7d35ce28985a29ae31a54340431f85720c7a6b7c439097135b602b80a89ad735b40d68d6a9adb3e840d890429ad706bc7ee4d69a6c21d6a6b3d2fb0d8502660c580989867036c6194d6581b6011411d4d6389c6068a6b0c03f079a0e946afc1f300ed35760d9810502e9356e261859a8a17142c33e85048feb02643fa81c69ab3042c0ba4d3381de014490c4d2f888e136c27984c69a53080c15f82d08fb30d8424587d8988b0374619c0450139001e9b0934f000d2fa60de84fe97cb2f94205841523652f968e5840923692f8e2af85650c492f4e254850097971394340479786da0dac312475986ce0e4a259c7590f2e12ca5e0c0c5065d1ffe07687fe971b0af41674af585662a0e349834c947f108405b4a3387ba0efa511c40b0e89287603681b901a5284e939833c92434bec964491d8bda0aca44cc04b015121f63eb80768fff01543ff480380a602a2400c2b50b6e09ea3ffc26d01551ff60de92288ff70d541d147f981fa051a368c6af0da11fde0e3809b0feb4d8437e47f386ce0e5a03ac039030601d23f8c4250bb91fbe210848b07851f9e36e86c68fbf375421647dd87b601ec3edd365038d1f6621083bc8faf1ae49b0809a8fab0314199427384e61a023e9d3710dc51f4617f83368f8f0d841c947c180660e523ddc1e304051ee622d81148f6f0d8405b47b585b24dd23d7d32700f11eb62118361077d1e9e1aa83a48f4b1cec33947a38b5e1b92003c099000e08f20e2c0f9034e1b1c364931f0dda04cc0e282d906720cba3d0c6730e760cfa1b3c36706ca18923cec05504e602aa3ccc1af0e891e4634586668f1f06bc984423b810e08ea3c6c0d926991e16038923482c3103c0b0477b83524c1a249c49309291de61b492368edf0494908476d81c6376a3b3c40b086508ce274823283b706a40ed46bb80d61aea3b2c1a9265d174e0d485d28e17021c5e944fb850a1c2a00ac01509f51d861ed923e80f3018c03c407780c601da03dc06300f514b6314852c841f019c107409d810e027211ec08b047905be044816e874f01a41d343a580d20e9204cc08701310fd604683f4874701a41d143ab80d20eaa1d4c0690751084e0338212842f019c10b413980ca04e209ac065026904de03281368267019409943f3811a0fca04dc0870135027e043809e88c318ac230445f8c56117a329c6270ca5195e313865688bb18ac22e475da3d647a2297c6290a5d14a631485288a5718a429547598fce1f5a3abc7e70f6d1cd63f387348ea31f9c3d646e58fee1b92391c7f70e451a863ef86a08e9f1f7c3c646dd8fbe1b723a2c7ef1be51a663f786988e871fbc3b2473b8ea21d3a39cc7510e851c9e3a887268e2f1d4438b46f98ea21be2396c7a70f311cae3d387848def1e9c37b47258fa21f02390c7d10f711c763e887ae8d53200c354471b90061eea388c8030f6910f63a2843c8e1f1d143d2470d8e8a1e42384c7450ef11c1e3a287568e031f1c3d046ef8f8e1e3a376c7c70e0119ce3ff86728dd71ff433946e58fea19ca371c7f30ce51b7e3fd86728daf1fe4339460f8fba183a369c7db0c1d1b463ec860e8d531f4c307443d8ef610f200bc6a9002d1a8635080168d331a6400b407581be018c03a46cf81f2019497646bf89ca49b22e8c6430cc5172e3459258815f) (ReplayFast.packedGroup 6 0x3aa2977c75f267648e49a0800d02694bb628985ab0a554bae28c853a9dbb187c30984969d9f3b7476752e58b22163c28c853ea5c3030c2f885910b720aca3c6c2830ae702243c6456f8ae6184c2b752db80da01ac0ac52d9879a455296bc00f075504560c58114a5a718bc34152cf804e00642da8394a5970d6c1f94e2d835a38b23f3c02700320e4a08ac09b0fce0452964d2bd1dc54b1e2da85389d4716cc751447f886e11fa962c2a906a14b0e035806d02a14af61e883d722a14ae66b4809a860f19141838f76a55f16e434052a9886e11726b0c06d00d60c3c0ac491786aa358245fc8bf0536245a763c07100de01ac1e783db1d8d234e469849d121d4a9e19a9192a2cb45942a29180a54b49d4951c33d0e76202a76ec2251db94a862728392a16308a411390b0a53b16e40fe8dc9059d4a6e2dc8540a53314642b85251803e086a6c6c6bd0ebe0f446c6417981ba06bc0c384b1013605e4928529389be068a947c35507960e8a3d7c42d0f5e1dd2939d233077d49b621183bea4b3031c2ef525786c61a6a928c0f7030e05ba261c4c32511490e942821aa47f06b407c8138a46f01940d893aaa46b0dc431245fd898a491a10bc285042d17e62fc867b0bf948b60ca8df0a43703ac04152198c4a485620f837107f94846036806b02a5483e21f91f18c9618928f5c443072947a62898528a3970c0493f51b586f636fa789c5191e25411e160811f05a9410e1c2838d006940fe2d9832703e20a4c131500b80ae02ba7d0c5c90a913df686290d70b3243823e6c7510f993dee10690de9ef319047bbc68f0cc13cde1ba846a9e2b441c7ac824f22493c4e2bd85389d4b18841674ea383e214ba03ac1a700e93a8632086609d3f188c1684d778c66127c6bb4e998fc6194a74ac8e50d2a0c2c0648e91866e0d32747c60905ae044423046d38da61cac22e4e8b8b6a1a02743c6e50fc6195a742cf7b1eee060c7894e699cd219ca410c08f012616e44104e838cfe09e2740c08f0122139409681a09cfb18d432946a78c8e1a9a73dc4e11b41399606580c9012a024473284ff0995397e31393ae9cab144c2954e498192025419b80a0925316b447748518872117a41dc0950122137422084cc903b20ec0648e5f103a0cdc428491b82620b7a428c0290192051c48d8e551c92214248dc3111cf6214241dc81d1cbe228401480c9028e0cbc41d8e7b061e21422a6c54d0c4920ee47d80cb0ba219f4346868b1cca176c494883b02ca246a494c09501260244811903f208e16644944e7b829639ea729c5ad046a0c742cf8e518e4a1cfa723c6df0e3a14a271fc27901820ad2410c1fd04f5207672f88a10262207441089358c6a0ae416f8e6d0ca520be9ab8684903b207441780c9066e24d2613c62105a924d673d88918cfa309a447c88f0b5e16ac4a1488f926a16a449c481d903a223a413ce47206d207641784d10cfe189c72f88a10262023c04982b90c6a2244413832105be1ccc39a93c30dca1d2c8f2833d0516094413c881c91230324197808f1cf6052c71f48379ca2394a417c0c90052051c7328e5f112220bc41b83371cf539de31a8e769cf7023c73d8e519ca23df40c38f36912b4f0c399482f819200a40a388911b42397c450808f01222254197882f10420594729482f826220bc0b28e7b811e0244729482f8c6a0ae4313882f104e10e4269832105be1ccc9e186e70dca47942ca8842912b228409888950d2a141c274888f0c6a0ae492e8e79a4ae201a729ce53201539a639c8b02912b397c4508895026218d415c8e69107539de16f86511cdb1acc3f64e6b87f20d42734c32502ca0c6492b873c9123032419b88909ccf1cac3f586548fa705943e983189123399c04a80a102961a041a685a70252032401481471cca39a40a586271cbe2284735882111220c9426a816508721bac39684b509d2141c44a4e6b8c4e04c415c86351c9220bc41384d30642495c36b4e698296397c72488369ccf052c72f80cb1c9220ec34885db1092453c2df88429ccb02540488e63888e1332385c03900ee4f443854e5f811e0244090819a8d631ac422f4e5d81820aca72dc6af0dbd1e063c086d69b8f371c22e4e598c4e35da72ac6430d1e198a729cf7903163caa728c18103063c52724c08f1c7f38fc723cf4f030641ea71fc091206d38ee0f2821c9c73015c0554e378b5a172437288051c4138d60f581ed0c4938c6045827f275538be1b2843f073215ec1c94a3386c228ca716c0f9053d38ae04684110e8938a609282d69c4703b413380aa9c4318dc3424e1fa2ae0f5c8b94e1d9eb201047c54e1b8b5e2612512ca250fc1386628992009c2f14bc70ad1ff0ca5384e224848906da1892708c3af0069380e0368e028a5b144c2964e0f80ba1fca705c327052e4822704c5e71c0f1abc3f44d5f9abe0e8a5afcb5f09691c36253870d0d81380e03884989ba700e404d4bdd8b320fd25c3c6c901351ee602387b8970b137c0d04b1982164a2214fc065053d2c5e02e8034961b147c517c6490c4928ae063821d003e020a508c1b3020a051a507c4210785282620d8dd292df06a499081368da303b4055466b8c2e49bc36886450c8619043168617061e37fc09482cf03de25bc5048321064a0c8c4d4897d1356258c15c843703fa19ac4d84a0986620c3c504898d12f6)) (q (ReplayFast.packedGroup 6 0x16ac28985a2a1df355c2d78d4c8f5f038c3d747f581b21fd23eec0e30fb93b6620f83fc90b7036442d45058c6e14126c6c0e31b19394e1918e529bdf037c0e3416181c60582240c633090124b604790ee83230c940c8480f8086203a432c8651259379606e809a8133010404c44bb887612ea6ecc6910bfd1d9e0738766846704c41194dd7880e3b6242ec1b71d59204e020885c8f6b1a4c962452d8b5614b2351c0ef0565076e03281da878b0224334808d1bca491c6f1808b1bb24f7c6eb86a31bde1864308930a854b19a40bd803125aa034434d81b50141008e012824900460334945930f00da01ac12281bf01f201c419d80270cd2033c34d835d081e4bd403782a50502204c1e2850108e206b4050930d0f6a0cda261c1b709854c562a88eb6a6271a342e853118242472a90dc04b2435356e0db8d5aa61715142ba88ea84bf1c8c12f530983e216cc4c2530783ba087a981c62305f54c0635b8076874f0d541d347f98ff2056a2ecc41f0bb14bf621281bd09f9085e0ec821694032804190832513514be6190832513554b3e26992cea5e345c48c18599220d4b8697092f10b5e3352978ccdf25c316a42d58cd695cb2b942d88d0c8903127c21b8480a59f135c4e852b389c211a2953c64b0c920f0291bc3d1125948a62e085bf19293e6e32485190ad51d8607782b48ba7174c78487611e19174e2e98f9aa3f7192c24582faa25b0dec52151058f9a179a261c10d098543be03580eb245122660758898a183077c10150bd8882132284dc1b71be1064626a8190a12318941b38f978a4200d276dc6930bf53b661ab83f29daf15549364ecb83ca091a763c30f0cc13aee34892f69d7306e419a460b8b821a1440387350eae0b7430585489d6f184c30c861f1d674a1410e445d89a610e422e485b8082216a757c63d0cad3ab626281769d5706a4072829e9d531a342864ea789d228923a5c74b1c071f949d6406180c20444908490fa30245bc2cc9104921b06c423e813491fb370c1c948d381860064055485d8316036404d4179808e05e242dc18b0fed045602080d902292056038806f0c8e15c2409c4e9019e0334038806d00d6009c011861b0c2219a41228a7f2516126c23e80151219203e12a809c901b146429c477b8d5e1cec2f3866f06791aae35584308a8f08d48f245058b82151a1a3c5c11c41083e319865080c3083c03084e900e2204c753850b068e205442e8ec6868f13a42858e03078e01ac1a388d307a60f3c23a83cb11fa119477b434789d2380c037806d1d660f448778ff5059a11f4860822710b5083e03084e91c0601bc036806b068e204c753877b101e10542828edb1e0e3abc76680e9050211f440682cd246e3aec95981d3044a083c16c8ef31d663adc2814505901e13a470184750a09203e038806b09d2380c0368eff1d5a11dc282c505121d1dee40984e91c0601c40368eab1d8e1dec1ed8fed225611dc754477b80e23b1c274806d237644b47f7840b04520a0416690bd0a0a4244407877a9d5713a4701806f00da0f4c1e890ef1fea3aac89a4eb7819a1a5419a4eab88fa3aa6114885a917f22fc42d4ea780e23a9c7558f969d4f01c40358ea91d4d0d1e036806b068e0562409c07125fa204c1e98d7587a245ca409d1630fcf0f6c8b0434780c201c40358813068e42fc2f987e71f363c023f3c06b0ba61f9c1e78f08925b467c1ec91c290cb0f341e991ac902724b427483c700e21a042838813217e4b3c2f888651f362052432c8650ba70f4c2e94865a5f23aca409c3c700d60d0c4328d751d660f3c18892e110253ace2748e0300da01ac757847d121d35d61e883d3232521961e38071102a3e6c18892e0902b13a4701807100da01ac77f8ead08ee243a409c3d31e111f9e0358f0c8ba70f448ec4061878e4844030881307a20f341e985d325e246922e9c0610fce174c2864813a4221f9c03085d3078e01c440983d907b64c048cd481380e20f1c8dd83d7260246722e9c6950d22174c4098071217e44ac1ed912c90271a4434a83d107a642fc89a45d380de204c1e883d321de1a54066806d21363fd42e982d9254d204e76382290d1a4c0a030c7e724220f1c038806b25fa018477f8ec71dfa0f5477a82cd1d6e4c0434a86910d1a42fc76b822500d601c485f8ed71aea219443485e323f5018697e806b078e3ae478383c908123be497882cd1d761434037806b1d9a074c0368eaf019a018434a86910d1a42fc7598edb0352039c14082251de60cd416c820f26f64d0440a88130bc647e275cd2fd00d60f1c03783cf07963b2c77b82cd1d724c0434a86910d1a42fc76c8225260721a4512ca2527594c06978850ca5fb01c40358ee31dce0f3c77252f980e201ac78083cb1df54bde2db8680a5eb01ac49682e6a5e706a40e652f1804e00642328392a17f030c15a4daf9b5e0b92496c0cf00de01ac0138a7f11ff002c1ae485189a621423f3d0e7217e3584496806b11fe128c97887e71df20f2478347e7878e1f9a978cd61125a23fc25190bf078e009c00c8393079a43a61e891a4a17f48448738d61125a01c403588ff094642fc76350e78252484285fceff22c62176166885d21793b1e038806f21d23b1c87350bda17e0f6c85e4f9ba37e0f6c8e14f979f2a0f6c7cb4eab87a60f447cd485d844e2172754ceab079e) (q (ReplayFast.packedGroup 6 0xc8434393c506352fae0128057011e2faca60c387297f048ca5ed04705aa0afc01a4beb80ae0e4c5edc03304912c9e5128c10964b2c9c2e48b2497132e2c2e48b8897b32f645ed4be797d617245f352a184560894761417182e206722f7c5b5297a09dc2f685ef0a76186428d92a10d0152f62da85df0492034420f803303da0ccc05083930bd62f2aa5dceeb224a52e611490de823b13948f3811d006936562718d94a96f07f413e52818c964a02a5ac12105ad52ce31182f697ef30ec60b84a317ed52c69a686850c6e2dd208ec11d08d1340618782d69913340468f849d191152be86390b11da952b639a8806a957138c6e254a98202040c31254898c5e5222a53d2890335529633e819ca947137c26354a186120bda926c2b9041a4932a4fc29b254952760838496a93729e41068d44a933113c264533f83fa14fa969d33f25a5006600c802700d601c41cc83e6a7f318a470a8457263133ae9fc846e98e333ac251849f18e133ae63284a119d533965f884a1182531ae67284a3093e31aa672cce509423172917c37b245d525e508815290e3018443854958bc61aaaa49c36107815246324856c984310e421b8c20a91f13a4285548d81be103c48b548b824206723c9c7930dc5522631c863b16c1521e71e8772a50719043469282a90b031c2805357a6ae0d1a990c4e92641520e1bd8c5aa903139423453ef864e4fbaa3fc69324aa0d42a3ec6470c4a3e5e28f8f96a7fb4ff401a547b8c6a4f42a3cc033040542463239090896b183425a53d18a2616ac9e8547786ea11baa17c327285d39562d58e54a8eb0edc1f254738e461d229f9c4490a3e4fcaa38c449161951be9de842ca3ff1d0c36146b18d62195a72ac65123fe3952a31c7ab0efe3954a31845ea8db0dec62c51e386f6314238bc7b30e2e478a9e0c5bf278151ae34e870109e151a618194678b0248825afc639087613ac5af8686a8cb1d4470d53b98d16191418193b8a8c704449d845cb8c86172aa30c0590d89517e14d85e6a8bb172455d545b8a26167a917d22f23d1516613087270f655136a26833c8b7b145c31f85bd28af08342a443ad875a0dcaa2ac03308a11ec623087b123d14e761b38394a7374e6c9ce53778c524ddaa29c495092e108427e5451818e13faa27c12105a95136357874ca8971124903544985362abaa23c297052a28eaa22c30b2745510e14a85e6a8831124312543f8b7e382236dc6db0eb550f6181927e8f271e4c25a543b825650e610082d486230c4491154378536287aa1ad0430a7150ce2df934ca8630e3429e542f85264a92a16c67b06a11a0e2df863b0d0550ae20e83fc9b7316d46dc5429876e0faaa13c5190a7950962da9382a84716d42a053cfa79e3292a10ccab0b5a2b32a0fc01f00660e4a517c519145d507666785ad15a52b9657285a90b5a2b9a5a8c29306792cce5a884a31665340e6458d491a4235141d085c92389339e673941f2839339e6738d030942317aa0fc49f094631b2a0ecc8b093a3482a0dc41d282950660d180eb02a5505e06382b2a82b0d8c1fe5405a80a16b42d48adaa62f019498b4b09961216b42d48b0aa82733842d68adca8231394091846ea81f16d46e852a3a5461a12a06c51d0a3249ca704ce092759502e2b8856d2813108c1de4b099aae16c45845405a80a337aa03c363080150162d88ad8a803014c05353ff8b7617da9fec6490a4218929fdc4eb1a414fe61ba8e14a7ef47fc32853f58b6a14642bb8538a7e7191c31253f189ba110402e805908d94fbe1499208a56317242ce92b11c414e9e2da93a6a7d716ac6534edb8b6e3b6a678ccf109aa27829f4c63d0ca54f9e2dd828b0bf538562d58e1523d14f962d986e4a7af135c9eb53db86f6315a9ebc4d313e94f4e2e486370d054f460f89200a79f134c65f53cd8d16162433353c78a2218c490053a98b764ea29e0d2a326994eee32482fa9b8f18ac6e353b98afa19829dbc647076e12429dac6310ca54ebe02a80aea7530a2c2fc523586de48d2582c59d16094e9e34585830be94e962bb93830ade3e6c94a53a1893e34629cdc5ab2735167628b85c90b394e7666a85b315b14e6e2d68ad4a73314fc29d858507254e5e65284d713a54e5602a80a8a7270a2c13b53918b5630229c7c22506794e362d58ccaa71716ac66c53898b5627529c3c57f0add4e0e28c85770a754e061b4937f88360ff29bec3e500a20faa9bdc49f13d54de624f8d1ca6ef144c2d59373a45e14aa9b7c6410ae94dae3238574a6cf05944e153638c7213ac9ad535f81a20cd29aec4a11a394d4e03088dea68b03449a2534f8b5e3a1a9a6c63b0d094d2e32384909d33145c31886e71d314d1e3a08d6e8f631cac3d841ed83da077c29d5345849200cc34d5343a65a4cfe7018806a673112c01a53378946321a999c4a319114cc630f861309214cbe2e091f8901b15e4406532d8c6e1704341532b9c36179c1128548992f16fc2e48c96a65316fc2e48d42a64b112c312532381d24f8270fce1f1dcd4c8634885088ff31fe40ac4025804a0922914c5ab1c31169628b85c90b49326e9148c9aa63b16fc8fc531b9afe195276dc2a91db54c663728dc092df01944b7530f8a264bd2985c62f1cbd4bd631792008f7f1efc6cb45a38c52168a305c637041a182a5ecc5c917b14b162df8a3c8b47) (ReplayFast.packedGroup 6 0x484988819b16e205745ef8d451a920ae428b85c91ca520562da93f50aee0d9628c8647102a0e4c6d18625005a0d9254ac70309ca2a54a098a5715ba36bc26893ef182136be3158cae9b2715dc2ff4a958b6a2a548fc867d1b5d180e54a8703002a16d43014bd98c4e28f4a0e8bd906424c62301c4e509a2372c608941314ae2b741498327067a48243a4862b0c0638346c993c3177e094c18b4dcb8cfa28f46d7c5bb0bf52a5626f8703002a4b4454a93a302420b04a534a958e0636bc26f8015059a066c968928907f22a526d7c0150e060abc062812109be066c58c82d497cb1f5415748d3a4b20aba3e8c0c7055d0a6695b8299049e0b92397c0451bc91c0e34980150b6a0a8438186810d26067c0d1929f28051c0e26f8693002a5114090830b0582066c1a6834f836a4a221a1c36300690a8e2dd8a3c85430c2ca5a42419732128c5dc4199803e00cc9cc402781ea04d200ac0270d2600542da84e5025a1a0430d861d08da50ec16a853503fa02ac07685fe802b009c00a81fd00aa1a4c04788d30156031406380ed28fe1f441a74015804e00540cc8db6804710445f240158b6a4e0c34983392436023c2f0817f0d02186401186cd054614fc6e580a106860b9c14e930d217606740df814b034e091407c81cb0dfa1c0c973872f02de00546d7824b014609dc15087fd1c7609026d7d2b71b5d42ee6e580a124924ab2858c59904793a66019802f0cd24a2495680d11d0f29fc050421586de1a6a013c027282208525f3c61f0a7d2d46592941528950d7e1938b50858f3b9c891822921b50856013921b0b6a2f9c1638d950c3214fc0fc824705ca085416686cc842b0d7c18a8215073e0f5422d8b9318ca08d45624d03818a5212257d3c30dce12bc18c410388a2040c1684b89843a4a025bac19502b51d1e21083be858f1d1c02a82c717ce009c9fa921b011e16d405580c301da49642fd867d240e046c0ce8a95820a054a518c49919cd1d1e01385b50a7e1884a27433f86420cfa163cbe7004e4fd42da851b0a7e28c401080ab089a137c33481ef2436025c3a38ce717ee2c945ba941316e204840ad9419033a0b1c0ae8625091a528c1f78a9496eb137c9d68a250fc613a49e184c902ba28f45998bd916df0c845814b25857a47c23a3c02101561f542268747262230ec26f93ad144a1f8c27493c30992057451e8d03164a2e24582c32316051d1e22684df004207bc04b80ab018a031ca45815d26221d1ca098b6f29460fbc5ba8a95976a0c84581873f02fa1c946a48a9516092dd65bb92b116e92dbe226866909fe13141b98e13058e45223a3c62f275a1f8c3f693c30e7628f43a3867117b22c0c18d8b6f046a2a4a54ac23504c128c65f385b5004e4fd485847478c4e2a5419387471d0e2d442d68251063628c254ac6271d320c84581831b1d0e164c54a50b1804200c405580c501da496494485fb0cfa522a5f3cbe70c4207f4a275091a4da17e208ec4df02392f9e2da8027267d1b4609e8152823b113c0b9811d2856133208ec4df294613241fe81732465033e2a28916804f16d406793830aee009c34881fd0da1009e06785b52706015c0478be70496047401343658c2e0af48c8924306c215c2013c0570726372c5f3824b019e15dc2da938300ae486c047802700620d841b293a51c72175406280ed0faa17fc050867d2122339c27f94a3251206741669148a123424416382cb02b52f9e06785b52706015c0478be7216204761c38e39018607e408e413fa40e464409f50b197ce033c2bb805724360e4c1b085d315852f9e5f380ce9cf31924161862497cf16d40fe93828da34f742ff413f82360b42067c0cf0496015c36880cf0496015c09f8e788e8f0c9c858833d0e921d1c39193c323ee098ca5885ad17ce2c0c5bb50b1864e18f43284e79a78a17e25f5c62b1c6d04fe067824b00ae1b4429a80cf049616d473c8dcb17d6138c348813f0bf52fae067824b0a6a2fac73cc057011e4a1a5f5cbeb0a6a033c02b808f21764d4c8588ce702424c4416a8623056e185c8c88361092e124409884e916e218ec73c9274a163033c5f590b0a17714d402b90b119ce048416a8a250c46185c15f82c109d212441b09272a16314d4988833121753ad61b09190964f2c9c75a90b1215142ee89390bb049a44222f7c2fb02121892067c057019e1b442f754158c964c922f7c5ef019e17e402b93c5a4b202aa952c53b0c42146c28e82d52543046c01a45ef819e015c04785350bde372c943ce39018653022f7c535019e015c04785b510e253042f75191857e0b0401a45ef80ae38e406292590bf619f42f7839324920d94a519289291517be2748a2515b917ae3138e8685870b0c2f7413f8bd604fc34050418376056274ccaa70b922aa2681d45d15792fae067824703d614d4a274b638c4e3a62593d2a1295d17be1628034819f07f4067413fa50e0282067c057011e04fc6e58363282a033ca5f414189d2528a09fc5b517d609dc09f84e50246050434085f30a76187c234414181421c540ce413f8b6a2fac13b828b00ae17bc90d83930066146c10e853b0be623fc6ca8681032e066426f805707260d8401380a32436023c59384e9084e034c0a98131143a050409f82d5056e339c68190411cee46442588b62964f4c445938a2516962ed419092a48d0f)))) (q (q (ReplayFast.packedGroup 6 0x558e0d4847b026d558620483cf08651c2e06b870aa9d753ac2cc87731c7a0fd2aafc0e307b610cc6ea8076aabb0a7c977955b80260e8aaacd0b921be089c77544bf836e12fc96a5557808a15caaaac4fd1cca034aaa9c3290642263a0c6c18d207d2596193832912c955461e883c91df5553e0288082aa1712f4a85554d89ae32a26cfc4e31b512e161808d9e9227023c0488b849203240424f8912aa9710dc24f845e8d5b195435691e49bf71a446fd554987125452aa3c4e11b55551618794e8aa8719a43a0c4db0d0112e63a084b89c1716c470548b1846a22c2aa0c0c906653b464108bd8865f032474a832e9d7f3afc2cc8ed0aa7f060c0e3553d805a006c1ca553b888e133a704c5bf1c1154e630b82ceaa6f16dc6e8402584f6009471955358d2e191419a53f7a7ee24b25dbcbb709aa134c4c94bb7932e135c5db4c2d935e1354616553384f654c607680a8aa5f16a472c45038a0654b633f85f4aa5713cc28155298b5e396270bc3b3092d084e0e98227042510f62d78e1683e707cca644017887a005a3a9d2dd0ea54ae606e92b92991528e07194a29aff18d46bf552788460faaa92d21b02a5531602394c4a8af18ec192882ea6ab37b49aa92ec8c7f18fca2b4df5860637d29c9c0ff10b908c619091e5067a08c49c9552386424822a90c1e7059d547e0f892ec89830dbc260869aaa3b52a401a51f1864647c29fdc6250aea4a149fd47c1803e1f029fdc2ed043502be02980aea19f0afc16750ad8b7207f49754fb18b7214ea767d3fb006939b631a8ecf1cda4eb210ac44704293b3e106932a9d7b3ec47678ebc9f633ec4114822721693ec6856822b219d1a760d681a7035e3ec2070c06301c209fc34e527b8c9649ea9e4c04b2791546e1298ad8aa333a1c1b180a0a967016c2334f2985720c5a0c3d4b3030e3ca2a67c40d299d545e272846caa2b10fc23354b383163ca28eac615296540ae0458089205546de0ee82f1043543b606b80788d6b1ad48f250138c56135c3725009a1da46dc2a291d49e533cd40c08f28830f061c8044e078316061c80945e99c0e17a2a89c2cd06a1544601e807685d7088410e82eb2509543e1858158aa1b03e409a550b883a495aa84c64f0b21541e15281beaa0b0d6c20783a4aa0700e403b55018212051aa7fc4e10a193c9e04580891e4d53f620684171ec5170e0d485c302651c1e38386caa9f716e429c4a0381ce071a4c4c98912b2083450154f983ca086aa7bc41b06d202daa7ac6c50ef70af417f805905a10d1e2e08347053620243bd880aa9e72f142ee5315a62a4a4429f54f1879e10b2a77c371099a1324a0d853c85c3019403382e0a9db050c0ac54eb880e10ba05fc68d017d53a63218664a9cf464401a811705a11ac621b849f0d6149b618082bd24da2e22a72c12908d50dc630f84c9099a0dc4a1554e38cd2137c6e8512f8c46185c24a479f89e205bc973879ea22344bc7b38247049e4442a70c7211011537e2dd8edaa9bb112c24b4e1b868e4d5470d54db85fe49faa6cc4d529af0c9437254d585fe2e32a69c05d06852e261808b88900f127c4038656a9a315148b354cf81d208faa66d285043d4c6601d80f70302037c0b7931900ed009e0d88477004d4a3e20a928ea997102423d928ea993103c1ad83a290fb0f6443e54c7835637ba082c10510b953161aa83cb1acf116c1bf41db9026359c0ed50bd89ba42f2a61c75f247204d2a60d14f0a8a450aa5fc3cd2351381e7038652a9630adc354532b85720b72403c7e30efe4aa23abc5110b5e201440388090f561d5c357932a9c130a542d88e08a8b718c432987e123ee0d1a71ace3504914f5e2b3821c9b1b10246c6402389d2008a8f4c5ab28b533c69eb8cf0925b16ac8f4480f837a24b206dc0db101d026606c8098a247136c891481589be20529d2c5b92749377626e8ddca3eb19148fa46a580ca1a923c7c0890f1d4bbe03292eea95f06a401354a387ae00fc03b4d5f9b1a0f4491c8765002600146af4e2d811238b2a4cc04f24f14f9631493e4a91718a43725485854e034aa3fc3b70931517614d9208a897016c1c94d7f9afe194aa20c5df0be94cde99b8cfea82b33842d48ce290cb21947865403828a0bea9fdc2c328294f7630a8617021d4f2607580aaa78b146c1c38538a17742ec6025319a5ce1ae2599c43908c12a5627485068c0706f419945318c9215c20f6cb3316e1005600a85b50c0607f413d8821263214c40f68025071e5302298c4e50b6a180c0fe8015152a4c642988199250d4e9628e81f70a7534b69fd8d2ca70713e42135353a1a2089c76f45f3a6d202820f6c5b504f64c642f981ed250d17ce2da827b012609f429885f303324f24340533f8a3a0662992c44906e5001e00393e2a63316d413d853f0a3a0922986c64b28814a1e124827a827f080409f526d83ba4a02924c2bd161947c611a825a99cb339424f84a317e5448e2798df2a21342e47ac8253220d42ee2698c0085cf020c0a9429985ce0a641084e538246370a71dc387088611b2706c5ad176137962d68c0c9b97191c9924a95952a146c29d41998b6a06621a1c0950685180e30180151b4704840d14bd981820aba54ac53b0a821884a1d8392902b05cca4c4703846a0c5a301c60304021c0c27184e509a219e400a8a9519ce2fdc40a8bd915fe) (ReplayFast.packedGroup 6 0x2bd4968411382261b74363809aabf357e40cd55ff8336068c26f834eabfb0ec42ba55fb82fe2262afcd293255557de15e927f0c4a118c3f95341811609fc9a055e98cfe3a4e33d850c8bcb4b2c74994c88a0b16e42c295e9274a410a261c5e5079e142c2748504897f130c84d84bf08d13f5e23a84771fad4a2e0db841d251600c453f55f599b216cc56e46d386f61b4a509ca13249922565818895249957ce0db92d4abcb57943f155f189aa31daaf7c57b25d557a6af48538abdb16ac98555eb8e8e3b72af4cd8103fe1502a1ad3a52869579eaf386fe896b059426a84b4a8d70224258841128d5579e98f8ef6800f060c0d380d9000d4dd62099374abcb1dfc42855e381b20272710d1f71c41305e2df922e8927111c24949af982e135c4d755e1995616a465655df94a216bc52a423d8b2608f2aeec3710a7d124e26384471be6357424955db8c2e18743118e34abb3041cab555abab561332abcc10b02f5049e08c812700693bf60d38efc9f4318dc7d05319834e4c62ab8c4152ae1003e073800eaac306a409b553f81ce55828f8c5ad23e1038604580e0823b00bc08e52cb881e4b2a930c68f24c1381634a8e048ccb0c24332550d881255e2a1cc12f287112962da84a4a4ef09a493b550381de3be214cd2e30531526606b9502a1db00e4876528f88ea4a3a793c0871e4d4aae0d992aaa90f01aca4c4d778c5635da369c62b0da517be16285eea81b16dc94347b18b561ec29ccc5b52731047600e811ca6070c8418c417189be05c293cc51b2819467602c92789dfb0364a9f4ef7835a543277ac4111bae521c3b64e33836a38ca1a2c3450d011f3630a9302879b1f341e683d3079e0f2c77b47cd8f9a3bd41ec83d51df93bd68cd83db1de91f363e6919ca5934b248b055b78d1e56daaebc1291b4156cead985d0979716dc5e555d5843a4a4428e853aaba71a4c15685b50b0a17fa7bcc5811ef157462dd92d2ab9f049c1c5846aa65b18dc2e0875726591e063158780ab9b0e0c233479389aa05943c955cb83564e12ae4c3b70c8e10fc24852618c824982ae3c5c10a2218fa3e9c2b90fa55716194945cab870ca436b47cd8f9a46ea6aad5c31aaa17246ab55c38b7e17046a955c18602539c092927e9f43145c7d05105852a4412a70c6290c563182282c511265a538428245e58b8217929c2c08b27093ace75982faab7f16d429d55bd8d161742addd297056556e61818b8cab6f0c34adac2cf0c2e198aad9c43f1b42119c02d839506c2052c24b4b51857a2d42a30d4612b1956c6090815aab5f0ae4373546d83de34d2383d26d29a90dfe022837f0e0e026a97ed46d195948be3e786889b6736cc6d14d5f8812357a708c1a9038d36ce26f84e325f91e562d5922e83d307a46d981451c2112d692e880527861e5425a831892c356bc4b1832112c156be1938323131956b6195832515593ad60388eb4ab5705d40bd81b7098d2f762098bdc8f171e2c52855a98f2e0ef2ad3c12b02363e5a896c05b0fe51e2e8968a48894b161429d40b5894a1e2c3a792dd0dfe0e8c05d80b5038d4aee50192bb0f71068602c80550341569627a850aa7fb0af492493fc8df336040fe94a483230c9437c8190ab4703fc0bb55a1856e4ec2acfc1fd2b1719fcac58dc99b920b52890c44f089a481a88fd1911d0e189276aced522420f5c88f51058b6217048829308ab3b0c9472c50f3a1e6430c1138f108ccb1914332559b8d2616dc15485feab33464416a5597984e14f2a1cc623287150c628c857b28611dee3bd94d4ab2b0af4180812505a5367615e83011b39564e0a1958d04325644ac784490772125aac8c3011719563e180958f00b2013c0ab558f806a045c8e5558d857a0c04940544d876e4a627a4d4d50fa93cf6a2685e6937f0ca4190899684a7135c4df424d84a63d3479e824d1e913bfe32482f88f9b0f341eb8efe8bcb16bc28885e50f9a14a2ac5c387071e1194a5e55898582046c6dd5587871211ac30f8db8a94b16e429f4d9985be11dc93a4317846a0ae41918316960b2c140ae8d991b0d43ee1918baaa16b52941a850af864e4f92379c11b03391bc60fd812f05a905a620580dd096205bc37986f102d21b241f980090135094e85790fb04a642d2857c255049e42baac2c67d0345288e0738a2297bb0d5c5ee558386c20ef2783c03f07ae3c1aac0d291252a15dca7a555d87a23c1a109d4d5044101e6109803d00f1003e20481a9079e11ecac0800f2ab956061e781a908f64bba3d3c40907921e9a408c361102138ae0d58e2aaaff1074262869aa477158c2b48624827304e491d94c8a7c306ac9f0557d81be01daabdc4c327f542c614390b0a5df4bbc1d1557987921feaabbc6e90e1210b2960d2c100f51ad619086b4aaeb1ba43b183a8aae748ec09b557188fa0ea2ab7d1cb252955b613282b2aad706e40a3556981ce558cab087090dd1559e20383f586ae0fd2991c35b07494afe2f1932280f34afc03c5565810203c29f0c40b27c128ae1f0855d14560efa58bc367162d494606385dca1d3031c0414f0781c601e277cd2510105130620e84c09daf0f7caa74e8588e204d22a6c5530a9920461ee8ed68147028c0d143cd879a43a477c43cd87920f347834187830e3a120f4c64b0929066601981e903320e62003c085050e16642098811000d)) (q (ReplayFast.packedGroup 6 0x251448288a90c4e18bc26b83250d624d6c48a84e928fd210e42185bf1091219e0b28b5e905700d41d883e48d47077410d809f27ea07740fe86a32ade053c789867b06a2048444c867707ca4f5c84a8091233220ac7a68f6d1192219c14988829edb178c7b68fb29e9b41dc7a6818320693f7e681850a9f8b01948958f632366423c1418413035235927e1c41707513ef68e083a723553ece2f1909e9f5f192c24b8edd0c36188c6da4fa785260a6c5854fa58c5218ac6844f67880e10b49de809c9e4716dc6ec4f2189c211ba78bd1e708d93b3e1aa8d189b6b4c347674da79ece41e26adcd5b08fa11dc8c54d5ba31a11ec8ca41c588f65832003c1dd1fd2077410e81c5000e3f7a68cc069082e4cf2003cd1903ba0714027806b27aa4a5498880070762539c048808f1e463ecc82f8fa6800f584428f86c50122024c0478095049640147918fb31fe63ef40038fa69a33027c0e2856707c9344e0ee9291043633c63248c229867049c2354c23857a369a5e1c14923951aee21d8c14838b077410e80811456027c1e3804f03ba01ac2a1855b0d7616042bd85510aae3fe494a91cb022e04a40e284e90932142c5e18ff51fde3f9420587a726761dd421680e71f5d2f0e15e92c1178624c48008d2c978713a418082bd05f24c4431389012b824004678878d13d6298c68c85af178657146114bc39a260cb41a78bc301a605942138db51ee91e3623a8fcc838b4a547fc81dd009e15ec2ad82bd239604a408886c50aae15442c080810d7628ac04f806b0f1a30cc047826d1ffa400427c81c498670774027809f145602042ad86bb0b0215ec2a885570d8a3fe494a91cb022204a43c693110602092c0f7806b1ab619ec1378351272e30cc45c882b11d223bc194937698670c0415e82f90252045c2a183c72b823ff48008353069e07140de80d3080a3e9478b8c331f853c5e1418f1725823c827d2cc331ff53c5e14185e31f5a3fb47f18fa31e3e01a4aab4dcd812a3dd4ae04d5b83ba013c04f8a2b0102156c35d85810af615442ab86c51ff24a548e5811102521e3415e806b1ab60254ae090011eea0ffc6e64d5ba52a3fe4450c55703ba013c2bd9311239604a49cb83010ab60af417c86c50aa2160404086bb145607bc03588a10ec21a5c34f82790d02024c80084e691430cb44508ffd20024e0c069478d86020af417c931101020f1c02781ef00d6142c90681bd0c4a356c3c6828b04de1d841a292e109a222847fe8c171d26273c35889cc982f338c60b8ce09d273a4c5d892c517653a4e1929358914320ac47488ef11423a0e19293768f1b092c3c68093011e3a0c74982788f1b4c442a1806b2b82034c1a98405113230cc7d68ffb1f863fb47f18fa31e3e01a4022878c986730cc06e80e71e2d30cea37842d0eea1ddc99d86ed074a37a47f08c331e393c867d78fef1f8a3f947d28f21034e01a46b250018cd24002801d1e729c94006312844f889e40027fec6a708924ce27e3c4e3033907167fe8ff71f8e07148015001889a00d27fcc1dd1fd305248e5821a897b12f4262819c9eeb0dbc92441799fd23fe47918fa71eea40040bc8ff2a26719dc88cd3df04f14046020818b25711a7609881a90d3a06c48085111835204ca04fc3e3013d37ae4e689dd139e4b3c6bb40b3816604ca6f4d075205e3bf47a54de3893e298a6cdc6e9263e1d8c37f83a51bfa366c6f18183140515ae36781371bd211dc6f5451f8c9207742b5851f2b81418e1858348a0ab1024206840723713d9e00791309d37488433293069d1b105caba8136962f3f6423d91888b872a1c5138297148108fe2128500838b178c9604139881a08fa059c47b2ae9027e0ee821b2396045cb0c929505b258541ef83c703ba01aca69809f0cd23a6c74680a1069e102410e85430389027e03581dd29a6586494a82d92c2a0f7c1e3961b2c2e2c5c04892910a8604e404f91bf239a103c0e2409f813e0214048814f2c324a5416c961507be039cb0e9166813f4a442a180c9011e0244b0c929505b258541ef83c7016602f40e291bf013e092c2e141c5838a1d7c91c95630d9e418a0e2c3a9264611ec8e8409f81663d9c82a8183231e071404f45c38122586494a82d92c2a0f7c15782b302420ce42f091112ad2415407c85c2a223023c0488f6f20c6417e0c1882a827301ac0ee92952c2e2c5c04280930122053ca6996152c3206a416c83df078e048409496051eda417c073961d220e09fc89d9133206a11ec07c8138a0bf023c88888769edb023c049809122323db495a905eac3b06a4204800f0d4a03e48315605805a07f4b025617ac2e4a52b0dc1dd00d60304b0b8b16ac3305241668fd0ac2f19249485615829e420258bc2cb162d46668cc9613a7aa460a84ac2bd0c923e6c28c87972a393bfe94881491dfd41c685290950a8a41c2960d1ef1a95405600790329f6b4b0409a4fa9a02a3ed40d38fa8a02b06b40d49014ac2315ec7cd560f889e043a515ca2b0aba00cc10e560daa1a35a66b48c448f3302243cc560b88ee3bda715c40701ce38ac6a855eb836a3562a8dcf59220e42e4978951aa44b57ac912560989462b1aa8ec06b009a5472b03c78b22b558160288398ac07111c24a5601a306534486f52bf995e135c4ee4d29809e34a289bc40d257d446688c8f6d049e44da57ac0c50372) (q (ReplayFast.packedGroup 6 0x27e099800724363d940ba8133013e008c027800701064a4403580c103ba086c28f85510c920b6406a8087038a3dfc84b8dfd01ea103435281b121060ba484941c582ea04cc04f8065009e001c90d81dd04360fe404192910c9201ac060851f0aa204dc01182d901aa06a40ed8f991f223e1c20680450476092c1278ecb1f0905d68dd813383ba086c180804f000e020c948806b0182077410d851f24360fe43248551004604dc04f813302ea3d540e28e01009e001c041929100d603040ee821b0a3e486c1fc80d505b219242a88023026e027c0998175010e07147c090a101ea105c35281b111064274174c2ed200236d468141c5810e001c0ee804f04360b6404180d5038a105c8ed41c583521a9407a8f8882eb053c8b941378a6a1b148e582cd226657da099c00703ba086c90d81332396053c7ab413383ba001c027821b0106035494885430046027c04380bd08120b6484581a90d4a03d47c9814f22ad02f63d380bd0eb614949b086c50496311205ec04507920d543d387530701027e7fc81dd0436472c0a78fce8047001c1fc809f27be008a05cc1dd04364a4432491b727aa0bb41a281548167479c7ef8ce6813f01ac027800701064a4406081dd0436147c9ef800707f2027c0598287050643e2059d13d04fe446a04fc04f000e020c948855103ba086c3248543018e03041fc806b013e02cc7fc8fbf04fe3f22059c00707f20a1c1418fbb236e43d204fc0bd01720b6423d81370dd21d8c1d583a906a60d6c1e782c320021a6c8e782872229001eab781211132001a011c02322620a1c87b402384fe0a0c889400780d6013c0ee956f029e1a8c515802325224a542ad85510aae15ec08b81210596001c0988cf106de0f1c040857f02ea1b1412582d90a8602f405c809f02660bcc05991c5235e3dc46b482e88167071407c86cf01661b848d08f6926c231120e2d057209e071479842f3817a02e4143828305e60e941d3847b1d190e9e817956d20490e9607c86cf01661b8498f93610dfe37a4ab68f47188a442a179c2f30d9e1ba498f87630dfe0ba46f4956d221d0dbe956884927f50bce819956d20510ba63d39505234505d616c8543017a02e40ee817527f621241b7828705060bccab6912b226a0ba4818436fa0c2476c17491c085e7445c813910d05d303e40594175a7be39d41438e428267001c098802325224a540ee86a319e2155c05e80b900d637349ef8e75050e0dbc72140238d4628ac040956f000e0f1c0ee804f00d604cc27481b1111e4a5410e82d90a8615ec2bf85570d8a045c09080230ec209b4196817504d60bcc04a8dcd0ede034c74482e9084d0bce0038133252a077410e804f0d4615ec01186c504de09b4274850b02622282135c1b108fa55ccab8402384d655bc0ee804f0d46223c10e81210aae15440a7929505da0bcc0998a2b000e027c035869f27f60d14424889903ba15441e3802309820fc2011c0230af61b141258543036201941e3869d074a0e9c07c847d108509ae0ee804f0d4608742bd86c50afe020493b956d04d64462447c0070262344a441c1a9210920ae043808d1e5915ae044931686df55bc0ee804f0d4615ec090889905961b142a8855b1456001c1e3806b012a0d143b79001054a0ffc9b4842725290d1604a862506de5472099c6a31456001c04f81dd00d604cc1a292950ad6087434ec3c703ba155c74e91db2382428489c91ab1b9a11ec0d480e506aa473c20792ee8ad704cc1a286a3145655bc0a78007009e0774035821d07e30b6409883c703ba150c2ad85510aae04841658cf10d3e18946e6884920aa3ea42b580e907e2474c8dc800f213115ae6d3913c87e3023403283f10d4a1d8c07c950520ad0d16351956f029e0204003813105164a4494a94670af615fc2ab82b30ec209bc0908cf11cea0d1426892e1182e3a4c91789da82671a8c515956f029e001c04f804f03ba01ac94894670ab615ec2bf85510d8a045c09082cb02664f7c41592950ec23bfc19681750ad623d42df88ee8ad70cb4137826d081a16ec09883c71ffa563ca42856b0d3a109a2b5c28b277e0d1426892e1182e3a4c4ed85bf13b1109e1a982d90a86109c7ba8d9b0ad520ae16583c703ba086c260c40d0242150c2dd813105b233c434f86251b9a2124260882b075254143d3847b234520ae3b4905120920d5c4154849812247f480095a290571034415902520a2178c07494ea8ed310340328089035a03e489b86a501ce41d2260c75f267648e43ba86cf299e20aa099d56f009e1a8c94882cb0242045c2a8855b1456001c04f83c700d64f7c09943a79f8a466a1d2d04b2062359479741338a8607740998091200205ea099c3a7074a06b409943a5a0b6409c829904b1bce11ec20b8625075213043ad884920b104ce07c83a5221a466c7448625098246cc5ee8769263e04cc16c9294874b105c421847b1d2e469488b862506aa13041d291c90eb6212671e8bdc908755d409a43a7a37a475c8d3905d0d3a11ec1d380f9298520ae8179015200d1a8e948956f013e0774027806b022e1a8c064882a8d4755bc02786a30d8a053c42187b505964a541998efe9087013c351956f03ba027c09081170252053c74d8111000e04c40f7806b252a33c441580cb111e176cb098843109224e445689071286135c74148498b7e) (ReplayFast.packedGroup 6 0xa6c422406f8032222c96d842f061e114445a884d25b60184061807100de01b40358869056a08348338fb721963b040e18153059a4334853847b0e1a5442228c94708a222d2217c019116a35844a3842f08a30a6c434442f916a00646b08947109a0ca449f92db018601bc0358869056a48441668ebd0af624ec2d790130e920cf200cc45300e201ac1f5858500310e9e26b83a6884f04b474f951687e3135c40343bb8c82198a1d5c6910bf50ea62d59462874f127c95443a59ab63f6a1b7c1291b850d16038806f2ba24daa183c323064a25e2174c2e91e1252fc8df42f38a6a1642176c3f902a10b4e31086170c3a188c921857084d704a4185927f25863a540948db724ce188c234830b04d60b4c33e835107f2056a174d2372aa23c02171ca89065625ea169d5cf29ce0e0c801426b857e499a11dc5870712197c33d867d1bbd088e272846e83cf184c30a8d8a83cb1c8431f41dba952118c8ce41799cda2a4a05ecaeb093e2b82008c01102f202f20e2c04d010505e651585670bf2540c0038b8c826727d427589ea817b02f409980ef0ec2020c026801102f20ef40a1815482f328ac183800d08420eec0aa850b05e20d3433e846f19ce465a09cc4db09c21142099c56702721a7c05e82ed043200442b18569000e04cc1694139817a001c09c83bd018e05d6aca808282c7339c8bd41399b3a02f209bcf5903164202099c04d2a3a030404140bd843628ac0038011017a0ef42b395030266486ca7c82750ad24a1422392472a3504ce34f8e86817b031c77c4011800e053c008862305a902e639391f08167582457f4011a702004400f92ff014248ec171821a802301ac04180c1018e0ef4008802f0896086c97f82c31d0e48ea008c00d029e020c0638a2b01de0314060921b029a001c035803503ce00440598669247502ce2b3924724761a7c050401183ca08641de8dad0ace111c2419247294e166c19b830f0bf209d42858011232e093456d8aff0b7e4cda008cd6b02f23e7c8cb91b123be42947b98e0701ea4aea006ca2b000e01441ef8361001a020c063814f077e00441de400d86c20f7c028806b001a02e405982190106030409d8034816701441ef8361001a02e41c980b3077a05240688147020e54042348679247502ce1ef9503001a02e40288a2b000e01ac1dd80b281730f7ca49848f090e05240a1821f283e4a1433c8da0801b0f7c1b08a2b000e0034a8180b90446524c3a383bf2122087ca0f843f24d6125432195a50f8222649d2910915f22bfca2d8afc81730f7c006950300a228ac003806b21d202ce1b083930ad2159c1de843f002204640599285006a0d0c049808f04ea0934978888081671a7ca8c40118726368433f92eb0729003602883df01060d841ef92a700a201ac06080c705860efc1de82f90432158c9468db4800f013c0ee80070106086c948800d0c92030403591cb057a0c040a48cf12b824a343cb400d83ba001c10d92911ff202cc0278007010601ac0ee83f9018e00340b180c104364a442b082bd1b6a19248008d030022155ca6d951d243a142c04f8c508167013c04187d519e1027e8d691c307924762008c00707f2013c04180c7001a058c94885610aae0774008821a80473394615849d183d004632480c100d60af418090011b6a189491080b2801b077402780070436020c94886490a86035406380c501820fe490d806b0a3e15440118137013e3fe47d7800d00d200441e780b9026602f47e08fab1e36178c04393e11fce14047ea82ed200102f61e787a7017a4cec78c8775027104ce79280bd1fd502e620483cf08f6485c1d440118c92150c16c80d500223eb48448f3b2142380423d83550796021c20b826b1a3238b484e88832af6403a008c0c11f5e19242a182d901aa031c062801109fe483405c847b2ac61ba43b18133082e4b5c4b74133a3560f2c7de40b98a863fec78f8fe3010e0f2c76781a71fb255ec7d140118a16004423a841518da24441e5896f1fc500467fb91dd1ed611ec20b808712dd00360278007010600348e08e8900d64a4406081dd0436147c2a88011082646cc05c9188802301ac027800701064a4406081dd0436147c04f8ff9001a3fb484781a924363d8c04380650046154432482d901aa25bc3a286a50ad61bec07980f520a6071c7ca817f162e053c176836e801b01ac027800701064a4406081dd0436147c04f8ff924360fe43248551026e008c16c80d500223c7479c8f691e963d7c03281a929fa0f5409c87750ee24c7c3a2800d2221004600881dd0436472c0a4814f1f99004604f804f000e486c0ee821b07f2020c948864900d6030428f8551026e008c16c80d50262004484b90751bfa421c20685e307aa011421787690ee640349b0908301364f5417693fb02fe21240aa401183ba086c16c81db00223e640a791688023001c90d804f010603540ee821b05b2008c1fc92910c9201ac060851f0aa204dc0ed809f035204c40328087081a1a942b58745275603cc00886c30df61dc49f68a0302fe04cc7c88f8707aa04e2099c04f000e486c0ee821b07f2020c948864900d6030428f8551026e053c0998ecb049631148a84133800e053c0278083252201ac06081dd0436147c2a8864907f2486c15e8cf106de4a3405c90251bd2414412790b0813f04cc04f814f22c5)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x24fc89189c083db07b4597849389b6124a22cc0a3192211644028ded191d149e5c98241093e136c5ca8493a24613cc69784931aba0da424c44fb8cae1f8c22c8c4b18b216bc37485ea88b331844e18753202502ce0c484df0166048418581a32436056a059c0b3172205fc0518189095218bc22c8b2d17e20ae46bf8a3d275a28940d584190fc61f849e191f70e622c0c6cc879f05bd11660598189093e1164999825318e511660c480b3093e149c05184fb066216bc22c47279c061cf222cc39100da048422c84571f19149e0f68253165d13ee64184c1a91e2892059cb910312028c05986570fc247dc3f193c309be2cac581927502ba13a42648623288902ce5c8817f014602cc59c8bfd095f195c8fc8d8705724c6c3f187ed083239dc9e1873b16063ca419e828701ca1e3a059c657263a4cbc3f187e10fda4f0c398873b0c5e2fbc5958f29067a4cac14d829709f5028e051898f1721028e0518ba3192631a405985910722520c8ad40b386420c2c5ff40a38312137c5c88321064612bc29384c102420c2c6db81a3033a2dd405180b31589028e09080a302bd149e672825317ed12be257852718ce4c74632452798b219bc32b87e30ce236fc98e93da895f324498e8c8e84a713cc28541898a4e06245d189cb064a33c20c4c1890a4e094ca7084af0e4e25fc59889c718ce31743e989ba938f18bc4e38c7f13924ccca4784b4938f094c2d786e323ee4dc46f68b0318fa05944e34b3184a653845ee8b030e721d4c339497f8a4e062425782530e4e538459681ed16722cd4598897f0b5e10e4a4787928e4f2e6c5d085af261512be12994e1186618d439382b91cb2195c3f193c316062f742d78c67095e31fa393cb9b2a522e820c4c5270e4e062460b8325127e2e5c4e04c179726090424f8b95172f158419b84f70a1506262938189131f0c944dc41898a4e305c31a86510fc61dfc3938b93131e2e5c428811103120c2c16895790b2240f260bcb0f064a25fa293c7270616305a257cd870ca21f8c3bf845d09a612bc293930a9867538459c8b3518664d3a60bc121296a056c0aa83f9255642d2260c4c114492f769b38c788e4f305c3818cf10e061c9a129c25317ba26ea678d4e118d2324c64f8b3b174632044e582530fa716bc3e94c178662305c0908b8519161c9e39393ac982f164460b894718560e448f191868f3f03e43cf4c6d852e0cf2619cb2d09a62cc2393c7e329c21d4c3728727189530ae5c9832117e1307e7c7818b03023d74822921b1aba054a60bc121170924fe49f89ba97bb135c26a8c5c970b138c6b1819d24364aac0a94b518c52391a58bc05d0ec52a261808a888e371ea438d91e895d70dbc63b4a9b89aa313a549c12917092a26094927e88db11b40308445088607ec515c1f500691c0eaa9870316f51d4e3a98c5293eb1394234846f08860e5402b81a2937b07d43b1496f89ca04b42288223256601748f5494797360c845fc463d8c7a2dec1938a9a9287324c5fc8d7f166924fe4e5849f13791c5e3198e5e815b03b405641db83e24c241498716803300640ed493b80323c5a49cc0191f5d212600c8848922b0064800444f8032113a483c0191b69241600c8dcc91eb006461948e180323ff246fc0192339049e00c81268a0b006428248dd803250d246cc0191c65235e00c95c091930064acf48bf8032564a45ac0192b3122b600c91208df3006437c48a980323e5a450c01928f9227600c95a683d300640f4488f8032562a445c019223d222600c93fc91070064a694881803239e2438c0191b0121a600c955490ab0064a73484d80324a921a1c019068504fe00c813e908b00645a848438032464241fc01929790b0e00c82c29063006482148178032395a3fec0190ff9201e00c92548f670064915476f8032481a3b4c0192415034e00c80d2806b006401a47638032479a3a9c5af18b11d164b289a506562aba393c4d3189d1c0e190832513491ba626b89b88dc30a1c3a246cf89ae2702352c633086e396432887e30efe56bc29392a88d470af4ad4469f8b6616ac564425389a6094a05cd30903e20a4c05c87b28d3b0c8c381463f805e515231ec32306422aba2fcc3231cbd166e6349483192515c600c812b254115a634885f48ac70864a4845618616363a2add16321b615148be451f8d2a0d42260c4e91c0912b621b95ae80c3018416a4463825a35f4311951688a304b46be862308d110be3498e8a839f10bc16a41c9839e02c40e44019a5b60c2c00c442f8c464aca1a2c73b06bd03360ae8b6e80e303e403840c388120e8a038c4a902dd0186311846c802f12b400b4019a5b60c0496d8061003201c418788de80e3018400c888900e2018442a88b510e20a4c193863527d101c6030801900e2222431a88b50b6e194c3f187ed0f564f0c39d80c304622272061c06103de07f446b92ed11b101c600c806111ba22d403080191112215473e829b0fda1cec9e5889c80df356c7ee40198032439c470406d8c6a397a035d2690c4635f200cc0190242484200cc88b00e201b400c806f00d6030c06688451062126476e84e9068a4d0c41f40cd8c6a194c45a83290c79030e037849f00d6006485f80cd066a449a035c06f0032222c45a806d00d6030c26b8153022210bc24f8e672a9510be45f807100da3a9c24c40c3902e) (ReplayFast.packedGroup 6 0x3812545ca8b15660c8c5bf4a8b864e0c8454f497d92fa0cac5454e07956a0cac4d543a98a260ea2702d2f917010ea621b94b107512e2e7028abd06462e2a702c32706422aa2701cab3065626a2700c3270652259a6fecde916fa0c944d34deb8ca21f8c338866f27ee46d45aa8321180137a619483211321378e32386211bc6210a6f3cccf125a332a4dcc4cd07fa03446f889b89a1b4f3c2f54bf98de24e725f9cbf317f12d561bd8ba488ab189c2898e1508aa1aa2573cc1d16aa34345738ba11779378e1dc85749bbf4b146384dcd9d6a2282598d31d166137066e084d709a6261a6e0cb4f09aa260a6dfc8051bd931b6609901313552fce9628d7e8d771aec6094b31981a31b456c446793b21354662438b87160e0c598412789a22394233846f0886049a50bcbf3129a0cac50b49e793ce0ca460e4aa5a95a37b24cdcdbf13360cac5524dbf86460c944b84aab95562684191897695570c941958aaa9b6b302419489d49b5b17248fc4da7928235cc49b4793887613ac3c94da182b23594ab54d9b840250c26ccc2d30762210a6c5d49d0c49361e5fe89d49b031a542864d7da59e35f426a8ca293af55344eb4d7f93b2135c6554d7d8ce237aa5fccbf9195910f6192843c93df309419489ee9ad3086c6274d6582b603f40ac4d618712508a697c7631a5d356e09482d49a5f11a4ae6812682d3451c8a2914b206e05a47a74d298a0a07f45538d1b822e0b5267ec2ad2ac931de63b8ca6972f2e5c67e4b5da74233ea55cc63116b92a9e31082bf058226c64188db8933b272455c89b092e726744b98325154d267619583231339252e50c894f064e252a68ccabb12e60c9c4d94abb86520cac55d44c7888e37cc2638d5d27021262689d5eb036a33c66f882d099d30e2c1c1884299232bd41a681bd093504ae16782d70256210a2b8c57110860b4263fc1bd0372126263ccc0109ae269a63bc4d713a9306e60d8ab298e719543f6873b23f24ea419e4c1b96fe0c5c60d4c6f824a210a630cb3d09ae260262eca4909ae2542627c64728992d76319863516b9310e018885483db13cc0f6427984f209da61ecc430b5a2aea619c4e12bad1146272812d1c76114423484450edd30ae56185ad18ad028e32780a2983f049c6d04c1789aa2d0255cc32b15712ff626a8cc097f3135c4ed4a1986560ca450c4bf5861621525f9c3250646252a5eec4a1094633a25d0c2350d592e6e10c82f680ab015402c81a29733146494c836128152c9621f851916492e5e24f8d1a972b113c2634b318ec62cc25bac03111ad2cee2dc94b6967307e4100876329c92cd62dc88dc94b7378c52d4b31824e4aca597c49f19652cb61c4941095d70f7c003929882af52a40ab49e1a6f6278213cd39504f12b1607e82d49533045c3b74a9583f2235a4fac51b24492726193832912e1271e80593c907d925862d58cda9113258444489c3864a0cac54c49bd8066008410149b9a17a1074266c44109ba56ac07f84cc935f0314a2849a58de226f24c7c6250cf211a24bfc3291329251e47f829885fb0bf417b494386c2502249ccc6f093e3182444c32912c1202ea5984688fa7051449c479f8222472a3c7c29327951d4e26d850c8e4f1354433470389ae134c4fb46e9889e2222367cded18791a9619680d28a4f4d349f3833c89f70ca480944498892228225aca9b1371118e1ba81ef08c512be0518c5a830b13a40f640a3814609ac59580a3016631444dc8b91030a135c62541858c4e3704a6b8185095d12ce33484db1ae112be19293c31606059462741c38d9e317a0c2c66909b6169c6b840a38166028c3818185165612bc5c889c1038613a425a8aea8387070c0ae8165217a31da257c4e10d223a9c283423d89d21a440f6c4e10a0d06160598185165631443818b911372312c24f8c4d038605740b29123189d070e3938b02830b02cc3818b2b0c6a070c32887e30fc21fb49e1877f0e621cec6c391f908322e6415c8b031e5239dc17082dd011206b407c81d9050a07b411e931b095e0cf40c081851d56552c62f423d8c6a19443f18627134a26bc5f8959d27ca1a9411e93b31ded070e59586350e06195c6c391f90fc61f843f6841927861cc439d8b9105722c0c7948e7705c20b740d681d9050a07b4259931b095e0cf40e181851c6256749f293ed047912ce0ae8627134a2fc40b284d717ea1a948918bf283db195c3f6873b1b0e47e420c87e318c2270c5fc901326360cf42c9825103864e12059c0a3016604841858db70f6a34a40ad418986464f92059c0b318a22e440518331165607b40c484e30d220ae431a86270ce230ac190863d25ee19a40508bfb17ea0fbc2898439152a12ca0f6c9470313138c3488121033a0574581873910162a5492e40a3814607b46498c9f16762e8c31485af0312272c192843d06de3202249d1f726e249d42748b0308b3057485e41ed814609ac0f6443d82ca135473441ed965606240f680a30662124c21e89c917fa11646bf443d825216bc6e1843d261657c44e0443d89c24acc237862306ea18d49d8843c89270cc405189c3128611660948591183d07b6051818904d61c0a0c4c0a3016704b44fa40a398b6312c0c480b3014613ec293862f29c2127c22c81ed0dd24ccc2498c728dd316bc3a987390dd219ca3a9cb0302ba1d4c26b930a8ea7)) (q (ReplayFast.packedGroup 6 0x63c32987e32786189c09083ad02e22eb45b786ad02ba0674268806d151616542568cb482e3048431a86530fda1cec3f193c30fc216ac9fb8e551cbe34340f78a4f02e2244c16a82b708aa0cbc1fdcb6719a10cbe1ba85b7065e08c45aa8b92875b063c1908bad031e03ec31a83210ce2194c3f087e30c4e2e941d48ba6865f0afc31086170c4616dca0680a510860cbc13b881707f60eb2197c6691c6903ee0c780fb0c6a04a4270846f06ea38549598445088623a4270846f039e1dbc29a832f232d23a609492b30c46186c30a84e108de0dbc49c8d8711d2253c1c58bf8929f4e6c4e48e5e927313840948e8112de068c0ce838b08c74f24a4b40fb8c6a194c2318451117a04a437887ed0e7603ec5988cd080c338ec030838f107d03ee0c780fb0aee31ca45ec1291179118e23181291bfa1afe66586350b564fdc72a806d06ea07bc268806088c718d40c784630472063c31a86530fc64f0c49c8b6f02ba1afa49cc4e51d0204a431a846d06ea38545eb48c98ca61f8c3d5941106ea379a3aec64f13be128449f46bb97e601b2235c54b071236ac235867f17cd152e62884a11965141667684a118cd120631a86530fd21c846548c4b1942120428b854a890332a41068a48874f486c699827c870f2f7449c4239975a2e8456a418f8c6a08e46038c6d074e232432987e3031e2afc1c384811386404a240cc1d1566382451b4387936a0e1c4a743f189a626b20c7c18f19ca18d432981fd0b72269c24085190a7e0dd460084d707e230a44bf952e89031fa43908eff1365063e31a86530fd21c843f1877f131a141455f84810d7615ec63c89c71cbe380c24f954b031e3dba35dcabf0d76404c3ae8a190b7a2aea282c1fd0b7257bc35d84d70a0a26ce6148e9d147126ae0fe8821253a0b3c1c2838d108526364d589a9136a253c75d849f0af642b44b182b1052a44ea464c4e102524acc71d8445287222e43b7883e8d77307460c85bd146d0e9e31a8e05180e31b47418ce50ca21f8c9e182390d764fd4a12857706ea07e40fe821b1732185460d83a717022ad21d3c77f08ba4f0c95483a709a2258c4c68b0513591aee31a8ce50ca21fa439087e313661aec4648ab50b5a1202464c6350ca21f843c387e90e42232426b8aaf1cb21d1416d8d18955f16b461e82db155d1aee31a8ce50ca21f8c3bf8e9b0d763bfc6098c2509ae117c5b18111056e36ea77fc1fd0fd21c843f1877f0c6a232426b83a71777552c1ba811117765292741c5b50d2216146948dd9055e1d4e28587531a05381663685b5180e37ee09492b30c3637ea4d9c94f1d2626ca636cc090c6a144c2d5920103de194c3f18e830472189c70282d5056e1b9c7808c6c9c0b18d42d586530fc63a0c11c8eff18db38146364eff8c6a3a0c08882390ca61f8c3bf8c792a963bfa780c4371dff16ac63c8c219402397a35dcc210d753a0e603812909c211bc31a83751c2a30225f8ce831cbd2eee3108dba91932fc460c8bbb146d22f644486f1919220840fe86f11b7638ec1c788428a0b20840fe85051b76188416088bc8a0b044409281172a961412694c8211a513be64448e5e9d83568461f4ebb929e26d42de89b2987f144c3d586e7125a10d479b4b81862e2e0211ccc070472300e09084e3033a2844367952503451b3e09084e31806068a11cc6351d76301c2718da90ca61f843f186cf181208e45be438b9e420e2c0fa81ce9807054c46e93c885cf138c0918dab033a088c508838f28320b9a367c6350c4e1b3c24f8c028d9f300c8fb83a90d9e30fa75dc6350ca61f8c3d58c010246088c1ba892d1811237641081fd2b1236ec31088bd857e20c4a5245058b7222f4438850511ba307451b857b0b7a3062753d54b1805118e72a84631c293a7e15b8d5a9d3b16f46124e9b8cd2136c75d442790860b3a1c3ce0912c504fe2138e81070e04fa74bc32117653a4e1068fa09d1b0e1c4214bbb8a2e08342a5c3a10a952a7e2c2801495174fac5dd832100d908a6114911c86b331740f8896709f62b32024d5db04ed005e31a93f70caa1f8c31385130dce0d643f085ab002e115473c806c802f19543f187bd1ae618d49fb8e550092144c2d58a8b00da005c52781f1153d2afe2d685a9157d3a262d495c29d0f16b45584e838b52303a73cc321064e2a7273bcab11b5b0c8c5be42398572115207dcdad1999005e32a87e10e621f8c9e186350c4e0ae45b786ad047256bc17080fb002d0b6e21b863505b539d641085b90a7618844264a8f8b5a2a3a733c329064e25a2240ce0718d90b6e28b8b630742152c16d8480909b50ec4264c17904256242824aa9982e26024bdc329064225ea4afc329064e257a37cce0d15511bc682386f9294a1884378487d81ae21f24fac51913e922561908894833307740cc4d61855256025c4c0e71711357e06f8d5e989f16146b045638af6313a228ce8108a1148629085629caf06d496a41e78b0e079a08ec031023920ae044882a9c8f189c7d24e4385de576245fc647117d38ce20394ea9447190cad9487d808a21f2113c1ab1445066600f819880f3089c03c4e31837a54d2281c6910a052e2620494f095c30af45c4499f933e2bfa464c82111911be641086f8827f04fc095499fac122b824bac97506560c8c4cf4b7f864a257a4bacaa9064a25d24bfd2f912fe) (q (ReplayFast.packedGroup 6 0x49ac0908c070ca61f8c3f693c30e76017c05985b903fa23741188240816718d432987ed0e761f8439887e30f56293c0598127199502ce67d8bb925da4e3c995405f85b6301a00bc0fb0c6a017c00b888902e24e5c05941718c6a575c26880b3a83a396200bc05f180e19543f6873b01f649ac00b8e7907f5017e60386550fda1cec3f193c30472017c31a80b302e24e5c9c68e5882e304a435f40b39bfa017e07d8c070caa1fb439d87e30efe4f0c327926b0242017c2dc81fd02e236ec1188621294a0dd45d2845d1751017e05980fb24d6301c32a87e30c6a329402f93cf1cb216ac66084390b2a25ba02fc0fb24d6329409086351226332c9fb8e5506ea478c0f7805e816703ec603863501660c845d6417183fa048416a861d11ba16e426f8681002a1a5a02fc121289e017c31186170c4205c445a40b38ca21f8c3d5866f24d6048432785130a524bb41ba81ef289e188c30b86211bd602cc0b8805f116a024c04780c1100209d202fc0a500fe017a0b8c3af09220dcc25e83fe824f16ac9fc40fb81f6063c0b8832f024e118c24084fb0b5a508424f8ace89f7063c07d8171024e118c1978481095a193c35d806d0d2213443c344ad86520c9c733849f12d512060948dc32a8e12b424085ad1856128456744ad86520c9c4b284a112d5120603684b5094211ae4e784d51961049e0b880fb0c6a063c32987e32786049c05e854707532cbc5dc4127865e05c407d86350252114445e846b0a9607e41c49587024e501472f432f82e203ec31a818f0ca61f8c9cd83a90902118c27d84ad18ee0cbc62e44fb89f625da231c4e30242358c231819c890304a447484e119d50ea69cd83a916ba02f4a3d8a5a875318d432987e30c4e04a466585131d8248020b8c0fb0c6a063c32987e302e21204378849f075213ec2d48cba875303ec37884a3093e05c431a86530fd21c841d486cf09020d642dc81fd0c9e27cc49f89550b5257bc2de89ef0d751bc60c780fb02e218d432987e90e420ea4367848106b216e40fe95e10d760ca44f3875d12a657bc2de89e48d9f04847e38d6311ba2844a92448186b207f469494250902127c2518c4c87530d642dc81fd0c9e339c69495ef23de296c2de8b9686b304a4378417181f618d40c783a925c205c41ac86cf0d760ca44648977893e273a464c6350ca61f848fb943313cd1b3e09481cf11d207bc70c435982e20ea407d8635031e194c3f091f70fc64f0c09089391f8e05745b78359093e50cc5e34359a8662ef20b8c63506b2134436780fb06b219c41d48635031e194c3f6873b024205c470a83750446296c5b391ee875303ec0c7864f0b6e0ea474d8d9f1bf623244aec66d1af9232631a86530fc6232424f89cf09f6253e2d58cb4919318d49f58c20875318d41ac84d107521b3e66593971c2a04a4a3b43a981f60d64597866d0c6a063c32987ed0e761f8c9e1812102e2144c70a920106ea07bc111823117710d6607d8635031e194c3f18359199616ac28992011cbe07bc19489e10c4e04a474f8c3e86b303ec31a818f02e216ac72f82db86422eaa0b8c63511922d7207dc18f0d9e0ea416d817101f6135c31a86530fda1cec1ac931d06be25721acd31d12ed03ee1d4817101f64c74573417185b60d64367817101f61a44268866d0c9e1e1e6be86691d150b6e1d486cf031e0b6ca02894e85b70d641d486cf02e203ec0c78e830c6a194c3f087870fd21c843f1877f095a253c2d68c2b159e492c16d837527ea2b5a4a7c6351c02397a256d4211cce397a1acc6cf01f612b433683a90c6a063c32987e318ee0d6472a44ad87521b3c31a939b1df10ea636780fb031e0ea42568bf30c6a194c3f193c30b721fb439d81fd04621dfc3f2894f0c4e1ab45e38e891329253e31a95e1184112b60c783a903fa05c407d8d29095a509431a86530fc64f0c2dc87ed0e7607f4118877f09021ab45d343a982e20ea425686cf01f62fca256c4d10d224bdc1988e7e87531b3c0b880fb0c6a063c32987e30fc212b49708e5f0652253c1d4931d14190ea631383a9139d253e31a92e11cbe1b3c07d8a00895b18d432987e327863a6c2568db500da4e244b78cc10dcf05945b746cf82e20484271819d1422358c37386cf2a491b9e0c786350ca61f8c9e181710242138c0ce815d16de03ec3f0894f175a39540f7944f1b3e0adc22a86e6929f063c31a86530fc64f0c0b8812109c606740ae8b6f12de253c72f496f8b562eb24a7c6530fc247dc6cf8ded1d2d1b9e98e8bbc8d5b07f437345958c6a189c2ca44ad8c6a194c3f087e30c4e16ac0368a01075225fa0b8c0fb031e18d40b884ad272e253c44486ad1cbd253e9cb86350ca61fb439d87e10f0e1fa439087e30efe4f0c0fe85b90462253ca978ba7174a2ecc694942517220b6c5d7494f83fa28044bf86e797764aa2256c1710c6a063c32987ed0e7612b41fdca4f07f6193c00a85850662465a356c6350ca61f8c31385ad28422b3c54e84370b2b1ab42ca95ae895b12b40c7832706422a8a256c1710c6a063c32987ed0e761f8c9e1823983fa16e41188baa82e303ec0c7863502e24e6c00b93971df1005e11c81210c6a194c3f186270a2639540f782d5056e005c3738437149e0cbea3d8acc82e303ec31a8171272e0cbc6da83ada71a01b2197c5ab1bfa397a0b8c0fb0c6a) (ReplayFast.packedGroup 6 0x16f60ac8af50ff11676441836303f20e5a2ccc68f1cd656da2cac2d11c8605422c9ced31e1e1664782454b9d7e3b22296c0df03990d2e14c834a8a53016c02e82d68a0f45d477583d722b5128e96484a325b23b9227dd17722d6166488144c7898e3b941e78ee2898f0f4c3f34463a3c244ec2f191d8854f3bac8ba83d122cd070e0e18507054e31d44e58c9f18d218e426b85a90c5637b440294d717450a9e28382a7195e127465e42a786160a9c29384fa854f1584185851f0a0e28546928d1108c610dc24e84d70c72044422f87830efa1c740be9371098e0a9c6a7452789b2142a28bc23515d10a9e185851f05160a9c585851729aa07bc8f88bec8a2f2c2c5bc831717d90a9e185929d0b7207f41538d6d283e4a1a263c37b098e14b415b946c8a0f0c2c28f869523ea56d41fc84808387070c66944fb8b7e45f2263c5130da5070e185868f24c656dc930862d03de175c735932922fa39cc7768c890b52131c0e18c851382386c6df8c830dca07f41958ac6898f0f641e9915d292645a2251d2bd07923b8222ecc0d08ba338426184a31a8d130e93e84bd93da1582251d5b703de0c442c3830b28ce350470d8d3a88bb303422e84a319c10e2e64e849d1a4635246ab89451a9a43bc1bd84c30716354c40288bf16ee523c93a44a384d60c2c347926524fa56dc735848108db11b46434481861636842b0446d99fe127468e445d88ba3382231c2d71a264d440c3445d8616488c347830b24c256dc2eb917d0b1614d47358e1f1935110e31586df0e3a0dec29486091b8d0fee1a895bb06990fc687e9145229a16642ab914e875b13846d4439592ce1354568432f975213544c842e7980a13544d342db92ae134c4a942519352135460a42418e0633cc26a89e282e313544e9414192b2135453440cd961a22a4440406d8cda16749e983ef0281005e0368017168d01b6066801705b60e54173806d0c9e05c463040cd802e094422e82410c5e0332120c2db072a01b43278171848205c2128c2db05ce005c6cf8c6105b6367c00b832f04a20fea197c01705b601b42da82e71a523a6c31781fd0ca61f8c3bf8b3d16820cbc595439587e20b9c00b8c61002e01b417383f1072a09445478b3d1aee2cfa1cac3ad08ba110c59f86330729110e5a684430e2d0eb60fe942515722cf432987e30efe0eb459f40cd819a397a1f8c06d18060b6a173c06d05b6005c17383f106b20dbc5478aa9261511762d48b4885cf49ac173406d802e0b6c036845d18c2005c5a2812105b6005c036845d163e13440ce815d0a2619b4317865324021f8c3f081ef27860b5415b845526062c4a22ec36f155230cc49c444396420ca44c143fb951e4c2a1f8c35904a10b6e00b8b4284a3257c4be40cd92f62c7a036c0cd002e01b498540cd802e2c7c1908b1080db16ac5a2401780da005c31a8c0d0ca61f8c9e180cd1afe0dbc23340cd89a204845d880cd0339073e67f84d7140901b60e7801717160b6c31a86530fda1cec3f193c300da1be48f2833d04a22b6216dc1cf002e2e2c31a8abd1bca397a118c093011e38fa0e7c0170c6a0b6c32987e30fda4f0c39d81cf0b7207f41188bb0865f128c0c741cf802e0cbc16d86350ca61f8c9e189d9039e4b846678e9b07e233120e7c2db002e0cbc0e789d9065235fc98541cf86b2333c47781ce87e31b9c5d84395893e3624356438b8f561dfc294860908c1073e270812908da4acc1c581cf088607ec1ca432f802e0b6c31a86530fc604849e1832f1f8e05745b78bb0875b127c356432f802e333a16dc017181909d6049808f04f5079690d8ec2831f214422e811106ea3722093c4d707e103ee6ac8cf0816728f42c98f28802f03ec00b80b3024e05c40f294050c6a063c72f42538af635a20c7c0fb002e049c444817189c604846b1819d2792054c12992aa8167005c07d8c33024e18d46cf82390166194c3f6873b02e222240c792cf14920d7c566418f8b6a18d432987ed0e761f848fb869100da16b49a6833d0b7617241458ad70aee17da0b8c6350ca61fb439d87e30e461eac9cd8e0100da361c96792ed067a2b3412a903f149102ce07d8017024e367c0b88c3318f202ca0b8c017024e367c444412781f6005c31a864f024e194c3f187ed27861cec0c785b903fa0904118817103ca09d403685a9176509d631a86530fc64f0c2dc87ed0e7607f411887e123ee0ca4a1989a0831f18d432987e123ee03ec00b817125c2063c0f2806d286647b20f2cc3317e5063e0b88017024e04847e386350ca61f8c9e1815d16de1f848fb9433176505c631a81270ca61fb439d87e123ee005c2db86911b3e37a42934127824e03ec00b86350c9e063c0b8824118f22fc40b881fd284a28d460593b50a2e17240f287e8848307f441085b92b1204846cf8e75289e358c46e858f170a188c30e80a525ca3734279934a82e3063c093827518f2005c07d8127031e4e4431a824102e109d69c8806c82e305c4329424189c61a4428384f3217601b211cc4db09e6131a0c7cdfd002e367c73e8171981e1f848fb948f0d05049e00b8c3301f502ce743806c802f005c31a8c070ca61f8c9e18ad300bf151c5d54017802e03ec02f80b3024e4e5c03685ab0b5233446658ca51a52128c628412786b2575c26883ac8167017c603832913a5017e07d80170c6a)))) (q (q (ReplayFast.packedGroup 6 0x9141548e95055a0c2c0698af5042a0bb416b421586162a0c10a8245055a3a54069826b0d2601240de81b5270254ec2738e8b1b0612bc1c885f1070d085612282ad1d2a034c13586930616012454181bd036a0854a9d84e71d16360c25783910be20ba210ac30b00921a4c1548e95055a034c10a8c910c2e0b3c02c86470c5a0fbc57a9397037a28c408b859d0ade128c61584c719164ac4282456f942e128c6158e59148d14a62948eb4848b1a4c6bc41bf834e06a40df8b07048915966dd81fd0c423ec22acc4f709ea201a2a5c9d513b2259c4ee947b130114164b985ea89f7174c3e38386898f325459b8c9d1cda2e7a224cdcb089200d2058c58d01610e1e1c384c707b20f5478444c79df60f6c8d44061911e0182236c0a3148d01260248121061611b4a6d82d705a20fe416083492ad60552240d4d5066d11b6231804888bb11741c8953d0f8204b40358b1708d1118e18595b088bb13941c8404984d60122202d40701424b8c94b93948273131c09c40cf819e3b0a1e6c39f23050eee9a88350873f325c64d43978a0e12ba17ad2f111b5083e34783ba82c745cc8b183c922ad04e68b18d751dcd033e86a83d121b102c617484ae814f0c34a9c8f7680eb14d41e6404980920c2c03a86cf06161a4c735407581620c2c0248139019e0494a6a82cf057e1884adf869306721ed41a8834d055a086caf580a72ab20e443c5908d209a3d8403a8efa819f012406781398d260c2c2ca834c819f0b2c08b805901620c2c02486930f6a544c1a6879102b216f4067917b19ce04e42ef84250a1504e63c88ce70d2654b46c040cf85ea0bc415681390baa033c50e85d3119d04e62b686190ade148432840cf885250242b288ff0f2d02c618580490d2602c473586ce81630c2c024869306a20c2c058804929aa0b5c16782c10c3a17c46c1846302b102c618580490d260d4418580490d2602c493f82d1058219541a640b180921a4c058830b1a260d32058c39700920aa402c838b0596045c1218d610bda083c18586932a1e0d342de82f5016210a447f86a30f2e032c21088df0a16489c6738c870952164c8bc84fb22ae3bd48b640b180920aa4a87830b0b7a1a4c1a682f515ea0b2c1cb80590716045c1218d6126a217b410785e106720e7c6c0850b241a136c1ff8501119e1014236813906a602c40678c5b18ae312c626849f0b2502c6058845d0a96058c76640b1816212040d3906d20e641bc71990648903406c80f90171c6640721cfc2a9059635842f685f119ce23541cf8d8308da187c2ba858d115a139a236c05903c6189446f851b0405117622e906d20d641cc799906f20ca0d5c06b8e32819f033c06b80df1e69033e236915522ee033c8b0446d88661dd4993949929463d4222ec0df0a5a1bfc993949900ee00fc7a0439780920aa402c838b022e35842f8820f072e10a447f8d8308ba543c231d56b1121117621488ff0596045c02c804906161a4c0ac834d05ea1e5c2fb81e30272339c70f439780920aa402c838b0616128a1c5c535072d083e024830b0d2647cc2de81c386161ed2024c0490616070c28f83f901de073e0e282d6838701240e1846d041e0c2c36781cf07f2057c34180c71aae176c231420f861601243678049039e163c185800702be1b9c35641cf861616620b1cc711a46343c24e8c9c809301240b1830b0d2a147c2b08481065a0acc063850b0a1a136c28041638386058c236850482c7058c024830b0b22163c2de81c308da0e7c15e8a2f086a25d4a6d8111039e351c1078d0f15ca1be2107c45f0f021cac2d88b090fd6083c576416383860ce4327845c80930c2c3ae838b29aa1204024859102c5012669a82bf0c2e1874185804925390e2e2ac830b0eba070c0fe859102b604446bf83910da631c41c58d0e8da7175c8f08387193515663ae81fd0b2207ec0fa824b0f0e12042ac935107221b4a3c3c5430616070c2c8815b0596359420183390c9224142fb912d0f0e31c422e47879e1a428c8e191d1291a46b23aec30b2b6e488c93081fd0b150e5ea3c83968e2f0c943c947038616141a37cc9750bd51956ab582ec870f46b478683d723b101262dc928700ae54c402487588387070c18583870caa1b3c341c30b0c9e0fe428f81628cab0e1c18586cf038654241c3830b0c9e0fe4003815f1cd6163c06290630cea1a0c19b4559861636848314387870e0c2c5c68da106920d3433d8654870f070c1c3855903fa0c2c38186f88de31bc428546f986161be22acc38703fa0c2c2ac87038a3e360428582b30de3136c68145bd9b4216f41a44559870e070c327858f04020c2c0fc815b0596339c1cf8d650ab214d41e68c508a4f1a541fd4505861645ea1c3c1c32a12100c185815902b6359408882cb00b21c0c2b0848105e20bd429387f3070e080c01981e3027236021c3c4810616147ca84840303ea09bc2fb8d710ade134426d86f1070e377c635850525fa10e43d846f190ca1bc2381c30b0386542437cc64f02c51b4e6738f6f0da646b435c9361188a4762378cc9723f11b9ea6d82bd0c92052417d46d399ce46b478694a323b11b3e5c686bf85ae013435dc0830d5b0314077833720c51a0ea6d82bd145e05243e6465585ae049416782bf171a1fe42de80c501524a1a2acc5590ca31e5c91995a88bef0af435187972465) (ReplayFast.packedGroup 6 0x133419880170d5a4cfc0928682899b19a4266463594ae2bfc14986348d5b0ac42eb85c31aaa44a22cdcd35002e166a351c5852845166e2cd8a568c5b0a4c87a45c38c5a170a341c871122919562da85851bb102e656e8cdd19c2295c60880b9176918d67239209182118b67d38c491f4e18b2318ca2714be2a1c3188a4084b70c9c12d8601a8e60d7a2cfc117024a00d212ec29504b90d4638d92ec86971ef4372862b0c02343c1a5859e869b5114090830b1b6e0b041a8834d0ffe57fa318c62b1c1515be2b78e5e85c70b8c1918b7e8c5b0a545604605841a2f3a2fbc9dd09aa33222f9c57b215917c66cd857b1b31152e2a5832b064a2a72122c1f10489150615485b7001607f4ae98585167635b42a0459b96962ed44ee8cdd1822166c66445ed843e4c1c86745d3a6f233fa2e7c1f90b390b6e16d84d509ae2962247c48f14a916f652d8a788b3b21c44d8459b82ca2252247c5b1143506760d1848f0339164e2c989b7064a2e3a0c8c4d503211666a3286d684a309442cd454796e635345f08547160113364dc9235099916565ab8d0f15d2151c5df459386520c844d14573807a55721cbc5b312cd0bd632782f5072e127c70345718c0a0912294c52909ae135456f456f8c6218d45b6448f80ae123a294c96909a625b228bc28b27fd14262d98ad28a0b49641d544fba71633821aec01719b10ba6174835d1581136664e85c919310d76174835c898f137c58c446d88da2c02256c017188e2ca45608317171d11b66a78e0b1881118e2368462871f0e3c7464417882e2ed2247c48f034505a66b58fcb206e03e40b4448f81560314944446d86460c9c5c74463955a0c84560441798222d2c56e854719c1100e68785c91a150d2e6878517177d0ab6156834b1a9d0fde73c8e7687d300840198095122a4da21e6c3cd079e0f6c78143cd9e160f4c8e04397895a0c9c1aec32912f1027e04f835d23520f3c8cf438b994e16cc566435d87aa0f2c8df434b8b5e338a13bd53304ed09461a5835d1a11049e0938250870f24a443b435d86f633621a5c37b195d0cee4588886862b11a4183c67d0cc50bd67338e0285db522441742e986560c9c4db42e58b5e4d5a156c5af19b10a768c98ef307a2462a122c62926e5086e1d783e88423491c1f241bf837e16c42d78ad4837f335c2d98ada80170c2c00540498b6a14fa005c00b009206fca6a81cb800e56320dfc00b037e013c35d41bf8d7e002e231800a825704ac0fa81fb0ae102c631d935480170c2c02480b12626086c30e82cf048a002c185821b0c3a0b3c33c866901621a5402482e90776090c108834b05ca505c0df924701420cb44518508837f0a941e29507067601a419c829d037e03640c185db03960fdc37d84170dc1002e185821b0c3a0b3c02480b12626002c122c1fd0f6a0912005c30b0436187416786690c22186c058869500920eec005924706960d3464883368437086c18594ed0091086e058830b0a3e086c74a82ad01621a541858049069a0564ad28a1c843702c4185851f06160124058931304360bd40fe859104de37e41cb421b81621a5417a830b059e012498982ed29fe086c94e88210a5231fc240421b861616441c8821b2c0d0bd6185852701610bb62b080b186161b3405842e98c3a0b3c33a83bb06961874167824305ca19d41dd829d05d20bb429a840285db0844a8381830c3219dc18a8539008a17b41fb882913b2173c143857285d31874167946105a10a6633485f2848b1644201400b81420d7414c92950015085618395ad134503c629a858c8163012493280490162535493680490616085405894d529b61dec0788245057a192c3cb958d022e077401a88d50aba13ea122c2bd0c961e5c21f920f023e078c46f927924e6024c04a953d0b222f8c1c382f481e302c4a6a804924da02c415e804928e21deca6a830b29b656340ee8117006a192c13587590946233a058c04924ca03c410a830b04d60bb42c7822107160b5c1688e9527b20b040588a090a5209140fe94170bba0f342c78506848b0c2c74a82d10a52163c1c384ae81634f64110858f016208040fe941705d216742ee8245079b290c9788c951ef62cda174d4170b1e0ba42ee83cc871703c417682150b1e09ac185838b00b20b2c2368117091e505c2ee84fb0799123e185804903ea49cc3cb848f02b111b62c780b103fa505c2ee8245079902c61c880b08717163c185821b149d0bb6185815b01e20854024838b0a320bb402c82cb03f207f472e844885db012418582cf024a0bb41dc8e9510850bb6024830b042a191c1c582cf0c46490c28c8575059e188c176438b84d608542c884af07221c0a10dc2cf2ab20afc10d40f1842a0c2c23682d701e2163c98384c6848b163c15340f1861611b416886170c46490c024830b08da0b4431082d7042a09ac26c820103fa3a5442183b9048a0e2c99293af1bc6107c1a480f1143a054226cc591072f0e441cb446d842a09ac236830b024a13642c79307297613ec52144d98b1e0c2c16786230c2e5334263d4bb149d11b613582150616012408b8125098e0b2c74a88a9114211243b481dd0b2252ec27d846c898f049416782bf098e3a5442a44c7859e188431180490c8e0ee41a493fb05db191c26c8490848b0ee4169421580924994185804929da1a4c185834d26da)) (q (ReplayFast.packedGroup 6 0x4bb443bc1ef2b2121b614d87cf8b7e1f3ca1948658c4649ba428caf7052629c2424c9e1140d20a606f807a900316142da88010a7e34cc2fd480187f217ea3f5c08b050e3b3a3f4c0fd06ce237a272c4970932111c920444587620b4a111d3110fcd06762728dc32902088c222819c8fcf165400b47cd9dd212c475847c189061e122ccc5af0b3112ce21b84b28f6307c451447a7866202823d2d2170f4d11f6203876c882b4bec96e847d082a556c4864795807e01dca5180df20dd1e4e31f81e280df3f5c0374791818a0ad2137c26f05611e2e77783cf1de1096e149825a8f0f18a43158a5c8ed303146ac475d9b7607f431094a48ea7435420a90dc8c5b04a4aa3433b97b2024c43688cd110e18b419d89448e63024c97889448c9749fc32582bd087e483c097928509991c8693f805903f2133442246618af2198238dca5f1502289c5f58a848e0f07f45c642c5858a20c20ecc1d9050a4e12381c5b9250d133630f86190a36192c16184cd00690b1610e82c48df316e428e81f70a7d0b1632582c48dd34b443e885008dcf158c10c857b076e51d49be87d3106106662da95d5262a066410e42638e46098a369c5b10b821b4a370c5b10da7396ca2146cf8bae355489f426d80161dec13687068d7f0fbc90246bb913a07d448a451f8c8a1a2c33142c5858a500a200d2350801110e2d78442896718a44c5417182e232fa136c1430d4e238410c87cc834719a4374419f89c6147c6c784b3034635c4136929f033d1ace06885de8d5b386c66646858c46241a337c693069916562ca8693069a0b022cac2c10b2a195e34a834c8967138c34a8669096609cc13795132525165601181ef0b2a1a12122c5b30489152669a8c6f1b6d0d163a18d508583005c32b86ad058214942d58a5325c218bc5a3866f0ca625843f4820d0a221c84a6f85488583195c52782c1180e4eb43f6834515a51ab62cd81ef0d0b4c3c66742c184d6166c32b81ef0a124e5c2a582c106460c944b3466f801615fcacd45d58baa0ed49c34657897a005a326c9851c421ea228bc5a70cde1f843f691f70e761a1428b833c8c6b579432b46318c4e1e922cdd5910046005a2cac5af19a115ae56684d712cd140e3488502847707f473a41e783ce08ea2b0c623109112060d7946a869f039c9f042a387c62baa138c1ad0ad5068e33f8271033e068c07f834e80470a840f682a325c24eb43f1802304d60c2c6db8d35057e1204197942d05161584a1f8cce8ac34e5c3138560865f0cbc943456193b6535c5d944818ac2266424045758616147a151c02305463b6a2b8c2a91e45152e2b88e5e8047535401145478506525211cc23914a1008e74a864f1b6e0484011450389b654aa279c66910761104440434386862e52266c1451d65116622c849f2bc112b606e8f66865f014c19744aba6ba321a249cde5156111b621f88f488b311642d48cb888b3578424f8cba85671d4c15944178b5250fa1fdc3050a3d0e562bd9426872342dc868822522390e3e0058016865f092413b41ed83da0cbc005830b13550cbeac8801683db07b498894b50616005a0f6d59103d90c66348954285c70c04a7641ed8172193c01140b99d2a005a011c023017207b211cc5b3143507b600b862f0472002c9d687e10e6207b417182c1072228f415c8647076e289449a82dd0b7613a409882050936187c2ba42c1953a0cac4c841ed85824eb43f187ab0c5e4e6c72f8319065e2aa46308b430d2a07b2197c62f1cbe13449d687e327861eac5818a2502ba12ac2748df3259e0e549e88ea306ea545467b4319865e2eac54e844709e61a540f69309276e275a160d3ad0fc218bc4cd82c12736397a11cca17047209ac62e42c19b0e2eb463b8493168908e69d687e314a24f9450d40b98046005c05c838f063208e416083912616318473689d687230b8c73689728583002c1609404847318bc32987e90e421f8c011801701720e3c18c8627069608e437282e312ea3a4c4b9438f801617c469a4239a72e08e45db434b9c1a2a7218ccc5d142e002c985848f05832a9c69a40b98252223caeb402381720b0418c80230696085472395f5257e2ed433986b30016522415f86210c2e0adc6db84bd0b3e295c5038b4b249a515c16e8d450b760814afe434ba57e0854afa8e4729124d6c274850b08d90c6616080b900460adc311831906de17da18cd5f52912085409492b3063218a469f43198ce64d6c5ef873909d234b422c83188583522405c821500460b0495f838f001612f42f88aa7161235546a5834b1b7e35221c7c0b90582504c95f8daf042a19cc39c84168583008c3108623071e493c29f40b98172005c1c882c10c5e13321c8c4d11b024e5a160c02305820afc310801700160c2c4188aa70a7e0d7633d83fa85db4d4c85b40b984d6005a011cd1b01720b546ad854b1a6a12b4afa92bf042a0d74a4495f51c8e0cc495f82150ce60bb49ad87390b7613a423680230afe140a011c39104a245040a595f52912391c9ad8391095e09447ea9185004611dc2a385950f2a348a256c331257e0854a1282b10b862c2472786730e724824256454b9a6a005a266d39b1cbe152c50b446d8b3630421aece4706620ac423686310b8642cc90481f1158102e62668d3506ba005c05c459ba57e57d44448634899b34d4326859b05aa) (q (ReplayFast.packedGroup 6 0x19620b0c0ed218e03ac76190d921aa102420b80d5007e245c03b85430d821c240b085e10bc61fc48704161a1b2102420b80d50865036e86e81a321aa058479f9069010e01a486c840b082e035406d82271aa1036e86c840b03be3b0c07790c704fe4314341877326c2036c96f90a883ff1adca4c41618346435403490dd082e436407690c720d207fc86b808d02c2438414185e3069d058686b835b20d203b486380eb1d8601a486c90dd082e16ec1c0816121a50e06205803f08fa1ebc3ba87731c5608ac3aa8e3d04fe0e041a8956682c3435c0469069035603b486380eb1d8601a486c8417089a431413f816107d20d3a226c05721ae03b40758ec321b211342a98269218214d486f45539d862c9c2b990a8889b4364205841701aa1adc36092dd0e121ca421983e98a86178492841ff81da431c86c840b082e035406381ff0866533c2f090df21c2485476c85d90aa60fa20ffd06901d63b0c86c841701aa19c407690c7018e09fc8628bdb07f9068e86e844d0346435c1b486ad1e7e03b40ff46ada1ba11340d190d706d2077c76180ef03ff431c1418ed921c1077e86c840b082e03543ef84172931068e86c840b082e1a0c3ba8773264e1d5471e93610346431c07680ef03fe3cfa0d1c41721b2389c141827f21a2438486286ad1e7e036c85481df0eae434c408805d0d5e3b0c35d81a320d11d5e6eb872f095212c40bf8e5720311aee06380c106c20f7c01a83bf247a157ca5446afa97243b2356c0eb1d86437c870841721b22044869803f1e0e0d5cab3838104560d42341c41721b20354216444da1b24374205844d1e7e03ac07690c70cba3b0c83490d9082e0354338c0630eea1dc49938227000601da32ec41721b2035421994cf0bc2438486f855524a1113622690688cb7438440890de889b43740d5808721b2102c20b80d52426105c0318ec30102142c4684417a1b2031c71383c721b60f6c1ea83cf1d86434c86a90df01de03ac1b08811218e3cfc83483bd21c2178c141865b21ba105c0d58785089a121c0328fb88cb7436486d83db1d8603bc86383cf21aa437c1ea90d310224384141840d078e41a40758f3f010e178c06a87d91f7201940d486aa8cb33e0c227c34321ad105e86c90db07aa434c1ed8ec300a20f3c86a8361082e4342226d0d90816021c06a86aa885f062c49094ae882f031406082c3066d0d0e0bf8183203203fc75641ffa9323b0a0fbc4c52555068e4098f82834318a42d786e282e70c3c88e40a58d163a82036c73b16cd017e0528c07149e017c669806d02370a4c9d687ed0e764f2c5d5405f80da02946038a4f052619c408d81ef2b722d0c19e87492786017a08dc06d014a301c5278293199e2eac8f8817d0e9a4f2a02fc0a5180e01b402f8cce814b046c66880a500da293c14a8417199d046e052864f279e19a403684d1085e332c0d087e30f56293ca8f8cce814b334c9cb868f069901b60528ad302e62d0c26893cf0cd24e5c08d868f255e332ca9b8cd1199e399431d85bf149e0c34005812b1b7e3de422687bd199a1d5c036417389a24f3c334811b0d1e4abc66595370d5a334208dccd302e64f3c9cb84d10cda39942d594d50ef6536c66581ef03ea046c9e381a3199905ce2ca85ab199502960b980a483434eb466940a5814a005c66940a5814a2b4a0b9d311272d02969e788dd014904e632294a0814b293c66886af199616e40b98b43014a20343058ccc814b05cc5a186af19960dc433484d1272e4abc7328a4f19a204e40d08831014a00841b383430cb2196c718914c83434e5c33881a0827305cc5a18a4f19a24e5c33881390343202440a41398d5e332c1b8866909a24e5c9578e651062314409c80a5814a0e4a09cc62106c207f409c41738d5e332c26893971cca0af40b941398b7214ec32e83a70271029605281ff0e0505ce3228371034205cc0fb86bb0d050dc637c93a50b0e507a0fbc1f703fe1a0a0d0c645089e07dc0d083711229113e32285b90cd2237caee87590b0e4e9422794ee91bf007c35dc0a50e051abe66886af0d5b134473293972b721aec0f786ac8d771914adc943d057a016435d480989d2527c60346af96863344527863b0cda237c40486af199e16fc2f3829b180d237e6688ded199d2376569939709a254dc46ac61d1bfd233e3b781ec8cbf190432f447f893a11fa466c3db0f5d05a64138168919307f47d848bd8142251c9ea86cc9163161c00545418016305c2a048a1a5be53523c5d14b228611d48a44557878e002c15e8331053b0a74450878a874b155c948406f80de0e92377c4750ddd12b68ba8e1d22e212b47ac46ef87964a3c3af86ef094d22b68ff809a9147187c310810e91430f6c1e99188913b203c6d9416f8dfa4b9c37f931f01f23bdc0b78471095213e2441c1831eb121de0058330862b04a443283148d3f1a34331466189d63132329c6410b15193632086608b5707f40f6439f873e16ec2d58a3d193116ae1cf85bb0b5628f464945ab873e175c2dd8c4d0c72144443b864d25a64804275869f0b5631f474d8c868c9b193464e439f8b1a0e7c1809182873f313431c84d90ca61f8c3d5839f191a220c64a439f989a18e426c86530fc61eac1cf85c9148a323c9848ac9144a321c2758e9b18f919362e485ab0c9922460f78022911f18ec55282dc9107) (ReplayFast.packedGroup 6 0x437a085c1a921b205fc50186fd26c21cbc79f819502de4062083c13100e60562080c0e7082a1bec70840eb90063cfa057c291056a431a028d0db01d6014486980af1d860f6408084af025203ac86d958d19cd0406080812900a203ac05790d321b63b0c1ec8ce700be000c712812100164a74ac6940117ee267c79f8e0b055e316486393f50526095c2b78a468203014486990db015e3b0c1ec812100164a743a240eb80a2434c00180eb020243640e284f909523b0ca5186b70e86375c86b841d208213fa080c64f21b60144869847121b20f540578ec30e1a528a075c64f000643740758101038a3b0a080d0db08e20144869803f07b241a4386957c81d7436c02890d301d63b0c1ec8c5081d7014486981491f72436423b83d518990146001805b01d6435408090db020e437423a8050820f04a408090db01d643541ba805f022213a486c83cf189a11e42398c5f08c236143be410188e2436c0808ec301d643541e981290006512c1b190d70086532479f875f1ada0654376906902fe40640d38a0321b1040602d80030105014662683d300a103ae02d81290f8d0386aa7815881b711c423b83bd08424372057c0030389014e0a48ec280a3020c761404387a607cca4c4003815e3cfc0758ec300c603b4863804321ba41a40d590d900a2102c001841701aa031406d90c500a609a459388290d6e1af436086ed0e122c640e6876720320a443cc40db80c606ac205808b04fe03849a0834f0dda4c9c0e6829b1051014e0298002815f010c86e906903564364205841701aa10b43bb86ed038e02bc7c1906900a203140bf8183070102be86c804321ba41a4205841701aa01040c5946f0135014e0f5824680a312a40288053203202bc79f818320d102be02180030c4612a402984c90cfe4064028817f20d206047c180af05960afc1974053800601440bf876880a341a486c804321ba102c00180d5035643440298fb900a2010c86e847721b501c6a37872e80a706ac721847100a313c43878705038d010e001841701aa014483481010086434c0388ec30f2a1af437681c700a2340c0b68f3f20d2036c80c81811f06014c001804321a601c40b084171d861e5435b874321b203042548dd721ae0da442140db8086434c20b80711d861e5435b8743020e000c86c80c5021605dc42e80da82db010c869841700e23b0c3ca86b70e86041c834800321b203140c181e12032435c08581770952375a038c10720d2000c06280eb1e7e068c02190d321b203ac79f81070006014483481010e5e1b0c0b690d11c8657ac6818fb900e24062083c04321a6105c86c817f020e05fc02190d3000601448348101082e035476187db0f29041e07780eb218e3cfc39786cb0e12533c870889d21a1010e86d81071d8603ac79f800320d20314021817f0347060c6ac90188087041c761800300a241a408090d914061c1438481a300860d845c490d4834741a400180510202041c76180eb1e7e03bc86381a30fe904060d490d11c863ee2021c0eb1e7e000c30b86230182389c021804121523e0c0809486820f01cc083815883c3062c2b94107800601440628107057a051a0d1c0030496095412790a9218a078412340db89520b0a028d0d908e2014486981a31d86528c35b92dd25f6543486a848b1f72036c86842c39bae435a0d1c05121a611c400180d5018a03ac0d18f3f20d243542458fb9035210bc7c182c30d8e1b2498f86ed1dee384480c817f1ab10b0e86c872f02fe060c84d90188347014486980eb1e7e011486c84712a1a1d6c71e93610345014686c805108124354206865a80a3434422780030c2e188c060805105de125c1b082c3252d0bbe1778002889f43440018ec3089e3ee4177c2ef252d113e86c841701aa55dc06dd069035211c420b80d52ac21d9416c800506620ce401ec71f2af9000e86c80db0cb2000c713840d0812101c87090d521ae120c2449218800719642278f3f0aaa434c02b90db0aa63b0c86c80ed218e036c71380032abe17842f190e121be1fc4717854c80071964238855521a641a42a98ec301b643640608e27000a00ec01e8f832152000c870865d21aa357c7dc848d090a1fa232ec65908e21554869844f1e7e41a407685531d86036c20b80d5091620447dc94bb03523ed2001c0050012000c32c8471089e3cfc83490d901da431c06d84170506533c75587751f724cec24583a321a9196606d90d1018e03146818be909b6143434a83328bb30f7486f45558aa63b0c2278f3f20d2436407690c701b6105c1ba81610f2a1af436086ed0e12533c23e90e121ae0da432e80bb0a5a0ce48688bc123f610a451f855507d9113e83485531d8600e406d84172afa1ae436093610e12105c86c80d5018a204c04d842d1f06101c227457386863e0a2a9c0db082e436406a80c501d63cfc834855321a615cc0bf818b03063e0c80c83432b460d1686b84a9080e0d146eb457381d63cfc86c855321a641a420b80d50e5e1b2436586ed0e1210b405d8a028aa7154c86a80db018e389c1b083df077a1f0486f4553a1b2102483480eb1e7e436c06d841717121dd43b9933b1c7a4d844098f83034600241d1847b089b05247dc41a381d63cfc83488131f060354062809b034605fc1f4c18309520e06ad1901883bf12a42f241a381aa0314409809b2596))))) (q (q (q (ReplayFast.packedGroup 6 0x2d603b90d301c23cfc00180a9012f05fc83480011f06436c021901901ee069c95d90d880ef038405d8f3e8087010c86e84c5036e01dc0bf92d480ef436486d804321ba1074262925721a600047c180971f7203d43dc86d925ba532c03b40af8eaa1dd45c44097808607dc86e4043a1b2436c1f780011f06010c83481ab016a039c0e386ff0df61c1498f8709004e3ee40d980f321a602bc3b3809707f903ce07381ab038e1c1438486fb012a0fbc00183d50ece025c069404381c23cfc86c95fb1d86038c02140eb9d86010c06f9068816b00047c1835306c60da486990d508b60f2c23a80b481c3010483440db86d2106c214923d01b62174b01817681b70da420d923d085204342fe8494808300047c1818b0081025e96e90d70836107c86a90e108ea17047e14043a1b6436476183db081600047c1803b008501060008f83008203d47dc80f72032025cafc8d5c819f0d8c47e9246815f0f3c05790d4808343640008f8301ba010408940138e5e1b1c36e80dd08b61ee4009837e8177000c6b6809506c604ac71c40af86c64dfa04dc48b085101de92390d480e74a3c36d87b880d311d486d405187360fe4adf40438fbe01da01cd4a31baa11f2000c03900023ee402890d321b6052476183d9008500e6001803910063cfc35e86ed00023ee48348efd1aba4062000c001203206b4834805121a600e400190d901ce200c79f804503061fda021c03900d10006021850b0001010e048804321aa000c21081b701a5014e01f957c8087436c02890d3079600e400188031e7e01cc86b80531f720524761887d2932010c35b84750e864374965906903760fa2029c07321ae103c01c805121a6436c1e5847b0ff617943af84a924723bdc0294073800600e44018f3f073a436c04d8fb908f601cc3a99069015e4e4c80c40afabce3bf204dd0db00a2434c1e5803902923b0ca4c86b725ba4a3c86e8105017501ce01c90db00a2434c1e5847b0ff61d7c91c87011dee406407f885d21ba06c427884a902f50146000809b00a24354057807321ae542c28540af80a2435486d83cf21b101ce01c8003013635b479f800109b6436c20780731d8605247dc906901b204040c1805380a64062039c40f0072000c6b68f3f29321b04384807321b1026e86c805121aa436c01c800308120f3c04d87750ee24c9c4018f3f29323b0c0a48fb920d211ec0d4807a8137014486a90db079e102404d80731d85026e02890d521b60f3c204800102923ee46c090690a1a11ec00781a901ce54fc348807b0df64bcc14880ae80e7038c2164069a93205b2028c05100e63b0a028d0d900a23cfc03490db07b6526436087090d7a1bb406b8039085a102c20390dd21ae217404d901880e7016c00183df010501a601c800301d60d842ec80fd1f7203fc80c81ad01e6436c06d8135263e1bfc04d40538302568a028c003100600e686d800100723cfc02890d321b241a40ca9019034e05fc07381c70dfe4c9ca518ec30e0a1c241ea850b085a1034870880f21a1014601c8f3f20d2065480c81a7011205fc86c80e7038e1bfc38293270e12014486a806908124b340298ec3019e20a4a888433051e42a43ff90c680a7436402890d5081241a40bf80e721b60f3c08340518006014476b8ec280a300e479f9069032a40640d3800102fe436407381c70dfe4c9c27180031c4e01cc02888292a2242a43ce8d951b8a1ffca5d83dd05e5014602990d8807305fc0288ec320d2436401c805387b6436a028d06921b2000402890d300a6000c86d817f0a16038486a83cf0812041e22681018352384423d807b0df503861ef87d901c10146028805381b241a2028d0db02023ee40288053017740641ec94990d7a1bb404dcefd20d101460808fb902fe026c86a83cb008a0144029409ba0d20244022817f0006026c36186c90e861bb40e380bb0356437486884210bfa23643fe90d71efa0fd2080c04502fe2e1c0bf86ed1c2241a2028d49901ae1f5a01ec6fb051a0732000c10721a6014401e8000815f1d84863407ba5ba4bec1d180130269000686c906901ce000486e8051078e3b0c09081611e7e526401c81590d8206ec38483430daa435a01cc0e729321ae49b08dd28003041c86990db21b201441e3803902fe00047dc81491d86038c83481ab298e1f7403d86ff08ea4c9c86a94992a220f7479f90a90ffe52ea03dd4c70dda363403d4001a1b2436c08390d300a202bc0008ec2815f00e40bf90d9020e434c02883c707be43540809068807300e48344001878e000403dc5d921a9000607181b1000210549804039820e434c028803902b200f61f190de807306ac86c80e7020e434c02883c700060524761806300f61d9c2f08d6d1e7e021c01c9499007a1adc19c80af044d01ee0d580e70eea1ddc33893270dda526403d95110a5a3cfc14690a926a2431a083d0db21b201441e3810721ba102c834810b1f72052476194a30d821c243b6410b8356039c2058477021613c4254816f203255dcb05416f81fe05bc0bb8181836a43420b7c17f032a01c479f410b81ce1c043bb842c820f41a41ba8051020e3ee40dd814907ce108424584fe820f43640738051078e042c083901901fe06dc42e834502ed041e08581071dfa05b679f81618006200a083d0d900a2041c76190db0dfe4ceca6590d507c2) (ReplayFast.packedGroup 6 0x18a491886eb16a207bc3958e8e8123083400040518aee4fd4a1285190c2222f415180508103550419d403b807605aa03fc5af291601ce3a48b6680d317b400040639162029a02bc05f2411013e2888244808f10243d240438086158c00180270d9a1c84021800105b2009c23880910126021404780951eb23bac8839171207a035c1428143008e3f448c181ad01f24dd2023c0cb0086158c2ef4043800611c41e381dd0086150c1db825305b2011c048809522e2459c81e95050ebe48e491f8fd105e24532023c0430a32000c0ee8253004e1b344224043a522000e0138003094a509402380431d6e5562021c0472a8a07b4001942519ba129430c861f004e0bac02180cb128a177c2e490f28087000ca1284a50c3e1864175954503da337401386a30b6a0e34021804710e2013c2ef90f30b923522027c003094a187c0278613028a385a027c003094a184c310861f0d460e342da804f2ba61a4c74a805710e203441d987b3158a126a02bc04f0006509434985b52881013e01380470006129428e9425043e3af4351838d070a34a45ec88710b3e1b42021c6910085011e0f6954514ad010e2b495272881000e0f6954514ae000c0139428808322049214003808255140014041804e01042eb80428083010401382b1282e177410990f2808744fc788822b21850106aa281ed004e4e9494d8fb10b720e3428c821d0082010c11d82768087099c75e8a56808316e49d29286804f551401381ed0082010c049808f008e16e413d4047811e024c72e824d110d010e0138043008e0e341c2814f1169011e0138043029e565a021c02700863a9429e4043aa8a009c0f680470ac63374000804107be175c0214047804e01fc02383df009e1b9c16982ce809f009c03f80472a420b1410f40478a7a0e5428e84cd043d010601386a3094a0f7c1c686211dba010456288708083009c35184a507be3b742da81ed2a8a024c047827b110e053488440298196177a013c0072a8a01040148385004e1dba014d5450052001c020c1fd2b1a3a5419880b9067500a601383e5075e1dba013d545000e158c013804100ae01cc1ef804f00c611c41e3813d01021264a6e86170052175c8048069008d01de0fe82b0808f175c00b800703fa38e40234069829e5802014c13d006200a4017841d24ae55fc0344073809e0f7c031801719b901a62cf960e80c700a401787d2808f35548388047238e3e7c8088f7280af013c01cc30b0071011e87891df0a8a46fa021d4d1230501060188029005e013c5fa802707be0e2422580070ac655141e3813d010249ec24c94dd0c2e04f429b844b0052001c238941b00820b3408781fd036e38e43d99585066257cc02190e503be438a021c01705d24afc66e871b041a2d2a013c0270083013c01c403b8b8216fc53e4039806200a40178854804f0c0409e844b007212542748041076600c401780070ac6013caa2803b0b6a36e4a2086210cfa1a4c3489549059a005c02f8dbb004e3374a298637023a504c1748caf0c564d6a01dc1fd000e158caa2803a8073001c2b195450c264b1c29c85b90616005c13780388083112c00385632a8a053c09e927b29ba3b7430b92c71b7600ee18582b1002e00e62e186ce804f03240db88a30069000e0f68d54800341a40208f3f0076000403181e4800301dc86c80e70086435c20881ab011a0004966817f00823cfc01c90d3000635b2000c0411e7e00e486980570076023c00180011f72009c034804721c20a0c03990c680d3436486a8069079e436a034c04321ae0d6c99d90d900d2030a023c3610f5a108ca0486470abe2874243888a804f010479f803921a601dc86c80e70356000c052400180ee436407381ab0006011c86380270bc201cc8708001263e1bfc99a81cc800300047c180f50072434c01d809700ed01ce0208f3f0072434c02b828700e5009e0008f8300ee4364073804321ae10442188775263e009c86d404780023e0c07a803921a600ec03b90d901ce010c86b8411035602342a390e1008e10c43ba931f012f52bc486847112864352023c0011f0603d401c90d300ee436407381ab0522437c0e688110dfe435498f890c807300ec0208f3f21b2010c86b803903c900ee03b90d901ce010c86b841100023e0c1e3803b21a6011c1ab842d0eea1d546b390da807702bc86a83c700823cfc03b81ab00023e0c00183df1d86025c01d40af878e010c86b835b00ee43640738411085a1dd4034933b0185029637f8097038d01a60348076807700ecabe93651bdd01de02190d700ee101c86c407780ee434204bc17f1ad9014e03183d901be4c140294077a1b6437402190d700023e0c00190d900823cfc04787fd21c201dc761803b00720f6cabe955f21a61adc2f180570e32431c0558e230ffe092c86290a903aa42c203bc0411e7e436c86c90dd00023e0c04b90d500ee434c05794c480ef437c1f1804100ed025e001808f037a10840694077a4363cfa039ce232189012e2be80a4808700040708f3f016a012c021807321a60f7c0674073812e038479f80b50096000c054404381c23cfc05a804b000602a403b90dd21b643540008f830086406407b80e11e7e05fc03980bb21a502d603b80eb21b901de0008f8300ee434c20e80432032038479f90db016a0084025869b1d8612a41ec931920d1)) (q (ReplayFast.packedGroup 6 0x4be549805e82330cac2d982c10a964f1c4de93ad00be16cc3f187ed0f561cec295850f025e04f46168119187104f60b78340825f017c0a08a7702334fc427940c9a2823b7c1eb9146804b00949578a22804b10fca7295d7004a0e0c21f95cf0cfe119413a883e804b2a24012812f01920e0c1c4843f2b9e04640f18035027a1a9c70b85231115046693581b3027a04649ee84bf09320f7c0a941b3951203241c1843f2b9e28aa064c0c9107620740de80b9036506f621f8c3328a506ce32188fa825f2a241358330804b2a2421f86770c22186430e86690cf239244c7951510160e0ca0380a126da4a5c9358c1f025e200c13b827d004a53e40d9412f8cd2501c050812f03ba0cdc0d9c8ff07be31fa0d8c6cd251a020a048c30d012106b62258d8a833314d470740918d1e199c04885890015024626181b12b6e07bc0cc868f035a386c333800b0b0e083c93e85ed012229d20d8d5b703de066434781ad1c36199c005858724fa2d120d6c4c319a1066610784c3199905360cc81238246127c655814d0b3607bc091863324510536091849f017a329a091c0bd196a166c0f780bd1972253c98740bd829a02f400c8459024616ac0d182f52615068e34a82b30ae905360a680bd8332068c32785d31202339c2de81ad002e1f9c5ae85ab03da080405e80391c12047c96041ada62256449d689e103de1f8c19587ab017a4bb42d58b5c8347048c0d185ab0332174caf68b5c8347066409185d301ae02f20ccc12904d6472c00b418fa622005a091c123031e4c4432b8016831f063c0cc864f12b906660d1818f0246066431984671c2a0dd40948f208333063c0cc81a30a260b043368a9303de4bd20d1c18f08d6063c091849f0942068c26a8ca3153618b45fe41a3939a12d43168d86833327c426a8d16831f0dbc091818f18ee00645f9418f8cda166c6bf81ef261d048e091817106de017a091c05f1ca6048c02f8b2d2822333c31783751c2a332a091c17100be1344255812308de18bc1ba8e1500be1144665418d8cc232020c5ce4b2411061e5218c59052a51220c1c1fd059d060619087a082f70c3ca33414b9ffe45ec0a58f9c82e74914329869e82df0c9c2d98723031a522a0b6c6290f4505ae0fa827c81c316b4070416180a208ea0acc2cf029f1c8428c8844829b4c446014125864e04920a2c4d3166504fe0da8b18826b0da420d8a7f0ef104be334840482570f8c1d341258b6235ea08fc2010b9d0476187813e82270c3cada410f8606147a086c33102e5042ea4d8b70820f059425c8dda820b552c65240fd870a3c4a079c35f064e097c3a440ed8bda0242075d3a501cf0cbc2b240d38c56482205fc579215902ee18794b4816b0c3c18a407181ba01c2056c11f025e173c62740a58536548a047c5872a8901d62bc865e803316d418c801880a3160c54f40298c5620ba013d03d1106420200cc50b005201442bb86b30b6a1a442fd8029011e01442bb86b3037606dc00c8585141e009c03a83ff0d2203cc66e850d14ae32f4270819918b60e8484b91c121d6415c7f8905501ce082c106827080a3006401485770b0a283c047802700ea16d43488d03047e02940798cdd197a316c1d091c1238a02ec1ea954f234100a600c80270b6a1a4401480510b6a1a4406890ad2881023e2c18019004e16d434880290b2e1acc9d3405180a200642da86910dd2023c2bb80a50d6617ea052c23f0bf5023e00c80510dd216d46ec4051820e00640138d030ffa1a449cf40299a061eca00cc0270032156405a401980a2009c0148691014a13d42da83ff0032510454f88d301e63374174828b017d014634885b50bf60ffc013801909ea177a00cc64727ea1464a12857709ee16d434887b30bfe03b407780512852023c73d93c50031023e02e8364805313d427b85b50d22205c0148d930a0900a627a84f701a5009e41083ff015a0294013800b0b6a1a445ec808f005217ea047c08f005a006c9fa805111f60e4c5928016804f16d42c28569004e50a401440ad81960324280407580ea16ec2da86910bf616ec07e800b1da101d62dd85b50d2204142fa8075021a02b42bb82210c960662056c0eb021a13d427b88170b7603cc082810b274e03f400a80ad00ea1a442da85f50aee33741ff85e1021e122c3a38a3313ea00c4709853f02ee0b2c0c389dc821f16ec000854522c241f48af9055182202340738ce111ee27742e681c10d5504362dd86910b6a17d42bb80fd141e01d407580f3020a4e9c66e84d9197a0e8474584e1080612748b140758b7603ac079810502164e9c34885b50bea15dc07e84e909b204345078cbd19ba1364286807509c2100c23f849d0f1233243bf818e821b1a44a7f86910b6a17d407e810d01de057c0a78c271001043627b8301066a15dc08687ef029601d42ab82d4821b27d40a9812505920b349cc8e130539042e2dd810781fa002a03ac3f900e904162dd80fd07fe02840de810180160cca079c0fd07fe07b407987ff07f222f207ec5b50b0a15a2079c1ed03fa07b400587d1002e4b440798533108a1402079c6910b6a17d2075c6910b7616d42fd40e1846a096a06bc5ad2615033e18792448187184c76340bf99c230442e48637254502ee1e691c4816b195400540af84523b7a052c583017d000e00181f9004e20c410d876e812f) (q (ReplayFast.packedGroup 6 0x57c90d8013296a0042009c1371f1500460128083009a3e2caa7915b02be42e401b80210036007c009808922ce0ef4245874708da3f448bd94270022019407a845b0f72278c00089bb0db2074c1bb86988113020caa7915b006e007490d8f5906aa420406c8089207a06dc0bb885d095245c420788ad07e5022690d8f590106553c8ad804d1f16420407b917b08b60452009c42122ce45d4aa7915b010601347c5921b1eb20f24009917a810f536c94b40859a7229d41068b6a80c323ec094838916720182039c32b009d00d60af8174804b00d43f18024806b02249e181df006a00969d68024806b22dc01287e3006a01cc47980850b2a0bfc3da8106810b002c3de93c3011a022c4528087112e0bfc49988a10b4a441c2bf88ea80e700943f1807300161dec2d594d529b607e447980850b3a161407f8243205501ce01285ab2786227c039808710dd01ce044808b06460c7415c888c806b22dc01a87e3004a16549e18073112e2294043c08901160c7a039c0250b5621d43f187230b6201cc0f780f310ad01ce0118024806b22dc3f187ab00e616bc08381c1010a022404680870ef60bfc15e94d529b607d40f789850a5623ac28786490c4a00d481d8f53032a158201ac64929523dd401a41078a4a0224043808b0ef60bfca6a94db21823d0c810922d032a3692039c7e30e46009403985ab29aa07bc43a8087011616c407982610646214a039c073126503ce043808b04b901ce012808d01161efc9d64025832e00940798073061e022443f93131d5221e426884db16be21ea079c0f30652009403980870116041c097885f02361bd40be812514aa006411c818504c1046e03980f30652009409f811b0112021c0b3885909ae064c088830f02b6055419893491aba3caa0b3c07309c23aa2097c12f03de0a4c08380730116059c0d986b5175506ce039812f030b07bc08941679126044e3468112825f03cc1498329010e022c3008258820f03cc1948087011604bc14b8107024904be09781ef2b7201ca097c073025e47d4495412f80e603cc1948087011637d49dc88eb025e16cc28894590a5504be043808b10c20a4c12c810782fa1d3419e40f380e604fc07988470d16046c4128819004a206c14983270b2e47cc475881f1426208a079c13f0236209440c802510360a4c043808b0b6203ca012c025025e06f40b38ca51232135408d88c300e60224046808b1756376c0838b5f0e7a10d4303860d12221cd43438643151213a424a891b1125059e08d845303a90096039868d037a04bc044808d0116071c3e1872d030a059c0e684d51ade12ec01283290b46239a012c0730d1a04fc0d9811b1176009446041cd825e238a0b3c019025e06f4039868d038e1f0c39681850f8a1ce408d816703c5071e039868d025e023404581c7030a16940e6807511d50616044808d123e13546b784b7030a240a0e6c08d0116365c2d28da711d619042be9252838f01cc046808b038e23b46cb85a51b4e165c47541c78f361ce408d808901160734039808d011616940e341bd827e20e40de80730d1a04bc09f8835036602240468d6f097620b4419802589c200920dec79b0e7206f20e3c0bf11d507163468740825f071409789411d36249a097c1c5038e046c044808b03c20794097889a83cb02240ef41e38112022c4558ddb118d07860e2808d01161cfc3928d730b4a23ac03980bf126e3a6c49241c780e604fc046808b1082211c0de873f0e4a35cc2d2883d11d6160c85641c582ce23b20dec13f0236022404588231bb620920b3c167032f046c45b4167811a022c6cb87c50e7202240e24073832e252408d88cb027e213c19488af02ce4f0c039886a832f24bc08d88cb032e248c00c893d01163a6c435888503e216cc12d41978d22065c3cd873902ce22ba0cbc13f109e1354044808d1ade12dc0c2890882cf046c46580890116376a09fc8f9023606f40b38197032a04fca1e830f0662022c87e4197827e021c0458f4503c60cc209fc13f256d059e09f92b702ce022c044902d124e16fc2e49023125623ac9dc833082cf04fc2dd8089011a022c4618bab10fe249c6ed85ad1ca2168209fc197027e021c046882b0e2a3d6a09fc167032e3c9c043808b1b22071c0f08331027e191420041e1832e07820b3c1c703ca0ccc0b381970112021c79541e5838e4d120f1c08701160c247a141e1810e022c7a241c78cd2137ca9b81c6832f071c2db94e3032e0f143458bcb03a9077e04581c483ab0224046808b118624645d58ca5268e376a0cbc1970d16071a0e6c8a71bb623120e3c089011a022c45b88f311da365c3e28739038b376c44f4197832a065c0e082731a01059e9a2816683830f1474c8249078a2c1c046808b1b7a3904119928b1c8906f62718ea883670a941e2412f864a0c6a08dc09111f1046608c826b025d046608c812f049604b40ce41198232269c08c811b12b1054e3c78baa825f04bc2ca94d529b607bc088815300be04642d9862f275a4c2c90087e3064618243bf83a908be4c444c94153849614940a9812f02df0af4a6a82ff29ea4a02097c12f064e36b20a9c12f064e0c8c2ca8b7c828316cc985412f8c5e017c2d98e5e823305fc16085b302320cac0f7812f261504660bf832b0b66092c292854b0282017c135811882830b0419585b30a96) (ReplayFast.packedGroup 6 0xcd4187914c80f3160c345839a80931a2c01e80c3119200f60fe8585000a160c2c2801506b24cfc024803d055635b4381403d8b7201242a08583025615dc0f68585002a00641108b3b1ada2f0453c810b215600f486440498092146c37c88210b3e1d7200fc2790492007c054816a80eb0c0c002858122490176346807480b70aa41fd40538faa0a62020c30504d900f61158ec4804b00940294037804a1daa01ac025053d00ce01286a0805b338456e82351769001e5c685190af600b4298800707d500b62bd8021005a39c432485190ace17bc910803311f62cd2019c0330af6150c1ef8eeb078e00b42b3800105b245d4071807921720e248bd9221076e0ed42ed80190b7a090ca5d91070ffe085c7ac92e903fd00ce2bd802d076a146496385da805b00842bd86491f3614842bd83b10a3215b49c0803307be00b2019c57b0a3253ec29c8ecb0cf64bc43268ce0805b14642bd856d1ce248841f6838d0e620104418810902ad00862bd80430af600360a6917a800b0c0415e82cf000a016493f4005805a077410e800d000a00b40ee8037000e1b3401a82bd0c92154431289150ec6040c005803d005a180c32482bd000e1b3491a800d000a0e940ee80370aa218943b1891503de00d4010824900660b44383811118a6016c0c6890f1939016e626863302463954632863518f900ce0f7820514861b140198577030e08b201ec649057a00b400386cd001a00140ee80370aa218943b189150c920af417c8005005a001c36681990aba150c1d28035001a1b34955803d1dbe41ec87e9037229e450c8a081a701be1faa01bc00b01260254aa0821d07e2236a01ac02d0042001415e800b006a1c1c5c6858d03ea07ec00385510d9a241caa08d9c806b49fc016800d057a00d46ce8b8d00b2077494881b1011500d6521800b2a8222cc4398bd905264472016c2bd000a0084016805b2776192417b81b9020100b60068c50804300348fa8c50800b0af418082cf06020af4168811700b22a2401a800d0042316433293111486002c738800522f63bac016824b03ea00dc892829b11662ffc454890719c900de9a8870b1eb100d6010866506020034005926d005a07f41cf402d8562061c8924021801a0084936866506022a248bd8ce700320e7a010ca8906020af416886490cca39c4002917b004207f4896915b05c605341284021860245ec0028e71057a0b4408b80591512199432481ef001a290c15e800b00421b1401985b50a3202f429c93f3005900ce5ff8c9d159603845d14021a9762f9417b400d8602008400684a3171a008400682bd001600d40038037006649fc0a493bb013e016e2c680190b1d00de15e87d5027100ce01a8b8d000e56344d782bd004200341688149025228c40b14021ab2200cc18080210262003415e805d17861b348e5811102521fcc32286490b1a016a019c02106020af411b8021060204c400682bd00161b3401b803306ce19141689591022203c402dd1671dd60f4c0a54033801600ca01bc2bd0c920d9c019402d8a6a00b43b740338602564454a8535005b55048a64021801a0af4005830100421914324802d0faa00d416780f1054d00b618080210c92191415e82cf01e20c048a6402198460c0415e800b0faa00d40a886cd0252016c3ac400d801600841b092a7001a00b40198301184655042cf8150806700b4010800d06c24a9c15e8301028604ec366865100ba5652016c021005a0d8495382bd00160c040a1958329261cdc5cd400d86c24a9c15e800b006a00343ea82fc805b0d840168361254e002c39b8c22805b0efc1de82192b19008601b836d00420af4016803306d20234050890700620dac06683c3018e00d418080c8811b00dc1b6836b004200c40168033057a002c18081b1120e033439b83c2806f0c0401b408b889214641014037a54e022c01a80c7077e0ef4046803703963d2201bc2bd1b6200dc17b408d818e4a3414c408b857a002c36685070116023408782bd0b1a0f041df80cb02b1022e28386cd011602642c583c1077e032c0a795b88133141c36682bd001602362a7855d23aa4eec0dc83328117141c36692a7057a002c2c785910a3228bc2ae81830bde475415895411daa233c2e1408381060ac2044c0c52746131c6d14083808a07f42dc94b505ae0dc4197407b80f6109c0fa885480f707ec7144069a6be2fa2032c6290c562d4a026d3130d1a56d40af86f11d51011605a81291bc100e62758b5a803b007401c403d9c6a18fc124402790a230d200dd2831a4d004ea239437156d0046106800f861e01a2004c30d24c201a2002d21b1eb2004406280c701aa03bc8ba9125001e006c0a48013004a42047e881a900ca3d64002817f004e568c06d84a922e2101c00486fd0ee64f8c9798291243d002671e936107e60024af1400583521fd47088005008a1bfc8ad931f1d0a560a00dc011001e4204077921b1f16006c09b81551eb23e2c04c86c90dda45d48bd8a03035645fc3ec809b22b60f542564037890e48ea007d167002245d4204908101de449406a921b22f60f3c521803702923f4423d800f035201ec01e4037a10244947ac8f8b003604dc04c86c90d961bb438481c9053654fa00dd1251eb2004e12582551e2a090c85c4011802245fc041804d24363e2c7ac90810356216a008c083009a)))) (q (q (ReplayFast.packedGroup 6 0x1fb42dd873b067a0a2c1d5850880d7114c985805f00c74c2c51284d126410176558862f27a23032007c525037e017400780591d5e115c318405d8a4a06fc1bd8c0f156228f414a93ad03e218bc98585c50bd21f8c26b807104c50166007833c809b0b640768cdc80971ce434e4049825a50440359481033a117467489a4804f45648a984b12071004e15e877b29aa0bfc36293ba8023187c342400f85260a6c56d4009814e0244602800f1982029c18780090672004419880bb0092020c0fe80132239003e00493111682009c0078cc6804f16bc526886d1989003e52682d9004e150c106800f014d009e6618597014d006e9d687e30f5622449764011a62200260538091014e011400880a700124a0c5348027014e0044004928300ba006c602805f01462bc2004c02700ba002402c804b14d62bcc617824119e60a4c31580932411012e02c804b004e018c0268c31024e01cc55b404d80c60164026804b004e01d45488b651b8201ca03ac06300b2012c013807509ae14a40ed8cf480eb018c01380a315a1018e3148059004e002416d8a6d143e38dc5374059808a029a026c027014e004402e810f06060ac40098e4d28d2011432295b9287a016493687930405012e01380a700ba255c4fb89ad12da0a4c0258987021e0ac44fe910500ea27e2025c957004e25b4149805d13ee16cc31480a700220024a1781db241213a44fc92830266572402f402780ba33040538009004e012c026817100c649f4adc81ef198e18a4526807f0b3230c2031c04d02e2012c3148009198e16bc526945d004e012c0268cc702e200240d08711014e024459195c71861013602684e11d52029a026c0a70122012c0138629001202f4663804d0b5e5174602404d8c5229541728a6c8097029c0088589009a033c025404d861a1ed2025c0a70022012c02284e6809716dc2c4810f1ba21e9ca038210804f029c0089283197d007e282801e80230284664805700ba0024022830f004e004424e804d009634549898d26809b29849898a6880970c3c002804d009656f465b800f041a2d62026c05706f60c3c0b9805f1a5616bc04b4011861e01140028010804f0c3c0228005004e004600886410d3e3292008ca59169e004467a402793a2009c00484d700ae0c3c221804d0ba24c4c3458d2a809b015c1bd830f001600148a491571782553c6d04027861e001402e8d27009a4c4c6d091488027004c013405d80ba0d6402e88210b72028403180a900f234da054c0a9000a018c02e8049017e2954698801116d102a602e89ab061e018c02e80a11a5234da031c063000a002c02e80a1001233245268b41180a02fc14d8ba91426330a053c0a11991018e0548063014d02a62d48cc4814f01740fe80a119f2030c2c380a71801018e02e85f3135602f405080090c561b943e580a90b0e29cc66e85c10bce0a6c03140a98b7207f4075405d814233240548091198e01740f380bd0012032455b8a3b180218ac369817b18610326009805d03ce02f40048ad10b62079c06980c394b20d1c652928319e902f69678ca280bb02a40508cc700ba332205ac3311c9d01760058c05149a01741a38cc280bb017465f40a98142012466440a1a75a1f848fb8cbf291e497204fcd872615018e1858c36801326fc0548325145a2e0c0318bd524fa002493086051629018e054832500c62f344df8b8301420b04a6a809f17a102a64df8063135a27dc05489ff05824eb4a6a87e303de1eac97689fa8153255c93e800924c2261c10689f880c726fc05485ab03fa02d419289ad00c627fa05acb8300c62f52054c0a112da0c9455040a186460cac4cb409fa75a1f8c3d581ef25da2f342d58aa081370c8c06b4095872e2752049ccc10b662b42036c6290c5629ec52f806180c20012032d4690009015e0368093013e015c346830f0cc618443208065038a31ea032c09f00da015c346830f0cc619040228c6300ca271426b85d1189a219c5ce406580ae024c03688d52955015e002800b17de01944e0832900ae0284521809518b20a6c9e08c86812b165c0364065814201b404d80650152025452180b1814a2eaa04ac09500bd019603686290c56314c08e8ca480af02c462c80a9014202d405e8a43053601b405f804500ca015a05ec321161d02d60588c59151a0a5c19380a9067201b41588045061e017c0c540b180da165c05040a998560284054806d0c82314c2d7925b18b102a605f806c814718a42d993ee8143315404fc00500da290c2a18011000a2caa04dc59718b1024e52180930b72314c03686770cfe54dc62c800b000a026c04f829b17f602c458e409f812601b433b867f2a6e3164005800501360a6c1128b7b17f62c7415c888e81370014049806d0cee19fca9b8c590136169c04f85bf18ad027ea2f8f3d0f920c848fb934d161d026e03686770cfe54dc62c800b0b4e2fec3e78b1c8127002c5f78ac318ae290c0498c53172202660f880e0812b01140364093801619fc33b806d281e0ac40c3800500160434036c06d001618f40028c5b0b5612ba046c00b000a005a036c06d18b60014051406d80162fbc62d8a430b5601b462c8019275a1fb439d835f158d01b652193ad00da1fb203cc03d00f1022e26a86e480f34e940fe85650a76146c2cf40498092160c1884049821e01e4024858325a2) (q (ReplayFast.packedGroup 6 0x4263348008802300440f4404988a20122008c61b0021011e1e480468103208404040dd89fe398c27e404781ba011a079c0f30211046e0f8806a81e70dbc079404d857218ec19086e50dc64d6ca9181810e664dc427784ed01ca0b740ec91e4801b00340264119801a3362036c00d00d901860068060805b0034016410b801a042a040c00d0101045e0068cdc822b0034377410f801a1ec2086c00d09f5042600685f6820f00342c94105801a0ba2081c00d1611040600682ac81ff003423140f7801a085207ac00d0b8503ce00692be81e30034afa40ef801a5052076c00d282503ae00688fa81c7003442540df801a24c206dc00d1215035e00684a681a7003467740cf801a3492066c00d16c1032e0068bc88193003469040c3801a2e3a05fc00d187502f60068cae817300345a540b3801a2b72056c00d197902a60068c10814f003467140a3801a334a050c00d13b9027e0068a06813700345944097801a2d5a04ac00d14f1024e0068ae8811b003457f408b801a2b02041c00d176901fe0068b1a80eb00345df4073801a2a5a038c00d136d01ae0068a5680c70034577405d801a299a02dc00d144d014e0068a5e806f00344f44031801a3382011c441001100860a482c6803707e446b80178062047c4de400f81c600da006c01704d6003c2d58023001e003405c80170036008404681ed03f225d40298f130cf60d32029c01d1061008e007800d0036130404681ed00a6053402f80170bd6008ca02405384a607742b14021a58a0034260805f00424eb498587e327860d2c0598a8e804313045d5800f0036005c01080238d2615dc2da8a3d0b7617d2010c32309822bf200dc00d0982017c00b800f0042006c2a0862f175650740118d4101362be2011c5f902f1006e02f8627275a1f8c00d86e50b562eac1918afb258a2bf200dc5ab28090036988800f0b56130400693ad0fc6017c313801b280a1b9200dc975258a2aaa006c017001e023417f85850086003200bc4c1001e005c2d3805b03da07e4011808d2616239400d4017801e16ac04680170cfa134402e858500c6014c9854063a75a124c317851680bb003c26885ab280a4c2c02dc00f00a716ac1fb4017831e003c0f681f9004616ac04684c100a6016c444808d03da07e42d5801726160e1c5ba811e80b7239402e40538c9e1a5ca0286810cd222240b8930a803f031c029400f80d6016c00f806306de003c9cd809e80d7016c00f8063001e09ac4ce405b803e018c007899b00d6016c00f8063004201cc985802100c6007c02d806b00e2003c12084d7141625c47048503141901ce038800f15c634149858e090482140c683407180be003c4cd930a80d7007c9cd405b803e018c007899b273605342f5800f18ed007e00f800f19a9007e00f92c5001e335a02cd591117e49b200fc06b00c616dc02c838f002e15c4154857f003d0166035805b00d6003c02c8bac80d7003c6654063831e018c32b806b001e34f2035c18f0cae003c9628d3a80ab0d34a2282a10cea19f4311861700aa1eea02cc00f00b23022031d3110cde005a010c021002e0084046801d00d607b42d5820103f202e42ce8a5500c628842d8826b00be43ec9854063803a167418585268043003c988830100c609aca6d81110042218c4ad8a5d04da135c3588a648043018ca6d811129aa09ac9d687e30efe0c0404685ab03f20084570807114c6017c08240718032068a031c06300d7003c5284063a62202342d5894b149e18b400c848f18ba4c2a02ec05f015a0e2449d40598d220c8402c85a700c5008e10081ec80371344697805e801f088c1608a890fce008c29292e1275a1f8c3d5800f003614ac0f7859a8037144c5d8400f80ba008c9d687e123ee1f94292862725c2003c317801b00d61b5c190807080d74eb43f187ab125a0de41be92ed0c5e1f848fb845508ae075c15d806b00e337b4607406ba75a1fb439d87e123ee497419f93cb147a4c7420c80e503560a0c478803680374eb43f6873b19be30341908b6714a5003e011801b29aa536c00781f505fe1dec15e852525c24eb43f187ab03de14ac287862719be23bca2d8cdb0c92245400494d9199e067c4ec405d804632b49628caa8047008c02e8c01001e16dc652869100b22e9202ec00f004656449d687e3262207d40fd808d0efe01ac45c8c79239601740888ea680d74eb43f187ab03de4bb44ec93ad0fc61eac0f7800f03ea07ec97685b700d61a4402c8bb080d7135c04693ad0fc61dfc47291cb00ba0444aa58cb28047008c349800f0552544ca6d405d95c2050c4704059a75a1fb439d93cb27ce28f2007c05915b2006c007405989820462007c22300d60fdc02c859b03de003c02e93ad0fc61eac313852f06ea3774045800880bb14949cd400f8a4a02549d687e30f56166c0f7852f001e254202cc05d00e2258c63c805880e301744b393ad0fda1cec1af93ad0fc6253462e818880bb4eb43f6873b0fc60174038813d18ba42ba038c56b00ba4eb43f183f70a4a189c3728a9d0b4e4eb43f6873b147a4f2c2dd828b075606fa02ecc0109ae2ac402cc3f70281003e1ba852507ee003c02e81bf00d601c43a5805880e3300445c8df72616012422082e680bb0fdc02e806300d70464569405d801e14941c583ad0a11003e1fb800f00ba01ac2d393ad147a) (ReplayFast.packedGroup 6 0x31407d95bd2626190c90d800b003e031c060800501ba04bc08e9243002613940a482d10c42176c9b78015800a002c198883713120002009c369108604d2007c003018e031400789af17a600460918ea8801f031490d800500160cc4285800f029237c4008842902d10046002800b066201bc41389ea801f01f406280c1000a05540a3802f18850036002800b06624532003c30f0007000c0068359001a001c00c80a2800f0044081800701ea003a008c00d0006001c15880f500c202d2007c00f000e0414079920901510036006800f80063a04024400d8106003c006800302a202b4050872700a1003e0078007020e04040798011023218a4001815126c6033c06580a500b9004600181290249003e00380a8801b00340078007015203cc07881190c524fbc00381050006054402e80f3023218a49f7800326c6008c09492b30129003e0788007020a03cc08c862900060544031863926b608f4046400d81e2001c08280f3023218a400681410115003605380f30c52001c70580a8800f09ac001c0150016003400185e1001e0bfc00b8007022e1704008862b00da39cc737809324a2247414a8e4a8023000c007801500160bfc00b8007022e170431b800d002603dc008803d105d005e00a800d001e53543bd82030056010400185e10346028a007c0b9002e01ac05e80830c76000c008800d002603dc08c816d0e660ae416e8207007a391c73482df01f20b844029275035e4d342e285c70dae1d4408d8515016605b4389829503e23a8c1178dcf06fa003a00bc017022e005400680030bc2002c74a85f106160074167876f06ba03f200bc0030b82020c0018011001a18dc00b860b00e6025c191862b0dc1005e0418011001a00f402d8053064600a2009c015001a0c2c02a82a102420d34100958501561ffc0438348802303cc00a865700bd00360188003017a005400694d503fa04640fa81ef0ef6002c2df851306a24bb43d491f70026017c041937706261a2401b84e9015a03ac0084013800616fc00a800d29aa07f408c803d03de4bb43d587cb0bce0a2c1fd400d8172000c00681fd023207bc31d93550061003605c8003002e004c00a8657001a00f407980a128ae020a009c00d0036017c00a803d0106515c009401b8006005e2f0813b0061004e15080a0801b18ac05e4003814e01340168013012a005400581c329aa3a541678aa702320adc0019489001a005c2a4400d807a045c0068097019a01cc08784b2802f15fc2224013814e013401680150386023400992950002042c00a800b0afe070c1218031220e08d45d540138006017c00a800b0d26070ca6d80df002e004c04685bd26222a641dd8849023253d45418cfd06561a942ea804e8027000c00a94db0222037c02f800b0386329404680950192006c21b811929ea2a0c22f8783065a1c7498481170026175440380208037005400581c301be006a001c0150016007401985850006010c74a4033802a002c0e1805500662a0c63f83b7022e391c08c8015038600f40ab4033802a070c0b7814e805b005405381c3003200b40b784bc805b005425e8015014e070c00c94d5137a1dec86094db24be0134a7a800100ce074428580bd015a10dc0538019023200c42898e47002a002c02681c3073250ac059802d010643fc880863922060df41bc840702721dd401982bb0096183a026c30b002900de31584370c721aa200ac0a9010600540798036802b4c4404180a9017200dc02f8321002a04847e3815d16de4f0c3a4813d067900de00a803d029900560418037262200dc002801500f2391c2db803d01e6041c3728749009a01c49e5828b013e37646d4857f0295013600a80791c8e01d401b8107007a03cc38b804d01b60164069404d8e2e0594375872b0dee001403c8119049610e43cf8191028a064c3c080d906fa0274363874f01ad00de00a807900ea01fc0838e47007a0464125804d012e10f401b404d887202e407982b9087a18ec03880e32406144c026407f9b3e028a03cc5b700f101d600a805181460424348812325ed013e0278116802b02a401e8015020a03cc0288e4700d602cc37287490f1e020a028c0bd002a01ac01e8051003202fa028c019020a18ac04680f30dca1d240a94015807a050c07f807500fe16d400c8081002a014402f8aa7109a047c379815d194a18ac7348baa80ff391c01e807501fe01ac04c86e50ce61d2439c807f06be02ca03fc0c301160c5c018407580fe01ac3158e4701b6024c03a8c01012e16d402882bd109a00c40f780e080ff03fc03f809980d6017c00c80b30152020c08c8099006101fe04d931100fd026e01e86e50e9204fc035878f013500f607685a701de043401e93a503fa05840734079810201e20acc4eb196d055e07980f70dbe1c74288811b8a56046c05941518252011473d80a2829f1a4c748409ba622026a0a6c0bd014e01ac31580a48297050c0a58083022e01ac07580a9014205943938895015a016405c414b8246028a0a1c4e30145050607a9208827f4c44039413d814e02a414d806a827716fc0534125804604942344139878e10aa06bc3c701ad015e1e88056826f0f4c02b413387b2015a098c3db00ad04be25484fc825b12a4944400989960022095c4cf0011049e2628008824b1374004412389b6002208ec4470011))) (q (ReplayFast.packedGroup 5 0x16bc058400b8012001c0068a768013000ca33800590ee001476f914702624522003c543000e001443b8edf0026001c43b80050016150c11080010012453c8a680150b1600ec1768077015d0056ade80028013000c2a18009084656f42ee4009800a3b7c8a18057228d001e001854304420004006800708e249942e894e90b9619f40049271002a1fc48a794c105120ecc1f08a33091604bc4348edf2282451c7e580d52946103471686b7206e1d0c0938dd7228900562a180d1034a06dc0dd87910bba40dc7e5907b223a453c07c80e5050200d420691468013000c00392650662000c2a18007001253a41108001001a453c8a494c122960ecc1f08a3308323b7c8a09147007e23341068b428013000c2e886750b96499432184710442000403394f30bba03449af83b3083e451c8a2914b223a4cc424880e9050206b408e8481025a40da003c0030a86005404893cd000e17749af842508461e2a003c003012200542a182210002003400c94f7000e01a421084ff229e45248a287b7034a41ec1448413228200948a683e11dbd001e0018543002a0064a7b8091000e284475c9037228a452c258812b001218541834007802a00642a1801b000e45247e584772295001e001822100020a24a7b8091001a4d7c19a80b70f6e06940da836b0256009c003917922fe45bc83f83e1082600943e64007800e00e200dcfd3230211dc8be4019800602442a1822100020034a608eb900d2006200ac0030a8600349e68014803300042ad916508ee1e3200accb716b6347c3058a62800f001c10681588023005c198400fa4fa000a006c003002e003c989869f0c82003400283310029003600180110006005c922801b07c60f842c393cd0d3e185c6ff86130c2a0114989800d0f0e007caef80192bd2142c11884e90cd601ec525837308761afa00cd5df003e1e1c4a5801c801b000c922801b07c60f8400c8587279a003c006869f0c824c1c30b8dff000245248a19141228e045444c8f4f008e08345a4932d1689006e001801b1d51007e26984d512a5006e001801b279a49142c3869f2626577c001812309a201143c3866b003b4d8c525401b8006006400b93cd001e003434f8641260e4c4c00080af0f221fe200cc017001e0cc200bc0910005005676f8013a29204dc099914329264502007d1f5000500360898002800f13ac5314005800e000c90d8005017604840af808903350016002815f039d0016001800d24360014005833101820314063801f00fa003c32193130ba219f407d8013002a052489784e50f2e0ff40b4401580064c4c321800510ca0b44921849110860ee400a40138006) (q (ReplayFast.packedGroup 2 0xe443b082ec800b000c9e680048003000c00293cd000600240038013001608840008067001a2db41038209012200346a18c3905364474a798791178a0ad41588265228e453c27f80d520f6092c87e840d2652572c8a540138006002c0048221000239840028007001a0544932808f0b96017c0428c391a86) (ReplayFast.packedGroup 1 0xc1878005171a0002002c007000a4a42003c00300020af432282f705f606e40078332800b000c03280018022001c006800904420004002801714ee)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35915 : (runProg 6 (evenMask 217) (s35915,get4 s35915 0) p35915).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H1 := by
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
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
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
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
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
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
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z612 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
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
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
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
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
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
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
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
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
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
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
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
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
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
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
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
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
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
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2566 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2726 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2774 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2783 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2909 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2922 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2937 := (m.upC 56 0 [57, 24] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2954 := (m.upC 56 1 [58, 60] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2958 := (m.upC 56 1 [60, 48] (by decide))
  have Z2959 := (m.upC 56 1 [60, 40] (by decide))
  have Z2960 := (m.upC 56 1 [60, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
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
  have Z3102 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3104 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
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
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3958 := (m.poolC true [52] [2, 4] 0 1 (by decide))
  have Z3963 := (m.poolC true [55] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z4050 := (m.poolC true [13, 19] [2] 1 0 (by decide))
  have Z4051 := (m.poolC true [13, 19] [4] 0 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4077 := (m.poolC true [13, 37] [2] 0 0 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4110 := (m.poolC true [13, 55] [2] 1 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4113 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4135 := (m.poolC true [19, 28] [4] 0 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4147 := (m.poolC true [19, 37] [4] 0 0 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4178 := (m.poolC true [19, 55] [2] 1 0 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4326 := (m.poolC true [26, 37] [2] 1 0 (by decide))
  have Z4327 := (m.poolC true [26, 37] [4] 0 0 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4355 := (m.poolC true [26, 52] [4] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4426 := (m.poolC true [31, 37] [2] 1 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4460 := (m.poolC true [31, 55] [4] 0 1 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4485 := (m.poolC true [35, 47] [2] 0 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4541 := (m.poolC true [37, 55] [2] 0 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4545 := (m.poolC true [37, 59] [2] 0 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4633 := (m.poolC true [44, 52] [2] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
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
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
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
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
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
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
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
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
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
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5886 := (m.poolC false [10] [57, 60] 0 1 (by decide))
  have Z5918 := (m.poolC false [30] [57, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6001 := (m.poolC false [3, 34] [57] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6057 := (m.poolC false [5, 23] [57] 0 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6357 := (m.poolC false [17, 23] [57] 0 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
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
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6493 := (m.poolC false [23, 27] [57] 0 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6497 := (m.poolC false [23, 30] [57] 0 0 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6533 := (m.poolC false [27, 30] [57] 0 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6561 := (m.poolC false [27, 51] [57] 0 0 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6565 := (m.poolC false [27, 54] [57] 0 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 54] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 54] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 18, 39] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 54] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 36, 54] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 43, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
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
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [36, 39, 54] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h28 h31 h38 h48 h52 h63 h64 h76 h80 h84 h87 h90 h93 h94 h102 h104 h108 h117 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u26 := (R u90 Z1288 90)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u122 := (R u126 (R u121 (R u90 Z2998 90) 121) 126)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have good : Claims4 f s35915 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3880,(R Z7290 u52 52),(R u1 Z3 1)⟩,⟨(R u90 Z910 90),(R Z5036 u48 48),(R u90 Z910 90),(R u90 Z910 90)⟩,⟨(R (R Z1922 u102 102) u117 117),(R (R Z5598 u38 38) u102 102),(R (R Z1922 u102 102) u117 117),(R (R Z1922 u102 102) u117 117)⟩,⟨(R u57 Z2935 57),(R (R Z6332 u80 80) u104 104),(R u57 Z2935 57),(R u57 Z2935 57)⟩⟩,⟨⟨(R u76 Z185 76),(R Z4240 u117 117),(R (R (R Z7451 u28 28) u52 52) u80 80),(R u76 Z185 76)⟩,⟨(R u7 Z1135 7),(R Z5185 u84 84),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2213,Z5685,Z2213,Z2213⟩,⟨(R u126 (R (R Z3210 u94 94) u122 122) 126),(R Z6592 u31 31),(R u126 (R (R Z3210 u94 94) u122 122) 126),(R u126 (R (R Z3210 u94 94) u122 122) 126)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4564 u48 48),(R Z7646 u28 28),(R u65 Z421 65)⟩,⟨(R u90 (R u76 Z1423 76) 90),Z5301,(R u90 (R u76 Z1423 76) 90),(R u90 (R u76 Z1423 76) 90)⟩,⟨(R Z2453 u127 127),(R Z5771 u48 48),(R Z2453 u127 127),(R Z2453 u127 127)⟩,⟨Z3472,(R Z6867 u52 52),Z3472,Z3472⟩⟩,⟨⟨Z653,(R (R Z4955 u38 38) u102 102),(R Z7767 u28 28),Z653⟩,⟨(R Z1735 u38 38),(R Z5512 u93 93),(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨Z2700,(R Z6024 u52 52),Z2700,Z2700⟩,⟨Z3710,(R (R Z7077 u80 80) u104 104),Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z4064,(R Z7333 u28 28),(R u65 Z23 65)⟩,⟨(R (R Z968 u84 84) u87 87),(R (R Z5066 u48 48) u84 84),(R (R Z968 u84 84) u87 87),(R (R Z968 u84 84) u87 87)⟩,⟨(R u71 Z2021 71),Z5617,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u121 Z2962 121),Z6404,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R Z273 u38 38),(R (R (R Z4380 u38 38) u93 93) u102 102),(R (R Z7482 u80 80) u104 104),(R Z273 u38 38)⟩,⟨Z1206,(R Z5227 u93 93),Z1206,Z1206⟩,⟨Z2250,(R (R Z5708 u38 38) u102 102),Z2250,Z2250⟩,⟨Z3321,(R Z6704 u52 52),Z3321,Z3321⟩⟩,⟨⟨(R u90 (R u76 Z478 76) 90),(R Z4636 u117 117),(R (R Z7692 u28 28) u104 104),(R u90 (R u76 Z478 76) 90)⟩,⟨(R u62 Z1504 62),Z5433,(R u62 Z1504 62),(R u62 Z1504 62)⟩,⟨(R u121 Z2548 121),(R Z5800 u48 48),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3524,(R Z6913 u108 108),Z3524,Z3524⟩⟩,⟨⟨(R Z703 u94 94),(R Z4976 u93 93),Z7802,(R Z703 u94 94)⟩,⟨Z1773,(R Z5529 u93 93),Z1773,Z1773⟩,⟨(R Z2743 u61 61),Z6092,(R Z2743 u61 61),(R Z2743 u61 61)⟩,⟨Z3754,(R Z7179 u31 31),Z3754,Z3754⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4107 u117 117),(R (R Z7366 u31 31) u108 108),(R u1 Z40 1)⟩,⟨Z1049,(R Z5125 u84 84),Z1049,Z1049⟩,⟨(R u121 Z2115 121),Z5641,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u121 Z3046 121),Z6472,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u71 Z318 71),Z4435,(R (R Z7557 u104 104) u108 108),(R u71 Z318 71)⟩,⟨(R u121 (R u90 Z1271 90) 121),Z5245,(R u121 (R u90 Z1271 90) 121),(R u121 (R u90 Z1271 90) 121)⟩,⟨Z2332,(R (R Z5726 u38 38) u102 102),Z2332,Z2332⟩,⟨Z3359,Z6807,Z3359,Z3359⟩⟩,⟨⟨(R u76 Z526 76),(R Z4711 u117 117),(R (R Z7733 u28 28) u31 31),(R u76 Z526 76)⟩,⟨(R (R Z1632 u28 28) u64 64),(R (R Z5456 u38 38) u102 102),(R (R Z1632 u28 28) u64 64),(R (R Z1632 u28 28) u64 64)⟩,⟨(R Z2612 u122 122),(R (R Z5843 u48 48) u117 117),(R Z2612 u122 122),(R Z2612 u122 122)⟩,⟨Z3595,Z6963,Z3595,Z3595⟩⟩,⟨⟨Z761,(R Z4995 u48 48),(R Z7826 u104 104),Z761⟩,⟨Z1815,(R Z5551 u93 93),Z1815,Z1815⟩,⟨(R u63 Z2830 63),(R Z6196 u28 28),(R u63 Z2830 63),(R u63 Z2830 63)⟩,⟨Z3806,Z7240,Z3806,Z3806⟩⟩⟩,⟨⟨⟨Z88,(R Z4167 u84 84),(R Z7391 u104 104),Z88⟩,⟨Z1101,(R Z5157 u84 84),Z1101,Z1101⟩,⟨Z2161,Z5666,Z2161,Z2161⟩,⟨(R Z3119 u122 122),(R (R Z6533 u28 28) u31 31),(R Z3119 u122 122),(R Z3119 u122 122)⟩⟩,⟨⟨(R u7 Z340 7),(R (R Z4514 u38 38) u102 102),(R Z7596 u28 28),(R u7 Z340 7)⟩,⟨(R Z1365 u28 28),(R Z5270 u48 48),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u126 Z2386 126),(R (R (R Z5748 u38 38) u102 102) u117 117),(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3424,(R Z6840 u28 28),Z3424,Z3424⟩⟩,⟨⟨Z605,(R Z4923 u93 93),(R (R Z7749 u28 28) u104 104),Z605⟩,⟨(R u65 Z1689 65),Z5479,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2652,Z5964,Z2652,Z2652⟩,⟨Z3649,(R Z7014 u52 52),Z3649,Z3649⟩⟩,⟨⟨(R u65 Z845 65),(R Z5014 u48 48),(R (R Z7851 u52 52) u108 108),(R u65 Z845 65)⟩,⟨Z1854,(R Z5575 u93 93),Z1854,Z1854⟩,⟨Z2878,Z6264,Z2878,Z2878⟩,⟨Z3858,Z7265,Z3858,Z3858⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3884,(R (R Z7297 u28 28) u80 80),(R u1 Z7 1)⟩,⟨Z922,Z5042,Z922,Z922⟩,⟨(R u7 Z1984 7),(R (R Z5602 u38 38) u102 102),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u57 Z2945 57),Z6352,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z4322,(R (R Z7463 u80 80) u104 104),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u7 Z1148 7),(R Z5208 u93 93),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2232,(R Z5690 u48 48),Z2232,Z2232⟩,⟨(R (R u63 (R (R Z3235 u31 31) u61 61) 63) u64 64),(R Z6636 u104 104),(R (R u63 (R (R Z3235 u31 31) u61 61) 63) u64 64),(R (R u63 (R (R Z3235 u31 31) u61 61) 63) u64 64)⟩⟩,⟨⟨(R u65 Z428 65),Z4583,(R (R Z7656 u31 31) u108 108),(R u65 Z428 65)⟩,⟨(R u76 Z1430 76),(R Z5308 u117 117),(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨(R (R Z2504 u80 80) u104 104),Z5777,(R (R Z2504 u80 80) u104 104),(R (R Z2504 u80 80) u104 104)⟩,⟨Z3498,(R (R Z6876 u52 52) u104 104),Z3498,Z3498⟩⟩,⟨⟨Z658,(R Z4959 u48 48),(R (R Z7777 u31 31) u104 104),Z658⟩,⟨Z1752,(R Z5516 u93 93),Z1752,Z1752⟩,⟨Z2709,Z6040,Z2709,Z2709⟩,⟨Z3718,(R (R Z7132 u28 28) u104 104),Z3718,Z3718⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z4077 u38 38) u102 102),(R Z7339 u108 108),(R u65 Z28 65)⟩,⟨Z976,(R Z5100 u84 84),Z976,Z976⟩,⟨Z2036,Z5622,Z2036,Z2036⟩,⟨(R u62 (R u57 Z2970 57) 62),(R Z6416 u31 31),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R Z295 u102 102),(R (R Z4408 u93 93) u117 117),(R Z7491 u28 28),(R Z295 u102 102)⟩,⟨Z1223,(R (R Z5231 u93 93) u117 117),Z1223,Z1223⟩,⟨Z2295,(R (R Z5712 u38 38) u102 102),Z2295,Z2295⟩,⟨Z3327,(R Z6743 u104 104),Z3327,Z3327⟩⟩,⟨⟨(R u90 (R u76 Z482 76) 90),(R (R Z4660 u48 48) u117 117),(R Z7704 u31 31),(R u90 (R u76 Z482 76) 90)⟩,⟨(R u62 Z1516 62),Z5441,(R u62 Z1516 62),(R u62 Z1516 62)⟩,⟨(R Z2581 u52 52),(R (R Z5819 u48 48) u117 117),(R Z2581 u52 52),(R Z2581 u52 52)⟩,⟨Z3545,(R Z6922 u28 28),Z3545,Z3545⟩⟩,⟨⟨(R u7 Z710 7),Z4981,(R (R Z7810 u52 52) u104 104),(R u7 Z710 7)⟩,⟨Z1790,(R (R (R Z5534 u38 38) u93 93) u102 102),Z1790,Z1790⟩,⟨(R u62 Z2774 62),Z6120,(R u62 Z2774 62),(R u62 Z2774 62)⟩,⟨Z3775,Z7187,Z3775,Z3775⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4112,Z7370,(R u1 Z45 1)⟩,⟨(R (R (R Z1075 u87 87) u93 93) u117 117),(R (R (R Z5138 u38 38) u84 84) u102 102),(R (R (R Z1075 u87 87) u93 93) u117 117),(R (R (R Z1075 u87 87) u93 93) u117 117)⟩,⟨(R u121 Z2123 121),Z5650,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u121 Z3059 121),Z6492,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u71 Z324 71),Z4460,(R Z7579 u31 31),(R u71 Z324 71)⟩,⟨(R u90 Z1317 90),(R Z5254 u117 117),(R u90 Z1317 90),(R u90 Z1317 90)⟩,⟨Z2344,(R (R Z5730 u38 38) u102 102),Z2344,Z2344⟩,⟨Z3376,Z6812,Z3376,Z3376⟩⟩,⟨⟨(R u76 Z574 76),Z4723,(R (R (R Z7737 u28 28) u31 31) u108 108),(R u76 Z574 76)⟩,⟨(R (R Z1653 u80 80) u94 94),(R (R Z5461 u38 38) u102 102),(R (R Z1653 u80 80) u94 94),(R (R Z1653 u80 80) u94 94)⟩,⟨(R Z2635 u52 52),(R (R Z5848 u48 48) u117 117),(R Z2635 u52 52),(R Z2635 u52 52)⟩,⟨Z3615,(R Z6980 u52 52),Z3615,Z3615⟩⟩,⟨⟨(R (R Z781 u12 12) u48 48),Z4999,(R (R Z7833 u104 104) u108 108),(R (R Z781 u12 12) u48 48)⟩,⟨Z1819,(R Z5557 u93 93),Z1819,Z1819⟩,⟨(R u63 Z2836 63),Z6212,(R u63 Z2836 63),(R u63 Z2836 63)⟩,⟨Z3826,Z7247,Z3826,Z3826⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4182 u84 84),(R (R Z7413 u28 28) u80 80),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1108,(R (R Z5165 u48 48) u84 84),Z1108,Z1108⟩,⟨(R (R Z2185 u108 108) u122 122),Z5670,(R (R Z2185 u108 108) u122 122),(R (R Z2185 u108 108) u122 122)⟩,⟨(R u126 (R u121 Z3156 121) 126),(R (R Z6552 u28 28) u104 104),(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R u7 Z344 7),(R (R Z4532 u38 38) u102 102),(R Z7614 u108 108),(R u7 Z344 7)⟩,⟨Z1375,Z5275,Z1375,Z1375⟩,⟨Z2401,Z5755,Z2401,Z2401⟩,⟨Z3430,(R Z6845 u28 28),Z3430,Z3430⟩⟩,⟨⟨Z615,Z4927,(R Z7753 u28 28),Z615⟩,⟨(R u65 Z1698 65),Z5485,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2659,Z5980,Z2659,Z2659⟩,⟨Z3665,Z7021,Z3665,Z3665⟩⟩,⟨⟨(R u65 Z853 65),Z5019,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R Z1868 u108 108),(R (R Z5581 u93 93) u117 117),(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨(R (R Z2904 u52 52) u64 64),(R Z6280 u108 108),(R (R Z2904 u52 52) u64 64),(R (R Z2904 u52 52) u64 64)⟩,⟨Z3862,(R Z7270 u52 52),Z3862,Z3862⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z3958 u117 117),(R Z7304 u80 80),(R u1 Z15 1)⟩,⟨Z940,Z5048,Z940,Z940⟩,⟨(R u7 Z1992 7),(R (R Z5606 u38 38) u102 102),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u121 Z2954 121),(R Z6364 u28 28),(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4332,(R (R Z7470 u80 80) u108 108),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1191,Z5214,Z1191,Z1191⟩,⟨(R Z2236 u108 108),Z5695,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u126 Z3304 126),(R Z6656 u104 104),(R u126 Z3304 126),(R u126 Z3304 126)⟩⟩,⟨⟨Z440,(R Z4595 u48 48),(R Z7671 u52 52),Z440⟩,⟨(R u76 Z1439 76),(R (R (R Z5420 u38 38) u93 93) u102 102),(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨(R u57 Z2509 57),Z5786,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3505,(R Z6883 u52 52),Z3505,Z3505⟩⟩,⟨⟨Z675,(R (R (R Z4968 u38 38) u93 93) u102 102),(R (R Z7783 u31 31) u108 108),Z675⟩,⟨(R Z1759 u102 102),(R (R (R Z5521 u38 38) u93 93) u102 102),(R Z1759 u102 102),(R Z1759 u102 102)⟩,⟨(R Z2718 u84 84),Z6056,(R Z2718 u84 84),(R Z2718 u84 84)⟩,⟨Z3732,Z7145,Z3732,Z3732⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4086,(R Z7348 u104 104),(R u65 Z32 65)⟩,⟨Z1023,(R (R (R Z5111 u84 84) u93 93) u117 117),Z1023,Z1023⟩,⟨(R (R Z2054 u38 38) u48 48),Z5627,(R (R Z2054 u38 38) u48 48),(R (R Z2054 u38 38) u48 48)⟩,⟨(R u57 Z3020 57),Z6440,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u7 Z304 7),(R Z4416 u93 93),(R Z7512 u28 28),(R u7 Z304 7)⟩,⟨(R (R Z1230 u84 84) u87 87),(R (R Z5236 u38 38) u102 102),(R (R Z1230 u84 84) u87 87),(R (R Z1230 u84 84) u87 87)⟩,⟨Z2310,(R (R Z5717 u38 38) u102 102),Z2310,Z2310⟩,⟨Z3337,(R Z6769 u28 28),Z3337,Z3337⟩⟩,⟨⟨Z493,(R Z4668 u48 48),Z7717,Z493⟩,⟨(R (R (R Z1601 u87 87) u93 93) u127 127),Z5446,(R (R (R Z1601 u87 87) u93 93) u127 127),(R (R (R Z1601 u87 87) u93 93) u127 127)⟩,⟨Z2589,Z5829,Z2589,Z2589⟩,⟨Z3572,Z6931,Z3572,Z3572⟩⟩,⟨⟨(R u7 Z723 7),Z4985,(R Z7817 u52 52),(R u7 Z723 7)⟩,⟨Z1794,(R (R (R (R Z5538 u38 38) u93 93) u102 102) u117 117),Z1794,Z1794⟩,⟨(R u62 Z2787 62),Z6148,(R u62 Z2787 62),(R u62 Z2787 62)⟩,⟨Z3782,(R Z7199 u80 80),Z3782,Z3782⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4116,Z7377,(R u65 Z65 65)⟩,⟨Z1080,(R (R (R Z5142 u38 38) u84 84) u102 102),Z1080,Z1080⟩,⟨Z2131,(R (R (R Z5656 u38 38) u48 48) u102 102),Z2131,Z2131⟩,⟨(R (R Z3092 u52 52) u64 64),(R Z6500 u31 31),(R (R Z3092 u52 52) u64 64),(R (R Z3092 u52 52) u64 64)⟩⟩,⟨⟨(R u71 Z331 71),(R Z4485 u48 48),(R (R Z7588 u28 28) u31 31),(R u71 Z331 71)⟩,⟨(R (R (R u90 Z1337 90) u94 94) u122 122),(R (R Z5260 u38 38) u102 102),(R (R (R u90 Z1337 90) u94 94) u122 122),(R (R (R u90 Z1337 90) u94 94) u122 122)⟩,⟨Z2348,(R (R (R Z5735 u38 38) u48 48) u102 102),Z2348,Z2348⟩,⟨Z3385,Z6817,Z3385,Z3385⟩⟩,⟨⟨(R (R u76 Z593 76) u80 80),(R (R (R Z4910 u38 38) u84 84) u102 102),(R Z7741 u28 28),(R (R u76 Z593 76) u80 80)⟩,⟨(R (R Z1658 u80 80) u94 94),(R Z5466 u48 48),(R (R Z1658 u80 80) u94 94),(R (R Z1658 u80 80) u94 94)⟩,⟨Z2643,(R Z5863 u117 117),Z2643,Z2643⟩,⟨Z3620,(R Z6993 u28 28),Z3620,Z3620⟩⟩,⟨⟨Z811,(R (R Z5004 u38 38) u102 102),(R (R Z7838 u52 52) u108 108),Z811⟩,⟨Z1825,(R (R Z5562 u93 93) u117 117),Z1825,Z1825⟩,⟨(R u63 Z2840 63),Z6232,(R u63 Z2840 63),(R u63 Z2840 63)⟩,⟨Z3830,(R (R Z7255 u28 28) u52 52),Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4206,(R (R Z7421 u52 52) u80 80),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1118,(R Z5169 u84 84),Z1118,Z1118⟩,⟨Z2189,(R Z5676 u117 117),Z2189,Z2189⟩,⟨(R u62 Z3193 62),(R (R Z6564 u28 28) u52 52),(R u62 Z3193 62),(R u62 Z3193 62)⟩⟩,⟨⟨(R (R Z386 u80 80) u104 104),(R (R Z4541 u38 38) u102 102),(R (R Z7625 u52 52) u104 104),(R (R Z386 u80 80) u104 104)⟩,⟨Z1384,(R Z5285 u48 48),Z1384,Z1384⟩,⟨(R Z2423 u48 48),(R Z5761 u48 48),(R Z2423 u48 48),(R Z2423 u48 48)⟩,⟨Z3446,(R (R Z6851 u31 31) u104 104),Z3446,Z3446⟩⟩,⟨⟨Z629,Z4931,(R (R Z7757 u28 28) u52 52),Z629⟩,⟨(R u65 Z1704 65),(R Z5492 u48 48),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2663,(R Z5996 u31 31),Z2663,Z2663⟩,⟨Z3689,(R Z7033 u108 108),Z3689,Z3689⟩⟩,⟨⟨Z877,(R Z5025 u117 117),Z877,Z877⟩,⟨Z1885,Z5588,Z1885,Z1885⟩,⟨Z2917,(R Z6296 u80 80),Z2917,Z2917⟩,⟨Z3868,Z7277,Z3868,Z3868⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4051 u84 84),(R Z7322 u28 28),(R u65 Z19 65)⟩,⟨Z958,(R Z5060 u84 84),Z958,Z958⟩,⟨(R u7 Z1997 7),Z5612,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u121 Z2958 121),Z6380,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨Z268,(R Z4355 u117 117),(R Z7478 u80 80),Z268⟩,⟨Z1199,(R Z5222 u93 93),Z1199,Z1199⟩,⟨(R Z2240 u108 108),Z5700,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z3317,(R Z6680 u104 104),Z3317,Z3317⟩⟩,⟨⟨(R u76 Z470 76),(R Z4623 u48 48),(R (R Z7680 u52 52) u104 104),(R u76 Z470 76)⟩,⟨(R (R Z1470 u31 31) u61 61),(R Z5428 u93 93),(R (R Z1470 u31 31) u61 61),(R (R Z1470 u31 31) u61 61)⟩,⟨(R u121 Z2535 121),(R Z5796 u48 48),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3517,Z6906,Z3517,Z3517⟩⟩,⟨⟨Z696,(R (R Z4972 u48 48) u93 93),(R (R Z7796 u31 31) u52 52),Z696⟩,⟨(R Z1763 u102 102),(R (R Z5525 u48 48) u93 93),(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨Z2735,(R Z6068 u31 31),Z2735,Z2735⟩,⟨Z3739,Z7157,Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4095 u48 48),(R Z7354 u28 28),(R u1 Z36 1)⟩,⟨Z1041,(R Z5118 u84 84),Z1041,Z1041⟩,⟨(R u57 Z2089 57),(R Z5633 u48 48),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u63 (R u57 Z3030 57) 63),(R Z6456 u28 28),(R u63 (R u57 Z3030 57) 63),(R u63 (R u57 Z3030 57) 63)⟩⟩,⟨⟨(R u7 Z314 7),(R (R Z4428 u38 38) u102 102),(R (R Z7529 u28 28) u52 52),(R u7 Z314 7)⟩,⟨(R u57 Z1248 57),Z5241,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R Z2320 u61 61),(R (R (R Z5721 u38 38) u102 102) u117 117),(R Z2320 u61 61),(R Z2320 u61 61)⟩,⟨Z3352,(R Z6801 u104 104),Z3352,Z3352⟩⟩,⟨⟨Z519,Z4684,(R Z7726 u104 104),Z519⟩,⟨Z1606,Z5451,Z1606,Z1606⟩,⟨(R Z2607 u122 122),(R Z5838 u48 48),(R Z2607 u122 122),(R Z2607 u122 122)⟩,⟨Z3589,(R Z6939 u80 80),Z3589,Z3589⟩⟩,⟨⟨(R u71 Z748 71),(R (R Z4991 u38 38) u102 102),Z7822,(R u71 Z748 71)⟩,⟨Z1805,(R (R Z5544 u48 48) u93 93),Z1805,Z1805⟩,⟨(R u126 Z2816 126),Z6180,(R u126 Z2816 126),(R u126 Z2816 126)⟩,⟨Z3789,(R Z7217 u28 28),Z3789,Z3789⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4151 u84 84),(R Z7383 u104 104),(R u65 Z69 65)⟩,⟨Z1097,(R Z5149 u84 84),Z1097,Z1097⟩,⟨Z2149,(R (R Z5660 u38 38) u102 102),Z2149,Z2149⟩,⟨Z3102,(R Z6520 u108 108),Z3102,Z3102⟩⟩,⟨⟨(R u7 Z336 7),(R Z4498 u117 117),(R (R Z7592 u28 28) u104 104),(R u7 Z336 7)⟩,⟨Z1341,(R (R (R Z5264 u38 38) u102 102) u117 117),Z1341,Z1341⟩,⟨(R (R Z2370 u38 38) u48 48),(R (R Z5741 u38 38) u102 102),(R (R Z2370 u38 38) u48 48),(R (R Z2370 u38 38) u48 48)⟩,⟨Z3412,(R Z6834 u104 104),Z3412,Z3412⟩⟩,⟨⟨(R (R (R u76 Z597 76) u80 80) u108 108),(R (R Z4914 u48 48) u84 84),(R Z7745 u28 28),(R (R (R u76 Z597 76) u80 80) u108 108)⟩,⟨(R u1 Z1668 1),Z5473,(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨Z2647,Z5886,Z2647,Z2647⟩,⟨Z3642,(R (R Z6999 u28 28) u52 52),Z3642,Z3642⟩⟩,⟨⟨(R u1 Z823 1),(R (R (R Z5008 u38 38) u102 102) u117 117),(R (R (R Z7844 u52 52) u104 104) u108 108),(R u1 Z823 1)⟩,⟨Z1833,(R (R Z5567 u48 48) u93 93),Z1833,Z1833⟩,⟨(R (R Z2874 u87 87) u117 117),Z6248,(R (R Z2874 u87 87) u117 117),(R (R Z2874 u87 87) u117 117)⟩,⟨Z3839,(R (R Z7260 u31 31) u104 104),Z3839,Z3839⟩⟩⟩,⟨⟨⟨Z164,Z4219,(R Z7443 u80 80),Z164⟩,⟨(R Z1126 u94 94),(R (R Z5176 u48 48) u84 84),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z2197,Z5681,Z2197,Z2197⟩,⟨(R u126 Z3198 126),(R Z6576 u31 31),(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4547 u38 38) u102 102),(R Z7639 u108 108),(R u1 Z398 1)⟩,⟨Z1390,(R Z5293 u48 48),Z1390,Z1390⟩,⟨(R Z2448 u127 127),Z5766,(R Z2448 u127 127),(R Z2448 u127 127)⟩,⟨Z3458,(R Z6859 u108 108),Z3458,Z3458⟩⟩,⟨⟨(R Z649 u93 93),Z4935,(R (R Z7763 u28 28) u108 108),(R Z649 u93 93)⟩,⟨Z1720,Z5506,Z1720,Z1720⟩,⟨Z2694,Z6008,Z2694,Z2694⟩,⟨Z3696,(R Z7059 u31 31),Z3696,Z3696⟩⟩,⟨⟨(R u90 Z899 90),Z5031,(R u90 Z899 90),(R u90 Z899 90)⟩,⟨Z1897,Z5592,Z1897,Z1897⟩,⟨(R Z2927 u104 104),(R (R Z6312 u28 28) u80 80),(R Z2927 u104 104),(R Z2927 u104 104)⟩,⟨Z3876,(R (R Z7285 u52 52) u104 104),Z3876,Z3876⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3881,Z7291,(R u1 Z4 1)⟩,⟨(R Z913 u84 84),(R Z5037 u48 48),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R Z1923 u117 117),(R (R Z5599 u38 38) u102 102),(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨(R u57 Z2937 57),(R Z6340 u80 80),(R u57 Z2937 57),(R u57 Z2937 57)⟩⟩,⟨⟨(R Z190 u84 84),Z4244,(R (R Z7454 u31 31) u80 80),(R Z190 u84 84)⟩,⟨(R u7 Z1139 7),(R (R Z5187 u84 84) u117 117),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2226,(R Z5687 u48 48),Z2226,Z2226⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R Z6596 u31 31) u52 52),(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4575 u117 117),(R (R Z7647 u28 28) u104 104),(R u65 Z422 65)⟩,⟨(R u90 Z1424 90),Z5304,(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨(R (R Z2501 u104 104) u108 108),(R Z5772 u48 48),(R (R Z2501 u104 104) u108 108),(R (R Z2501 u104 104) u108 108)⟩,⟨Z3473,Z6868,Z3473,Z3473⟩⟩,⟨⟨Z654,Z4956,(R (R Z7768 u28 28) u52 52),Z654⟩,⟨Z1740,(R Z5513 u93 93),Z1740,Z1740⟩,⟨Z2703,Z6028,Z2703,Z2703⟩,⟨Z3712,(R Z7097 u28 28),Z3712,Z3712⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z4067 u93 93),(R Z7334 u31 31),(R u65 Z25 65)⟩,⟨(R Z969 u87 87),(R (R Z5069 u84 84) u117 117),(R Z969 u87 87),(R Z969 u87 87)⟩,⟨(R u71 Z2022 71),(R Z5618 u48 48),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u121 Z2963 121),Z6408,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z287,(R (R Z4396 u48 48) u93 93),(R (R (R Z7484 u52 52) u80 80) u108 108),Z287⟩,⟨Z1207,(R (R Z5228 u48 48) u93 93),Z1207,Z1207⟩,⟨Z2256,(R (R Z5709 u38 38) u102 102),Z2256,Z2256⟩,⟨Z3322,Z6708,Z3322,Z3322⟩⟩,⟨⟨(R u76 Z479 76),Z4643,(R (R Z7693 u28 28) u108 108),(R u76 Z479 76)⟩,⟨(R u62 Z1509 62),Z5435,(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨(R Z2556 u117 117),(R Z5812 u117 117),(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3528,(R Z6915 u52 52),Z3528,Z3528⟩⟩,⟨⟨(R (R Z704 u80 80) u94 94),(R Z4977 u93 93),(R Z7804 u108 108),(R (R Z704 u80 80) u94 94)⟩,⟨Z1787,(R Z5530 u93 93),Z1787,Z1787⟩,⟨(R Z2744 u61 61),Z6100,(R Z2744 u61 61),(R Z2744 u61 61)⟩,⟨Z3756,(R Z7183 u104 104),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4108 u117 117),(R Z7367 u31 31),(R u1 Z41 1)⟩,⟨(R (R Z1072 u87 87) u117 117),(R (R (R Z5127 u38 38) u84 84) u102 102),(R (R Z1072 u87 87) u117 117),(R (R Z1072 u87 87) u117 117)⟩,⟨(R u121 Z2117 121),(R Z5643 u117 117),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u121 Z3047 121),(R Z6476 u104 104),(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R u71 Z319 71),(R Z4443 u48 48),(R Z7566 u52 52),(R u71 Z319 71)⟩,⟨(R u121 Z1276 121),(R (R Z5247 u38 38) u102 102),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2334,(R (R Z5727 u38 38) u102 102),Z2334,Z2334⟩,⟨Z3372,(R Z6808 u28 28),Z3372,Z3372⟩⟩,⟨⟨(R u76 Z529 76),(R Z4712 u117 117),(R (R Z7734 u28 28) u31 31),(R u76 Z529 76)⟩,⟨Z1637,(R (R (R Z5457 u38 38) u48 48) u102 102),Z1637,Z1637⟩,⟨Z2613,(R Z5844 u48 48),Z2613,Z2613⟩,⟨Z3596,(R Z6972 u28 28),Z3596,Z3596⟩⟩,⟨⟨Z772,Z4996,(R (R Z7828 u52 52) u108 108),Z772⟩,⟨Z1816,(R (R Z5552 u48 48) u93 93),Z1816,Z1816⟩,⟨Z2831,(R Z6200 u31 31),Z2831,Z2831⟩,⟨Z3808,(R Z7243 u104 104),Z3808,Z3808⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4168 u84 84),(R (R Z7393 u52 52) u108 108),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1102,(R (R Z5158 u48 48) u84 84),Z1102,Z1102⟩,⟨Z2171,Z5667,Z2171,Z2171⟩,⟨(R (R Z3120 u108 108) u122 122),(R (R Z6536 u28 28) u31 31),(R (R Z3120 u108 108) u122 122),(R (R Z3120 u108 108) u122 122)⟩⟩,⟨⟨(R u7 Z341 7),(R (R Z4523 u38 38) u102 102),(R Z7598 u31 31),(R u7 Z341 7)⟩,⟨Z1369,Z5271,Z1369,Z1369⟩,⟨(R u126 Z2390 126),(R (R Z5750 u38 38) u102 102),(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3425,(R Z6841 u28 28),Z3425,Z3425⟩⟩,⟨⟨Z606,Z4924,(R (R Z7750 u28 28) u108 108),Z606⟩,⟨(R u65 Z1692 65),(R Z5481 u48 48),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2655,Z5968,Z2655,Z2655⟩,⟨Z3651,(R Z7017 u104 104),Z3651,Z3651⟩⟩,⟨⟨(R u65 Z847 65),Z5015,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1860,(R (R Z5577 u93 93) u117 117),Z1860,Z1860⟩,⟨Z2888,Z6268,Z2888,Z2888⟩,⟨Z3859,(R Z7267 u104 104),Z3859,Z3859⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3886,(R (R Z7298 u31 31) u80 80),(R u1 Z11 1)⟩,⟨Z924,(R Z5043 u117 117),Z924,Z924⟩,⟨(R u7 Z1986 7),(R (R Z5603 u38 38) u102 102),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u57 Z2946 57),Z6356,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z4326 u38 38) u102 102),(R (R Z7464 u80 80) u108 108),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1182,Z5209,Z1182,Z1182⟩,⟨Z2233,(R Z5691 u48 48),Z2233,Z2233⟩,⟨(R u126 Z3301 126),Z6644,(R u126 Z3301 126),(R u126 Z3301 126)⟩⟩,⟨⟨(R u65 Z430 65),Z4584,Z7660,(R u65 Z430 65)⟩,⟨(R u90 (R u76 Z1432 76) 90),Z5310,(R u90 (R u76 Z1432 76) 90),(R u90 (R u76 Z1432 76) 90)⟩,⟨(R (R (R Z2505 u80 80) u104 104) u108 108),Z5781,(R (R (R Z2505 u80 80) u104 104) u108 108),(R (R (R Z2505 u80 80) u104 104) u108 108)⟩,⟨Z3500,(R Z6877 u104 104),Z3500,Z3500⟩⟩,⟨⟨Z663,Z4961,(R (R Z7778 u31 31) u108 108),Z663⟩,⟨Z1753,(R (R Z5517 u93 93) u117 117),Z1753,Z1753⟩,⟨(R Z2715 u84 84),(R Z6044 u80 80),(R Z2715 u84 84),(R Z2715 u84 84)⟩,⟨Z3725,(R (R Z7135 u28 28) u52 52),Z3725,Z3725⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z4080 u38 38) u102 102),(R Z7341 u52 52),(R u65 Z29 65)⟩,⟨Z982,(R (R Z5102 u84 84) u93 93),Z982,Z982⟩,⟨(R (R Z2051 u38 38) u48 48),Z5623,(R (R Z2051 u38 38) u48 48),(R (R Z2051 u38 38) u48 48)⟩,⟨(R u62 (R u57 Z2971 57) 62),Z6424,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R Z296 u102 102),(R Z4411 u93 93),(R Z7492 u31 31),(R Z296 u102 102)⟩,⟨Z1224,(R Z5232 u93 93),Z1224,Z1224⟩,⟨Z2299,(R (R (R Z5713 u38 38) u102 102) u117 117),Z2299,Z2299⟩,⟨Z3328,(R Z6744 u108 108),Z3328,Z3328⟩⟩,⟨⟨(R u90 Z483 90),(R Z4663 u48 48),(R Z7713 u104 104),(R u90 Z483 90)⟩,⟨(R u62 Z1520 62),(R (R Z5443 u38 38) u102 102),(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨(R Z2582 u52 52),(R Z5820 u48 48),(R Z2582 u52 52),(R Z2582 u52 52)⟩,⟨Z3547,(R Z6923 u31 31),Z3547,Z3547⟩⟩,⟨⟨(R u7 Z714 7),Z4982,(R Z7811 u104 104),(R u7 Z714 7)⟩,⟨Z1791,(R (R (R (R Z5535 u38 38) u48 48) u93 93) u102 102),Z1791,Z1791⟩,⟨(R u62 Z2777 62),Z6124,(R u62 Z2777 62),(R u62 Z2777 62)⟩,⟨Z3776,(R Z7194 u80 80),Z3776,Z3776⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4113,(R Z7372 u104 104),(R u65 Z62 65)⟩,⟨Z1076,(R (R (R Z5139 u38 38) u84 84) u102 102),Z1076,Z1076⟩,⟨(R u121 Z2125 121),(R (R Z5653 u38 38) u102 102),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u121 Z3060 121),(R Z6493 u28 28),(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R u71 Z326 71),Z4463,Z7581,(R u71 Z326 71)⟩,⟨(R u90 Z1322 90),Z5256,(R u90 Z1322 90),(R u90 Z1322 90)⟩,⟨Z2345,(R (R (R Z5732 u38 38) u48 48) u102 102),Z2345,Z2345⟩,⟨Z3380,(R Z6813 u104 104),Z3380,Z3380⟩⟩,⟨⟨(R u76 Z575 76),(R Z4904 u84 84),(R (R Z7738 u28 28) u31 31),(R u76 Z575 76)⟩,⟨(R Z1654 u94 94),(R (R Z5462 u38 38) u102 102),(R Z1654 u94 94),(R Z1654 u94 94)⟩,⟨(R Z2637 u52 52),(R Z5850 u48 48),(R Z2637 u52 52),(R Z2637 u52 52)⟩,⟨Z3616,Z6985,Z3616,Z3616⟩⟩,⟨⟨(R Z782 u48 48),Z5000,(R Z7834 u104 104),(R Z782 u48 48)⟩,⟨Z1820,(R (R Z5559 u48 48) u93 93),Z1820,Z1820⟩,⟨Z2837,(R Z6216 u104 104),Z2837,Z2837⟩,⟨Z3827,(R (R Z7248 u28 28) u31 31),Z3827,Z3827⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4183 u84 84),(R Z7415 u80 80),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1109,(R Z5166 u84 84),Z1109,Z1109⟩,⟨(R (R Z2186 u108 108) u122 122),Z5672,(R (R Z2186 u108 108) u122 122),(R (R Z2186 u108 108) u122 122)⟩,⟨(R u62 Z3190 62),(R (R Z6556 u28 28) u108 108),(R u62 Z3190 62),(R u62 Z3190 62)⟩⟩,⟨⟨(R u71 Z361 71),(R (R Z4535 u38 38) u102 102),Z7617,(R u71 Z361 71)⟩,⟨Z1376,(R Z5278 u48 48),Z1376,Z1376⟩,⟨(R u63 Z2413 63),(R Z5757 u117 117),(R u63 Z2413 63),(R u63 Z2413 63)⟩,⟨Z3441,(R (R Z6846 u28 28) u52 52),Z3441,Z3441⟩⟩,⟨⟨Z618,Z4928,(R (R Z7754 u28 28) u104 104),Z618⟩,⟨(R u65 Z1700 65),(R Z5488 u48 48),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2660,Z5984,Z2660,Z2660⟩,⟨Z3666,(R Z7028 u104 104),Z3666,Z3666⟩⟩,⟨⟨(R u65 Z854 65),(R Z5022 u48 48),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R (R Z1869 u104 104) u108 108),(R (R Z5582 u93 93) u117 117),(R (R Z1869 u104 104) u108 108),(R (R Z1869 u104 104) u108 108)⟩,⟨Z2909,Z6284,Z2909,Z2909⟩,⟨Z3863,Z7271,Z3863,Z3863⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3963,(R (R Z7305 u52 52) u80 80),(R u1 Z16 1)⟩,⟨Z941,(R Z5051 u117 117),Z941,Z941⟩,⟨(R u7 Z1993 7),Z5608,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u121 Z2955 121),(R Z6368 u31 31),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4343 u48 48),(R Z7471 u80 80),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1193,(R Z5215 u48 48),Z1193,Z1193⟩,⟨(R Z2237 u108 108),Z5696,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u126 Z3305 126),Z6664,(R u126 Z3305 126),(R u126 Z3305 126)⟩⟩,⟨⟨(R (R Z461 u12 12) u26 26),(R Z4596 u48 48),Z7672,(R (R Z461 u12 12) u26 26)⟩,⟨Z1452,(R Z5421 u93 93),Z1452,Z1452⟩,⟨(R u57 Z2512 57),(R Z5789 u48 48),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3509,(R Z6891 u28 28),Z3509,Z3509⟩⟩,⟨⟨Z677,(R Z4969 u93 93),(R (R (R Z7787 u31 31) u104 104) u108 108),Z677⟩,⟨(R Z1760 u102 102),(R Z5522 u93 93),(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨Z2723,Z6057,Z2723,Z2723⟩,⟨Z3733,(R Z7148 u108 108),Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4087,(R Z7349 u108 108),(R u65 Z33 65)⟩,⟨Z1027,(R (R Z5112 u84 84) u93 93),Z1027,Z1027⟩,⟨(R Z2055 u48 48),(R Z5628 u117 117),(R Z2055 u48 48),(R Z2055 u48 48)⟩,⟨(R u57 Z3021 57),(R Z6444 u52 52),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u7 Z305 7),Z4424,(R Z7513 u31 31),(R u7 Z305 7)⟩,⟨(R (R Z1231 u84 84) u87 87),Z5237,(R (R Z1231 u84 84) u87 87),(R (R Z1231 u84 84) u87 87)⟩,⟨(R Z2316 u61 61),(R (R (R Z5718 u38 38) u48 48) u102 102),(R Z2316 u61 61),(R Z2316 u61 61)⟩,⟨Z3339,(R (R Z6789 u80 80) u108 108),Z3339,Z3339⟩⟩,⟨⟨(R Z514 u12 12),(R Z4679 u117 117),(R Z7721 u52 52),(R Z514 u12 12)⟩,⟨(R (R (R Z1603 u87 87) u93 93) u127 127),(R Z5447 u48 48),(R (R (R Z1603 u87 87) u93 93) u127 127),(R (R (R Z1603 u87 87) u93 93) u127 127)⟩,⟨Z2590,(R Z5832 u117 117),Z2590,Z2590⟩,⟨Z3574,(R Z6933 u80 80),Z3574,Z3574⟩⟩,⟨⟨(R u71 Z742 71),Z4986,(R Z7818 u104 104),(R u71 Z742 71)⟩,⟨Z1796,(R (R (R Z5539 u38 38) u93 93) u102 102),Z1796,Z1796⟩,⟨(R u62 Z2790 62),Z6160,(R u62 Z2790 62),(R u62 Z2790 62)⟩,⟨Z3783,(R (R Z7200 u52 52) u80 80),Z3783,Z3783⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4135 u84 84) u93 93),(R Z7378 u104 104),(R u65 Z66 65)⟩,⟨Z1082,(R (R (R (R Z5144 u38 38) u84 84) u102 102) u117 117),Z1082,Z1082⟩,⟨Z2136,(R (R Z5657 u38 38) u102 102),Z2136,Z2136⟩,⟨(R (R (R Z3093 u28 28) u52 52) u64 64),Z6508,(R (R (R Z3093 u28 28) u52 52) u64 64),(R (R (R Z3093 u28 28) u52 52) u64 64)⟩⟩,⟨⟨(R (R u71 Z333 71) u87 87),(R Z4486 u48 48),(R Z7589 u28 28),(R (R u71 Z333 71) u87 87)⟩,⟨(R (R u90 Z1338 90) u122 122),(R (R (R Z5261 u38 38) u48 48) u102 102),(R (R u90 Z1338 90) u122 122),(R (R u90 Z1338 90) u122 122)⟩,⟨(R u62 Z2354 62),(R (R (R Z5736 u38 38) u48 48) u102 102),(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3386,(R Z6825 u108 108),Z3386,Z3386⟩⟩,⟨⟨(R (R (R u76 Z594 76) u80 80) u108 108),(R Z4911 u84 84),(R Z7742 u28 28),(R (R (R u76 Z594 76) u80 80) u108 108)⟩,⟨Z1659,Z5467,Z1659,Z1659⟩,⟨Z2644,(R Z5864 u117 117),Z2644,Z2644⟩,⟨Z3632,(R Z6995 u28 28),Z3632,Z3632⟩⟩,⟨⟨(R u1 Z814 1),(R (R (R Z5005 u38 38) u48 48) u102 102),(R Z7839 u108 108),(R u1 Z814 1)⟩,⟨Z1827,(R Z5563 u93 93),Z1827,Z1827⟩,⟨(R u63 Z2842 63),(R Z6236 u80 80),(R u63 Z2842 63),(R u63 Z2842 63)⟩,⟨Z3833,(R Z7256 u28 28),Z3833,Z3833⟩⟩⟩,⟨⟨⟨Z141,Z4208,(R Z7422 u80 80),Z141⟩,⟨Z1121,(R Z5170 u84 84),Z1121,Z1121⟩,⟨Z2191,Z5677,Z2191,Z2191⟩,⟨(R (R u62 (R Z3194 u61 61) 62) u64 64),(R Z6565 u28 28),(R (R u62 (R Z3194 u61 61) 62) u64 64),(R (R u62 (R Z3194 u61 61) 62) u64 64)⟩⟩,⟨⟨Z387,(R (R Z4543 u38 38) u102 102),(R Z7632 u52 52),Z387⟩,⟨Z1385,Z5286,Z1385,Z1385⟩,⟨Z2428,Z5762,Z2428,Z2428⟩,⟨Z3449,(R (R Z6852 u31 31) u108 108),Z3449,Z3449⟩⟩,⟨⟨Z632,Z4932,(R (R (R Z7759 u28 28) u104 104) u108 108),Z632⟩,⟨Z1706,Z5497,Z1706,Z1706⟩,⟨Z2664,Z6000,Z2664,Z2664⟩,⟨Z3690,(R Z7036 u52 52),Z3690,Z3690⟩⟩,⟨⟨(R Z885 u26 26),Z5026,(R Z885 u26 26),(R Z885 u26 26)⟩,⟨(R Z1893 u38 38),Z5589,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨Z2922,(R Z6300 u80 80),Z2922,Z2922⟩,⟨Z3873,(R Z7281 u52 52),Z3873,Z3873⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4055,Z7326,(R u65 Z20 65)⟩,⟨(R (R Z964 u84 84) u87 87),(R (R (R Z5062 u38 38) u84 84) u102 102),(R (R Z964 u84 84) u87 87),(R (R Z964 u84 84) u87 87)⟩,⟨(R u71 Z2016 71),(R Z5613 u117 117),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u121 Z2959 121),Z6392,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R Z269 u38 38),(R Z4371 u93 93),(R (R (R Z7479 u80 80) u104 104) u108 108),(R Z269 u38 38)⟩,⟨Z1200,(R Z5223 u93 93),Z1200,Z1200⟩,⟨Z2241,(R Z5702 u117 117),Z2241,Z2241⟩,⟨Z3318,(R (R Z6684 u52 52) u104 104),Z3318,Z3318⟩⟩,⟨⟨(R u90 Z472 90),(R Z4624 u48 48),(R Z7684 u108 108),(R u90 Z472 90)⟩,⟨(R (R Z1471 u31 31) u61 61),(R Z5429 u93 93),(R (R Z1471 u31 31) u61 61),(R (R Z1471 u31 31) u61 61)⟩,⟨(R u121 Z2541 121),(R Z5797 u48 48),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3519,Z6909,Z3519,Z3519⟩⟩,⟨⟨(R (R Z699 u80 80) u94 94),(R Z4973 u93 93),(R Z7798 u104 104),(R (R Z699 u80 80) u94 94)⟩,⟨(R Z1764 u102 102),(R Z5526 u93 93),(R Z1764 u102 102),(R Z1764 u102 102)⟩,⟨Z2738,Z6076,Z2738,Z2738⟩,⟨Z3741,(R (R Z7163 u104 104) u108 108),Z3741,Z3741⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4096 u48 48),(R Z7356 u28 28),(R u1 Z37 1)⟩,⟨Z1044,(R Z5119 u84 84),Z1044,Z1044⟩,⟨(R u57 Z2095 57),(R Z5636 u48 48),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u63 (R u57 Z3031 57) 63),(R Z6460 u31 31),(R u63 (R u57 Z3031 57) 63),(R u63 (R u57 Z3031 57) 63)⟩⟩,⟨⟨(R u7 Z315 7),Z4431,(R (R Z7535 u31 31) u108 108),(R u7 Z315 7)⟩,⟨(R u57 Z1254 57),Z5242,(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R Z2321 u61 61),(R (R Z5722 u38 38) u102 102),(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3353,(R Z6802 u108 108),Z3353,Z3353⟩⟩,⟨⟨(R u76 Z522 76),Z4686,(R (R Z7728 u52 52) u108 108),(R u76 Z522 76)⟩,⟨Z1620,Z5452,Z1620,Z1620⟩,⟨(R Z2608 u122 122),(R (R Z5839 u48 48) u117 117),(R Z2608 u122 122),(R Z2608 u122 122)⟩,⟨Z3591,(R (R Z6941 u80 80) u104 104),Z3591,Z3591⟩⟩,⟨⟨(R u71 Z749 71),Z4992,(R (R Z7823 u104 104) u108 108),(R u71 Z749 71)⟩,⟨Z1808,(R Z5545 u93 93),Z1808,Z1808⟩,⟨Z2825,Z6184,Z2825,Z2825⟩,⟨Z3801,Z7227,Z3801,Z3801⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4154 u84 84),(R (R Z7388 u104 104) u108 108),(R u65 Z70 65)⟩,⟨Z1098,(R (R Z5150 u48 48) u84 84),Z1098,Z1098⟩,⟨Z2151,(R (R Z5661 u38 38) u102 102),Z2151,Z2151⟩,⟨Z3104,Z6524,Z3104,Z3104⟩⟩,⟨⟨(R u7 Z337 7),(R Z4500 u117 117),(R (R Z7593 u28 28) u108 108),(R u7 Z337 7)⟩,⟨Z1355,(R (R Z5265 u38 38) u102 102),Z1355,Z1355⟩,⟨(R u126 Z2377 126),(R (R (R Z5743 u38 38) u102 102) u117 117),(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3413,(R Z6835 u108 108),Z3413,Z3413⟩⟩,⟨⟨(R (R (R u76 Z598 76) u80 80) u108 108),(R Z4915 u84 84),(R (R Z7746 u28 28) u52 52),(R (R (R u76 Z598 76) u80 80) u108 108)⟩,⟨(R u1 Z1672 1),(R Z5474 u48 48),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2648,(R Z5918 u31 31),Z2648,Z2648⟩,⟨Z3644,(R Z7003 u31 31),Z3644,Z3644⟩⟩,⟨⟨(R u1 Z828 1),(R (R Z5009 u38 38) u102 102),(R (R Z7845 u104 104) u108 108),(R u1 Z828 1)⟩,⟨Z1836,(R (R (R Z5568 u48 48) u93 93) u117 117),Z1836,Z1836⟩,⟨(R (R (R Z2875 u87 87) u117 117) u127 127),Z6252,(R (R (R Z2875 u87 87) u117 117) u127 127),(R (R (R Z2875 u87 87) u117 117) u127 127)⟩,⟨Z3840,(R (R Z7261 u31 31) u108 108),Z3840,Z3840⟩⟩⟩,⟨⟨⟨(R Z166 u12 12),Z4223,(R (R (R Z7444 u28 28) u31 31) u80 80),(R Z166 u12 12)⟩,⟨(R Z1127 u94 94),(R Z5181 u84 84),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z2198,Z5682,Z2198,Z2198⟩,⟨(R u126 Z3201 126),(R Z6580 u31 31),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R u1 Z405 1),(R (R Z4548 u38 38) u102 102),(R Z7641 u52 52),(R u1 Z405 1)⟩,⟨Z1391,(R (R Z5294 u48 48) u117 117),Z1391,Z1391⟩,⟨(R Z2450 u127 127),(R Z5768 u48 48),(R Z2450 u127 127),(R Z2450 u127 127)⟩,⟨Z3469,(R Z6861 u52 52),Z3469,Z3469⟩⟩,⟨⟨(R Z650 u93 93),(R Z4952 u93 93),(R (R (R Z7764 u28 28) u52 52) u108 108),(R Z650 u93 93)⟩,⟨Z1726,(R Z5509 u93 93),Z1726,Z1726⟩,⟨Z2695,(R Z6012 u104 104),Z2695,Z2695⟩,⟨Z3706,(R (R Z7072 u28 28) u80 80),Z3706,Z3706⟩⟩,⟨⟨(R u90 Z907 90),(R Z5032 u117 117),(R u90 Z907 90),(R u90 Z907 90)⟩,⟨Z1908,(R Z5594 u117 117),Z1908,Z1908⟩,⟨(R Z2928 u104 104),(R (R Z6316 u31 31) u80 80),(R Z2928 u104 104),(R Z2928 u104 104)⟩,⟨Z3877,(R Z7286 u104 104),Z3877,Z3877⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3882,(R Z7292 u52 52),(R u1 Z5 1)⟩,⟨Z917,(R (R Z5038 u48 48) u117 117),Z917,Z917⟩,⟨Z1977,(R (R Z5600 u38 38) u102 102),Z1977,Z1977⟩,⟨(R u57 Z2939 57),(R (R Z6344 u52 52) u80 80),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z194,Z4247,(R (R (R Z7456 u31 31) u80 80) u104 104),Z194⟩,⟨(R u7 Z1141 7),(R (R Z5188 u84 84) u117 117),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2228,(R Z5688 u48 48),Z2228,Z2228⟩,⟨(R (R u63 (R (R Z3233 u31 31) u61 61) 63) u64 64),(R Z6600 u31 31),(R (R u63 (R (R Z3233 u31 31) u61 61) 63) u64 64),(R (R u63 (R (R Z3233 u31 31) u61 61) 63) u64 64)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4576 u117 117),(R Z7649 u28 28),(R u65 Z424 65)⟩,⟨(R u76 Z1426 76),Z5305,(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨(R (R (R Z2502 u80 80) u104 104) u108 108),(R Z5775 u117 117),(R (R (R Z2502 u80 80) u104 104) u108 108),(R (R (R Z2502 u80 80) u104 104) u108 108)⟩,⟨Z3475,(R Z6870 u108 108),Z3475,Z3475⟩⟩,⟨⟨Z656,Z4957,(R (R Z7772 u31 31) u108 108),Z656⟩,⟨Z1741,(R (R Z5514 u48 48) u93 93),Z1741,Z1741⟩,⟨Z2704,Z6032,Z2704,Z2704⟩,⟨Z3713,Z7111,Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z4071,Z7336,(R u65 Z26 65)⟩,⟨Z971,(R Z5070 u84 84),Z971,Z971⟩,⟨(R u71 Z2023 71),Z5620,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R (R u121 Z2964 121) u122 122),(R Z6409 u28 28),(R (R u121 Z2964 121) u122 122),(R (R u121 Z2964 121) u122 122)⟩⟩,⟨⟨Z290,(R Z4399 u93 93),(R (R Z7488 u52 52) u80 80),Z290⟩,⟨Z1208,(R Z5229 u93 93),Z1208,Z1208⟩,⟨(R (R Z2264 u12 12) u48 48),(R (R (R Z5710 u38 38) u48 48) u102 102),(R (R Z2264 u12 12) u48 48),(R (R Z2264 u12 12) u48 48)⟩,⟨Z3324,(R Z6712 u52 52),Z3324,Z3324⟩⟩,⟨⟨(R u90 (R u76 Z480 76) 90),(R Z4651 u48 48),(R (R Z7695 u28 28) u52 52),(R u90 (R u76 Z480 76) 90)⟩,⟨(R u62 Z1510 62),Z5438,(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨Z2560,Z5814,Z2560,Z2560⟩,⟨Z3531,Z6916,Z3531,Z3531⟩⟩,⟨⟨Z705,Z4979,(R (R Z7808 u104 104) u108 108),Z705⟩,⟨Z1788,(R (R (R Z5532 u38 38) u93 93) u102 102),Z1788,Z1788⟩,⟨(R Z2745 u61 61),Z6108,(R Z2745 u61 61),(R Z2745 u61 61)⟩,⟨Z3757,(R Z7184 u108 108),Z3757,Z3757⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4110,(R (R Z7368 u31 31) u52 52),(R u1 Z42 1)⟩,⟨(R (R (R Z1073 u87 87) u93 93) u117 117),(R (R Z5134 u84 84) u117 117),(R (R (R Z1073 u87 87) u93 93) u117 117),(R (R (R Z1073 u87 87) u93 93) u117 117)⟩,⟨(R u121 Z2119 121),(R Z5647 u117 117),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u121 Z3048 121),Z6484,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u71 Z320 71),(R Z4455 u117 117),(R Z7568 u28 28),(R u71 Z320 71)⟩,⟨(R u121 Z1277 121),Z5248,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2336,(R (R (R Z5728 u38 38) u102 102) u117 117),Z2336,Z2336⟩,⟨Z3373,(R Z6809 u31 31),Z3373,Z3373⟩⟩,⟨⟨Z535,(R Z4716 u117 117),(R (R Z7735 u28 28) u31 31),Z535⟩,⟨Z1641,(R (R Z5458 u38 38) u102 102),Z1641,Z1641⟩,⟨Z2632,(R Z5845 u48 48),Z2632,Z2632⟩,⟨Z3613,(R Z6973 u31 31),Z3613,Z3613⟩⟩,⟨⟨(R Z779 u12 12),Z4997,(R Z7829 u108 108),(R Z779 u12 12)⟩,⟨Z1817,(R (R Z5555 u93 93) u117 117),Z1817,Z1817⟩,⟨(R u63 Z2833 63),Z6204,(R u63 Z2833 63),(R u63 Z2833 63)⟩,⟨Z3809,(R Z7244 u108 108),Z3809,Z3809⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4178 u84 84),(R Z7411 u80 80),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1103,(R Z5159 u84 84),Z1103,Z1103⟩,⟨Z2180,(R Z5668 u117 117),Z2180,Z2180⟩,⟨(R (R Z3121 u108 108) u122 122),(R Z6544 u28 28),(R (R Z3121 u108 108) u122 122),(R (R Z3121 u108 108) u122 122)⟩⟩,⟨⟨(R u7 Z342 7),(R (R (R Z4528 u38 38) u48 48) u102 102),(R Z7599 u31 31),(R u7 Z342 7)⟩,⟨Z1372,(R Z5273 u117 117),Z1372,Z1372⟩,⟨(R u126 Z2393 126),Z5753,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3427,(R (R Z6843 u28 28) u104 104),Z3427,Z3427⟩⟩,⟨⟨Z609,Z4925,(R Z7751 u28 28),Z609⟩,⟨(R u65 Z1694 65),Z5483,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2656,(R Z5972 u80 80),Z2656,Z2656⟩,⟨Z3661,(R Z7018 u108 108),Z3661,Z3661⟩⟩,⟨⟨(R u65 Z849 65),Z5016,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R (R Z1865 u104 104) u108 108),(R Z5578 u93 93),(R (R Z1865 u104 104) u108 108),(R (R Z1865 u104 104) u108 108)⟩,⟨(R (R Z2899 u52 52) u64 64),Z6272,(R (R Z2899 u52 52) u64 64),(R (R Z2899 u52 52) u64 64)⟩,⟨Z3860,(R Z7268 u108 108),Z3860,Z3860⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3939,(R Z7300 u80 80),(R u1 Z12 1)⟩,⟨Z926,Z5044,Z926,Z926⟩,⟨(R u7 Z1987 7),(R (R (R Z5604 u38 38) u102 102) u117 117),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u57 Z2947 57),Z6357,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z4327 u38 38) u102 102),(R (R Z7466 u52 52) u80 80),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1187,Z5210,Z1187,Z1187⟩,⟨Z2234,Z5693,Z2234,Z2234⟩,⟨(R u126 Z3302 126),(R Z6648 u52 52),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R u65 Z431 65),Z4590,(R Z7668 u104 104),(R u65 Z431 65)⟩,⟨(R u90 Z1433 90),(R Z5418 u93 93),(R u90 Z1433 90),(R u90 Z1433 90)⟩,⟨(R (R (R Z2506 u80 80) u104 104) u108 108),(R Z5783 u117 117),(R (R (R Z2506 u80 80) u104 104) u108 108),(R (R (R Z2506 u80 80) u104 104) u108 108)⟩,⟨Z3501,(R (R Z6879 u52 52) u108 108),Z3501,Z3501⟩⟩,⟨⟨Z667,(R Z4966 u93 93),(R Z7779 u31 31),Z667⟩,⟨Z1754,(R Z5518 u93 93),Z1754,Z1754⟩,⟨(R Z2716 u84 84),Z6048,(R Z2716 u84 84),(R Z2716 u84 84)⟩,⟨Z3727,(R Z7137 u31 31),Z3727,Z3727⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4083,Z7342,(R u65 Z30 65)⟩,⟨(R (R Z992 u28 28) u52 52),(R (R Z5107 u84 84) u93 93),(R (R Z992 u28 28) u52 52),(R (R Z992 u28 28) u52 52)⟩,⟨(R (R Z2052 u38 38) u48 48),(R Z5625 u48 48),(R (R Z2052 u38 38) u48 48),(R (R Z2052 u38 38) u48 48)⟩,⟨Z3018,Z6428,Z3018,Z3018⟩⟩,⟨⟨(R Z297 u102 102),(R Z4412 u93 93),(R Z7499 u52 52),(R Z297 u102 102)⟩,⟨Z1228,(R Z5233 u93 93),Z1228,Z1228⟩,⟨Z2302,(R (R Z5714 u38 38) u102 102),Z2302,Z2302⟩,⟨Z3333,Z6757,Z3333,Z3333⟩⟩,⟨⟨(R u90 Z485 90),(R Z4666 u48 48),(R Z7714 u108 108),(R u90 Z485 90)⟩,⟨Z1585,Z5444,Z1585,Z1585⟩,⟨Z2585,(R Z5821 u48 48),Z2585,Z2585⟩,⟨Z3548,Z6926,Z3548,Z3548⟩⟩,⟨⟨(R u7 Z716 7),Z4983,(R (R Z7813 u52 52) u108 108),(R u7 Z716 7)⟩,⟨Z1792,(R (R (R Z5536 u38 38) u93 93) u102 102),Z1792,Z1792⟩,⟨(R u62 Z2781 62),(R Z6136 u31 31),(R u62 Z2781 62),(R u62 Z2781 62)⟩,⟨Z3778,(R (R Z7197 u80 80) u104 104),Z3778,Z3778⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4114,(R Z7375 u52 52),(R u65 Z63 65)⟩,⟨Z1077,(R (R (R Z5140 u38 38) u84 84) u102 102),Z1077,Z1077⟩,⟨(R u121 Z2126 121),(R (R Z5654 u38 38) u102 102),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R Z3069 u127 127),(R Z6496 u28 28),(R Z3069 u127 127),(R Z3069 u127 127)⟩⟩,⟨⟨(R u71 Z327 71),Z4464,(R Z7584 u108 108),(R u71 Z327 71)⟩,⟨(R u90 Z1328 90),(R (R Z5258 u38 38) u102 102),(R u90 Z1328 90),(R u90 Z1328 90)⟩,⟨Z2346,(R (R (R Z5733 u38 38) u48 48) u102 102),Z2346,Z2346⟩,⟨Z3382,(R Z6814 u108 108),Z3382,Z3382⟩⟩,⟨⟨(R u76 Z580 76),(R (R Z4907 u84 84) u93 93),(R (R (R Z7739 u28 28) u31 31) u52 52),(R u76 Z580 76)⟩,⟨(R (R Z1655 u80 80) u94 94),Z5464,(R (R Z1655 u80 80) u94 94),(R (R Z1655 u80 80) u94 94)⟩,⟨Z2640,(R Z5858 u117 117),Z2640,Z2640⟩,⟨Z3617,(R Z6990 u52 52),Z3617,Z3617⟩⟩,⟨⟨(R (R Z783 u12 12) u48 48),(R (R Z5002 u38 38) u102 102),(R (R Z7835 u52 52) u104 104),(R (R Z783 u12 12) u48 48)⟩,⟨Z1822,(R Z5560 u93 93),Z1822,Z1822⟩,⟨Z2838,Z6224,Z2838,Z2838⟩,⟨Z3828,(R Z7250 u28 28),Z3828,Z3828⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4184 u84 84),(R Z7417 u80 80),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1114,(R Z5167 u84 84),Z1114,Z1114⟩,⟨(R Z2187 u122 122),(R Z5673 u48 48),(R Z2187 u122 122),(R Z2187 u122 122)⟩,⟨(R u62 Z3191 62),(R Z6560 u28 28),(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨(R u71 Z363 71),(R (R (R Z4539 u38 38) u102 102) u117 117),(R Z7621 u52 52),(R u71 Z363 71)⟩,⟨Z1378,(R Z5281 u117 117),Z1378,Z1378⟩,⟨(R u63 Z2415 63),Z5758,(R u63 Z2415 63),(R u63 Z2415 63)⟩,⟨Z3443,(R Z6847 u28 28),Z3443,Z3443⟩⟩,⟨⟨Z620,Z4929,(R (R Z7755 u28 28) u108 108),Z620⟩,⟨(R u65 Z1701 65),(R Z5489 u48 48),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2661,Z5988,Z2661,Z2661⟩,⟨Z3668,(R (R Z7029 u52 52) u104 104),Z3668,Z3668⟩⟩,⟨⟨(R u65 Z856 65),Z5023,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R (R Z1870 u104 104) u108 108),(R Z5584 u93 93),(R (R Z1870 u104 104) u108 108),(R (R Z1870 u104 104) u108 108)⟩,⟨Z2911,(R Z6288 u52 52),Z2911,Z2911⟩,⟨Z3864,(R Z7273 u104 104),Z3864,Z3864⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3967,(R Z7306 u80 80),(R u1 Z17 1)⟩,⟨Z942,Z5054,Z942,Z942⟩,⟨(R u7 Z1995 7),Z5609,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u121 Z2956 121),Z6372,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4344 u48 48),(R (R Z7472 u52 52) u80 80),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1195,(R Z5218 u117 117),Z1195,Z1195⟩,⟨(R Z2238 u108 108),(R Z5698 u117 117),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u126 Z3306 126),Z6672,(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R Z462 u12 12),(R Z4608 u117 117),(R Z7673 u104 104),(R Z462 u12 12)⟩,⟨Z1464,(R Z5423 u93 93),Z1464,Z1464⟩,⟨(R u57 Z2515 57),Z5790,(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3512,(R Z6892 u31 31),Z3512,Z3512⟩⟩,⟨⟨Z683,(R Z4970 u93 93),(R (R Z7791 u31 31) u108 108),Z683⟩,⟨(R Z1761 u102 102),(R Z5523 u93 93),(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨Z2726,Z6060,Z2726,Z2726⟩,⟨Z3735,(R Z7153 u104 104),Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4091,(R Z7351 u52 52),(R u65 Z34 65)⟩,⟨Z1032,(R (R (R Z5116 u38 38) u84 84) u102 102),Z1032,Z1032⟩,⟨Z2083,Z5629,Z2083,Z2083⟩,⟨(R u57 Z3022 57),Z6448,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u7 Z306 7),(R (R Z4426 u38 38) u102 102),(R Z7520 u52 52),(R u7 Z306 7)⟩,⟨(R (R Z1233 u84 84) u87 87),Z5238,(R (R Z1233 u84 84) u87 87),(R (R Z1233 u84 84) u87 87)⟩,⟨(R Z2318 u61 61),(R (R Z5719 u38 38) u102 102),(R Z2318 u61 61),(R Z2318 u61 61)⟩,⟨Z3341,(R Z6796 u28 28),Z3341,Z3341⟩⟩,⟨⟨(R Z515 u12 12),(R Z4680 u117 117),(R (R Z7723 u104 104) u108 108),(R Z515 u12 12)⟩,⟨(R (R Z1604 u87 87) u127 127),Z5448,(R (R Z1604 u87 87) u127 127),(R (R Z1604 u87 87) u127 127)⟩,⟨Z2602,(R Z5833 u117 117),Z2602,Z2602⟩,⟨Z3575,(R (R Z6936 u28 28) u80 80),Z3575,Z3575⟩⟩,⟨⟨(R u71 Z745 71),Z4988,Z7820,(R u71 Z745 71)⟩,⟨Z1797,(R (R (R Z5540 u38 38) u93 93) u102 102),Z1797,Z1797⟩,⟨(R u126 Z2809 126),Z6172,(R u126 Z2809 126),(R u126 Z2809 126)⟩,⟨Z3784,(R Z7201 u80 80),Z3784,Z3784⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4142 u84 84),(R Z7381 u52 52),(R u65 Z67 65)⟩,⟨Z1088,(R (R (R Z5145 u38 38) u84 84) u102 102),Z1088,Z1088⟩,⟨Z2141,(R (R Z5658 u38 38) u102 102),Z2141,Z2141⟩,⟨(R (R Z3094 u28 28) u64 64),Z6512,(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨Z334,(R Z4488 u48 48),(R Z7590 u28 28),Z334⟩,⟨(R (R (R u90 Z1339 90) u94 94) u122 122),(R (R Z5262 u38 38) u102 102),(R (R (R u90 Z1339 90) u94 94) u122 122),(R (R (R u90 Z1339 90) u94 94) u122 122)⟩,⟨(R u62 Z2358 62),(R (R (R Z5739 u38 38) u102 102) u117 117),(R u62 Z2358 62),(R u62 Z2358 62)⟩,⟨Z3388,(R Z6829 u28 28),Z3388,Z3388⟩⟩,⟨⟨(R (R (R u76 Z595 76) u80 80) u108 108),(R Z4912 u84 84),(R (R Z7743 u28 28) u104 104),(R (R (R u76 Z595 76) u80 80) u108 108)⟩,⟨(R u1 Z1663 1),Z5470,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2645,Z5866,Z2645,Z2645⟩,⟨Z3635,(R (R Z6996 u28 28) u104 104),Z3635,Z3635⟩⟩,⟨⟨(R u1 Z817 1),(R (R Z5006 u38 38) u102 102),(R Z7842 u52 52),(R u1 Z817 1)⟩,⟨Z1829,(R Z5564 u93 93),Z1829,Z1829⟩,⟨Z2857,Z6240,Z2857,Z2857⟩,⟨Z3835,(R Z7257 u31 31),Z3835,Z3835⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),(R (R Z4211 u38 38) u102 102),(R Z7437 u80 80),(R Z162 u12 12)⟩,⟨(R Z1123 u94 94),(R (R Z5172 u48 48) u84 84),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z2194,Z5678,Z2194,Z2194⟩,⟨(R u126 Z3195 126),(R Z6568 u28 28),(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4544 u38 38) u102 102),(R Z7634 u31 31),(R u1 Z389 1)⟩,⟨Z1386,(R Z5288 u117 117),Z1386,Z1386⟩,⟨Z2432,Z5763,Z2432,Z2432⟩,⟨Z3455,Z6856,Z3455,Z3455⟩⟩,⟨⟨(R Z646 u93 93),(R Z4933 u117 117),(R (R (R Z7761 u28 28) u52 52) u104 104),(R Z646 u93 93)⟩,⟨Z1712,Z5501,Z1712,Z1712⟩,⟨Z2665,Z6001,Z2665,Z2665⟩,⟨Z3691,(R Z7051 u52 52),Z3691,Z3691⟩⟩,⟨⟨(R u90 Z895 90),(R Z5029 u48 48),(R u90 Z895 90),(R u90 Z895 90)⟩,⟨(R Z1894 u38 38),Z5590,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R Z2925 u104 104),(R Z6304 u80 80),(R Z2925 u104 104),(R Z2925 u104 104)⟩,⟨Z3874,(R (R Z7283 u104 104) u108 108),Z3874,Z3874⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4056,(R Z7327 u104 104),(R u65 Z21 65)⟩,⟨(R (R Z966 u84 84) u87 87),(R Z5064 u84 84),(R (R Z966 u84 84) u87 87),(R (R Z966 u84 84) u87 87)⟩,⟨(R u71 Z2018 71),Z5614,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u121 Z2960 121),(R Z6396 u52 52),(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R Z270 u38 38),(R Z4374 u93 93),(R (R Z7480 u80 80) u104 104),(R Z270 u38 38)⟩,⟨Z1203,(R (R (R Z5224 u38 38) u93 93) u102 102),Z1203,Z1203⟩,⟨Z2244,(R Z5703 u117 117),Z2244,Z2244⟩,⟨Z3319,(R Z6688 u104 104),Z3319,Z3319⟩⟩,⟨⟨Z473,(R Z4633 u117 117),(R (R Z7688 u28 28) u31 31),Z473⟩,⟨(R Z1472 u61 61),Z5431,(R Z1472 u61 61),(R Z1472 u61 61)⟩,⟨(R u121 Z2542 121),(R (R Z5798 u48 48) u117 117),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3521,Z6910,Z3521,Z3521⟩⟩,⟨⟨(R (R Z701 u80 80) u94 94),(R Z4974 u93 93),(R Z7799 u108 108),(R (R Z701 u80 80) u94 94)⟩,⟨Z1765,(R Z5527 u93 93),Z1765,Z1765⟩,⟨(R Z2740 u61 61),Z6080,(R Z2740 u61 61),(R Z2740 u61 61)⟩,⟨Z3742,(R (R Z7168 u52 52) u108 108),Z3742,Z3742⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4099,(R (R Z7360 u28 28) u52 52),(R u1 Z38 1)⟩,⟨Z1046,(R (R Z5123 u84 84) u117 117),Z1046,Z1046⟩,⟨Z2105,(R Z5639 u117 117),Z2105,Z2105⟩,⟨(R u57 Z3032 57),Z6464,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u7 Z316 7),Z4432,(R Z7547 u104 104),(R u7 Z316 7)⟩,⟨(R u121 (R u90 Z1265 90) 121),(R Z5243 u117 117),(R u121 (R u90 Z1265 90) 121),(R u121 (R u90 Z1265 90) 121)⟩,⟨Z2323,(R (R Z5723 u38 38) u102 102),Z2323,Z2323⟩,⟨Z3355,(R Z6804 u52 52),Z3355,Z3355⟩⟩,⟨⟨(R u76 Z523 76),Z4687,(R Z7729 u108 108),(R u76 Z523 76)⟩,⟨(R (R (R Z1628 u28 28) u31 31) u64 64),(R (R Z5454 u38 38) u102 102),(R (R (R Z1628 u28 28) u31 31) u64 64),(R (R (R Z1628 u28 28) u31 31) u64 64)⟩,⟨(R Z2610 u122 122),(R Z5840 u48 48),(R Z2610 u122 122),(R Z2610 u122 122)⟩,⟨Z3593,(R Z6957 u52 52),Z3593,Z3593⟩⟩,⟨⟨(R u71 Z751 71),Z4993,(R Z7824 u104 104),(R u71 Z751 71)⟩,⟨Z1813,(R Z5548 u93 93),Z1813,Z1813⟩,⟨Z2826,Z6188,Z2826,Z2826⟩,⟨Z3803,(R Z7236 u52 52),Z3803,Z3803⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4162 u48 48) u84 84),(R Z7389 u104 104),(R u65 Z71 65)⟩,⟨Z1099,(R Z5151 u84 84),Z1099,Z1099⟩,⟨Z2157,Z5664,Z2157,Z2157⟩,⟨Z3115,(R Z6528 u52 52),Z3115,Z3115⟩⟩,⟨⟨(R u7 Z338 7),Z4502,(R Z7594 u28 28),(R u7 Z338 7)⟩,⟨(R (R Z1363 u28 28) u31 31),(R (R Z5266 u38 38) u102 102),(R (R Z1363 u28 28) u31 31),(R (R Z1363 u28 28) u31 31)⟩,⟨(R u126 Z2380 126),(R (R Z5745 u38 38) u102 102),(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3415,(R Z6837 u52 52),Z3415,Z3415⟩⟩,⟨⟨Z599,(R Z4918 u84 84),(R Z7747 u28 28),Z599⟩,⟨(R u1 Z1677 1),Z5476,(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨Z2649,Z5956,Z2649,Z2649⟩,⟨Z3645,(R (R Z7007 u31 31) u52 52),Z3645,Z3645⟩⟩,⟨⟨(R u65 Z840 65),(R (R Z5010 u38 38) u102 102),(R Z7847 u104 104),(R u65 Z840 65)⟩,⟨Z1847,(R (R Z5569 u48 48) u93 93),Z1847,Z1847⟩,⟨(R (R Z2876 u87 87) u127 127),(R Z6256 u28 28),(R (R Z2876 u87 87) u127 127),(R (R Z2876 u87 87) u127 127)⟩,⟨Z3841,(R Z7262 u31 31),Z3841,Z3841⟩⟩⟩,⟨⟨⟨(R u76 Z178 76),Z4224,(R (R Z7446 u28 28) u80 80),(R u76 Z178 76)⟩,⟨(R Z1128 u94 94),(R (R Z5183 u84 84) u117 117),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z2207,(R Z5683 u117 117),Z2207,Z2207⟩,⟨(R u126 Z3202 126),(R (R Z6584 u31 31) u104 104),(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨(R u65 Z415 65),Z4554,(R (R Z7643 u28 28) u31 31),(R u65 Z415 65)⟩,⟨Z1393,(R Z5295 u48 48),Z1393,Z1393⟩,⟨(R Z2451 u127 127),(R Z5769 u48 48),(R Z2451 u127 127),(R Z2451 u127 127)⟩,⟨Z3470,(R Z6864 u104 104),Z3470,Z3470⟩⟩,⟨⟨(R Z651 u93 93),Z4953,(R (R Z7765 u28 28) u108 108),(R Z651 u93 93)⟩,⟨Z1732,(R (R (R Z5510 u38 38) u93 93) u102 102),Z1732,Z1732⟩,⟨Z2697,(R Z6016 u108 108),Z2697,Z2697⟩,⟨Z3707,(R (R Z7073 u31 31) u80 80),Z3707,Z3707⟩⟩,⟨⟨(R u90 Z908 90),Z5033,(R u90 Z908 90),(R u90 Z908 90)⟩,⟨(R (R Z1920 u102 102) u117 117),Z5595,(R (R Z1920 u102 102) u117 117),(R (R Z1920 u102 102) u117 117)⟩,⟨(R Z2929 u104 104),(R Z6324 u80 80),(R Z2929 u104 104),(R Z2929 u104 104)⟩,⟨Z3878,(R Z7287 u108 108),Z3878,Z3878⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3883,(R Z7296 u80 80),(R u1 Z6 1)⟩,⟨Z919,(R Z5040 u48 48),Z919,Z919⟩,⟨(R u7 Z1981 7),(R (R (R Z5601 u38 38) u48 48) u102 102),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u57 Z2940 57),(R Z6348 u80 80),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z4248,(R Z7461 u80 80),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u7 Z1145 7),(R Z5190 u84 84),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2230,(R (R Z5689 u48 48) u117 117),Z2230,Z2230⟩,⟨(R (R u63 (R (R Z3234 u31 31) u61 61) 63) u64 64),Z6632,(R (R u63 (R (R Z3234 u31 31) u61 61) 63) u64 64),(R (R u63 (R (R Z3234 u31 31) u61 61) 63) u64 64)⟩⟩,⟨⟨(R u65 Z427 65),Z4580,(R (R Z7650 u28 28) u52 52),(R u65 Z427 65)⟩,⟨Z1427,(R Z5307 u117 117),Z1427,Z1427⟩,⟨(R (R Z2503 u80 80) u108 108),Z5776,(R (R Z2503 u80 80) u108 108),(R (R Z2503 u80 80) u108 108)⟩,⟨Z3488,(R (R Z6874 u104 104) u108 108),Z3488,Z3488⟩⟩,⟨⟨Z657,Z4958,(R (R Z7774 u31 31) u52 52),Z657⟩,⟨Z1746,(R Z5515 u93 93),Z1746,Z1746⟩,⟨Z2706,Z6036,Z2706,Z2706⟩,⟨Z3716,Z7121,Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4072,(R Z7338 u104 104),(R u65 Z27 65)⟩,⟨Z973,(R Z5071 u84 84),Z973,Z973⟩,⟨(R Z2024 u104 104),(R Z5621 u117 117),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u62 (R u57 Z2966 57) 62),(R Z6412 u28 28),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨Z294,(R (R Z4407 u93 93) u117 117),Z7490,Z294⟩,⟨Z1222,(R Z5230 u93 93),Z1222,Z1222⟩,⟨(R (R Z2267 u12 12) u48 48),(R (R Z5711 u38 38) u102 102),(R (R Z2267 u12 12) u48 48),(R (R Z2267 u12 12) u48 48)⟩,⟨Z3326,Z6741,Z3326,Z3326⟩⟩,⟨⟨(R u76 Z481 76),(R (R Z4659 u48 48) u117 117),(R (R Z7701 u31 31) u108 108),(R u76 Z481 76)⟩,⟨(R u62 Z1515 62),(R Z5439 u117 117),(R u62 Z1515 62),(R u62 Z1515 62)⟩,⟨Z2566,(R Z5817 u48 48),Z2566,Z2566⟩,⟨Z3534,Z6920,Z3534,Z3534⟩⟩,⟨⟨(R u7 Z707 7),(R (R Z4980 u38 38) u102 102),(R Z7809 u104 104),(R u7 Z707 7)⟩,⟨Z1789,(R (R (R Z5533 u38 38) u93 93) u102 102),Z1789,Z1789⟩,⟨Z2772,(R Z6112 u80 80),Z2772,Z2772⟩,⟨Z3763,(R Z7186 u52 52),Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4111,(R Z7369 u31 31),(R u1 Z44 1)⟩,⟨(R (R Z1074 u93 93) u117 117),(R Z5136 u84 84),(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,⟨(R u121 Z2121 121),(R Z5648 u117 117),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u121 Z3058 121),(R Z6488 u52 52),(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R u71 Z322 71),Z4459,(R Z7578 u28 28),(R u71 Z322 71)⟩,⟨(R u90 Z1316 90),(R Z5251 u48 48),(R u90 Z1316 90),(R u90 Z1316 90)⟩,⟨Z2342,(R (R Z5729 u38 38) u102 102),Z2342,Z2342⟩,⟨Z3375,Z6811,Z3375,Z3375⟩⟩,⟨⟨Z545,Z4722,(R (R (R Z7736 u28 28) u31 31) u104 104),Z545⟩,⟨Z1650,(R (R (R Z5460 u38 38) u102 102) u117 117),Z1650,Z1650⟩,⟨(R Z2634 u52 52),(R (R Z5847 u48 48) u117 117),(R Z2634 u52 52),(R Z2634 u52 52)⟩,⟨Z3614,Z6975,Z3614,Z3614⟩⟩,⟨⟨(R (R Z780 u12 12) u48 48),(R Z4998 u117 117),(R Z7832 u52 52),(R (R Z780 u12 12) u48 48)⟩,⟨Z1818,(R Z5556 u93 93),Z1818,Z1818⟩,⟨(R u63 Z2834 63),Z6208,(R u63 Z2834 63),(R u63 Z2834 63)⟩,⟨Z3823,Z7245,Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4180 u84 84),(R Z7412 u80 80),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1105,(R Z5163 u84 84),Z1105,Z1105⟩,⟨(R (R Z2183 u108 108) u122 122),Z5669,(R (R Z2183 u108 108) u122 122),(R (R Z2183 u108 108) u122 122)⟩,⟨(R (R Z3123 u108 108) u122 122),(R Z6548 u28 28),(R (R Z3123 u108 108) u122 122),(R (R Z3123 u108 108) u122 122)⟩⟩,⟨⟨(R u7 Z343 7),(R (R Z4531 u38 38) u102 102),(R Z7613 u104 104),(R u7 Z343 7)⟩,⟨Z1373,Z5274,Z1373,Z1373⟩,⟨(R Z2396 u102 102),(R Z5754 u48 48),(R Z2396 u102 102),(R Z2396 u102 102)⟩,⟨Z3428,(R (R Z6844 u28 28) u108 108),Z3428,Z3428⟩⟩,⟨⟨Z612,(R (R Z4926 u38 38) u102 102),(R (R Z7752 u28 28) u52 52),Z612⟩,⟨(R u65 Z1695 65),(R Z5484 u117 117),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2658,Z5976,Z2658,Z2658⟩,⟨Z3663,(R Z7020 u52 52),Z3663,Z3663⟩⟩,⟨⟨(R u65 Z851 65),Z5018,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R (R Z1866 u104 104) u108 108),(R Z5579 u93 93),(R (R Z1866 u104 104) u108 108),(R (R Z1866 u104 104) u108 108)⟩,⟨(R (R Z2900 u52 52) u64 64),(R Z6276 u104 104),(R (R Z2900 u52 52) u64 64),(R (R Z2900 u52 52) u64 64)⟩,⟨Z3861,Z7269,Z3861,Z3861⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z3947 u48 48),(R (R Z7302 u80 80) u104 104),(R u1 Z14 1)⟩,⟨Z938,(R Z5047 u117 117),Z938,Z938⟩,⟨(R u7 Z1990 7),(R (R Z5605 u38 38) u102 102),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R (R u57 Z2948 57) u61 61),Z6360,(R (R u57 Z2948 57) u61 61),(R (R u57 Z2948 57) u61 61)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z4328 u38 38) u102 102),(R (R Z7469 u80 80) u104 104),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1189,(R (R Z5211 u38 38) u102 102),Z1189,Z1189⟩,⟨Z2235,(R Z5694 u117 117),Z2235,Z2235⟩,⟨(R u126 Z3303 126),Z6652,(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨Z436,(R Z4594 u48 48),(R Z7669 u108 108),Z436⟩,⟨(R u90 (R u76 Z1436 76) 90),(R Z5419 u93 93),(R u90 (R u76 Z1436 76) 90),(R u90 (R u76 Z1436 76) 90)⟩,⟨Z2507,(R Z5784 u117 117),Z2507,Z2507⟩,⟨Z3503,(R Z6880 u108 108),Z3503,Z3503⟩⟩,⟨⟨Z669,(R Z4967 u93 93),(R (R Z7780 u31 31) u52 52),Z669⟩,⟨Z1758,(R Z5519 u93 93),Z1758,Z1758⟩,⟨(R Z2717 u84 84),Z6052,(R Z2717 u84 84),(R Z2717 u84 84)⟩,⟨Z3729,(R (R Z7143 u31 31) u52 52),Z3729,Z3729⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4084,Z7346,(R u65 Z31 65)⟩,⟨(R (R Z996 u28 28) u52 52),(R (R (R Z5108 u48 48) u84 84) u93 93),(R (R Z996 u28 28) u52 52),(R (R Z996 u28 28) u52 52)⟩,⟨(R Z2053 u38 38),Z5626,(R Z2053 u38 38),(R Z2053 u38 38)⟩,⟨(R u63 (R u57 Z3019 57) 63),(R Z6432 u104 104),(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩⟩,⟨⟨(R Z298 u102 102),(R Z4415 u93 93),(R Z7510 u52 52),(R Z298 u102 102)⟩,⟨(R (R Z1229 u84 84) u87 87),Z5235,(R (R Z1229 u84 84) u87 87),(R (R Z1229 u84 84) u87 87)⟩,⟨Z2308,(R (R Z5715 u38 38) u102 102),Z2308,Z2308⟩,⟨Z3335,(R Z6760 u108 108),Z3335,Z3335⟩⟩,⟨⟨(R u90 Z486 90),(R Z4667 u48 48),(R Z7716 u52 52),(R u90 Z486 90)⟩,⟨(R (R Z1600 u87 87) u93 93),Z5445,(R (R Z1600 u87 87) u93 93),(R (R Z1600 u87 87) u93 93)⟩,⟨(R Z2586 u52 52),(R Z5828 u117 117),(R Z2586 u52 52),(R Z2586 u52 52)⟩,⟨Z3550,(R Z6927 u104 104),Z3550,Z3550⟩⟩,⟨⟨(R u7 Z720 7),(R Z4984 u48 48),(R Z7814 u108 108),(R u7 Z720 7)⟩,⟨Z1793,(R (R (R Z5537 u38 38) u93 93) u102 102),Z1793,Z1793⟩,⟨(R u62 Z2783 62),Z6144,(R u62 Z2783 62),(R u62 Z2783 62)⟩,⟨Z3780,(R (R Z7198 u80 80) u108 108),Z3780,Z3780⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4115,Z7376,(R u65 Z64 65)⟩,⟨Z1079,(R (R (R (R Z5141 u38 38) u48 48) u84 84) u102 102),Z1079,Z1079⟩,⟨(R u121 Z2128 121),(R (R Z5655 u38 38) u102 102),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3071,(R Z6497 u31 31),Z3071,Z3071⟩⟩,⟨⟨(R u71 Z329 71),(R (R Z4472 u38 38) u102 102),(R Z7586 u52 52),(R u71 Z329 71)⟩,⟨(R (R (R u90 Z1336 90) u94 94) u122 122),(R (R Z5259 u38 38) u102 102),(R (R (R u90 Z1336 90) u94 94) u122 122),(R (R (R u90 Z1336 90) u94 94) u122 122)⟩,⟨Z2347,(R (R (R (R Z5734 u38 38) u48 48) u102 102) u117 117),Z2347,Z2347⟩,⟨Z3384,(R Z6816 u52 52),Z3384,Z3384⟩⟩,⟨⟨(R u76 Z586 76),(R Z4908 u84 84),(R (R Z7740 u28 28) u31 31),(R u76 Z586 76)⟩,⟨(R (R Z1656 u80 80) u94 94),Z5465,(R (R Z1656 u80 80) u94 94),(R (R Z1656 u80 80) u94 94)⟩,⟨Z2642,Z5860,Z2642,Z2642⟩,⟨Z3619,(R (R Z6992 u28 28) u31 31),Z3619,Z3619⟩⟩,⟨⟨(R (R Z784 u12 12) u48 48),(R (R Z5003 u38 38) u102 102),(R Z7836 u104 104),(R (R Z784 u12 12) u48 48)⟩,⟨Z1823,(R Z5561 u93 93),Z1823,Z1823⟩,⟨(R u63 Z2839 63),(R Z6228 u52 52),(R u63 Z2839 63),(R u63 Z2839 63)⟩,⟨Z3829,(R (R Z7253 u28 28) u108 108),Z3829,Z3829⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4195,(R (R Z7418 u80 80) u104 104),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1115,(R (R Z5168 u84 84) u117 117),Z1115,Z1115⟩,⟨(R (R Z2188 u108 108) u122 122),Z5674,(R (R Z2188 u108 108) u122 122),(R (R Z2188 u108 108) u122 122)⟩,⟨(R u62 Z3192 62),(R (R Z6561 u28 28) u52 52),(R u62 Z3192 62),(R u62 Z3192 62)⟩⟩,⟨⟨(R u71 Z366 71),(R (R (R Z4540 u38 38) u102 102) u117 117),(R (R Z7623 u104 104) u108 108),(R u71 Z366 71)⟩,⟨Z1379,Z5283,Z1379,Z1379⟩,⟨(R u63 Z2417 63),Z5759,(R u63 Z2417 63),(R u63 Z2417 63)⟩,⟨Z3445,(R Z6849 u31 31),Z3445,Z3445⟩⟩,⟨⟨Z621,(R Z4930 u48 48),(R Z7756 u28 28),Z621⟩,⟨(R u65 Z1703 65),(R (R Z5490 u48 48) u117 117),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2662,(R Z5992 u28 28),Z2662,Z2662⟩,⟨Z3670,(R (R Z7032 u52 52) u108 108),Z3670,Z3670⟩⟩,⟨⟨Z864,Z5024,Z864,Z864⟩,⟨Z1871,(R (R Z5587 u38 38) u102 102),Z1871,Z1871⟩,⟨Z2913,Z6292,Z2913,Z2913⟩,⟨Z3866,(R Z7274 u108 108),Z3866,Z3866⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4050 u84 84),Z7320,(R u1 Z18 1)⟩,⟨Z943,(R (R Z5059 u84 84) u93 93),Z943,Z943⟩,⟨(R u7 Z1996 7),(R Z5610 u48 48),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u121 Z2957 121),Z6376,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z247,Z4347,(R Z7473 u80 80),Z247⟩,⟨Z1197,Z5220,Z1197,Z1197⟩,⟨(R Z2239 u108 108),Z5699,(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨(R Z3315 u127 127),(R (R Z6676 u104 104) u108 108),(R Z3315 u127 127),(R Z3315 u127 127)⟩⟩,⟨⟨(R u90 (R u76 Z469 76) 90),Z4610,(R (R Z7678 u104 104) u108 108),(R u90 (R u76 Z469 76) 90)⟩,⟨(R (R Z1469 u31 31) u61 61),(R Z5425 u93 93),(R (R Z1469 u31 31) u61 61),(R (R Z1469 u31 31) u61 61)⟩,⟨(R u57 Z2518 57),(R Z5792 u117 117),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3515,(R Z6902 u80 80),Z3515,Z3515⟩⟩,⟨⟨Z687,(R Z4971 u93 93),(R (R (R Z7792 u31 31) u52 52) u108 108),Z687⟩,⟨Z1762,(R Z5524 u93 93),Z1762,Z1762⟩,⟨Z2729,(R Z6064 u28 28),Z2729,Z2729⟩,⟨Z3737,(R Z7154 u108 108),Z3737,Z3737⟩⟩⟩,⟨⟨⟨Z35,Z4092,(R (R Z7353 u28 28) u31 31),Z35⟩,⟨Z1038,(R Z5117 u84 84),Z1038,Z1038⟩,⟨(R u57 Z2086 57),Z5630,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u63 (R u57 Z3029 57) 63),Z6452,(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩⟩,⟨⟨(R u7 Z309 7),(R (R Z4427 u38 38) u102 102),(R (R Z7522 u28 28) u31 31),(R u7 Z309 7)⟩,⟨Z1235,Z5239,Z1235,Z1235⟩,⟨(R Z2319 u61 61),(R (R Z5720 u38 38) u102 102),(R Z2319 u61 61),(R Z2319 u61 61)⟩,⟨Z3351,Z6799,Z3351,Z3351⟩⟩,⟨⟨(R Z518 u12 12),Z4683,(R (R Z7725 u52 52) u104 104),(R Z518 u12 12)⟩,⟨(R (R (R Z1605 u87 87) u93 93) u127 127),(R Z5450 u117 117),(R (R (R Z1605 u87 87) u93 93) u127 127),(R (R (R Z1605 u87 87) u93 93) u127 127)⟩,⟨Z2605,Z5835,Z2605,Z2605⟩,⟨Z3579,(R (R Z6937 u31 31) u80 80),Z3579,Z3579⟩⟩,⟨⟨(R u71 Z746 71),Z4989,(R Z7821 u52 52),(R u71 Z746 71)⟩,⟨Z1799,(R Z5543 u93 93),Z1799,Z1799⟩,⟨(R u126 Z2813 126),(R Z6176 u80 80),(R u126 Z2813 126),(R u126 Z2813 126)⟩,⟨Z3787,Z7216,Z3787,Z3787⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R (R Z4147 u38 38) u84 84) u102 102),Z7382,(R u65 Z68 65)⟩,⟨Z1092,(R (R (R Z5146 u38 38) u84 84) u102 102),Z1092,Z1092⟩,⟨Z2147,(R (R (R Z5659 u38 38) u102 102) u117 117),Z2147,Z2147⟩,⟨(R (R (R Z3097 u28 28) u52 52) u64 64),(R Z6516 u104 104),(R (R (R Z3097 u28 28) u52 52) u64 64),(R (R (R Z3097 u28 28) u52 52) u64 64)⟩⟩,⟨⟨(R u7 Z335 7),Z4490,(R Z7591 u28 28),(R u7 Z335 7)⟩,⟨(R (R (R u90 Z1340 90) u94 94) u122 122),(R (R Z5263 u38 38) u102 102),(R (R (R u90 Z1340 90) u94 94) u122 122),(R (R (R u90 Z1340 90) u94 94) u122 122)⟩,⟨(R u62 Z2367 62),(R (R Z5740 u38 38) u102 102),(R u62 Z2367 62),(R u62 Z2367 62)⟩,⟨Z3390,Z6832,Z3390,Z3390⟩⟩,⟨⟨(R (R u76 Z596 76) u108 108),(R Z4913 u84 84),(R (R Z7744 u28 28) u108 108),(R (R u76 Z596 76) u108 108)⟩,⟨(R u1 Z1666 1),Z5471,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2646,(R Z5869 u117 117),Z2646,Z2646⟩,⟨Z3641,(R (R Z6997 u28 28) u108 108),Z3641,Z3641⟩⟩,⟨⟨(R u1 Z819 1),(R (R Z5007 u38 38) u102 102),(R (R Z7843 u104 104) u108 108),(R u1 Z819 1)⟩,⟨Z1831,(R (R Z5566 u48 48) u93 93),Z1831,Z1831⟩,⟨(R (R (R Z2873 u87 87) u117 117) u127 127),Z6244,(R (R (R Z2873 u87 87) u117 117) u127 127),(R (R (R Z2873 u87 87) u117 117) u127 127)⟩,⟨Z3837,(R Z7258 u31 31),Z3837,Z3837⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),(R (R Z4212 u38 38) u102 102),(R (R Z7442 u52 52) u80 80),(R Z163 u12 12)⟩,⟨(R Z1124 u94 94),(R (R Z5173 u48 48) u84 84),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z2196,(R Z5680 u48 48),Z2196,Z2196⟩,⟨(R u126 Z3197 126),(R Z6572 u31 31),(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4545 u38 38) u102 102),Z7636,(R u1 Z392 1)⟩,⟨Z1389,Z5289,Z1389,Z1389⟩,⟨Z2434,(R Z5764 u117 117),Z2434,Z2434⟩,⟨Z3456,(R Z6858 u104 104),Z3456,Z3456⟩⟩,⟨⟨Z647,Z4934,(R (R Z7762 u28 28) u104 104),Z647⟩,⟨Z1715,(R Z5504 u117 117),Z1715,Z1715⟩,⟨Z2693,Z6004,Z2693,Z2693⟩,⟨Z3692,(R Z7058 u28 28),Z3692,Z3692⟩⟩,⟨⟨Z897,Z5030,Z897,Z897⟩,⟨(R Z1895 u38 38),(R Z5591 u48 48),(R Z1895 u38 38),(R Z1895 u38 38)⟩,⟨Z2926,(R Z6308 u80 80),Z2926,Z2926⟩,⟨Z3875,(R Z7284 u104 104),Z3875,Z3875⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4063,Z7331,(R u65 Z22 65)⟩,⟨(R Z967 u84 84),(R Z5065 u84 84),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u71 Z2019 71),Z5615,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u121 Z2961 121),Z6400,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R Z271 u38 38),(R (R (R Z4379 u38 38) u93 93) u102 102),(R (R (R Z7481 u52 52) u80 80) u104 104),(R Z271 u38 38)⟩,⟨Z1205,(R Z5225 u93 93),Z1205,Z1205⟩,⟨Z2245,Z5705,Z2245,Z2245⟩,⟨Z3320,(R Z6700 u108 108),Z3320,Z3320⟩⟩,⟨⟨(R u90 Z476 90),(R Z4635 u117 117),(R Z7689 u28 28),(R u90 Z476 90)⟩,⟨(R (R Z1473 u31 31) u61 61),(R (R Z5432 u38 38) u102 102),(R (R Z1473 u31 31) u61 61),(R (R Z1473 u31 31) u61 61)⟩,⟨(R u121 Z2547 121),(R Z5799 u48 48),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3522,(R Z6912 u104 104),Z3522,Z3522⟩⟩,⟨⟨(R (R Z702 u80 80) u94 94),(R (R Z4975 u93 93) u117 117),(R Z7801 u52 52),(R (R Z702 u80 80) u94 94)⟩,⟨Z1770,(R (R Z5528 u93 93) u117 117),Z1770,Z1770⟩,⟨(R Z2741 u61 61),(R Z6084 u104 104),(R Z2741 u61 61),(R Z2741 u61 61)⟩,⟨Z3752,(R Z7172 u52 52),Z3752,Z3752⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4102,(R Z7364 u31 31),(R u1 Z39 1)⟩,⟨Z1047,(R Z5124 u84 84),Z1047,Z1047⟩,⟨(R u121 Z2112 121),Z5640,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u57 Z3033 57),Z6468,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u7 Z317 7),Z4434,(R Z7548 u108 108),(R u7 Z317 7)⟩,⟨(R u121 (R u90 Z1270 90) 121),Z5244,(R u121 (R u90 Z1270 90) 121),(R u121 (R u90 Z1270 90) 121)⟩,⟨Z2325,(R (R (R Z5725 u38 38) u48 48) u102 102),Z2325,Z2325⟩,⟨Z3357,Z6806,Z3357,Z3357⟩⟩,⟨⟨(R u76 Z525 76),Z4702,(R Z7732 u52 52),(R u76 Z525 76)⟩,⟨(R (R (R Z1629 u28 28) u31 31) u64 64),(R (R Z5455 u38 38) u102 102),(R (R (R Z1629 u28 28) u31 31) u64 64),(R (R (R Z1629 u28 28) u31 31) u64 64)⟩,⟨(R Z2611 u122 122),(R Z5841 u48 48),(R Z2611 u122 122),(R Z2611 u122 122)⟩,⟨Z3594,(R Z6961 u28 28),Z3594,Z3594⟩⟩,⟨⟨(R Z754 u80 80),Z4994,(R (R Z7825 u52 52) u104 104),(R Z754 u80 80)⟩,⟨Z1814,(R Z5549 u93 93),Z1814,Z1814⟩,⟨(R u63 Z2827 63),Z6192,(R u63 Z2827 63),(R u63 Z2827 63)⟩,⟨Z3805,Z7237,Z3805,Z3805⟩⟩⟩,⟨⟨⟨Z87,(R (R Z4163 u48 48) u84 84),(R (R Z7390 u52 52) u104 104),Z87⟩,⟨Z1100,(R Z5155 u84 84),Z1100,Z1100⟩,⟨Z2159,(R Z5665 u48 48),Z2159,Z2159⟩,⟨(R (R Z3118 u108 108) u122 122),Z6532,(R (R Z3118 u108 108) u122 122),(R (R Z3118 u108 108) u122 122)⟩⟩,⟨⟨(R u7 Z339 7),Z4506,(R (R Z7595 u28 28) u52 52),(R u7 Z339 7)⟩,⟨(R (R Z1364 u28 28) u31 31),Z5269,(R (R Z1364 u28 28) u31 31),(R (R Z1364 u28 28) u31 31)⟩,⟨(R u126 Z2384 126),(R (R (R Z5747 u38 38) u102 102) u117 117),(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3422,(R (R Z6839 u28 28) u31 31),Z3422,Z3422⟩⟩,⟨⟨Z603,Z4922,(R Z7748 u28 28),Z603⟩,⟨(R u1 Z1678 1),(R Z5477 u117 117),(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨Z2651,Z5960,Z2651,Z2651⟩,⟨Z3647,Z7009,Z3647,Z3647⟩⟩,⟨⟨(R u65 Z843 65),Z5012,(R (R Z7848 u52 52) u104 104),(R u65 Z843 65)⟩,⟨Z1848,(R (R Z5570 u48 48) u93 93),Z1848,Z1848⟩,⟨(R (R (R Z2877 u87 87) u117 117) u127 127),(R Z6260 u31 31),(R (R (R Z2877 u87 87) u117 117) u127 127),(R (R (R Z2877 u87 87) u117 117) u127 127)⟩,⟨Z3854,(R (R Z7263 u31 31) u52 52),Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R u76 Z182 76),(R Z4227 u48 48),(R (R Z7450 u28 28) u80 80),(R u76 Z182 76)⟩,⟨(R u7 Z1132 7),(R Z5184 u84 84),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2210,Z5684,Z2210,Z2210⟩,⟨(R u126 Z3207 126),(R (R Z6588 u31 31) u108 108),(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4562 u48 48),(R Z7644 u28 28),(R u65 Z418 65)⟩,⟨(R u90 Z1421 90),(R Z5296 u48 48),(R u90 Z1421 90),(R u90 Z1421 90)⟩,⟨(R Z2452 u127 127),(R (R Z5770 u48 48) u117 117),(R Z2452 u127 127),(R Z2452 u127 127)⟩,⟨Z3471,(R Z6865 u108 108),Z3471,Z3471⟩⟩,⟨⟨Z652,Z4954,(R (R Z7766 u28 28) u52 52),Z652⟩,⟨(R Z1734 u38 38),(R Z5511 u93 93),(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨Z2698,Z6020,Z2698,Z2698⟩,⟨Z3708,(R Z7075 u80 80),Z3708,Z3708⟩⟩,⟨⟨Z909,Z5034,Z909,Z909⟩,⟨(R (R Z1921 u102 102) u117 117),Z5596,(R (R Z1921 u102 102) u117 117),(R (R Z1921 u102 102) u117 117)⟩,⟨(R Z2930 u104 104),(R Z6328 u80 80),(R Z2930 u104 104),(R Z2930 u104 104)⟩,⟨Z3879,(R (R Z7288 u52 52) u108 108),Z3879,Z3879⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35915 ok35915)
