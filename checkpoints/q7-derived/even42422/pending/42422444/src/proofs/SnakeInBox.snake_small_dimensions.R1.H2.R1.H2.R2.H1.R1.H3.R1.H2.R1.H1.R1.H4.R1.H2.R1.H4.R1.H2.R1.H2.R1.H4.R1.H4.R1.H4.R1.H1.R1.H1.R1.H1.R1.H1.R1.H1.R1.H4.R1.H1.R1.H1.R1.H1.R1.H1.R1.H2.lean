import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s25774 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 9060728922) (lf 90117) (lf 90117)) (node (lf 11476967587) (lf 112158642454604) (lf 11476967587) (lf 11476967587)) (node (lf 53331750395977) (lf 828753600028393480) (lf 53331750395977) (lf 53331750395977)) (node (lf 2007261) (lf 828759099599880230) (lf 2007261) (lf 2007261))) (node (node (lf 106507) (lf 8456142888) (lf 106507) (lf 106507)) (node (lf 6936768500368374268044) (lf 136347495776342) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 14832738461) (lf 7305586270103599759372) (lf 14832738461) (lf 14832738461)) (node (lf 3162407) (lf 127555697705028) (lf 3162407) (lf 3162407))) (node (node (lf 10134659219) (lf 94565114265644) (lf 10134659219) (lf 10134659219)) (node (lf 1564735) (lf 1103490769752735756) (lf 1564735) (lf 1564735)) (node (lf 131407277777063) (lf 1044936278552674324) (lf 131407277777063) (lf 131407277777063)) (lf 3490139)) (node (node (lf 18143888236565) (lf 8456585268) (lf 18143888236565) (lf 18143888236565)) (node (lf 44535120453641) (lf 1103512762401538096) (lf 44535120453641) (lf 44535120453641)) (node (lf 1958118) (lf 891797393983979546) (lf 1958118) (lf 1958118)) (lf 10469212171))) (node (node (node (lf 1597573) (lf 16644104312) (lf 1597573) (lf 1597573)) (node (lf 125355869642914) (lf 112158642618444) (lf 125355869642914) (lf 125355869642914)) (node (lf 46734814781461) (lf 101164197117960) (lf 46734814781461) (lf 46734814781461)) (node (lf 3195139) (lf 972868784883269670) (lf 3195139) (lf 3195139))) (node (node (lf 95118293049477) (lf 1117009263874179112) (lf 95118293049477) (lf 95118293049477)) (node (lf 1450033) (lf 1032282) (lf 1450033) (lf 1450033)) (node (lf 141302345490649) (lf 8781415867995595816972) (lf 141302345490649) (lf 141302345490649)) (node (lf 3391797) (lf 127558248497256) (lf 3391797) (lf 3391797))) (node (node (lf 14295408787) (lf 136350985551916) (lf 14295408787) (lf 14295408787)) (node (lf 9445602264933595545776) (lf 134700241289238) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 66527500755045) (lf 7305631311597431685142) (lf 66527500755045) (lf 66527500755045)) (lf 3457383)) (node (node (lf 8117414155484147122316) (lf 1026926275271098432) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 128106595147913) (lf 16443490372) (lf 128106595147913) (lf 128106595147913)) (node (lf 111830139851395718072385586) (lf 909828290536620064) (lf 111830139851395718072385586) (lf 111830139851395718072385586)) (lf 116553870114827))) (node (node (node (lf 1409392645) (lf 864776898818342940) (lf 1409392645) (lf 1409392645)) (node (lf 26940786663433) (lf 8486511196778003169364) (lf 26940786663433) (lf 26940786663433)) (node (lf 53332287348821) (lf 999907978054778888) (lf 53332287348821) (lf 53332287348821)) (node (lf 3178765) (lf 1044936280029069354) (lf 3178765) (lf 3178765))) (node (node (lf 1187975) (lf 868392) (lf 1187975) (lf 1187975)) (node (lf 11363716796102272647188) (lf 15435907174) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 15369789603) (lf 972854491232108556) (lf 15369789603) (lf 15369789603)) (node (lf 3260741) (lf 1071984262045827140) (lf 3260741) (lf 3260741))) (node (node (lf 10134659209) (lf 116554004594740) (lf 10134659209) (lf 10134659209)) (node (lf 55531042021443) (lf 1103486373316771876) (lf 55531042021443) (lf 55531042021443)) (node (lf 136904835899593) (lf 8781442895090918227990) (lf 136904835899593) (lf 136904835899593)) (lf 3375481)) (node (node (lf 14966579351) (lf 9150539933640156676168) (lf 14966579351) (lf 14966579351)) (node (lf 113263322349706) (lf 1103512765085892696) (lf 113263322349706) (lf 113263322349706)) (node (lf 8523817079) (lf 1071944679627030560) (lf 8523817079) (lf 8523817079)) (lf 13422362631))) (node (node (node (lf 319495) (lf 123155772080156) (lf 319495) (lf 319495)) (node (lf 26941055082509) (lf 7114276950) (lf 26941055082509) (lf 26941055082509)) (node (lf 14564368585) (lf 6124985642184786214924) (lf 14564368585) (lf 14564368585)) (node (lf 3211543) (lf 972874282441408560) (lf 3211543) (lf 3211543))) (node (node (lf 5435957257) (lf 8412634126500250615852) (lf 5435957257) (lf 5435957257)) (node (lf 16711688377) (lf 134702523547656) (lf 16711688377) (lf 16711688377)) (node (lf 1099008066820260004) (lf 8781370836397368541204) (lf 1099008066820260004) (lf 1099008066820260004)) (node (lf 3375445) (lf 127558247841872) (lf 3375445) (lf 3375445))) (node (node (lf 14563942537) (lf 737332) (lf 14563942537) (lf 14563942537)) (node (lf 98531217821735768226848774) (lf 1103490771497566246) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 7315742797) (lf 7969885235038023893014) (lf 7315742797) (lf 7315742797)) (lf 3359103)) (node (node (lf 12953329821) (lf 9150611991234194735176) (lf 12953329821) (lf 12953329821)) (node (lf 1695823) (lf 693629113969360904) (lf 1695823) (lf 1695823)) (node (lf 136904835801273) (lf 7969786163542802956324) (lf 136904835801273) (lf 136904835801273)) (lf 116554273030155)))) (node (node (node (node (lf 155655) (lf 1117015861950873696) (lf 155655) (lf 155655)) (node (lf 15235113123) (lf 1008918473831350348) (lf 15235113123) (lf 15235113123)) (node (lf 12396576851988690042896) (lf 7969741112153366380552) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 1810621) (lf 855785095410728998) (lf 1810621) (lf 1810621))) (node (node (lf 1155211) (lf 954873077803057192) (lf 1155211) (lf 1155211)) (node (lf 8707709974640019669132) (lf 136347898544214) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 123160269275294) (lf 828747003226963980) (lf 123160269275294) (lf 123160269275294)) (node (lf 3326247) (lf 1044943977549987910) (lf 3326247) (lf 3326247))) (node (node (lf 14161207443) (lf 8412724198492798189612) (lf 14161207443) (lf 14161207443)) (node (lf 1581247) (lf 1103512759985618956) (lf 1581247) (lf 1581247)) (node (lf 131407143526599) (lf 1071938082557165588) (lf 131407143526599) (lf 131407143526599)) (lf 3408225)) (node (node (lf 1279039888305635348) (lf 109964048269376) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 48933703852101) (lf 134704671424600) (lf 48933703852101) (lf 48933703852101)) (node (lf 958563) (lf 828753601639006240) (lf 958563) (lf 958563)) (lf 9060401192))) (node (node (node (lf 1204363) (lf 1032203) (lf 1204363) (lf 1204363)) (node (lf 56627600613411) (lf 116554273046612) (lf 56627600613411) (lf 56627600613411)) (node (lf 12544308434414017740820) (lf 122058139828232) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 3285391) (lf 972868784883367974) (lf 3285391) (lf 3285391))) (node (node (lf 6346382602072256233604) (lf 704552) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 11215908654132681342992) (lf 126458870415456) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 1013431976714764448) (lf 7305703363693911605260) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 3522869) (lf 1044957172092174398) (lf 3522869) (lf 3522869))) (node (node (lf 14295408773) (lf 918844280247222324) (lf 14295408773) (lf 14295408773)) (node (lf 9445602263833815416992) (lf 1103509462121775126) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 66527500754985) (lf 828752501456273430) (lf 66527500754985) (lf 66527500754985)) (lf 3359083)) (node (node (lf 2214846487) (lf 105561572851776) (lf 2214846487) (lf 2214846487)) (node (lf 127556839325832) (lf 1103500669249847366) (lf 127556839325832) (lf 127556839325832)) (node (lf 2023635) (lf 891800691847757856) (lf 2023635) (lf 2023635)) (lf 1105972))) (node (node (node (lf 4630683653) (lf 109961632350236) (lf 4630683653) (lf 4630683653)) (node (lf 57727649128485) (lf 1026937270387376212) (lf 57727649128485) (lf 57727649128485)) (node (lf 66526963769431) (lf 122054918144008) (lf 66526963769431) (lf 66526963769431)) (node (lf 3326221) (lf 101166881472560) (lf 3326221) (lf 3326221))) (node (node (lf 1695883) (lf 1032232) (lf 1695883) (lf 1695883)) (node (lf 16577454265) (lf 16643981418) (lf 16577454265) (lf 16577454265)) (node (lf 59930430971973) (lf 7969885229540465754124) (lf 59930430971973) (lf 59930430971973)) (node (lf 3227975) (lf 1071965570347958342) (lf 3227975) (lf 3227975))) (node (node (lf 12416458903) (lf 14227767348) (lf 12416458903) (lf 12416458903)) (node (lf 55531042086981) (lf 134701180911652) (lf 55531042086981) (lf 55531042086981)) (node (lf 1117020816129425608) (lf 122058139942934) (lf 1117020816129425608) (lf 1117020816129425608)) (lf 3473785)) (node (node (lf 53330676293663) (lf 1026930672914841672) (lf 53330676293663) (lf 53330676293663)) (node (lf 42336231399437) (lf 5460866824533992112136) (lf 42336231399437) (lf 42336231399437)) (node (lf 8523800663) (lf 6494001601647080685604) (lf 8523800663) (lf 8523800663)) (lf 1117002667811340360))) (node (node (node (lf 1368199) (lf 10469851164) (lf 1368199) (lf 1368199)) (node (lf 11068532859376786292772) (lf 1035951066443415638) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 16711885001) (lf 7010429357724455305228) (lf 16711885001) (lf 16711885001)) (node (lf 3326231) (lf 972874282441506864) (lf 3326231) (lf 3326231))) (node (node (lf 9731940489) (lf 954857684774584364) (lf 9731940489) (lf 9731940489)) (node (lf 12819194011) (lf 134699301863432) (lf 12819194011) (lf 12819194011)) (node (lf 61029942616103) (lf 999890386673778708) (lf 61029942616103) (lf 61029942616103)) (lf 3490133)) (node (node (lf 972878685320429716) (lf 123152416636980) (lf 972878685320429716) (lf 972878685320429716)) (node (lf 927851487757353094) (lf 1103509463195516966) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 7315497005) (lf 8781559988681230073878) (lf 7315497005) (lf 7315497005)) (lf 3506559)) (node (node (lf 15100813457) (lf 136352864600136) (lf 15100813457) (lf 15100813457)) (node (lf 5302214727) (lf 720650712538939400) (lf 5302214727) (lf 5302214727)) (node (lf 9187586568371679461560) (lf 122058140057636) (lf 9187586568371679461560) (lf 9187586568371679461560)) (lf 1117009265149542484)))) (node (node (node (node (lf 286739) (lf 15436144742) (lf 286739) (lf 286739)) (node (lf 29140078370853) (lf 1026932872340865100) (lf 29140078370853) (lf 29140078370853)) (node (lf 1728595) (lf 765686708812726280) (lf 1728595) (lf 1728595)) (node (lf 1720444884832141374) (lf 101166210482214) (lf 1720444884832141374) (lf 1720444884832141374))) (node (node (lf 1155085) (lf 954875276826345512) (lf 1155085) (lf 1155085)) (node (lf 4228259887) (lf 15301640282) (lf 4228259887) (lf 4228259887)) (node (lf 53332287299617) (lf 6493992581253686394892) (lf 53332287299617) (lf 53332287299617)) (node (lf 3309867) (lf 1044946176573243466) (lf 3309867) (lf 3309867))) (node (node (lf 29139004465171) (lf 1026915280154820652) (lf 29139004465171) (lf 29139004465171)) (node (lf 35738356162593) (lf 1103486372243030036) (lf 35738356162593) (lf 35738356162593)) (node (lf 135805189808295) (lf 8781541973183208931348) (lf 135805189808295) (lf 135805189808295)) (lf 3539297)) (node (node (lf 88521223397525) (lf 954868682575216704) (lf 88521223397525) (lf 88521223397525)) (node (lf 48933166948361) (lf 134702925643838) (lf 48933166948361) (lf 48933166948361)) (node (lf 974931) (lf 8781415878990712094752) (lf 974931) (lf 974931)) (lf 1138728))) (node (node (node (lf 1597587) (lf 1026906483658653724) (lf 1597587) (lf 1597587)) (node (lf 10847144904496058220550) (lf 116555346788436) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 1098997070630109332) (lf 891787497708224520) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 3449251) (lf 1044957170481561638) (lf 3449251) (lf 3449251))) (node (node (lf 253969) (lf 123152416636968) (lf 253969) (lf 253969)) (node (lf 12886352044) (lf 136354475212896) (lf 12886352044) (lf 12886352044)) (node (lf 1153045214430691488) (lf 8781442889593360089100) (lf 1153045214430691488) (lf 1153045214430691488)) (node (lf 3408193) (lf 1044943972181000260) (lf 3408193) (lf 3408193))) (node (node (lf 1252017190627065862) (lf 109959619084340) (lf 1252017190627065862) (lf 1252017190627065862)) (node (lf 5033746499) (lf 134700912476192) (lf 5033746499) (lf 5033746499)) (node (lf 57731139051561) (lf 6494019608349008805910) (lf 57731139051561) (lf 57731139051561)) (lf 3539307)) (node (node (lf 4228112407) (lf 8265060189303468556360) (lf 4228112407) (lf 4228112407)) (node (lf 58829979623499) (lf 134705074225226) (lf 58829979623499) (lf 58829979623499)) (node (lf 991349) (lf 1044923081460056096) (lf 991349) (lf 991349)) (lf 136348770959412))) (node (node (node (lf 11074084997) (lf 116558702215196) (lf 11074084997) (lf 11074084997)) (node (lf 10994466657705893576714) (lf 126458065109076) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 66526426865737) (lf 8560262102494514708488) (lf 66526426865737) (lf 66526426865737)) (node (lf 3260687) (lf 122058140155952) (lf 3260687) (lf 3260687))) (node (node (lf 927828394321723526) (lf 11543150636) (lf 927828394321723526) (lf 927828394321723526)) (node (lf 12819161239) (lf 134699302215688) (lf 12819161239) (lf 12819161239)) (node (lf 107598678076773038304280612) (lf 999917873928011788) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3162443) (lf 1044957172629045318) (lf 3162443) (lf 3162443))) (node (node (lf 14564139159) (lf 123151745466420) (lf 14564139159) (lf 14564139159)) (node (lf 97926681115943860034904068) (lf 1071946879120293924) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 61030076604459) (lf 8781505945485701529622) (lf 61030076604459) (lf 61030076604459)) (lf 3219847)) (node (node (lf 10625612834976808796176) (lf 1117002666804428872) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 12249124497688531386436) (lf 666607516205088776) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 2023655) (lf 8560036937906308562980) (lf 2023655) (lf 2023655)) (lf 112156226453515))) (node (node (node (lf 9740205138888510980100) (lf 94564040146984) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 97318390292645) (lf 123153758814294) (lf 97318390292645) (lf 97318390292645)) (node (lf 1558312547387064346) (lf 666609716033650700) (lf 1558312547387064346) (lf 1558312547387064346)) (node (lf 3440925) (lf 972881985465417790) (lf 3440925) (lf 3440925))) (node (node (lf 11879456905) (lf 116559775957036) (lf 11879456905) (lf 11879456905)) (node (lf 12617859226) (lf 1103512759717183496) (lf 12617859226) (lf 12617859226)) (node (lf 61029808136231) (lf 828759098391920660) (lf 61029808136231) (lf 61029808136231)) (lf 3424599)) (node (node (lf 1269787) (lf 125351439925300) (lf 1269787) (lf 1269787)) (node (lf 1035941177349128326) (lf 1103509463463952426) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 1957999) (lf 8781623039076013375510) (lf 1957999) (lf 1957999)) (lf 1105931)) (node (node (lf 1335331) (lf 954875278302806092) (lf 1335331) (lf 1335331)) (node (lf 14966972619) (lf 6493992579054663139336) (lf 14966972619) (lf 14966972619)) (node (lf 1007707) (lf 1044925280483311652) (lf 1007707) (lf 1007707)) (lf 123154362794070)))) (node (node (node (node (lf 1106053) (lf 1106026) (lf 1106053) (lf 1106053)) (node (lf 55528894275589) (lf 126457528238156) (lf 55528894275589) (lf 55528894275589)) (node (lf 14295916739) (lf 7305703361494888349704) (lf 14295916739) (lf 14295916739)) (node (lf 17248821441) (lf 1071957877524906022) (lf 17248821441) (lf 17248821441))) (node (node (lf 81000834017446539126980612) (lf 116554004594728) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 7449468971) (lf 868442) (lf 7449468971) (lf 7449468971)) (node (lf 1585320401054597152) (lf 828753600296828940) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 3178801) (lf 127555697705040) (lf 3178801) (lf 3178801))) (node (node (lf 46732801122309) (lf 126455380754476) (lf 46732801122309) (lf 46732801122309)) (node (lf 106115691389105) (lf 1103472078725873686) (lf 106115691389105) (lf 106115691389105)) (node (lf 9076843046387410583718) (lf 999917874464882708) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3506533)) (node (node (lf 6936696433977169445004) (lf 12885639232) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 57729796874249) (lf 134703462531140) (lf 57729796874249) (lf 57729796874249)) (node (lf 1007667) (lf 7305703374689027883040) (lf 1007667) (lf 1007667)) (lf 11543085067))) (node (node (node (lf 872488965) (lf 774704904928591900) (lf 872488965) (lf 872488965)) (node (lf 126455045701766) (lf 1008922871206723668) (lf 126455045701766) (lf 126455045701766)) (node (lf 47834326425623) (lf 122054918045704) (lf 47834326425623) (lf 47834326425623)) (node (lf 3227913) (lf 7010555475006696325162) (lf 3227913) (lf 3227913))) (node (node (lf 647199) (lf 1117018059967332392) (lf 647199) (lf 647199)) (node (lf 3557187619) (lf 1117018059967381604) (lf 3557187619) (lf 3557187619)) (node (lf 7181492323) (lf 101164465651724) (lf 7181492323) (lf 7181492323)) (node (lf 3547567) (lf 130849266335812) (lf 3547567) (lf 3547567))) (node (node (lf 10256777031044682629126) (lf 1026932871938015284) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 14161633475) (lf 1103473179177041956) (lf 14161633475) (lf 14161633475)) (node (lf 13282196222757367775272) (lf 792716002353086486) (lf 13282196222757367775272) (lf 13282196222757367775272)) (lf 3482023)) (node (node (lf 10671579287) (lf 954873077937373256) (lf 10671579287) (lf 10671579287)) (node (lf 927853687049044106) (lf 134705744511056) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 2040053) (lf 999907979665391648) (lf 2040053) (lf 2040053)) (lf 1116998269764829248))) (node (node (node (lf 738671712145571973) (lf 10469687324) (lf 738671712145571973) (lf 738671712145571973)) (node (lf 1417261) (lf 136353669906516) (lf 1417261) (lf 1417261)) (node (lf 123709622493385) (lf 5534689831825006821388) (lf 123709622493385) (lf 123709622493385)) (node (lf 3195157) (lf 855780691592855600) (lf 3195157) (lf 3195157))) (node (node (lf 3288473613) (lf 109962706092076) (lf 3288473613) (lf 3288473613)) (node (lf 135252682408086) (lf 1103472077786349576) (lf 135252682408086) (lf 135252682408086)) (node (lf 130307766132901) (lf 999881590580625428) (lf 130307766132901) (lf 130307766132901)) (node (lf 3211601) (lf 1071978770661752906) (lf 3211601) (lf 3211601))) (node (node (lf 12416360585) (lf 704564) (lf 12416360585) (lf 12416360585)) (node (lf 56630687883331) (lf 101166210785318) (lf 56630687883331) (lf 56630687883331)) (node (lf 109412288167125515646877738) (lf 972859988790247446) (lf 109412288167125515646877738) (lf 109412288167125515646877738)) (lf 3441021)) (node (node (lf 10625756967207516209168) (lf 9150593976835685220424) (lf 10625756967207516209168) (lf 10625756967207516209168)) (node (lf 129756131049612) (lf 7305586267904576503816) (lf 129756131049612) (lf 129756131049612)) (node (lf 1693419988264583256) (lf 828759099465662500) (lf 1693419988264583256) (lf 1693419988264583256)) (lf 13690830859))) (node (node (node (lf 13490004101) (lf 1116987273641295912) (lf 13490004101) (lf 13490004101)) (node (lf 130304007577765) (lf 125352782102614) (lf 130304007577765) (lf 130304007577765)) (node (lf 15101305037) (lf 8781316788803793485836) (lf 15101305037) (lf 15101305037)) (node (lf 3211553) (lf 111063023042628) (lf 3211553) (lf 3211553))) (node (node (lf 1543675923) (lf 94565114232876) (lf 1543675923) (lf 1543675923)) (node (lf 1548445) (lf 1103472078054785036) (lf 1548445) (lf 1548445)) (node (lf 128108608643271) (lf 8781442893991406600212) (lf 128108608643271) (lf 128108608643271)) (lf 3359067)) (node (node (lf 10671595675) (lf 15435874356) (lf 10671595675) (lf 10671595675)) (node (lf 57729259987013) (lf 1103490772168654896) (lf 57729259987013) (lf 57729259987013)) (node (lf 69826438291535) (lf 7305703371390492999706) (lf 69826438291535) (lf 69826438291535)) (lf 85767678558219)) (node (node (lf 2886000675) (lf 1026932871938097228) (lf 2886000675) (lf 2886000675)) (node (lf 16040845519) (lf 7969732104954111623176) (lf 16040845519) (lf 16040845519)) (node (lf 2105581) (lf 999917875538624548) (lf 2105581) (lf 2105581)) (lf 9060565082))))) (node (node (node (node (node (lf 155653) (lf 8456454155) (lf 155653) (lf 155653)) (node (lf 15235063971) (lf 112157300310092) (lf 15235063971) (lf 15235063971)) (node (lf 53331750395921) (lf 747672309497905160) (lf 53331750395921) (lf 53331750395921)) (node (lf 2007229) (lf 7305703377987562766374) (lf 2007229) (lf 2007229))) (node (node (lf 221195) (lf 12885426216) (lf 221195) (lf 221195)) (node (lf 8707709976289488486564) (lf 8456585302) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 15034212558) (lf 7453160222693544607756) (lf 15034212558) (lf 15034212558)) (node (lf 3227943) (lf 108863999836230) (lf 3227943) (lf 3227943))) (node (node (lf 10403094675) (lf 11543461932) (lf 10403094675) (lf 10403094675)) (node (lf 69823350956079) (lf 1103500665357533196) (lf 69823350956079) (lf 69823350956079)) (node (lf 135805324288199) (lf 891794094777991188) (lf 135805324288199) (lf 135805324288199)) (lf 3539291)) (node (node (lf 18143888236557) (lf 16643981364) (lf 18143888236557) (lf 18143888236557)) (node (lf 57730333745223) (lf 16443179076) (lf 57730333745223) (lf 57730333745223)) (node (lf 1958094) (lf 999917874867535898) (lf 1958094) (lf 1958094)) (lf 10470121500))) (node (node (node (lf 1204359) (lf 16643981323) (lf 1204359) (lf 1204359)) (node (lf 1026915284114751620) (lf 136353133035596) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 48933972254741) (lf 891813890416492552) (lf 48933972254741) (lf 48933972254741)) (node (lf 3227907) (lf 891803991053746214) (lf 3227907) (lf 3227907))) (node (node (lf 112710479093893) (lf 116556688949288) (lf 112710479093893) (lf 112710479093893)) (node (lf 35737416622121) (lf 1026943867457142880) (lf 35737416622121) (lf 35737416622121)) (node (lf 123710025179297) (lf 828759097855049740) (lf 123710025179297) (lf 123710025179297)) (node (lf 3424565) (lf 130856783380590) (lf 3424565) (lf 3424565))) (node (node (lf 117108525670547) (lf 11543756844) (lf 117108525670547) (lf 117108525670547)) (node (lf 9445602264933595545760) (lf 1103490770423824406) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 57731273498697) (lf 7969714098252183502870) (lf 57731273498697) (lf 57731273498697)) (lf 3211625)) (node (node (lf 8117414157133615890572) (lf 125357211287616) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 128107668906121) (lf 134705744511044) (lf 128107668906121) (lf 128107668906121)) (node (lf 2023669) (lf 972878685319921696) (lf 2023669) (lf 2023669)) (lf 5771788299))) (node (node (node (lf 2483134469) (lf 7527172387765978988572) (lf 2483134469) (lf 2483134469)) (node (lf 57727649128487) (lf 123159530176596) (lf 57727649128487) (lf 57727649128487)) (node (lf 48934106603593) (lf 8560181037701221892104) (lf 48934106603593) (lf 48934106603593)) (node (lf 3195149) (lf 891806190077001770) (lf 3195149) (lf 3195149))) (node (node (lf 1302673) (lf 136347495776296) (lf 1302673) (lf 1302673)) (node (lf 1387172460461588500) (lf 136354877866086) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 15504007363) (lf 1044912086343778316) (lf 15504007363) (lf 15504007363)) (node (lf 3342661) (lf 972886377069412422) (lf 3342661) (lf 3342661))) (node (node (lf 12416376981) (lf 116554273030196) (lf 12416376981) (lf 12416376981)) (node (lf 46734412161093) (lf 134701180813348) (lf 46734412161093) (lf 46734412161093)) (node (lf 1117020816129425608) (lf 891813891356016662) (lf 1117020816129425608) (lf 1117020816129425608)) (lf 3408249)) (node (node (lf 14966841503) (lf 954873080621727816) (lf 14966841503) (lf 14966841503)) (node (lf 1679437) (lf 134705745477736) (lf 1679437) (lf 1679437)) (node (lf 8121147495) (lf 999917875270189088) (lf 8121147495) (lf 8121147495)) (lf 13422878792))) (node (node (node (lf 581639) (lf 1026906484061798428) (lf 581639) (lf 581639)) (node (lf 59926672416805) (lf 737366) (lf 59926672416805) (lf 59926672416805)) (node (lf 16711885013) (lf 6272559594774731063308) (lf 16711885013) (lf 16711885013)) (node (lf 3227927) (lf 1044931877553078320) (lf 3227927) (lf 3227927))) (node (node (lf 3288604689) (lf 918828889097732140) (lf 3288604689) (lf 3288604689)) (node (lf 2039993) (lf 1103486371437723656) (lf 2039993) (lf 2039993)) (node (lf 1099008067021611172) (lf 828752501322055700) (lf 1099008067021611172) (lf 1099008067021611172)) (node (lf 3391829) (lf 1071984262045827152) (lf 3391829) (lf 3391829))) (node (node (lf 14564139169) (lf 136347495645236) (lf 14564139169) (lf 14564139169)) (node (lf 98531217821735768159698950) (lf 134701315129382) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 7315742765) (lf 999907978994302998) (lf 7315742765) (lf 7315742765)) (lf 3383707)) (node (node (lf 15100813469) (lf 126457259802696) (lf 15100813469) (lf 15100813469)) (node (lf 5436465227) (lf 693629114774667272) (lf 5436465227) (lf 5436465227)) (node (lf 9445854497302812360920) (lf 8560081973902582349860) (lf 9445854497302812360920) (lf 9445854497302812360920)) (lf 1008922873824018516)))) (node (node (node (node (lf 155659) (lf 15301927012) (lf 155659) (lf 155659)) (node (lf 1017906985415508131) (lf 123158993305676) (lf 1017906985415508131) (lf 1017906985415508131)) (node (lf 12396644407632502292496) (lf 8560036922513145774088) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 1153055660864929980) (lf 101166210383910) (lf 1153055660864929980) (lf 1153055660864929980))) (node (node (lf 1269899) (lf 109956934729768) (lf 1269899) (lf 1269899)) (node (lf 8707709976289488437388) (lf 123152416637018) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 123160269275294) (lf 6493974566855176880140) (lf 123160269275294) (lf 123160269275294)) (node (lf 3162411) (lf 1071965575314260038) (lf 3162411) (lf 3162411))) (node (node (lf 14161240211) (lf 1008900881645305900) (lf 14161240211) (lf 14161240211)) (node (lf 12953575583) (lf 1103472078591655956) (lf 12953575583) (lf 12953575583)) (node (lf 127008828350631) (lf 891794095449096212) (lf 127008828350631) (lf 127008828350631)) (lf 3440993)) (node (node (lf 1279039888305635340) (lf 918839882871832640) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 57729796874309) (lf 16443490488) (lf 57729796874309) (lf 57729796874309)) (node (lf 958547) (lf 747685504442744864) (lf 958547) (lf 958547)) (lf 327687))) (node (node (node (lf 1335435) (lf 136348502573176) (lf 1335435) (lf 1335435)) (node (lf 56628003282983) (lf 1008922871206690900) (lf 56628003282983) (lf 56628003282983)) (node (lf 12544308436063486509076) (lf 1044936277747367944) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 3318163) (lf 1044926379995037734) (lf 3318163) (lf 3318163))) (node (node (lf 7526974222789667537028) (lf 8456421416) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 11215908654132681310224) (lf 15033253984) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 9445746397716005191840) (lf 7453277316283856453644) (lf 9445746397716005191840) (lf 9445746397716005191840)) (node (lf 3309887) (lf 108857020432452) (lf 3309887) (lf 3309887))) (node (node (lf 117108525670533) (lf 109957203165236) (lf 117108525670533) (lf 117108525670533)) (node (lf 1597507) (lf 1103472079396962336) (lf 1597507) (lf 1597507)) (node (lf 57731273269289) (lf 8560027923010472411158) (lf 57731273269289) (lf 57731273269289)) (lf 3391851)) (node (node (lf 4228128799) (lf 136352327729216) (lf 4228128799) (lf 4228128799)) (node (lf 1044953874296258696) (lf 134705074192454) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 1859795) (lf 87966299488288) (lf 1859795) (lf 1859795)) (lf 425995))) (node (node (node (lf 4630814725) (lf 900805695837372444) (lf 4630814725) (lf 4630814725)) (node (lf 57727112224777) (lf 125358553464916) (lf 57727112224777) (lf 57727112224777)) (node (lf 66526426882121) (lf 1044909887320621064) (lf 66526426882121) (lf 66526426882121)) (node (lf 3162383) (lf 909828291610361904) (lf 3162383) (lf 3162383))) (node (node (lf 1302663) (lf 918828887084269612) (lf 1302663) (lf 1302663)) (node (lf 12416508055) (lf 1032298) (lf 12416508055) (lf 12416508055)) (node (lf 57731139018789) (lf 8781541968785162420236) (lf 57731139018789) (lf 57731139018789)) (node (lf 3260743) (lf 999917877820325958) (lf 3260743) (lf 3260743))) (node (node (lf 14563942551) (lf 1117009263874179124) (lf 14563942551) (lf 14563942551)) (node (lf 55531042021381) (lf 1103500666968145956) (lf 55531042021381) (lf 55531042021381)) (node (lf 136355080093896) (lf 1044936278686892054) (lf 136355080093896) (lf 136355080093896)) (lf 3506553)) (node (node (lf 53328528777233) (lf 1035937872303800392) (lf 53328528777233) (lf 53328528777233)) (node (lf 59928820162629) (lf 630578719186059272) (lf 59928820162629) (lf 59928820162629)) (node (lf 7986798679) (lf 828753601907441700) (lf 7986798679) (lf 7986798679)) (lf 109960223506504))) (node (node (node (lf 1630343) (lf 85770363551772) (lf 1630343) (lf 1630343)) (node (lf 11068532859376786292748) (lf 123152416637014) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 1117015867454554312) (lf 666609715228344332) (lf 1117015867454554312) (lf 1117015867454554312)) (node (lf 3162395) (lf 999917876343930928) (lf 3162395) (lf 3162395))) (node (node (lf 10805715085) (lf 954857685043019820) (lf 10805715085) (lf 10805715085)) (node (lf 12752224426) (lf 1103500665089097736) (lf 12752224426) (lf 12752224426)) (node (lf 57731273252903) (lf 6494019607249497178132) (lf 57731273252903) (lf 57731273252903)) (lf 3539285)) (node (node (lf 972878684649324680) (lf 15033172020) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 8486430125394151096454) (lf 1103512761730449446) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 15906676941) (lf 972859988790345750) (lf 15906676941) (lf 15906676941)) (lf 3539327)) (node (node (lf 15101075617) (lf 13422805064) (lf 15101075617) (lf 15101075617)) (node (lf 7449731147) (lf 7969714090555602108424) (lf 7449731147) (lf 7449731147)) (node (lf 9445854496202495295672) (lf 1044936279626416164) (lf 9445854496202495295672) (lf 9445854496202495295672)) (lf 116557293273172)))) (node (node (node (node (lf 548883) (lf 15435874315) (lf 548883) (lf 548883)) (node (lf 55528357437477) (lf 125358016593996) (lf 55528357437477) (lf 55528357437477)) (node (lf 5839167571) (lf 999892584891760648) (lf 5839167571) (lf 5839167571)) (node (lf 1720444884832075838) (lf 972878685722574886) (lf 1720444884832075838) (lf 1720444884832075838))) (node (node (lf 42334217805837) (lf 112155958018088) (lf 42334217805837) (lf 42334217805837)) (node (lf 7449485359) (lf 125352782102618) (lf 7449485359) (lf 7449485359)) (node (lf 193520556769360) (lf 828752500785184780) (lf 193520556769360) (lf 193520556769360)) (node (lf 3391789) (lf 1071967774337515594) (lf 3391789) (lf 3391789))) (node (node (lf 46732801122323) (lf 125355869110316) (lf 46732801122323) (lf 46732801122323)) (node (lf 175926223028272) (lf 1103490770289606676) (lf 175926223028272) (lf 175926223028272)) (node (lf 9076870068535266394310) (lf 909808493958610964) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3391845)) (node (node (lf 88521223397517) (lf 1008911876090413120) (lf 88521223397517) (lf 88521223397517)) (node (lf 57729259970569) (lf 1103490773108179006) (lf 57729259970569) (lf 57729259970569)) (node (lf 974899) (lf 828759099197227040) (lf 974899) (lf 974899)) (lf 136348502523944))) (node (node (node (lf 1597603) (lf 10469310492) (lf 1597603) (lf 1597603)) (node (lf 10847144907794660253702) (lf 14227783764) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 1098999269653364884) (lf 909801896486141960) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 3383707) (lf 1071978768245833766) (lf 3383707) (lf 3383707))) (node (node (lf 647185) (lf 15033172008) (lf 647185) (lf 647185)) (node (lf 11879678096) (lf 15033417824) (lf 11879678096) (lf 11879678096)) (node (lf 6913040483) (lf 101164465553420) (lf 6913040483) (lf 6913040483)) (node (lf 3440961) (lf 1071965570347876420) (lf 3440961) (lf 3440961))) (node (node (lf 10256777031044682629126) (lf 954875276826345524) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 13624729795) (lf 1103500666699710496) (lf 13624729795) (lf 13624729795)) (node (lf 66527500509225) (lf 8781415873493153955862) (lf 66527500509225) (lf 66527500509225)) (lf 3285391)) (node (node (lf 10805829787) (lf 8412634141893413404744) (lf 10805829787) (lf 10805829787)) (node (lf 99739700883462732043010058) (lf 1103509465611436106) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 958565) (lf 1071944679626932256) (lf 958565) (lf 958565)) (lf 12886007872))) (node (node (node (lf 10000375941) (lf 9150539909450900865052) (lf 10000375941) (lf 10000375941)) (node (lf 90068884478223274941366282) (lf 14227947604) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 66526963769417) (lf 1044957168468295688) (lf 66526963769417) (lf 66526963769417)) (node (lf 3293455) (lf 1044936280431722544) (lf 3293455) (lf 3293455))) (node (node (lf 1187857) (lf 1116987273641361452) (lf 1187857) (lf 1187857)) (node (lf 16577257623) (lf 1103458883646619656) (lf 16577257623) (lf 16577257623)) (node (lf 107598678058756990325784612) (lf 1044957168736731148) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (node (lf 3195211) (lf 1071978770393317446) (lf 3195211) (lf 3195211))) (node (node (lf 10805747849) (lf 125351037157428) (lf 10805747849) (lf 10805747849)) (node (lf 1630279) (lf 1103512761596231716) (lf 1630279) (lf 1630279)) (node (lf 109412288176133265261609034) (lf 891795194289618966) (lf 109412288176133265261609034) (lf 109412288176133265261609034)) (lf 3375485)) (node (node (lf 10625756950164884652048) (lf 13422510152) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 121509793849485) (lf 7305577260705321746440) (lf 121509793849485) (lf 121509793849485)) (node (lf 2039929) (lf 8781397866791225835556) (lf 2039929) (lf 2039929)) (lf 1026932871938015243))) (node (node (node (lf 79791760605864921497911300) (lf 1008900880973791272) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 97318390292621) (lf 125351439925334) (lf 97318390292621) (lf 97318390292621)) (node (lf 1558312547386998810) (lf 7969660049559096819724) (lf 1558312547386998810) (lf 1558312547386998810)) (node (lf 3490077) (lf 122058542874686) (lf 3490077) (lf 3490077))) (node (node (lf 11879587985) (lf 9150539918246993887276) (lf 11879587985) (lf 11879587985)) (node (lf 12752076954) (lf 666609718516678668) (lf 12752076954) (lf 12752076954)) (node (lf 108203214782563847118798918) (lf 7010555462912068419604) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3490135)) (node (node (lf 50029859676187) (lf 15301640244) (lf 50029859676187) (lf 50029859676187)) (node (lf 1646665) (lf 134702523875376) (lf 1646665) (lf 1646665)) (node (lf 69826438324327) (lf 828750302701420570) (lf 69826438324327) (lf 69826438324327)) (lf 136348502523915)) (node (node (lf 2617548835) (lf 116561923440716) (lf 2617548835) (lf 2617548835)) (node (lf 16040714443) (lf 828752500516749320) (lf 16040714443) (lf 16040714443)) (node (lf 1007725) (lf 891802891542118436) (lf 1007725) (lf 1007725)) (lf 1106006)))) (node (node (node (node (lf 1138821) (lf 868363) (lf 1138821) (lf 1138821)) (node (lf 125905692565667) (lf 9150621000632472748108) (lf 125905692565667) (lf 125905692565667)) (node (lf 14295916691) (lf 792708306576998408) (lf 14295916691) (lf 14295916691)) (node (lf 141303889002688) (lf 999903582021468198) (lf 141303889002688) (lf 141303889002688))) (node (node (lf 81000834017453136196747268) (lf 1008922871206674472) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 4228243495) (lf 136347495776346) (lf 4228243495) (lf 4228243495)) (node (lf 1585320401054597152) (lf 6494019602851450667020) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 3244337) (lf 122060287705176) (lf 3244337) (lf 3244337))) (node (node (lf 10182836931262867980292) (lf 11543593004) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 106115691323553) (lf 1103478675795738646) (lf 106115691323553) (lf 106115691323553)) (node (lf 9076870068535266164902) (lf 1044957169273602068) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3539301)) (node (node (lf 8117288054694580748428) (lf 1116998268757950528) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 57730333745161) (lf 134703730999364) (lf 57730333745161) (lf 57730333745161)) (node (lf 811091) (lf 7969786161343779700768) (lf 811091) (lf 811091)) (lf 11543863340))) (node (node (node (lf 1409359877) (lf 94568469331996) (lf 1409359877) (lf 1409359877)) (node (lf 26940786663461) (lf 116555346821204) (lf 26940786663461) (lf 26940786663461)) (node (lf 12618104419557713788998) (lf 1044909887320522760) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 3260681) (lf 7305703380186586021930) (lf 3260681) (lf 3260681))) (node (node (lf 647215) (lf 125352782102568) (lf 647215) (lf 647215)) (node (lf 3557187603) (lf 125352782151780) (lf 3557187603) (lf 3557187603)) (node (lf 6913024067) (lf 972878683977744396) (lf 6913024067) (lf 6913024067)) (node (lf 3178821) (lf 122060286918724) (lf 3178821) (lf 3178821))) (node (node (lf 1237139) (lf 112157300195380) (lf 1237139) (lf 1237139)) (node (lf 15235375299) (lf 1103478676735262756) (lf 15235375299) (lf 15235375299)) (node (lf 136904835916005) (lf 7305703369191469744150) (lf 136904835916005) (lf 136904835916005)) (lf 3359091)) (node (node (lf 12819095707) (lf 954873078205808712) (lf 12819095707) (lf 12819095707)) (node (lf 927853687049044106) (lf 134706147213392) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 2007269) (lf 8781541979780278698016) (lf 2007269) (lf 2007269)) (lf 105562176995392))) (node (node (node (lf 1105927) (lf 1116978477548617756) (lf 1105927) (lf 1105927)) (node (lf 26941055131685) (lf 14228111444) (lf 26941055131685) (lf 26941055131685)) (node (lf 136904298930389) (lf 5682263784414951669772) (lf 136904298930389) (lf 136904298930389)) (node (lf 3227925) (lf 7969849220534656024624) (lf 3227925) (lf 3227925))) (node (node (lf 5435957261) (lf 7822338316140471222316) (lf 5435957261) (lf 5435957261)) (node (lf 135252279607446) (lf 1103473177297993736) (lf 135252279607446) (lf 135252279607446)) (node (lf 1099008067021611234) (lf 828747003763834900) (lf 1099008067021611234) (lf 1099008067021611234)) (node (lf 3244369) (lf 8781695125257353756746) (lf 3244369) (lf 3244369))) (node (node (lf 14563844233) (lf 136347495612468) (lf 14563844233) (lf 14563844233)) (node (lf 56630687948871) (lf 134702523793446) (lf 56630687948871) (lf 56630687948871)) (node (lf 109412288176132714901618730) (lf 1071939182068793366) (lf 109412288176132714901618730) (lf 109412288176132714901618730)) (lf 3473789)) (node (node (lf 10805829789) (lf 1008916276150272072) (lf 10805829789) (lf 10805829789)) (node (lf 1062970472097464460) (lf 675614716265152520) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 1693419988130267224) (lf 7010555471708161441828) (lf 1693419988130267224) (lf 1693419988130267224)) (lf 13691347020))) (node (node (node (lf 13490069641) (lf 123151745187880) (lf 13490069641) (lf 13490069641)) (node (lf 130304007577741) (lf 15435874390) (lf 130304007577741) (lf 130304007577741)) (node (lf 15101304989) (lf 5903633720499123699724) (lf 15101304989) (lf 15101304989)) (node (lf 3244321) (lf 12348686404) (lf 3244321) (lf 3244321))) (node (node (lf 1812111379) (lf 11543429164) (lf 1812111379) (lf 1812111379)) (node (lf 12953559213) (lf 1103473177566429196) (lf 12953559213) (lf 12953559213)) (node (lf 128108608643239) (lf 101165002424340) (lf 128108608643239) (lf 128108608643239)) (lf 3391835)) (node (node (lf 10537361555) (lf 1117019159478976564) (lf 10537361555) (lf 10537361555)) (node (lf 40136939708425) (lf 134701986218032) (lf 40136939708425) (lf 40136939708425)) (node (lf 69826438291503) (lf 122058139975706) (lf 69826438291503) (lf 69826438291503)) (lf 85767946993675)) (node (node (lf 3422871587) (lf 112157300277324) (lf 3422871587) (lf 3422871587)) (node (lf 1071978770998051014) (lf 8560027915313891016712) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 2105565) (lf 1071978768111616036) (lf 2105565) (lf 2105565)) (lf 737287))))) (node (node (node (node (node (lf 286725) (lf 15033491552) (lf 286725) (lf 286725)) (node (lf 11476983971) (lf 13690945612) (lf 11476983971) (lf 11476983971)) (node (lf 53331750363153) (lf 7305658325498614562824) (lf 53331750363153) (lf 53331750363153)) (node (lf 1941725) (lf 7969786164642314584102) (lf 1941725) (lf 1941725))) (node (node (lf 352267) (lf 1116998268757737512) (lf 352267) (lf 352267)) (node (lf 8707655931444491223180) (lf 16643981398) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 123160269275294) (lf 675616915288408076) (lf 123160269275294) (lf 123160269275294)) (node (lf 3260711) (lf 972886383511928902) (lf 3260711) (lf 3260711))) (node (node (lf 14161191059) (lf 1116987273641672748) (lf 14161191059) (lf 14161191059)) (node (lf 69823350956063) (lf 134705073717260) (lf 69823350956063) (lf 69823350956063)) (node (lf 135805324288167) (lf 81369229721620) (lf 135805324288167) (lf 135805324288167)) (lf 3318163)) (node (node (lf 15944730714125) (lf 1032244) (lf 15944730714125) (lf 15944730714125)) (node (lf 48933166964745) (lf 134703463465030) (lf 48933166964745) (lf 48933166964745)) (node (lf 16040902862) (lf 828752502127362080) (lf 16040902862) (lf 16040902862)) (lf 1116978478555529244))) (node (node (node (lf 1335431) (lf 16644137080) (lf 1335431) (lf 1335431)) (node (lf 125355399856260) (lf 13691240524) (lf 125355399856260) (lf 125355399856260)) (node (lf 12544308436063486623812) (lf 101164197216264) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 3252619) (lf 7969885243834116915238) (lf 3252619) (lf 3252619))) (node (node (lf 112711552835717) (lf 123151745466408) (lf 112711552835717) (lf 112711552835717)) (node (lf 35737416605737) (lf 125359358771296) (lf 35737416605737) (lf 35737416605737)) (node (lf 141302345490593) (lf 7010555458514021908492) (lf 141302345490593) (lf 141302345490593)) (node (lf 3473717) (lf 7969885257028256448574) (lf 3473717) (lf 3473717))) (node (node (lf 10537312389) (lf 1116987274044571692) (lf 10537312389) (lf 10537312389)) (node (lf 9445602264933595480224) (lf 1103500666028621846) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 57731273498665) (lf 999887088273063958) (lf 57731273498665) (lf 57731273498665)) (lf 3228009)) (node (node (lf 1302559) (lf 126456722931776) (lf 1302559) (lf 1302559)) (node (lf 127557845983430) (lf 134706147213380) (lf 127557845983430) (lf 127557845983430)) (node (lf 2007267) (lf 122058140024864) (lf 2007267) (lf 2007267)) (lf 6040223755))) (node (node (node (lf 4630618117) (lf 900805693153017884) (lf 4630618117) (lf 4630618117)) (node (lf 57727112241161) (lf 9150593983432754987092) (lf 57727112241161) (lf 57727112241161)) (node (lf 66526426882133) (lf 999910177078067208) (lf 66526426882133) (lf 66526426882133)) (node (lf 3244301) (lf 8781623050071129653290) (lf 3244301) (lf 3244301))) (node (node (lf 1695889) (lf 8456585256) (lf 1695889) (lf 1695889)) (node (lf 12819308711) (lf 15436071014) (lf 12819308711) (lf 12819308711)) (node (lf 15504007331) (lf 1071933684510654476) (lf 15504007331) (lf 15504007331)) (node (lf 3162439) (lf 122059078893638) (lf 3162439) (lf 3162439))) (node (node (lf 14563860629) (lf 1008922871206674484) (lf 14563860629) (lf 14563860629)) (node (lf 55530505183301) (lf 1103490771363348516) (lf 55530505183301) (lf 55530505183301)) (node (lf 136355080093924) (lf 101165136740374) (lf 136355080093924) (lf 136355080093924)) (lf 3424633)) (node (node (lf 1318945) (lf 109957203279944) (lf 1318945) (lf 1318945)) (node (lf 44535388921925) (lf 130856782831726) (lf 44535388921925) (lf 44535388921925)) (node (lf 8121147479) (lf 8781623044573571514400) (lf 8121147479) (lf 8121147479)) (lf 13422362635))) (node (node (node (lf 1122439) (lf 125354795368476) (lf 1122439) (lf 1122439)) (node (lf 59926672416781) (lf 136347495645270) (lf 59926672416781) (lf 59926672416781)) (node (lf 15101272265) (lf 6493920523659648335884) (lf 15101272265) (lf 15101272265)) (node (lf 3277079) (lf 891809488611885104) (lf 3277079) (lf 3277079))) (node (node (lf 5436088337) (lf 112161729380396) (lf 5436088337) (lf 5436088337)) (node (lf 16711688377) (lf 134699301765128) (lf 16711688377) (lf 16711688377)) (node (lf 1892455) (lf 8560027921910960783380) (lf 1892455) (lf 1892455)) (node (lf 3424597) (lf 1044957173837004888) (lf 3424597) (lf 3424597))) (node (node (lf 14564139145) (lf 8456454196) (lf 14564139145) (lf 14564139145)) (node (lf 127007083520195) (lf 1103500667102363686) (lf 127007083520195) (lf 127007083520195)) (node (lf 7315693645) (lf 8781541974282720559126) (lf 7315693645) (lf 7315693645)) (lf 3408255)) (node (node (lf 123705863938193) (lf 13422641224) (lf 123705863938193) (lf 123705863938193)) (node (lf 5436465223) (lf 720650711733633032) (lf 5436465223) (lf 5436465223)) (node (lf 9445854497302812360888) (lf 8781442902787499622436) (lf 9445854497302812360888) (lf 9445854497302812360888)) (lf 14228217940)))) (node (node (node (node (lf 286731) (lf 15301640203) (lf 286731) (lf 286731)) (node (lf 1351717) (lf 9150593979034708475980) (lf 1351717) (lf 1351717)) (node (lf 12396644407632502259728) (lf 8781397851398063046664) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 1720444884832141422) (lf 891813892429758502) (lf 1720444884832141422) (lf 1720444884832141422))) (node (node (lf 1400971) (lf 1026930672914726952) (lf 1400971) (lf 1400971)) (node (lf 3288719403) (lf 15033172058) (lf 3288719403) (lf 3288719403)) (node (lf 14966964382) (lf 828750301761896460) (lf 14966964382) (lf 14966964382)) (node (lf 3195179) (lf 111063023091786) (lf 3195179) (lf 3195179))) (node (node (lf 945840594210685075) (lf 123156845821996) (lf 945840594210685075) (lf 945840594210685075)) (node (lf 1564831) (lf 1103478675661520916) (lf 1564831) (lf 1564831)) (node (lf 135805726941383) (lf 7969885233938512265236) (lf 135805726941383) (lf 135805726941383)) (lf 3490145)) (node (node (lf 1279038238836817932) (lf 918839885556187200) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 44535120437257) (lf 134705745166440) (lf 44535120437257) (lf 44535120437257)) (node (lf 1007735) (lf 999890387479085088) (lf 1007735) (lf 1007735)) (lf 1105960))) (node (node (node (lf 1597579) (lf 774704900767809564) (lf 1597579) (lf 1597579)) (node (lf 10846892702916925472774) (lf 1026937269984608340) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 1098999269854716114) (lf 855758700554993672) (lf 1098999269854716114) (lf 1098999269854716114)) (node (lf 3350935) (lf 1071947978161913894) (lf 3350935) (lf 3350935))) (node (node (lf 7527046280383705464964) (lf 737320) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 106114751766673) (lf 1117015860944126048) (lf 106114751766673) (lf 106114751766673)) (node (lf 1153045214564941984) (lf 792710505600253964) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 3350935) (lf 972886377069330500) (lf 3350935) (lf 3350935))) (node (node (lf 954848892909928580) (lf 109958276907060) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 4765294659) (lf 134702523744288) (lf 4765294659) (lf 4765294659)) (node (lf 66527500738633) (lf 828753600967917590) (lf 66527500738633) (lf 66527500738633)) (lf 3441003)) (node (node (lf 2080595991) (lf 12885934144) (lf 2080595991) (lf 2080595991)) (node (lf 127557845983368) (lf 1103509465343000646) (lf 127557845983368) (lf 127557845983368)) (node (lf 135256306630866) (lf 972865486348386336) (lf 135256306630866) (lf 135256306630866)) (lf 1138740))) (node (node (node (lf 9463472261) (lf 112160655638556) (lf 9463472261) (lf 9463472261)) (node (lf 57727649128457) (lf 9150611997831264501844) (lf 57727649128457) (lf 57727649128457)) (node (lf 53332287332425) (lf 1071931485487497224) (lf 53332287332425) (lf 53332287332425)) (node (lf 3211535) (lf 101166881570864) (lf 3211535) (lf 3211535))) (node (node (lf 1695879) (lf 1008900880973856812) (lf 1695879) (lf 1695879)) (node (lf 16577405095) (lf 136347898544234) (lf 16577405095) (lf 16577405095)) (node (lf 59930162274341) (lf 972854491232206860) (lf 59930162274341) (lf 59930162274341)) (node (lf 3293511) (lf 8560262136579375169606) (lf 3293511) (lf 3293511))) (node (node (lf 12416376969) (lf 116556688949300) (lf 12416376969) (lf 12416376969)) (node (lf 97926090784102505085681668) (lf 134705073913892) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 136355080077512) (lf 1071957876451164182) (lf 136355080077512) (lf 136355080077512)) (lf 3539321)) (node (node (lf 53330676293661) (lf 109958277021768) (lf 53330676293661) (lf 53330676293661)) (node (lf 44535388872717) (lf 7305541231908302716936) (lf 44535388872717) (lf 44535388872717)) (node (lf 16712130791) (lf 7305658340891777351716) (lf 16712130791) (lf 16712130791)) (lf 109959619084299))) (node (node (node (lf 1122313) (lf 136349911810076) (lf 1122313) (lf 1122313)) (node (lf 11068532857727317475340) (lf 15033172054) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 50033349713947) (lf 7305577262904345001996) (lf 50033349713947) (lf 50033349713947)) (node (lf 3195163) (lf 8781623053369664536624) (lf 3195163) (lf 3195163))) (node (node (lf 11879456909) (lf 8486457131592242069548) (lf 11879456909) (lf 11879456909)) (node (lf 12752224410) (lf 134705073684488) (lf 12752224410) (lf 12752224410)) (node (lf 56631493189671) (lf 999892585697067028) (lf 56631493189671) (lf 56631493189671)) (lf 3359063)) (node (node (lf 972878685320429704) (lf 1117015860944044084) (lf 972878685320429704) (lf 972878685320429704)) (node (lf 1035937878814244998) (lf 1103478677137915946) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 15906676909) (lf 1071939182068891670) (lf 15906676909) (lf 15906676909)) (lf 9060024331)) (node (node (lf 123708011454609) (lf 1117002667207360584) (lf 123708011454609) (lf 123708011454609)) (node (lf 7449731143) (lf 999887087333539848) (lf 7449731143) (lf 7449731143)) (node (lf 1040507) (lf 1071957877390688292) (lf 1040507) (lf 1040507)) (lf 116556688949259)))) (node (node (node (node (lf 548899) (lf 15436177510) (lf 548899) (lf 548899)) (node (lf 55528894308389) (lf 9150611993433217990732) (lf 55528894308389) (lf 55528894308389)) (node (lf 6107603027) (lf 828759097586614280) (lf 6107603027) (lf 6107603027)) (node (lf 17249018081) (lf 122058140074022) (lf 17249018081) (lf 17249018081))) (node (node (lf 80999653353768227677749252) (lf 1026932871938015272) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 3154468903) (lf 15435874394) (lf 3154468903) (lf 3154468903)) (node (lf 193520556769312) (lf 8560027917512914272268) (lf 193520556769312) (lf 193520556769312)) (node (lf 3457325) (lf 118759604551760) (lf 3457325) (lf 3457325))) (node (node (lf 29139004465157) (lf 9150611975841031946284) (lf 29139004465157) (lf 29139004465157)) (node (lf 175926223028256) (lf 1103500665894404116) (lf 175926223028256) (lf 175926223028256)) (node (lf 9076870068535266394278) (lf 972858889278717972) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3424613)) (node (node (lf 86322065875085) (lf 105560230510656) (lf 86322065875085) (lf 86322065875085)) (node (lf 57730333810761) (lf 1103500668712976446) (lf 57730333810761) (lf 57730333810761)) (node (lf 1007715) (lf 7010555469509138186272) (lf 1007715) (lf 1007715)) (lf 9060728872))) (node (node (node (lf 7158066364012550996100) (lf 774704901304713244) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 10847144907794593103878) (lf 1117009263874195540) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 1098999269854716052) (lf 74772159954952) (lf 1098999269854716052) (lf 1098999269854716052)) (node (lf 3178761) (lf 8781695105466144456742) (lf 3178761) (lf 3178761))) (node (node (lf 253963) (lf 1117015860944044072) (lf 253963) (lf 253963)) (node (lf 105564995944592) (lf 126459138850916) (lf 105564995944592) (lf 105564995944592)) (node (lf 7181475939) (lf 891813890684928012) (lf 7181475939) (lf 7181475939)) (node (lf 3506497) (lf 118753162035268) (lf 3506497) (lf 3506497))) (node (node (lf 1252047976952643590) (lf 112156226453556) (lf 1252047976952643590) (lf 1252047976952643590)) (node (lf 14161600707) (lf 134705073881120) (lf 14161600707) (lf 14161600707)) (node (lf 13282196222757368004680) (lf 828759098526138390) (lf 13282196222757368004680) (lf 13282196222757368004680)) (lf 3309935)) (node (node (lf 12819112095) (lf 112163608428616) (lf 12819112095) (lf 12819112095)) (node (lf 99740291179273090748661770) (lf 134704670638160) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 958549) (lf 891800692518862880) (lf 958549) (lf 958549)) (lf 12885426187))) (node (node (node (lf 11074117765) (lf 85767947468828) (lf 11074117765) (lf 11074117765)) (node (lf 11611234467) (lf 1117009263874359380) (lf 11611234467) (lf 11611234467)) (node (lf 12691792317210438565960) (lf 1071978766232567816) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 3326223) (lf 1071957878195994672) (lf 3326223) (lf 3326223))) (node (node (lf 1140957193) (lf 864785693569187884) (lf 1140957193) (lf 1140957193)) (node (lf 104465954029718) (lf 1103464381204840456) (lf 104465954029718) (lf 104465954029718)) (node (lf 107598678076771388835266596) (lf 1071978766501003276) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3457357) (lf 8781695123058330501190) (lf 3457357) (lf 3457357))) (node (node (lf 12416458901) (lf 126450683002932) (lf 12416458901) (lf 12416458901)) (node (lf 47834058006599) (lf 1103475378334548006) (lf 47834058006599) (lf 47834058006599)) (node (lf 109412288176133265261609002) (lf 909809593067536406) (lf 109412288176133265261609002) (lf 109412288176133265261609002)) (lf 3391869)) (node (node (lf 10625756967207516225564) (lf 8486511190180933402696) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 129757137707210) (lf 666607517010395144) (lf 129757137707210) (lf 129757137707210)) (node (lf 13872496543863466164312) (lf 6494019616045590200356) (lf 13872496543863466164312) (lf 13872496543863466164312)) (lf 112159515033676))) (node (node (node (lf 9740205152083120300038) (lf 1026915279751708712) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 95119232770189) (lf 15301640278) (lf 95119232770189) (lf 95119232770189)) (node (lf 12765696388194831515674) (lf 999880490532110348) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 3522845) (lf 1071961177267748926) (lf 3522845) (lf 3522845))) (node (node (lf 792721505079361672) (lf 954857687458938924) (lf 792721505079361672) (lf 792721505079361672)) (node (lf 1581245) (lf 1103463281961631756) (lf 1581245) (lf 1581245)) (node (lf 108203214782563847118798886) (lf 792714902841458708) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3178841)) (node (node (lf 10404098780955983101962) (lf 1117018059967332404) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 44535120453701) (lf 1103486374122078256) (lf 44535120453701) (lf 44535120453701)) (node (lf 61030076833839) (lf 6493992588950267789338) (lf 61030076833839) (lf 61030076833839)) (lf 85770967089180)) (node (node (lf 2885984291) (lf 9150539935839179931724) (lf 2885984291) (lf 2885984291)) (node (lf 14966972615) (lf 738665110243147784) (lf 14966972615) (lf 14966972615)) (node (lf 208915397509228) (lf 8560199067492894195748) (lf 208915397509228) (lf 208915397509228)) (lf 136348502523990)))) (node (node (node (node (lf 1204357) (lf 1138794) (lf 1204357) (lf 1204357)) (node (lf 125905692565637) (lf 13691076684) (lf 125905692565637) (lf 125905692565637)) (node (lf 116562394103954) (lf 7969786148149640167432) (lf 116562394103954) (lf 116562394103954)) (node (lf 3162371) (lf 891803990382641190) (lf 3162371) (lf 3162371))) (node (node (lf 112710479126669) (lf 1026937269984591912) (lf 112710479126669) (lf 112710479126669)) (node (lf 7449468967) (lf 8456585306) (lf 7449468967) (lf 7449468967)) (node (lf 123710025212121) (lf 828755799320117260) (lf 123710025212121) (lf 123710025212121)) (node (lf 3309873) (lf 1044953873154637912) (lf 3309873) (lf 3309873))) (node (node (lf 10182981046450943836164) (lf 1116987273641803820) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 106115288670369) (lf 134702523662358) (lf 106115288670369) (lf 106115288670369)) (node (lf 9076870067985174806694) (lf 8781695095570539806740) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3408231)) (node (node (lf 8117414157133615939732) (lf 105561572720704) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 128107668906183) (lf 16442327108) (lf 128107668906183) (lf 128107668906183)) (node (lf 811059) (lf 8781442900588476366880) (lf 811059) (lf 811059)) (lf 105562176487476))) (node (node (node (lf 2483101701) (lf 9150359765465805717532) (lf 2483101701) (lf 2483101701)) (node (lf 22542605918217) (lf 14227816532) (lf 22542605918217) (lf 22542605918217)) (node (lf 12618104419557713788950) (lf 891787498379329544) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 3293449) (lf 7969786166841337839658) (lf 3293449) (lf 3293449))) (node (node (lf 81605370723245044590002182) (lf 15435874344) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 1387172460461703204) (lf 136354743648356) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 15504023779) (lf 122058139861004) (lf 15504023779) (lf 15504023779)) (node (lf 3195205) (lf 1044953867785797700) (lf 3195205) (lf 3195205))) (node (node (lf 1302679) (lf 13690830900) (lf 1302679) (lf 1302679)) (node (lf 1017928978064261315) (lf 792723702625468452) (lf 1017928978064261315) (lf 1017928978064261315)) (node (lf 128108608659657) (lf 792716003158392854) (lf 128108608659657) (lf 128108608659657)) (lf 3391859)) (node (node (lf 14966579355) (lf 8265096218100487585864) (lf 14966579355) (lf 14966579355)) (node (lf 113263389532298) (lf 134705074339928) (lf 113263389532298) (lf 113263389532298)) (node (lf 2007253) (lf 972865486348484640) (lf 2007253) (lf 2007253)) (lf 109960223178824))) (node (node (node (lf 73735) (lf 85770363387932) (lf 73735) (lf 73735)) (node (lf 26941055131661) (lf 123151745499222) (lf 26941055131661) (lf 26941055131661)) (node (lf 15101272277) (lf 5903624713299868942348) (lf 15101272277) (lf 15101272277)) (node (lf 3277077) (lf 891809487940780080) (lf 3277077) (lf 3277077))) (node (node (lf 2214731785) (lf 918828887755554860) (lf 2214731785) (lf 2214731785)) (node (lf 135252682260630) (lf 1103475376321282056) (lf 135252682260630) (lf 135252682260630)) (node (lf 9003074085041039229092) (lf 828750302298767380) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3260753) (lf 1044953867785797712) (lf 3260753) (lf 3260753))) (node (node (lf 14564139157) (lf 8456421428) (lf 14564139157) (lf 14564139157)) (node (lf 98530627489893313900199942) (lf 101166210834470) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1941613) (lf 7453376400973216923670) (lf 1941613) (lf 1941613)) (lf 3506557)) (node (node (lf 12953329823) (lf 8486529204579442917448) (lf 12953329823) (lf 12953329823)) (node (lf 1062970472097464460) (lf 7969669054559328321544) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 141303956185305) (lf 7305703376888051138596) (lf 141303956185305) (lf 141303956185305)) (lf 116557292945492))) (node (node (node (lf 900799099506311300) (lf 426024) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 103915460010125) (lf 126452293746774) (lf 103915460010125) (lf 103915460010125)) (node (lf 14832804045) (lf 6493929530858903093260) (lf 14832804045) (lf 14832804045)) (node (lf 3277089) (lf 118759604551748) (lf 3277089) (lf 3277089))) (node (node (lf 1812127763) (lf 1116987273641639980) (lf 1812127763) (lf 1812127763)) (node (lf 12953559197) (lf 1103478675124649996) (lf 12953559197) (lf 12953559197)) (node (lf 135805726957799) (lf 101165002522644) (lf 135805726957799) (lf 135805726957799)) (lf 3440987)) (node (node (lf 711654513434574986) (lf 868404) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 48933703852103) (lf 1103500667773452336) (lf 48933703852103) (lf 48933703852103)) (node (lf 13503516619794991923246) (lf 1044936278955327514) (lf 13503516619794991923246) (lf 13503516619794991923246)) (lf 1026906483658555403)) (node (node (lf 6644097059) (lf 13690912844) (lf 6644097059) (lf 6644097059)) (node (lf 53331750412365) (lf 8781388844198808289288) (lf 53331750412365) (lf 53331750412365)) (node (lf 2105533) (lf 8781695104366632828964) (lf 2105533) (lf 2105533)) (lf 737291))))) (node (node (node (node (node (lf 548869) (lf 15033171979) (lf 548869) (lf 548869)) (node (lf 15235080355) (lf 1117004865827717196) (lf 15235080355) (lf 15235080355)) (node (lf 101553310987325458780586000) (lf 747672310303211528) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 1941693) (lf 8560081975002093977638) (lf 1941693) (lf 1941693))) (node (node (lf 614411) (lf 918844280247222312) (lf 614411) (lf 614411)) (node (lf 8707709976289488486540) (lf 1032278) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 15034212510) (lf 8781325796003048243212) (lf 15034212510) (lf 15034212510)) (node (lf 3309863) (lf 122059079745606) (lf 3309863) (lf 3309863))) (node (node (lf 10403111059) (lf 94566456442924) (lf 10403111059) (lf 10403111059)) (node (lf 11732696719620923834398) (lf 1103509461450686476) (lf 11732696719620923834398) (lf 11732696719620923834398)) (node (lf 128108608413863) (lf 972858889278619668) (lf 128108608413863) (lf 128108608413863)) (lf 3375457)) (node (node (lf 18143888187405) (lf 136347898544180) (lf 18143888187405) (lf 18143888187405)) (node (lf 57729259986953) (lf 16443179088) (lf 57729259986953) (lf 57729259986953)) (node (lf 16040902862) (lf 8560027928508030550048) (lf 16040902862) (lf 16040902862)) (lf 1116978478823964700))) (node (node (node (lf 1597575) (lf 1106046) (lf 1597575) (lf 1597575)) (node (lf 125355869642884) (lf 1117004866230616140) (lf 125355869642884) (lf 125355869642884)) (node (lf 12544308436063486623764) (lf 972878683709308936) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 3260675) (lf 999907980068044838) (lf 3260675) (lf 3260675))) (node (node (lf 112711552966797) (lf 7114244136) (lf 112711552966797) (lf 112711552966797)) (node (lf 11215841098488869093392) (lf 9150612004428334268512) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 1153045214564942040) (lf 792710504794947596) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3506485) (lf 8781623061066245931070) (lf 3506485) (lf 3506485))) (node (node (lf 14295474325) (lf 12885426228) (lf 14295474325) (lf 14295474325)) (node (lf 9445602264933327044768) (lf 134705073799190) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 66527500755017) (lf 6493992586751244533782) (lf 66527500755017) (lf 66527500755017)) (lf 3309929)) (node (node (lf 2214846491) (lf 12885770304) (lf 2214846491) (lf 2214846491)) (node (lf 118760746303624) (lf 134703462613062) (lf 118760746303624) (lf 118760746303624)) (node (lf 2023651) (lf 1044936279357980704) (lf 2023651) (lf 2023651)) (lf 125351036878859))) (node (node (node (lf 2483200005) (lf 900805693421453340) (lf 2483200005) (lf 2483200005)) (node (lf 26940786647049) (lf 1008922873220038740) (lf 26940786647049) (lf 26940786647049)) (node (lf 53332287348809) (lf 972852292208951304) (lf 53332287348809) (lf 53332287348809)) (node (lf 3260685) (lf 855785096081817648) (lf 3260685) (lf 3260685))) (node (node (lf 1302667) (lf 16643981352) (lf 1302667) (lf 1302667)) (node (lf 12819308695) (lf 1117019159881777254) (lf 12819308695) (lf 12819308695)) (node (lf 1876069) (lf 891789697402585100) (lf 1876069) (lf 1876069)) (node (lf 3211591) (lf 1044943972181082182) (lf 3211591) (lf 3211591))) (node (node (lf 10805764233) (lf 1026937269984591924) (lf 10805764233) (lf 10805764233)) (node (lf 55531042054213) (lf 1103492970386636836) (lf 55531042054213) (lf 55531042054213)) (node (lf 128108541542600) (lf 972878684648833046) (lf 128108541542600) (lf 128108541542600)) (lf 3449251)) (node (node (lf 53328528793629) (lf 1008916274136924232) (lf 53328528793629) (lf 53328528793629)) (node (lf 44535388921869) (lf 1103512766159634536) (lf 44535388921869) (lf 44535388921869)) (node (lf 8523800679) (lf 1044957170078908448) (lf 8523800679) (lf 8523800679)) (lf 13422911560))) (node (node (node (lf 1237127) (lf 126454307012636) (lf 1237127) (lf 1237127)) (node (lf 59926403915789) (lf 1026943867054456918) (lf 59926403915789) (lf 59926403915789)) (node (lf 16711950553) (lf 828743704692031500) (lf 16711950553) (lf 16711950553)) (node (lf 3293463) (lf 7969885249331675054128) (lf 3293463) (lf 3293463))) (node (node (lf 5436219409) (lf 9150503889449974857772) (lf 5436219409) (lf 5436219409)) (node (lf 12819341483) (lf 1103490769484300296) (lf 12819341483) (lf 12819341483)) (node (lf 61029942616135) (lf 828753600833699860) (lf 61029942616135) (lf 61029942616135)) (node (lf 3473749) (lf 1071984269562069096) (lf 3473749) (lf 3473749))) (node (node (lf 828750302433935496) (lf 1026943867054456884) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 127007486189767) (lf 134705073930278) (lf 127007486189767) (lf 127007486189767)) (node (lf 7315693613) (lf 909809593470238742) (lf 7315693613) (lf 7315693613)) (lf 3441023)) (node (node (lf 123708011454621) (lf 109959619362888) (lf 123708011454621) (lf 123708011454621)) (node (lf 7449747535) (lf 7305631303900850290696) (lf 7449747535) (lf 7449747535)) (node (lf 9445854497302812229816) (lf 909828290805055524) (lf 9445854497302812229816) (lf 9445854497302812229816)) (lf 1117009264881107028)))) (node (node (node (node (lf 548875) (lf 15301959780) (lf 548875) (lf 548875)) (node (lf 29140078338083) (lf 1008918475173527628) (lf 29140078338083) (lf 29140078338083)) (node (lf 12396644407632368042000) (lf 765686708007419912) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 14093884496544902529086) (lf 909828290939273254) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 1663115) (lf 13422362664) (lf 1663115) (lf 1663115)) (node (lf 3288719399) (lf 125351439925338) (lf 3288719399) (lf 3288719399)) (node (lf 1843297) (lf 8781370831999322030092) (lf 1843297) (lf 1843297)) (node (lf 3244331) (lf 122059348181066) (lf 3244331) (lf 3244331))) (node (node (lf 1220629) (lf 1008900882987483180) (lf 1220629) (lf 1220629)) (node (lf 1581121) (lf 134702523645972) (lf 1581121) (lf 1581121)) (node (lf 131407143297191) (lf 999907978860085268) (lf 131407143297191) (lf 131407143297191)) (lf 3514795)) (node (node (lf 1279039888305586188) (lf 116561118134336) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 57730333745221) (lf 134706147819630) (lf 57730333745221) (lf 57730333745221)) (node (lf 974947) (lf 6494019613846566944800) (lf 974947) (lf 974947)) (lf 327691))) (node (node (node (lf 1335443) (lf 85765396955164) (lf 1335443) (lf 1335443)) (node (lf 88859811084653856798556166) (lf 1035944469373567060) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 9003002018649834406036) (lf 855758701360300040) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 3416479) (lf 999917875672842278) (lf 3416479) (lf 3416479))) (node (node (lf 7527046286980775231620) (lf 1026943867054456872) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 105564995944592) (lf 123153758896224) (lf 105564995944592) (lf 105564995944592)) (node (lf 1153045214564909216) (lf 7969786150348663422988) (lf 1153045214564909216) (lf 1153045214564909216)) (node (lf 3375425) (lf 122059078811716) (lf 3375425) (lf 3375425))) (node (node (lf 1237015) (lf 13422362676) (lf 1237015) (lf 1237015)) (node (lf 5033730115) (lf 1103486373048336416) (lf 5033730115) (lf 5033730115)) (node (lf 66527500738601) (lf 999890386807996438) (lf 66527500738601) (lf 66527500738601)) (lf 3457387)) (node (node (lf 4228112411) (lf 7822338331533634011208) (lf 4228112411) (lf 4228112411)) (node (lf 1663051) (lf 1103512763877933126) (lf 1663051) (lf 1663051)) (node (lf 2007157) (lf 122056528658464) (lf 2007157) (lf 2007157)) (lf 136348502523956))) (node (node (node (lf 10000343173) (lf 954848888681562140) (lf 10000343173) (lf 10000343173)) (node (lf 1400875) (lf 1026937271729553492) (lf 1400875) (lf 1400875)) (node (lf 66526963769429) (lf 999917873659576328) (lf 66526963769429) (lf 66526963769429)) (node (lf 3244303) (lf 972878686393663536) (lf 3244303) (lf 3244303))) (node (node (lf 1695903) (lf 94565113954348) (lf 1695903) (lf 1695903)) (node (lf 16577405079) (lf 16644030584) (lf 16577405079) (lf 16577405079)) (node (lf 107598678076773038304280644) (lf 1071933684510752780) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3342663) (lf 8781623065464292442182) (lf 3342663) (lf 3342663))) (node (node (lf 14563860617) (lf 6040502324) (lf 14563860617) (lf 14563860617)) (node (lf 97926681079912863791333380) (lf 1103509463061299236) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 61030211084363) (lf 7969849206241004863510) (lf 61030211084363) (lf 61030211084363)) (lf 3187075)) (node (node (lf 53330676293649) (lf 13422477384) (lf 53330676293649) (lf 53330676293649)) (node (lf 59928820162573) (lf 630578719991365640) (lf 59928820162573) (lf 59928820162573)) (node (lf 2040055) (lf 7969741127546529169444) (lf 2040055) (lf 2040055)) (lf 112155958018059))) (node (node (node (lf 9740061023700435124228) (lf 10470015004) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 11068532859376786243596) (lf 1117015860944044118) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 1558312547387064394) (lf 7453151215494289850380) (lf 1558312547387064394) (lf 1558312547387064394)) (node (lf 3375389) (lf 1044957171152650288) (lf 3375389) (lf 3375389))) (node (node (lf 10805715081) (lf 954857686116761644) (lf 10805715081) (lf 10805715081)) (node (lf 104466222497946) (lf 1103509461182251016) (lf 104466222497946) (lf 104466222497946)) (node (lf 65428391780423) (lf 8781415872393642328084) (lf 65428391780423) (lf 65428391780423)) (lf 3408215)) (node (node (lf 972878685320413320) (lf 123153758814260) (lf 972878685320413320) (lf 972878685320413320)) (node (lf 1035941177416278150) (lf 134705073963050) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 15906480301) (lf 999917874599100438) (lf 15906480301) (lf 15906480301)) (lf 105562176487435)) (node (node (lf 8265006124671624773776) (lf 8486457149184428113996) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 13893198023) (lf 6125057697579801018376) (lf 13893198023) (lf 13893198023)) (node (lf 1007723) (lf 891802890871013412) (lf 1007723) (lf 1007723)) (lf 6040502283)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1117019160485757030) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 55528894341157) (lf 1026932873683042380) (lf 55528894341157) (lf 55528894341157)) (node (lf 6107619411) (lf 792708305771692040) (lf 6107619411) (lf 6107619411)) (node (lf 17249018049) (lf 1044936279760633894) (lf 17249018049) (lf 17249018049))) (node (node (lf 81000833945388945089052676) (lf 13690830888) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 4228243499) (lf 126452293746778) (lf 4228243499) (lf 4228243499)) (node (lf 193520556703776) (lf 8781388846397831544844) (lf 193520556703776) (lf 193520556703776)) (node (lf 3522861) (lf 14899675216) (lf 3522861) (lf 3522861))) (node (node (lf 46732801187861) (lf 1026915281496997932) (lf 46732801187861) (lf 46732801187861)) (node (lf 175926222913568) (lf 1103509461987557396) (lf 175926222913568) (lf 175926222913568)) (node (lf 8781695141208057757862) (lf 1071938082557263892) (lf 8781695141208057757862) (lf 8781695141208057757862)) (lf 3457381)) (node (node (lf 88521223348365) (lf 105561572687936) (lf 88521223348365) (lf 88521223348365)) (node (lf 48933703852041) (lf 1103509464806129726) (lf 48933703852041) (lf 48933703852041)) (node (lf 1007699) (lf 792721499911225376) (lf 1007699) (lf 1007699)) (lf 94567328989228))) (node (node (node (lf 1089541) (lf 8412490002516081475612) (lf 1089541) (lf 1089541)) (node (lf 15503515811) (lf 116556688965716) (lf 15503515811) (lf 15503515811)) (node (lf 48934106488855) (lf 972852292208853000) (lf 48934106488855) (lf 48934106488855)) (node (lf 3211529) (lf 828759099868315690) (lf 3211529) (lf 3211529))) (node (node (lf 385055) (lf 15301640232) (lf 385055) (lf 385055)) (node (lf 12886352016) (lf 15301689444) (lf 12886352016) (lf 12886352016)) (node (lf 6778806307) (lf 909828289194442764) (lf 6778806307) (lf 6778806307)) (node (lf 3522881) (lf 127550328799300) (lf 3522881) (lf 3522881))) (node (node (lf 1252047977422446598) (lf 1008918473160097844) (lf 1252047977422446598) (lf 1252047977422446598)) (node (lf 15235342531) (lf 1103509462792863776) (lf 15235342531) (lf 15235342531)) (node (lf 13282128667113555558440) (lf 7010555464011580047382) (lf 13282128667113555558440) (lf 13282128667113555558440)) (lf 3342703)) (node (node (lf 14966595743) (lf 9150503904843137646664) (lf 14966595743) (lf 14966595743)) (node (lf 113813212455107) (lf 16443490384) (lf 113813212455107) (lf 113813212455107)) (node (lf 958517) (lf 7969885240535582031904) (lf 958517) (lf 958517)) (lf 12886040640))) (node (node (node (lf 11074183301) (lf 1008892084881113116) (lf 11074183301) (lf 11074183301)) (node (lf 94569476931722) (lf 116556689129556) (lf 94569476931722) (lf 94569476931722)) (node (lf 12691900407449987481672) (lf 8781695088973470040072) (lf 12691900407449987481672) (lf 12691900407449987481672)) (node (lf 3178773) (lf 7305766433879904206896) (lf 3178773) (lf 3178773))) (node (node (lf 2214731789) (lf 900814489246040108) (lf 2214731789) (lf 2214731789)) (node (lf 135252682408102) (lf 1103469878763061256) (lf 135252682408102) (lf 135252682408102)) (node (lf 128108474425509) (lf 6493929535256949604372) (lf 128108474425509) (lf 128108474425509)) (node (lf 3178833) (lf 8560262138778398425162) (lf 3178833) (lf 3178833))) (node (node (lf 14563942549) (lf 7114244148) (lf 14563942549) (lf 14563942549)) (node (lf 56630687899719) (lf 1103478676869480486) (lf 56630687899719) (lf 56630687899719)) (node (lf 109412288176133265261412394) (lf 82468741349398) (lf 109412288176133265261412394) (lf 109412288176133265261412394)) (lf 3416479)) (node (node (lf 10625756967207516225552) (lf 123158724870216) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 120960038027404) (lf 675614715459846152) (lf 120960038027404) (lf 120960038027404)) (node (lf 1693419988264583272) (lf 828755800930730020) (lf 1693419988264583272) (lf 1693419988264583272)) (lf 13690830855))) (node (node (node (lf 9731907717) (lf 11543085096) (lf 9731907717) (lf 9731907717)) (node (lf 97318390243469) (lf 1117018059967332438) (lf 97318390243469) (lf 97318390243469)) (node (lf 15101305045) (lf 8559955859918876213260) (lf 15101305045) (lf 15101305045)) (node (lf 3178785) (lf 108863999754308) (lf 3178785) (lf 3178785))) (node (node (lf 1204243) (lf 1008900880974135340) (lf 1204243) (lf 1204243)) (node (lf 1548461) (lf 666609718919331852) (lf 1548461) (lf 1548461)) (node (lf 131407277777123) (lf 7305703368091958116372) (lf 131407277777123) (lf 131407277777123)) (lf 3277145)) (node (node (lf 85232590831888008332066826) (lf 125352782102580) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 48933166964805) (lf 134701986119728) (lf 48933166964805) (lf 48933166964805)) (node (lf 69826438324303) (lf 828753601236353050) (lf 69826438324303) (lf 69826438324303)) (lf 900805692213133323)) (node (node (lf 3422855203) (lf 1008918473160179788) (lf 3422855203) (lf 3422855203)) (node (lf 16040714439) (lf 7305649318299359805448) (lf 16040714439) (lf 16040714439)) (node (lf 2105589) (lf 1044925280483409956) (lf 2105589) (lf 2105589)) (lf 126452897726554)))) (node (node (node (node (lf 1335429) (lf 16643981319) (lf 1335429) (lf 1335429)) (node (lf 94569074278532) (lf 1117004865827848268) (lf 94569074278532) (lf 94569074278532)) (node (lf 1744981) (lf 8560081958509419560968) (lf 1744981) (lf 1744981)) (node (lf 3187075) (lf 91264834371622) (lf 3187075) (lf 3187075))) (node (node (lf 112711552868493) (lf 14227767336) (lf 112711552868493) (lf 112711552868493)) (node (lf 7449600047) (lf 16643981402) (lf 7449600047) (lf 7449600047)) (node (lf 123710025212065) (lf 7453250294686092181516) (lf 123710025212065) (lf 123710025212065)) (node (lf 3326257) (lf 1071975470918910040) (lf 3326257) (lf 3326257))) (node (node (lf 10537312403) (lf 94566456573996) (lf 10537312403) (lf 10537312403)) (node (lf 7121298999747529801888) (lf 1103486372377247766) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 1908841) (lf 6493974572352735019030) (lf 1908841) (lf 1908841)) (lf 3424615)) (node (node (lf 8117414157133615939724) (lf 123158187999296) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 119310502125705) (lf 134704670638148) (lf 119310502125705) (lf 119310502125705)) (node (lf 679987) (lf 101165807730720) (lf 679987) (lf 679987)) (lf 109955995041803))) (node (node (node (lf 4630585349) (lf 1026906483658752028) (lf 4630585349) (lf 4630585349)) (node (lf 57727112241189) (lf 8412724220483030745172) (lf 57727112241189) (lf 57727112241189)) (node (lf 1777753) (lf 7969885227341442498568) (lf 1777753) (lf 1777753)) (node (lf 3326217) (lf 122058140106794) (lf 3326217) (lf 3326217))) (node (node (lf 1187979) (lf 126452293746728) (lf 1187979) (lf 1187979)) (node (lf 1387172460461703188) (lf 15301853284) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 15369789635) (lf 1044936278015803404) (lf 15369789635) (lf 15369789635)) (node (lf 3227973) (lf 127558247841860) (lf 3227973) (lf 3227973))) (node (node (lf 10805764245) (lf 1117004865827602484) (lf 10805764245) (lf 10805764245)) (node (lf 55530505150531) (lf 134702523777060) (lf 55530505150531) (lf 55530505150531)) (node (lf 136904835915977) (lf 7969786155846221561878) (lf 136904835915977) (lf 136904835915977)) (lf 3252619)) (node (node (lf 12819095703) (lf 116561655005256) (lf 12819095703) (lf 12819095703)) (node (lf 112163810721930) (lf 1103509466550960216) (lf 112163810721930) (lf 112163810721930)) (node (lf 2023543) (lf 122056528756768) (lf 2023543) (lf 2023543)) (lf 109957203165195))) (node (node (node (lf 188423) (lf 10469720092) (lf 188423) (lf 188423)) (node (lf 24741897609229) (lf 125351037190230) (lf 24741897609229) (lf 24741897609229)) (node (lf 136903762026697) (lf 6051198665889813790732) (lf 136903762026697) (lf 136903762026697)) (node (lf 3162391) (lf 96762392510512) (lf 3162391) (lf 3162391))) (node (node (lf 3288473609) (lf 8265060173910305767468) (lf 3288473609) (lf 3288473609)) (node (lf 1581241) (lf 1103478674856214536) (lf 1581241) (lf 1581241)) (node (lf 1099005867797004452) (lf 999887088138846228) (lf 1099005867797004452) (lf 1099005867797004452)) (node (lf 3342673) (lf 1071975465952673872) (lf 3342673) (lf 3342673))) (node (node (lf 12416458889) (lf 125351037190196) (lf 12416458889) (lf 12416458889)) (node (lf 98531217785703672605851654) (lf 134701315031078) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 7315742821) (lf 891795194960723990) (lf 7315742821) (lf 7315742821)) (lf 3539325)) (node (node (lf 10805813393) (lf 125357748158536) (lf 10805813393) (lf 10805813393)) (node (lf 129757137707148) (lf 999881589775319048) (lf 129757137707148) (lf 129757137707148)) (node (lf 141303956185273) (lf 7453277329477995986980) (lf 141303956185273) (lf 141303956185273)) (lf 116554004594699))) (node (node (node (lf 1138699) (lf 136347495333928) (lf 1138699) (lf 1138699)) (node (lf 130303739076749) (lf 868438) (lf 130303739076749) (lf 130303739076749)) (node (lf 14832803997) (lf 675616914483101708) (lf 14832803997) (lf 14832803997)) (node (lf 3326241) (lf 14899675204) (lf 3326241) (lf 3326241))) (node (node (lf 5570224147) (lf 94566456410156) (lf 5570224147) (lf 5570224147)) (node (lf 12684992669) (lf 134702523580428) (lf 12684992669) (lf 12684992669)) (node (lf 131407277777095) (lf 122058139926548) (lf 131407277777095) (lf 131407277777095)) (lf 3473755)) (node (node (lf 1286173) (lf 136347495776308) (lf 1286173) (lf 1286173)) (node (lf 57729796874311) (lf 1103509463866605616) (lf 57729796874311) (lf 57729796874311)) (node (lf 13503584176538181550126) (lf 891797393312874522) (lf 13503584176538181550126) (lf 13503584176538181550126)) (lf 10469212167)) (node (node (lf 11208532131) (lf 1117004865827684428) (lf 11208532131) (lf 11208532131)) (node (lf 53331750412361) (lf 6494001586253917896712) (lf 53331750412361) (lf 53331750412361)) (node (lf 2007277) (lf 828755801064947750) (lf 2007277) (lf 2007277)) (lf 1138778))))))
set_option maxRecDepth 524288 in
private def p25774 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x10c62de8430885b16f421644338b7a10ca03ec06500f917962dc85e48bd316e42f445e78b72179a77ac08b1de905f6045817c86db01ac1b6436f80d60dba791c3331e4540ce0288486867b12fc19e4fa7810603ec0c081748d2b1ce434a419b81be3e9a0ccc19b0c120662818c56f050540be2b783d486e301ac1b846ab89463c6a193c7050d550c7e19385fd063d19ae3a7866a826303e4098502d81e240ae16f82b6a0530854783502783fe0892812c13b0219088e0ff8222a047030c062848ca04311942414fe187ee3f8280fc2df064540760e08f6ca0370194028807c88db11b4784501987ea147280bc14d05b9405623284b0a0270e8403e50118caa026232ec7330cb918a60f08328817b017405e805d0c51403e18881d09ec30904343464b817a3d84325500d8d8a18d27f9c05d010e18ac7f9500b9e6e14727e2cfc503ad3dee14a8f7a8da71d443695009811a03421dec08f0779401e02e8071000e0d72802c0ed20010f0604783c0a00722f446085731191400603480d09fff0e342034ffd818a0aca7fdc03901313fe606282b69fef18e43474ff387c601741988ff29feb01747f9c38106bd3fc627285809fdf0fcc2c14fed80ba04ca7f5c0c305653fa631c86da9fcf192c05e4227844e08ba39ec7570e7a16827f2c05d047a00f40374fe381ba090414786869fc3143c2c34fdf80ba00fc1c980709fbb0c441554f9b861e0ada7c3c0cf0a02161a343c05d1f361c14343822d002200147c34f9b80ba18f43338f9a9f13005c05e8f890c411a4638286908d7f1cfc35f4fdb84020a1a367c6ad0d9d195632a80bc84eb015413a8fd98402087a326c64d01793e2e05e8f8b02e93f5e35983169fab015c7d74fd380ba035404a80711fa318e43224fcf882e11c2128c08504a13ed62d88fb49f9b0a9418b4fcb85060a247e4c0ed056d3f1e02e80dd035207440988fc58cc619ea7e1c0c3056d3f0636f86ad0c913efe07982b68c9f022407682770c9d3ef60f584b08d671d143594fbb84ee0aca7dcc5d71f6f17d43a187570ea93d167a284949f6b17042eb4fb38eca1bee3ab86fa8e8b1d1c3a246538ca602f27d8c6f30e1e1da2371c7570dc518462e486108c5f18bc2fa4f9581d63e523b0c7630ec23d92316c0e90c593ebe0ff821e9eeb030c0638f749f5b033c2c1468b8e9e1a2a341c73f0d053eae33d86398e7e18e27d3c06104823e9a328c05f026104e602f80bd0ca204e27d4c5b7057a3d8c2eb4fa7807601ba321c7510c853e967bc82a69e1316842fa8f090e753e7e31986109f2f16c43198f648c9f01540544625817a193c312868304651a363a8868c8d0301847cf46558c961d3c320462d81120134054462b8d9e02f431686548c3f1a04343861f0c5618d43668f969f47193c05e4f979f2e01ca7d0c0bd06be193c364c73f0d913e7e0fc822e9f3b03f47cc4f9b80de000c0984f998c5202f2331c73f0cc51946331873f0c9d18a631486508d3b18ac34e4f97800e0d7a7cac089032e3dd232fc74f0cbd3e4e10a88d09eef01bc332c0bd1eee18d2314c6290cca04c27c1cf830d013e460d681309f1f14f41124f8d8e9e1a02336c7510cd91b163a786c49f1719b47c4c7510c991a1633287330d093e1e098806f1f0b197c7c1c74f0c693e0633c86598ea21962790c08f1e413dfe31586869efb1d94395c7570e55089e34380bd0c56194a110c221003e089a7bdc1f904593de605e86991eef1d3c3254f7580a602a27b9cef90ba93dc60108033043d3dbe2e3860f0c671d8431987538ea617d27b6c3f509193dae2de847d08593da610385ac9ecf16e422f853f0bc5027604e83de9ecb17047924f638e861a863ab86a09ec3187c36b84089ebf172c1ab843a9eab17d424b8f550ea93d762e785b90c2e0b842f34f5b840600d27acc4950b6a104c38586e5084d3d5e24986e31eab1d5c3844f53838a049c0ce4f258bda1842351c2bf0bea3c9435145d98b621762372c7470dc93d4637086f98ec61be27a7c43b0dc21bb63b186ec9e9b1d1c3514f4b88fa3d262b583d49e8f124c7a2c7450e8e1c2a7a1c5bb09b618142164f418b6a110c20984249e7f08041784f3d85e23cee046820104ad3ce61fa8f1a87730ccc1dc4f37811e0fbc19983c08bd718542f54f35854e1a043a786989e670bdc1784f31818603142424f2f85f6182a1b4c06b06d13cb63658f2b8e66199227cc36b09f2140c2d64f298192033401a4f278bea1c54792c7470eb1080e10185ac9e4701ac1f783689e430fc41e04f1f80d6178c2e683709e3b0bdc4904d0f87f2034266ccd1919b210dc6874f1b836e121278cc5cd0bd13c5e23c83de9e2b030406581ee9ddb16e42f5448780ca03c403e43b9811e0fbc1dc4483890e033c24146318bea0c4c3aa87570d6118be3ac86310d461d5431787431dd93c4e24082ff0c153c46240860a9e1f17c41d885611e1b11bc785c5f50df23c263b187528aaf17c42b083b10aad3c1e2d885d709a23c163a187138eae1c4a781c5f10ad23c0613485f50d2a1ce43ad4eff8be20ec423a4efd820a042c0ce4efb8b6217042f685190a3a147c2b885d70c1e3be63a08ef78ec61d8277ac10b02f93bc67788ef3948611145364ef18892113c5194eef8832106c01a4eed8bb2164c15e4eeb8ac62302774c5f1082e11ba2eac5b10ba9) (q (ReplayFast.packedGroup 6 0x1d0c38987250b2a13427efc74d0bad3c7e1028238913b3c7c7ef4891913a22441a2888884cf16dc350872504ce0b0a7b7c5ed0ac615cc7b7511b841216b288cc5fd0bee16b410482f0a22f3ba422491158df61c2424a4653810a0a34329511383fe08e2888cebb092236ba887c0ed04e602b2886c5c70c1d442e0799109836e0342883ce7d071a3a52882c3f706dd440e65f80411a01440629689e2a1ff149c29089de8ec31d843a04f059e0a175a87ec4b509a943ee1e383c518d541c6838835c9f673ecc23850f981d631c287bc397071a35620bac1ad01fa05d287acfe9081143ce38687589feb01247fa50f181f203f462d4ff79fee0942877c4c321db17442d650eb818a160a874c3ed09ce0d7a873c0c50472007c03e50e58aaa438e180824f05d543862c7860ca1bf0c2417550dd8902029c0d150db930621f42978972a1b33bdc30650918602424286bc1eb08ee12c286ac4b309a1434e2098441084d432e20990caa1a31844867c495219b1c343b450cb8882184421386e50ecd432630b860aa18f11dc21650c586021842861d0b5085943063748758a17f157c84c50bd8dc61c4c267859b084942ee2248494a147170485150b98c32129a85bc73b0e5e156285ac5ab09b542be22290af084d42ce18082eca16319cc3ac50af8dd242b63a585d8a1571bf43728426a15317042ec50a7898212fc01a50a585ee182a359c6b30629428e21f85d8831b045c0c650a1888a425a84fc72f0e7542762fa858d0bb1426e7db85d4a133021c042908ca12f3edc2ec418b810602040e6818aa12b3f3c849d08f0df942460e28322a11f1d142ec508d896a1562845c41508e9422603086cd0d923dfc7d1800d045d421e04383eb0da1421604480eb01a1420e00e821e83a307448218094a103190c3634cad81c2035406f8cac994b0d7c806807283cb0a4c14f8ca483670fd40d98ef503ca121283fcf2d026541f6020805f01ae41f4098865f0c8141f60c38094a0f716ec1125079807e037c126839300e541de06c83c9008a026283ac47b034541ce01f837b06be41c68068070a0df41bc73383911cb941be1bd83851cc141b602680aaa0d715bc1ee506989ce15f2257c465095312bc2fd84a8a0cf025482181d2a0cb06c4328506381b601141e680988a1b00c408283710a13142428685aca0c311fc305505f859e417619b83350b593e2e04282971f15416e7c1822ea0b310542374fe783e63f9c7f2505780ce06fc068505580720e341e6807120a73f4404b505185f20bc2827c47d0c1541360e18d0ea09712442035049865a0d72823c03106d141160e980972087190c33c5041845e00541af503f87f2161281ec3f506e140ee1fa836ea073196c3224fab9f56074a81bc3f506d140d60e990138cf6198c0985011879a025a7ffc49103a53fee27f83708d0b04cc13fc6850469005e795801684fb09fc13e860a9feb108c08e4ff39e7e087a7f6c63900e53f9e31a8f8d04590a16196835e85030a1430382809fc73c9c26a40af825a3d2c0574fdd8c8a198c3284fd38bea1adc18a4f9f80de3e147c84f9787ce102278fc6350cbe19423b1c7590e1a124a3afc0812021089e03082268c4b0184312475d8bda3e7a27cc06b09f11d6e1f48ff28c3f018c30f475781c23ffa3aac2911fb91d462f68f968e9f02047e947478b723c7a098c1a902611cfe03590128e7306a47f6473783523f8a39ac3e51fe91cce0408ffa80e70174039406f80ba01ba038c05d00e101d602e80748ab717bc2ad45598bde15622aac5ef0aa9154e2f7855288e717c4239446f8be211ba269c5b309a513562d984d482eb020c0ba422d80c208b204cc0810131026e040809a84a702141294177810605da1afc06306bd02560408094876b021c1da435d80c60d721b1c06306c50d86031836084630184118423580c208d2117c061045d08ce03082328267017c099413580be04d209bc05f026d0ece04383b2812f020404b42c18b6e0b0215fc5b7057d0b0e2db82c2885716d421544298b6a10a2213c5b5084d0af62db82bc8baf16c42eb460d8bda183223ac5f108e911c62f884708bb716c42ed44258b6a1092307c5ed0c1d184e2f68612899f16cc26744d18b66134238fc7470e3d1bc63a386f08e2b1d1c38a47258eae1d52349c7570d25188e39f86228e1f1cfc392465b8e7e196a368c74f1fcd18763a7861c8d731d3c36846b78d721ada354c6b90d511a5e35c86968ceb1ae433a470d8e1e1c32380c70f0e011bce38786f28dd31c3c37446738e1e19ca397c7390e5d1c8639c87208dab1ce436a47178e721c5a2d0c7630b411ca63b187288d5b1ab439b46df8d5a1b7a361c6ad0d851c1638287348e4f1c1439346f78e661bda33ec7330cf918863a886208d7b1d4435e45f58ebe17d23acc75d0be91d563aa85f48e771d6c2fa46278eb217d22d0c73b0b41005e31380168c47188c00b46218c42005a30ec61d002d3dee0308f7a9f2303f402f8f909f4f069c7d34fcf8be23f3a308c5ed0c213d9e2e68f668bd716e42f54f198b723c62057c089015d02b604480ac89bb16ec26e43bb811e0eea1dfc08f077d08e6034823884af023412b45e38b72178a217c5bd085d0dae035836a8157022405540a9811202a226dc5bb09b5138e2dd84e289bf16ec26f44e18b76138221ac5bd0869) (ReplayFast.packedGroup 6 0x12740cd806b1b6a01ac1c68bd08337127403580670c9e36040cd81a91abe0e346a9419b893a07f406e803b06e601ac03480671be6388c6af8e6501f2066c12086351f56197c247873917d235fc7614df3893a07f406e806b00d20e3461c81d30cf618e46f9819b1c3937ce0358e5c9873123c61c4d8183fa12743278df3071a360403580671aa537ce327849d03fa01ac0338d5f1b0303e48c7830f1f8d35fe0d480f901ba00ec31b863b0cb219f408e81d3083e123c8d3464f893a07f406e80c100d601a4033801902fe061c0c08d7f1c46357c6638d81035202a412c8e3b0c9e09cc6f98e431fca07cc14a8ff69c77019c0358d5f00d2388c7328e3b1ec135fe0fe817f093a0e346bf80cb004605f271dc06b051e0a6c14a8e5705d238ea6bfc18100d635fa5f3c5c508761bcc8564bd9847a3772250c18709412f3604281f90c41128606b8096893b01940358c3d093a470461f449d80ca01ac8ed8c2302c612845e6849d18811286032806b23b612846204bcd83fa019403591db091e2f9c61e80e523c22b9c06080190c162f640bf8187179a02ac2b780a897b307f4032806b187a03940338bd90352476c247805b20694786032806b00ce2f640d4805b206a01ac0328187179a030400c817f05ee02a2822c187208940e602080d72071477e26d91dd8b5610ca8edc06500d630e461e4be9888e112c839880897cb01ac0328be517d20dd45f351d980d601948ec8c31187a0e2c62151d997b630ec1ba8c4aa3af0dd46034bcb979e0dd45e551d5982e0dd460d51b998420dd46124bdb86fe46e25ebc06700ca2f5c1ba8bda9f573eac03751ab80d646aa8e9c2610131474625e84daa39f1aa416151cd8b8a1762682c3851a0947161c08eb49ec7175c7b182be9b53037c120828f0da204e431a800300dd07f60fe8da9238a472e1c0837b070a3ad28e4c1f9044d47160fe8da900d647148e3c391072e3aaa8e2c06b23873b0c1c68eac8d030a543404fe7847a3f9a6d4c1fd00d601946d48c3f187a47061c48c309b5301946d491bf988e0dd461b4da980ca34161be837718692f563b08fb483fb07f45ea8d0500ca36a41ba815d184130ce1f2806500b646fc6078085052a1b44320854d019a03040328027003215ac2b684d9015a0eec5fa8bcb1866097c1e38098a37f009412b856d0a9946f606082b29b5307f45ea806502ba3092682cbd503fa01ac032815d18452f560fe8bd5071a01ac0ae91aa97ab07f4035815d233239ea5e8cda9070236aa2d0c593057d07f603581fd17a2342a0fecbd506f60e0468241fb83fa07ec2d04bd580ca2f445ea51bb8d961b247958fa3001604ca8dcc3791869307e25a855f09a1302e60f8c0aa36f1e140e687b8a36b15342a584bd09c146ce060854d0ada0aca28dc6a10585145e28d85a70a2d46c60d48c58a3573a0c8c3c37b1cf53abe08e841f08d530e661c91ab071a01ac8c38eaea073061c81c51af88fa10ca8d6c5c10c1946ae61c806500d6461c62051a98ade029c1ef4c3986ea0e0406680cb00ca121461c51a7a0e611aa8d2c3310765468e35082bca073025c81c811ca3430dd4610519fa332308a652c015000a32928cec1c502cd466e2098f5e97a706a43684bd180d62f441c0838d1a052f46035806517a60dd45e8519987020e3473b51578b9e0b848ab4c5387020dfc629519787023a1a8cac413084941ce2e7806900ce0b8c16d4e03865a41ca6e6cdcd048e380a8c9c23b047a3072769d13d057938ce035806700ca313c5ef8437188138c621b87f29c4f3b4c7188e2709ce38ca769d1931da213a4769519389d613c477351919d0e13c475150d9a1b21c1a60fc23b183d437617f90dca31f030415b518d848208f46ec518b80d601a48c4c4bd0a31461e06680cb090944be301912ea00f18ec3658381200d187e30f822ea30b16ac105518384ae460617b82eca2ff0cb41bb835ca2fb07cc14e822ea2f711fc2164fed9fda1b6a8bcc021004e00b40198eef086145de1fb836aa2eb141c8895173818a16128b8c0a9015a3c4617c8f10a2df06b407e8132a2db0cec2d6516b852a08d28b4c0e900f91ace35985daa2cf1cbc37f50df85ea437a8b2c2f50c153cbe30c8f2ea2c7173c2a385e2a2c31674160515f896a133a899c5910b2644ca256c47b095945762e085d4a17b0d1c85e44218b36108426a47b1897a1ec28adcc011c160dec70651599bfe383c2a88e18a2af185c2f251558c4e3d3415e51538c2e118c2f3505ba0b601ca720ce41197e097472951518dc21bb421e4c9d88ce179a3d8c53d09b51e1e3d881170f0d32161308c9c98ff454464283c518fd45461e383c91aad43ce8798494a29f005c098514d83d60ca28a5c6e9084945261d88ee88fab15a43ea426b854209aa66dccdd19b6060c6335147824e06828a2c2bf0d521d342ec47978ac21e5a8a1c089011a0a1c140856d2255450622c842ca27f134489ec7170d4944ee08781a0901f1e44297880e8fab158c3ea51398762154a89bc415084d44d629d8224a267109c15f91318d521baa27bc4f70b5944be83d8288a25b0a1c05f82b6a257006c0158224a253427c2aa5127903a158c3cd4fdf8d523f7a7e8d03306511cce01c80711fa21cca892c1e10645448e044808b033f11ec0f1819ea24302fc159511fa182109288ec5b10baa))) (q (q (ReplayFast.packedGroup 6 0xbd418482ec91c724442b3856511c524464888569142123862b1856111c148962279223822e47ba910c1cd1fa5487e22791efa26647ba833c091051510a68338428a18316dc84b442ba18210aa3d5c7ab154d48760be82f0a4370c3417552198bde12d42af92179e4e134290ac7430df63ba2909c0c5078148462e28a82a41f07346e14a6188922982906d1d30bb1482e04792099dde10b2903c123006926862e4875c90c7218c4d0911714e5423e2e0908ea40b16c42d98974a407066c3e45201a36a138a8ffc5b10b6e1eba7f2c5c51fc947f608782bea3f716e430a860a9faf3f5c2ec4a2d889228b2846c55f21191eae2208a7683b7076c068458b89020f7a2c4c7ab0b12162c2ac91f9a2ce11d23d5c753216e1be43d550938b82113c8499058a2ef45dc3b34a6b888a29aa8fbc44508a2273a8fac45113ad47ce16c91f18372041c0be51ef8bb241a63a186a10dc641a27a8cee91ea2434a897c5ed225d47962f691e4a3db1d0c2ed51eb8e4a189c3a18f4d0b42175a8f4cee9150d478629d84bd23c1479e0e6818ea3a314ec8e851e59e1641628f1c30d05b147862e68512a3b721a408b8a52a3b315cc55451d78ae629428eac57312f126e622484531371474e28d8742a397109421d83750925471e20a908b1ea210928e1c0e70c9540a62979028a15f104c8575107a20e309a8e0c6f90e0d445e0e69116a19316e486451bf8ec217628dec35709e5156e25c85730ab546e610084e0a36745742ea91ab8b8a25728d4c3471e81126e2208117039a126c86951a7825e10f2857c1170b8a42ba8c7c21d09c145de3a28fb4a2d721b408b8a58a2d33d3415f51538b6216d44a55141841a0b0a897c7250e863ed2880c4eb10692a062208a80a16f17bc85b50ff85be0b5287ec5ed0e4a1d0c8ae50ad839a062284fc1cd13552746226844f0882274284cc8690abe2192836c55f15492cd65de8491166941562f7855f20a941a621390678b3e0afa82ac4b5216d41162f690358b82425a7dbcfb70bb5404e40c855f10154046227844112b5401e2f68ff78bde26027f2c449212d3f7606b90669f1706bc7c540af80a602ba329c0d70ca53f1e2ff912e9f5f038480342ab81ce0aaa7d5c3ed20d114361fb850c8eb703843ad4be38abe2f8a7b9c04323a52f6e1c38bda9ed314848804f6181b64042757c0db20a9395e14b82508eab038c3aa474f80721d3a721c477228112260de84889c7f06f40be44a18082128271dc481235138c62af90fc9be70b948a9413180be04c239fc0f10e7d1f7627d87dc8f2f15a43cb4dcd809a45a26d5c1bd1de92036278861e8f57166c23a479990361eac2db880d0bde15743cc873b0102021434a826d04221e3a406c5ef0aba15b4406909f2131360610b826c9abf10cc6abc10f0585329622c84a6895b079c2564c4d81be187a61ccf8500e130ce0288fae985f0fcc2c3461f994a187a616c3f91823070c2454c0f83f245aa5f2c05702592f8e1a490fc97c32f8455b856514392f862b0855f14252f6623b842e958f172c2e285c9158d2f5e1c08be897a7174425e8512979b03c415b4bcb822e432a443c349068e221a4eec9e121fe277241fc1f3053608b241bc0e920d920d62e08f730c1920c627f9176905f081412b482d9b9a09045ec47f180960e2c265834e89130fc424447e38fc61fc441a8215106d1fc61088213107d1f8e4168831042e20ba169c08f00ce0b4c7b485ad067600d23eec5a70b4a16ac3b8cf6904711dbe2b284ce8edb1db43f184490fb91db622784450fe107f624081a28337066c0fe806717ae0dec1c08d568d231054212449b8dc61c2424d46578c1a3be42ec465380824112205c3c71afd0d5636f840a804f009c06683c083fb066c3b68bd300ca36ac8ea828f1b02357c0b18be501c647642f081a903fa03e41b9805b1c622f2c329865706ea30e40eb8355010a00046078c3304ea46d232bcbd3051e058c5f280e302c62f9416f81a901f2016c3b7835503ae123c6f9465380ca1db40cd80cd0ca60fb41f285831899194e032876d1b56066c8ea8d811abe058c5f283111c622f2c5e9828f01c606a40fe80c100b6006432b8375187230b43b881d302fe06040548be104b20ba460781f904a21a44329477180b6404a32bc16317ca0c445e9828f01c647642f081a901f20dcc032805b186a30bc19680490ee20d543268bcd18222f8c0e9848f0cad2f8e032818105d22f8a32bc0f90da2195c7574e3183361db45e980651b5647541478d811abe058c5f280e3035207f407c805b0102061c1aa81d3091e30e46f9c065019a032c2458c4886ab19ec33b86630da20d540994dab8eda36046af8163033607f41b9806517ca47640d485e1236646f48c791b504b20c3c13b8bcb0082061c0e8c0d703a12f4e034806523ae300a3c4c37b1d6d1db60fe819b1abe36041bd83810eda0b7c8c78e5e8edb0e041bd876d00d2090470f476d81be00ec037863507020dec0b1806900b61db43c48e1f1b560d541478bd29b03066c8e58d811c62066a6c0c19b00ca46fa6afc19b00ca357c8dc4d7f808203e40d48fdd0941357e0cd8381235512767518e8f0aa238fa0cdc06b093a066c8cc8e8297a30c0416a419b83361274035816317a12fa65f4838d07263b1a5f4ceab07323ac25e8d1c72385193e1c98b988337) (ReplayFast.packedGroup 6 0x24328a0c5ed0b6e11fc2fa9045225e45a4354843f0a3e16ac21a84df021e45028b8c5d90bae10fc28f90c2a233146428a83f706d13fbe2b587b08b4316ec2b58f1086770c047a840a381460ebc79b85a106763fbc1de83f323c2248c472926512310cee2d0847f05f245c491589250b76186c305856b077e0ce419d9118a2e31684051890308fe0be42dd83af245616dc30d860b0aba28427f7c47f05f216ec2b591e50c16136c2ee842d086a0f7c0ca91708b4316840514a118bde1d4c37c873b0e5e11cc23781710b3616442ac875d049e49ea41ac449106916862b18f370bde16dc1d785a11ea20c047f791e10ea63bdc37c8a1123d347a45504a119422184453d45a1a456158c23f82f90b7617bc2db861b0c1615ac1df803306720cec12b85ad05d616fc180875d0b422b3a8fed1fd0865080e101821ea457437c8dc9245077d47962d59276a37315ac8dc90dea27705c423a4f518b9e0be49154a9d88c64a5234ac5b724b90b062f685f1153909b62db86270e763d3434a82c104da024489d40a3875e028c7a889cd23c94a3e2348f18a49b17c4926525d8e4a476e3588316a1270734948818e9eb311047ac4f51a126028c1d78aab14a6476c54c8f5114fd48be25e92118a3e137a849c0a3212648bc41c9210a3cb16dc8f2522f85f216ec2b584810c16294c9178617159148be565861b23a20be41d78a99158241642e387010ed23c9418085cf24570bac417928ea42316dc1d791e594a62a648f28acaa127028c55583af14a62a648498acaa2e316ac19c8f3d077e3c362b584e09393437c184922e90c709841614839943a15a448d40a3814620e454c89cd0b6e0ebc4314839875e20e454c85b7143a246c2b4886390c6105c53f4839953211f42b583af107210b421f8ac91596474422f8ac113ca29fc2e38357082e3ba421d86f10df920e623e856b004e16f404785ab0832138426d83c1018a0f7c02a80a91dde45c417c8f3f032a10d42ee8ac8876f05c448840a395560edc0518839077e00cc12b90de907311f490880a305ea3cdc2db83af08222a64431929324de1d1441c89c890c717c478640a381460ef45f083bf10c6033c01980310672095c8b48609243945a6219842d021e10fc8b440a388fa028c908c433085a043c21f9169139b2adc41cc5671235028e79b85b7075e10641e080c5014615744e69237242220e24e6c449139a48ac5414839a4ba2a62051c47d07be4a640518053086a10fc41c8acaa533174c2de861b22e14a5e21f9294a50b1714860527788fa10cc2b584c106764a0c1e08103019e4a140be43b7876e0ef41df80cf006600c419c833b04ae4464304847f24394466219842d021e10fc88c855d22d345a42c6859922894466270911909b50ede2b5847d076e0f0419c833b086610b427084db021e10fc88cc20d0a3e23521dbc56b08fa0f7c1db80c5004e16f40479297086610b40878053087e49dc8b880a90246065488c8034a52f15ac23e83df018a0fcc2e980271e6e16f404785a90b56138426d805522e202a477785fd1e7e07fc0ca851d086a11842a5527f9f6a482e78387430b3a468a769c5931da5445e02980a891ab474c2ed486391c60efc19c80210066009c23f920b086610fc08785a10be21634480927f151d20e691b88630ace23544808839222e23e2431c863151d4a560938434a527247c2b38abaa52316dc33886751e9a17d42cc82be939b112422989cca51f0b8c16b528d842e085443951619e9a4582945c5d1098a16b2944c217042a21e293ec5ab0b5249f291fd23f02060bc2943c0a307bd4a1623e83df032a10ca941c25705e145a62d89168a50316c484b527f842e4832939c59f24e549f611b851ca13716c484d527b86020bba2d0c5b10c4e3d342168433087e043c2d090c0939317047da85d90a3e10fc2248453074a27221c1c395071e0e0c75552799e8a1762939cf4d24e60b028b4d0c10c4e164c8b452778b4e16fc27092758bb208348e948af842222ba939c10f086544fe89f82c2a4e315844fc526f8dfa1d9c239926d9eca42ce0b890b29efb0a943184a118ae628447be910ca4d716e42e785aca37346e412b526985be0b5a933c5b70e4949962b0925ea4c73ba451a515f8eb21c047748a369e0b157c782915ea4c3105c51a525f94223df4927525d8be2425a92dc5670e4949668af914ba2961c6204ec4810139485690a85d4a4af3c9c8af51b9898246e2317c5b5153a260448f8acd155e17c42b38217089e18ba924c6a9249149562b28349223d494e2268347084949463b4924f8ae6171c306524d882a447a925c2131e0d49262c982bca48f158491b4a71888a29c2922c03304ad490e0b882eea483085c90c523f85e2486c0be523d8b46169428951558b6e455291dd0df0612173c170922ea4730d5c293844b0bb21d2439084f2a37b12e42b991bc945b28b451f513da27a0b0a91bc5ed0b824302451c52f1145472e38686f30dd2172420991caa46b174416d511f8b6a447a919c95b0c22261a918c3010eb948be41782d692f7261c2b9897aa45717042db85ed0e4a1d0c8608fb5087e147c1d248ed8bde236c4768561245548b62118e30a2db0ce48b651cfa39e17d2915c73b0e5e2842914c445089e299a913c217058523862af88e0942312e42b985529197158c2b088ca9223)) (q (ReplayFast.packedGroup 6 0x1d6438087250eca0be4507817113de2a843a88a9493df2a5c5088a090762493c4f74a0d9dda15ac46d91f4804f0be494e8eed090215ac0138a0c952f3f3c50092a3146d23ae46d88eb04a129ae12884bd24d6173485a85f914bb0b8c2f24a55858a0baa522c56b09b523ae05182c10b6e0be45228839141e1d640b888ea948b0be42b58eed14734a748398a0da52e136a476c2e30bd123ae3808a0d14a5236e0518a451472094429d85b705f22ab42f788390eb21c0446d88eb144a4a8c55048eb94ba23d246dc5ef0eb21c0446d8a6b1e79236e52e88ed11b60ec44754a4584a216842ef85dd147214ec2a086e701460be452a8171148a2a5a52aca55250e4784893856314122464380925094ab17bc2db8eff0eb21c0452a8f3d9412240a52ac5b7056229ac4d688c914aa27aa535c5ef0ea61ca43ac870114d6282454a4eff8b6e23c452eca5b0bde1d4c3948a6b14a128e652e88390b6e028c5298a39155b05c417c8a4504a2028c54b4a5d8dce028c12885a10bbe294c2ee854114b92a5e17c928324d62a06017803308392976158891b134e23044f28a55854a11347274a3985821d643808a0d94122a62373c6e71556028c5068a42941f173c94189d980662762506c5b7151a282c20a8f0e8dcf3bb437382f90ad629147f984e08dcf1b9c55585b7151645a43ac870102e22824546493b8e4a1d9430648ef87e20eea347c3431e8109468dc82510146454c17c91b284a346e41288a9f0d1e23bc49d84150b6e2834220925d143e1d6438089ff07624162506cf0f141924ee5408aac9187247417683011e4a164c15e8211118523be34785b724ba287c351c7590dd21054507468f814649742db8a1f0eb21c0452a89f50762498a128d1b90d4623ba0fac1f50c461a3c12848efa48a23bc49d9245089e16dc16086270e8a3d3451c8a5d0b26170c54b84bd1dfd297616090c0947316dc92290449277028c51e48ef9516028c51c85b712762972351d1b90d4623ba518c61d0d760d3a351ca310d453bfe2ed921105792aa625e84de946320e422784150be216dc3ac86e9141f1c04213810f141e05c45044a0f85f23cf249dc5c521411a8e2f885b711be1d643808a31082a0be450783b11dfe05c4178824f216e163c2ce82f92506007c2db86270e8a175c351851f021e24ec5544a0f941e48dc22289f694d73dbc2b984b921c928c655788df14d648da477d2a5014623bc2f885b705f228c41d8915f0b6e0be45084a318be216dc52b85c10eb21d74380830105da05c47e78a30a54b028c4f946e78146290a36acf570d210f462268343080210941e886d50dcd484610692109e8f113495349f19e8e1762477c9f10ad2158447749f193e2158c46d4f3d948a3cf494184e1003e24ee30292a49197232c49d88cea54f0d0c92652a5833a068407580aca547105477f4a8b8be217bc54552a18b22447a94fc5bb097a43b2160c5ef0581427684e86a9057a16642c990969413105423848df941215842b188de941328242b4890aa537166415e5297898212fc94b528794a6158c4784a3b8be217bc51d51f589b6138c260821e9ddb12042b59286948b130494149d1854a0c4a4dec089011e0f6a4dcc9bd13a226e494d49d9805e107477649bd937a47d44ec49bd9456291422589bca53b022c015928293b327642218a6ea53728d422389c0804f009c1ea40a3953a028a8d9c839127a25844be91e51309028e093847f237248ac21a843f0146260c80388390b621c943a191b3253321f4299892e9f6f16c47db51b98b4246e430d493b8ad224ea94bc2f9006a05ec94147c383361f0a94ac9051f9e23f2949c08b0112068293dc4c104151a8e2db86a288eb17c43a986f91f9e11d44c583b1132949762f885ef153542763a6909ca3cb0ec45084eed8b7613042d6463388c60b9477640a3814618cc8f0cacb0ac6248a319c0a30c6647845504a9d88fe2a728f0c47f252e0be42db8a871ea717c43a986f908fe3f3c87981711ea5443623f9296907320e42b0856311c93e7602f8f9c938b10044f248dda46e114c4e24751897215cc872910c8147028c3a8925d24ee2374893ca990ac6240a46ec47f0aba16ec17c860b23c204ac893907323ca136c27085dd043e10b479f8201082205c40ca82eb08e20f74180870110721da42b085630c22237293bcac90ac6248250fca1f0ac2158c4734a1f923a15a450f525da4ba1d442f685b7153e1d4c5318ef724d30cec308525d8ea2028c2f685b705f21d4c77b86f91e964974508924f076249a2921c24f248549a65118a19097a14ec4fe84df1f9e05c479e525d8bda16dc3a986f91dee4972932c53b0bd1497617c8a7f22e33f3c85986108ea311fc17c85bb0ba61d442ae860b0c3645c48dc92459072158450251718aba45c23a8c6330ea216dc5318449208948ae23f812723fb118421a47518bda16dc23f82f90bea1d4c3a886a90df247f28b8c47f05f217048b887430e821a8437d8ef71e4a47f618091fd245611c28fec4110b3e47f2319c633156548ae0b882ec8c6718cc5465207861249a28f2c47f0b56130425f92070865450610882bc8c672aac8a0863322d216dc2f68a0b07621d4c53686f91dd118ce2db856b22d218ca554cf3d09c518ce2f68ab123a22aa4319924ea3c310d421985dd216945068a091698ac6) (ReplayFast.packedGroup 6 0x1bfe2c8826d0b661bfc46785670be240d44c047238b8246fa37fc59104da1bfc2af85b305f241142af85b31ea6257237fc55f04da16cc822834a8cd7184484787668c5f112480889408b2309b44b08aa10b8218bc480855f096a1642317c9610ace18bc550826d246e112491588dc8c5f09b455085c10bda2584335862f1202157c860462f8c5e19ae224844f145118be2b3895e8c27112422788e88b2340a443845779e9a357a136c5770be2082423f833b123a16cc17c86130c4e1d4c37c862f0b22093c1368171252a11c410b841124e509b62d985f10e4a1d9417c82ed0602268479288fd0b2609b2317c33b0aee0be430985f1041224743178171067617c448e85b30ea61be47e78a888c5f11fc2d982f905e2249412785f50d2e360404891468c2717c448e85b312b6262c4c345a1889216822bbc33b153d0ece297924a869708242d8833b05820d2c317855f0bea1cec35487170766265c4c243b3920e26744b2434b8b6223d452b894d11464902104c33b004e2af419d8ab10676248410489f9067624742d9925d06962a6c3a986f9076e28221a5c33b123a184c92e82f902fe12d486f824f105e0ecc493834a876724440b890df049e258c50486ff0e5e15544bd85d1240d0d2e10b85b30e761c5c718834b06820d1c3a987290df217d43548697096a41542aa8d8104d215dc06c80970c82192433586b90dbe0ecc2048a091eaa3e9c16146138b6649744c382170bea1a5c0f090df06120b7c127831f054209a2104c33b123a16cc92e82f904122494482898b11f9082619d891d0b6649744fc87530df217d435487250eca0be41048acd12fe2a6c5048171118508262d9833b24ba24744fc87530e521be4392876505f22b3c3a889270e46281c49f8a1b0c2628242c892410ba215c40b8882f0a3e145410492828e470be419d89f9123a2b3c49385b324ba1d4c39487250eca1d4439d87170df217d434b817f140205c450489631336085c9208e31068e0d2c391824f05d60c043088a648e47085c4968d8104d214e406c80970c861c8a500c33b159e247492e8a00924f16cc8f28927042e258a500c5b305f20bc412787250eca0bb418084810eba164c1369232923b159c2af891c93f30cec52c49ef804e2a924d4c33b157926762d98567042e489c916909c932f113c2d9909d0e4a493426591ec932b039c204498d842e42724bbce3108460b0a4afc5b3212d1566127855892af0c0449cc5c9082e3ecc79248e3a3b22aca19dd23b067523860b8819c88eb433c792433b804e0cec23a88e10582255c4af88e3127216dc4b9493985f21c948f2876524d229ca471c8e113f224e42e488e292bf285c55d8a7912ee105c2db8f0e92af2a4c52f85c912be238e2db8a6a88eb009c19d898d0b66238416082f908ea238c4ca91e50bea1d4c34b86f9132e255c2c8824f114e23e4496c2171259265e2d987250eca49a24cac5b305821d4c37c8995123e452447f49958b660b043a986f90bea1a5c4f789811506085c7e7817105e22314127892d854a09a2471c8e111c616cc16088e10e4a1d94496498b8ea61be4392876522e124b693489fc91c716cc16087530df216e417c8a011f9e05c449644758b660b0417c88e308ea16cc17c91e50e4a1d4c4ca87650df245c223ac5b31316172420b875d216611d24c6c02706762a844708a968b230bac178830102e21d742c8847091c726344cb899d11c626a219dc027139a0cea309c5b50e4a184c3b290e08c271c943a987650df21ca43098a090aaa0c0492149cd939a158c2af8912867728340b882c1004e283c51c8a9114ea17247e787010ed20cec7924a3994f22a4c7e787010eb216dc4bb4a0f941a05c424082c10b6628e454b8f0b1f9e28242388a330822283a54bc5b314c617245354a8fa1b21252535d2311ea128e650685b302e20b043a986f914232a847e78a8684db085c1364a0f824e118c2174a0d85f216e4496c5cf153a24b2501c2e30bcd253e2f79256928717c42f78a8e926f0fcc8b683c09267459c2a948e3882e3c3a470c8e111c524b694182f1005e24b2498d05d06e124b6019841d223524a62d99218924f17bc2da8f2717c51b9e1a492588d47176477c860e8b43171484a425187f21212051c5b12089009e01380a31dda15ac12882f90a8228e2051c6e70146252417c85b523650f461f883bc804f094437380a31262009c29d86e701460f442d085dd12d625244c2897d056216048ea892f089a39b44688927054a21f2013c02707a30f4437386a3126d232e37c84708d47028c1e886e712660f4437389350b6a0f4416086e71252113446586a292531b9c49443d18dce028c17c83d091b7113446d43d192d60f0c46582c1128625241e188cb0daa0f44496494392ca250c49585b5089a1d648e5894e9263185c2d0896b127a24c449786d5129124c64a1892b06861004226894f11b73d5c7a043d1876216d420a8a1107a224c236ac3430802113436a46e784a2236c373915691d717c42f78a028dcf094446d86e70146185c2d085410a760be441c85b705821c943b288eb141a16dc5358a0f13a647944f54a0f889a283a535ca5b23ca28f2507c4010b6e1d8a506ca5313ca3d1c54c48eb943a28949278a1891b7236c53588ea93df0ec48f448eb91d616dc1288a0d058220e405187530e52)))) (q (q (ReplayFast.packedGroup 6 0x122c402815505be46dc3798dc289db3a6c21b8e8682eb13b471985c9100a043c065806900ce008c2248e2f1ade05d40bf817d1b063e443338f7f0e46483411e883e82eb201422480671ade032c011812702fa05d46c144eda0e620143d7844909da049c3ba44ed900a032c011817f02fa244478a920f0f390b262e78805059230541648bf30b5220142df84ed236d16fe5f982c90b7e3c54379c7f5019a032c03580670916349421b8db88b7f0b242d484ed8fea10fc8bd876c859336045f987b30fee41cc3b991ff100a16fc02d882b0bda1e1416487c90fce11ac209837308761bbc37986f10dc61c943b4870b232a3c94306849509260f2c181830507ce0d6e0e7864a85932fcc3d98d810f0a41cc90184611b0241cc3d98bf30fee0334065848b09da174440b835b00d2019c697878510561ebc3b9880500ca1f9c164830106060c1416a816302ba363467481cf0226218a164d0d12196386c0e2810f0592059a276cd8120e61ecc41587af23fe20143e487e7082617b43b985bf00b6174440b835909e213b430687150eca1da4371873d0e1a434c07f82b9092a04648a747c997e61ecc8398d81240611843c2c0cd0196122c839882b100a1fdc2d4806b00d21f247658e2f0fce2b343b4870d14ae45ec3c24d818f661fe683987f48fef41cc3dc47b3900a2fcc3f987b30fee16fc2ec874b0e1a295c3a086ed1002105c2d0843d02eb3e440ba86608fef16fc2ec84990ba21d0477b8723060a0c0c6af87f7249e1fe26afc5d90e961c343a086ed0e861bec20b85a11dd2124c21e808307c63e7224cc74d0d6e1d2c38681cf0932039c18b4c8585f20bb25f9c30917e5305622487f297e701a403390fe81ff03fc07c842697c713947014bd989e244023e4c06b00d201947178ecb159a1da48e583a70f912b362df860d09e2174440b4ac79e4e1dba55cc44f24f12abe3a186e3232920262b691dd09c11db63b687e708822022155c2930555249605389248aa7157c2a946338c2e18ca256c61909592ab62b7918e953703647b94a078ada281a54bc5b724092a4e2e7861505c63272431c05f1f311ce630c90d687b3017c8dd43d787b218141eb4267871a00fc03840039f5e0e0479587390026000c838426590c617cc132826723b5218e39286270d623d34431831694fb16cc92d4a6b89264334792442b8b6a10aa532c2ad01a1130e261836882eb19b40ba4a5f88ba2f6252bc1cd092928e6564856114451d863b0915c9453022c0469050943703a40564a17897e136a0e8c04103560742507c2fd03ce41d2506c5d10a31281e260821b09b9280601a817b05d927e60bd811f20492476563891c93df106421949e78116023417849b78bfa068a4d4ce37190a375a4cec1c305d9266e0228f60932f00bc841498d8b6243f24c5c4bf09c104ce099800b0da1261e2a8825293030ce41dd497f88ba10d24bdcc271c9e0904709497785ae25c60a882dc92df306c72f837b1cc924b64968bf3231a372a4b2ced118a63b82496c96512591a8e2e086a28caf170432b496980c236a24b2c247047630024b1cc2b1ca6090470b495f9cde3aa41888dc69283056c0cc493f9ce2393c1888da2925b38048c68c14924f070416a41df820a16b20edc1df03b5243e4878e01048a3052492c48120d524762e18a7c921f090c1268c00920f16c48504905927a10044974901a2ee46b247cc217227d23d64f3844b150523a62e085c5150d237623d8f6b086a106446e85f907be0f540cb8f210951237623d84b1094e065c79083d68aa712d42a945238a462b0a46bc52d0a5e223a467c027119718640f382f90612407a458c5d10a2921ce29788828c270d24309475d91961d4a38ac5c90b221832317c1e70c2a11ec23384b08c270d1c4db433b83c64052104c41524c1009e10489ef04120cec0138613157218bc2248a728c5f009c104861314e6009c19d82090c262ae42e28971128627348604613804e273430985ef041229d42d88fe48c27009c10489a88767154c8b38472869711fc219420986960824555426d9da61342104c26d07660d2c2af84b50c261704814887304da184c2e083b3042e157c93f852d0696082491589d68c270d2c559420987660d2c309890b042e159c1048aaf0b8249fc29788b08c2718bc25a855f04120ecc1a586130b8240a43ae88730abe17bc2d982170c4e3d3438a89768c5f082431785c10abe17bc4af475da052226a317c20907660d2c309c55f0bde16cc523890f0c4e3d3438a899c87670d2c4b4834b119a184c31785c1076621ea317c34b12dd184e1a5833b12d916467d8843c86970be413685910c5e233c224834b0c2623e42e085f10b66159c3ae4613869609b4467844915050d2e13688cf0c5e164417c834b11ba114c22488d70c2523762e0855f0be216cc3aec2170eba189c3ac83011e9a1c0417682bd02e2167c238434b84da233c22984490c5e16442f8834b08fe237446bd22b11ad23762af843f0b66085c3138f4d0586043c21a48cf919e18bc2c8826d004e17c446e88f9139a4a1246ec5b30ace2632467c62f04da233c2af9236919f18bc2c8826d0abe17c446e855f119d237694288fe919f16cc4c648c3882a228e3a187410df63bdc936847090e323847e743b3896a157c1d946ff81ca192a317c6ff221a09b437f833b0c5d) (q (ReplayFast.packedGroup 6 0x1584499846e80ff2094064802d00fe0da403f851f13ce032401685fd08d21d1a315c11718dd0abe2b78f12818f147c1c38be880ff031c05f8825182630e403f82b7228501fe3c88c13017e0abc125824d00ba023c044807f00360234015808b043e30546ec8ddf1aea37746488dd504720b2c16283e906620e1c06a84e51a4e376c1af81ad052e18aa61cc5cf0a3e17f452e4c15817e006c01582af043e302a609c51f22ad302e122824d049637225fdc08d01163cca5f9cc5f099631aa063c0c70a3e20942e780bf003601f423488ec818f031c0478bf3103a31145fd855118a92fee0468c1297e703242c14bed8306074a177c2f505dd031e06480c709192f6615b828094cf117c21a4a2b8a5e08548e98fb493ef11f48ee8f0c92cf17bc2b0872490ff14bc43f4951824e43724a7c56d231d2426260821b1e1923de15d8111057d233657788a7914e2ee2457c38d1745229e1c08bac9143052c16c44d3a346167426947e997b21fa42dc8a848fd31fa42278a2a9127038406f8b7a826b03e409a423183e608f4118487b949a0854450485790f6259c10988cc8fd31fa44ac4845a51a22bc48447e997b2045c30085f711261fa4228844f108a405442b489397b216e4449844f1509224e0878bd9084625442dd88f713ee29d45ec842312a216bc10a88930aca253c45349f78b7643744fb928d14cd27de30085bb0bee16e45f648f793ee23da5f6d0150a9a2e8a4fbc43f0c0217dc25848f78b7616e45338a6f04da159c2b288f721ba27da5efc59d05792f662de8a3297a316ec2dc854c966b061c3f14a3f8b76014411282010442180c2ff8dcd20660a1a4a2c5bb0b7a28fc44d8215128925d62b3897496630a3c1174acd8c861282557c43f166a2abc5984ab98d8a1aea557c491176d28d607082668fd316e43f4485b8abe253a3f4c95b0b7216f451a811710b51e1e08786010c0616e42de92930f0e1fa2515ca6d12b2078c08b885892a322a42dc8a850b7614bc53a41e98c0217dc0f484b08197012406548578b7a215c4a88117145529ae21b8baa8ee7039c3b945578ba20b721d9c3b30762155c2cd91f8876715841d883b294370ce41e0499d83be00d24bac21704d925c612a8f3290ff08541364879871a398241fc3f9221520ae0de899c902f205c6058bfa902f205c120823d1bc5205e6e882471c0d16462e485911e49203620985c90c2211042c8480588f605f2400c47f24111fd60268a1a8fbb46542098f4e8f971fd43e587dc8ff3098406c8f348fef15ac27147f5830e1f723f9c29b04651fc61f6880c8fd711f421a47e78b6a1c923eecc8d030232223e5c1851ae51eee29087bb118d1f2645c887f042e21e23dec211042625d2290c7bd116e148445e47bd8a5214bc55a420380a2080a3ddcabd0a4a2b0a3dcc53115791ece06b81870942410c0ec406f807a01ba3d7c03d00e11e761028501047101be123806e88ab10dc22a479586620fa41af4793807201c23bac4770ee91e1616882cb063d1dd622e84b08ee70a4c7bc82aa8edb06a47e286508d871b0c324476780a2089410f873d8ada136a39bc0e51ffd1c8e1f7833306e10056844835f001e005411346f39ff21612335c7dd222613822dfc37d209513b62b1857c89330f9c249426d8932163c1364499a416175a21dc3e3081110e62fc91d08757112433542cd8b6644742c7858d242d0b2616f81e1063d09fe2d8912e83f7111455790a8839f0a3c626419b918205d62b0889682cf0f143f84155859a24c207fc3e5086e45fa066c3e906620d72065c32d06ee108c1a6405ba262434a012c0df00e5005e1648025002e1fcc02d843f100a47343a686b703361714034806701961f2c3ca82df08c21eec3f582dd10020c0424c8ab9062607241518d5e819710fc8e687411dee01a40ba861080d715b43d8403b81ba04c401d8c3880b701a403382da802f1fe401282c900d2019c00b815d05b5005e01280cd0196122c164880502aa41cc0b1843f00d601a4033806500b647fc41587730f5e480c23087e7002e059c16f81a90f72073c3dc920308c21f9c20985c90ee610fc3c981fb0c2229ac3b287670ed61b8c37886b706260a8c07f843b04ef0f9443141fb80d205d6180897082cf104c2e4806b00d2019c032843d0e2a2f7c6978d630dde0fb427880dd0dc6380c8ca401797da337c6c68db91a4a00ec089801682ab009421f880500ce01940b381c520e620ac0348067092a1c1c77b8bd10c21009601280cd0196122c035806900ce209c2f681550b6217040ba90a90e823bdc13b86111d9638bc6b78cd9053610e45ec80f9036219440fd827e84ef05544138175004a0334065848b033601ac03480671d9638bc6b78d190cae1c8c5ec83ed06c203e40d8907e82eb0554402819b00d6019422483a70f790556839920300d601941d34017887217242f684950e121c1c3718ef703f64654308832d002e4192012c827021e0334065848b100a01a40338023003200940ba812d02fe1fcc71990730eda38bc6b78e9b02aa066c6e180dd07560a6c39b8fe71cd637e410f825904ee1d3c66843ab8e46432c3f34175859241cc0ba87f500d2019c1d5830105b90eae0cd87bd00d601945ea851f075505d606680cb091605d406680cb091613b409385be89db01ac03384ed1a9116fe83980cd0196) (ReplayFast.packedGroup 6 0x1c8c63740df81c6037c1b5cc5d15ee2f22037c0df00dd06fe0df81bb1872316207ecc4d06d603f462c436b8fe20daa6e1c1b718e90dae57b8c5d06d605a416282df18d2357c632831111050dae1b58c5909fa370a1b5c36b1b85363633486cf06c10dae1b58dc90a02141c63c8c6d15ee317463880e51b1a374663481c318e9372611b8c771abe31941248c5f164f014411284bd0ecd0dae06191130472317c00f803300fa0dac63b824918ce40b4632436b95ee31741d1836b18e631ac6368c71164e3cb407f4dc381fa36a662c81c118e903f663a81c3036e03f462e4155853e35ba07ec0fd18ee2f2406e8c69019e2bd46338f8718f23634636850702a936360d2829f07da31d40de8c5b21e2360604188629aeb380c63540fd9792037407e889d98b606f463a40fd81fa06945e4889d18d535ce35580f49adf31146344d63886e194463981a902c631726afc0f11a5f40ac6334d27865e0ed2342c32f02cd00360d8805f001a3e8c09c8683002208d2006c00b001a1a12689c1a918b206ac1688c6880e73e0c03947af98e2349c06980f11792344c63087af18da34bc11c47af81e631740788bc90352021402e8c7101a60e043d78c750c6a1b4414c903f18f134be01980c506e1349e1f183e51a4b31bc3918c6c9a270a547f341338db61b5c331813286d70e8428390e706d533a600d808f017e00b46378c7700fa31c41d081d718d9337e03280f101a1336e62e87f300ba01b4069816f05960b7c1638c6118d20a6c0d586d11fce021462f8cd998c6334613882b0995731c406980c5018631ac87d8267071a18fc36f8407193f123c2428c7497e7021414b8fa28fe72fcc64687f3192305246334c8d82a2319a5f9cc71029a019c1f283e307ce31b46378c790e462fcc2e8850f05ad1fce1f08af5179205bc16582cf18c21fcc1228c7118ee0f941f38c6d18f213fc49847f3979202cc1f08c7315ea05bc16782c718d231c41f2839718da01d4498863509ca3e343f94bf387c2023c1f283e718da31d463c833306d201ec82641d797e6075c6468c6483af039419883e300ca03c487d8c7503ae06ac0d481a718d2316462d814f011631cc82685bf18f21b6c364835f09e20b4463041d7a1f603c457980e507c612442df86dd0cfa3e6c0eb4c8d991a06a427e8c58991b1e74031808707c6039436886d70fe203945898c728f3b0a34147829318c631843ce8c7897e70df45794875829e31ca103c207040a318c10680c501e23194140825b191a0e8463b84df17e6092443a4c8d80660da2644c0e7081931561c0837d179205846394c4d8596319a624c3f1143531161628c6698733e4462d4c15810a472257bc15f18cd13b663884f107da039c3568bc918ce05940af8c7318ba2c4c1be84ed0db52bce63987f182ca319a356c0e7053a09041c087f08d030ba463186810d121ab42be85511e6e31ba34fc3e718e1089e2748243044e02140418c6305cf0ba462d4227851e01841138fa503e207e412c8c6305ce0ba4941464b9de2231a29bc001001a416a276c6c918720d7a155cf1f18c50a9e14980e707ca018c1bf869f054e0aac12682431792319c630815f058a317463481ab09da43a4195800f0662305432544ed8d3e0a9c155824d1792319c0af8c5d048631841628c690356039c14982a904b20f9403186c91f4602144178c62854f0a9c12682431792319c630815f058a31741888c68854f1a7c273837f0526039c1f2806315e62bdc1538c3906be1b3436487270e0a14dc29c8fab0afe13b453e87530eca1ca485f8fa3060a3d9261cc32d18d51a7e1bf83e50d361a7c36486df21d226541958331182b0f0c63788ef18e9304e0a6815117920e1463944fd829a319a27bc4fd09ed302e60591c5186d302e1ba837b188d1f2e3e58cda8f5b0bdc3d64bff89020f525fecbfd1a260f246384bfd879a0f146374bf181c23fb421d496396962c645a2896316152fbe2dd9026964f06a421b813696270f94248837d08192a9e010836a94d703e44314a5d832e25124b1c4370fd11cce06a8732928b014c0964933878a10ec2a888b58db21b4c1da443b878a10ea40ac5b90b7a22d440a84410892252a40ac8b50b7220544a248b58b7616e44998945088a2a9c10a88b4926716ec2dc85bd0882112443d490f886e2c9a40bcb2317522c4c53587e8902b11144b6480f9f8210223f2cf1f22260a223dbc13907b2004c1ae47ad9e6606ec175479b921e258a11fc23f048a2ff23cbc415215611ba3c1c8170f2e302c3c188170f2e302c5f84797902e0924125823f17fd1e0e1218bee8c57173c52e42b587020dd461d409387163b0a03fcc49070e3b12016c07f101e1ffc0168797056a20741d8879b0fca023c044802900361edc3d6812d0f06024c31547b785f2448c01342b58fb624cc7f782b48f2f24cc03582b48f23160c5e942b580fe1e442948814805b00b43db808b122100b615a851f0ada24cc230802c856b304c093810f00fe0c3c5f487ff0be216c405f808f011202343cb82b50f5a1f6c40e879b0f060ec404986271956327c7a6825b0585304e28f8c1312671f1c499807e982711846098434920f17144834be98ad62fa2609c605005b032401687b106e20e925f4c47d137924ce29987908fab11dc22c84348f2f1f543cb88e4904b14543dd47478762))) (q (q (ReplayFast.packedGroup 6 0x3dc632879d18e206e457b8c5d09fa31640d4805f07ce042463687f118e62c4c21b813280530df401441098742042209cc3a10a0e439c1b740f795ee317467480f718f204e463340f798e22bdc62e80fd113a03dc63681d718dd04e657b8c5d19d204e46388af718ba0e8463681d718ea0b4c637413998d613f462c816518e604e421b810918d904e66388c7307122bdc62e849107ce06e427e8c590352271c25486d718da075c196835d18de0fc40d240f787e6337a059caf718ba124443a4029835210dc1ae400d87ca0dd4142400798e2319c001c2cb058a31641558c68800300c40598c6d00020f846d4400198e200040038c5c800302cc636800118c231540148023000631e463a883f18ca003457b8bc9039e139481f400d800631e40008c6118ea008c014800718ba2bdc41f8bc904823192003c00318f214dc6098277000e31640aa80f7035204e2001cc75182609dc0598c6d000e31640aa80f7005203f41538c6518e2003462e81a900062f2466f83f118de021c09c400d854e319413b800718b200046308c1302aa02cc63684f100190a9e0598c6d000213b46304277982602cc636800718b210dc639800118c231d407b82770352317457b84a30c4a2f241dd8c7918de13c41988c710e6a1b2c7958d6318cd09de0038c5902aa03dc4318c750062021c7908c6e800331c4609800718b2055407b800117922bdc62e81a904ee31e429b886284ef09dc62d810b016631b40178af5047243b427d80bd98ee357c1538c648003001c62c8c711826055407b8001017a06c46b7462587f21aaa1ddc3f11e3500060598c6d070231d401880fd010e0004637807107e20eec31f848507861b7c2478406801b00346348c6706323efa29bc031010e31bc1f983c084ef001c62c81ad010602cc636815501ee304c13b8c7089f340fc63a43eb87ca31c214ec07b02131b5c63a410785d2318a059cbe300620da40848f2b0c7613e45e480b318c2041c6328c71035f037c0df4107805e041c0d740b389f22f240848f2b0c76199c7bf837302aa0a741f58c65016606ba27cc1090cd21b7c1b98af7073e31746388c6b18e6124461c898687d706fc638429d84821ebc002822c82130dcc0038c59053a02c405c81a9035e31d462e8c6515ee2f240848c61048231c40aa803101fa0dc427282330d121b7c206848f09150a760038c5901ee19420d9c2450a6e18920d7c00718b2055407b8031004600a407e8af501a2337c06980f318e22f2462e81a90ca2218c7958083000218ec62d807102160dcc1cc84f918ed0426014802301fa03440038c59005e2bd40d481ad18ea317462d81b3053a08e2083c69f18f2143c11c4007800e31a41638c66800f001c45a80071826041c62d8301189a31840848029005e2bd469284e50a1213dc6368c771b020fac0d78155006230546d4c3e9078231ba6c0c0fd048609146328cdf179134962c38007800e304e0dc8c7087d7460c631400798f2360463a83eb006240f46368c67189a31842788061020e316c0418155035e3e8c31c86c9029a304c0038bc887d70fb41f58d249b0331e4272810718b606bc1808c4d18c201840aa802f2306318c0fc8d811cae319c12c814d17921a7c60a823d132e317a6c0c08302aa1a3434f864c853b142c28885ac82ab0a746c0815518f1360645a80fd091a31d2179d181105e0bca14ec023005203f4630829d18f2360487580d09b03318414e8bfd98f222d61fc8c748aa30f9c6378bfd130e154419788b497c70fd463a473f8ae207c400f84e5098a174411b851518c21cfc14e823517923e3431a8be318e12fce93e928a855706c402f81b917c618d431c86c50cbe19440058013143631e47f08c6d07ca1cd45f984e505552f8e0dc81be94370f9c14f8fa28f5f090401242d3811e03f41f88cdf011e0fc45f18c7918da31ac07e8af51792360427284f118c2444c8008c5f00b23c7c11c8c63005e1ebc50d82d318b136061f281b91c052f8e6368c6b01fa0fc466f8bc907ca06e45f1903e987306e461c8b1318d930e61b984910372103c1e183b8930f06e46378bfd07c6101a44ec3f701fa337c00d802d0e7e31da3b6c0dd00e10f6614c898686bb0f641ae46d7a06e0dae19a8af521de40ea0d2c0fd0526337c63240fd834a2f2407e8c7118ce0594639838918d5069607e8c71071a31aa07ecc71037231d40e081bd18b2316c07e8bc91f22059e795863b037d03f663880fd07c631bc6c08c6d02ce31cc1cf8f2282cf31c463a81c318d2070462c81b718ba06f487881b9092206943b640fd9ba231c40dc816701fa36a20d2c0c3061e0c4415b8c6481fb03f4630806118e206e41b581a505363e8c34182350022218a1b5c0831139099e7d18639037f099c63541b981c203941b5416789ca36046368c7103722f2457b8c5d037e0e841cf8c7718d631cc2488c391b0231b43918c7101fa318403081a518de2ff419784070db61b5c35f86d102ce0a541478c5f18c63194115c20104e2095a0dfcd8118da033c1b741b9837203f4630829b045631a46e481be837331ac63880fd18c201840d282670c6a197c36880830016316c32881b918b130e60438c38800f01c4003835e9b870dd48244d819b5231c41f280fd18c206946e18c5d01ca31d40e181bd18d2316c878829b1b0137267c280749873) (ReplayFast.packedGroup 6 0x8ce0cb8232906311dc4bf45898be216223fcc2f914011b9e2af86e68fe716dc84e47f18b8a48e239cc45d0e711ede2e0891c8f5f015c7ad479d81ae2fb205ac479016a12c20ddc1bb20111dce2d482da81fb03f46828c0a81fb03f43b98391071230f23b9ceab072e30c207ec0fd1d591dbe8cf8e828ecf169c118475588f23d2239fc46f075e2ffa39ac2af004d1b5e2318a028d87131c2a246ad9e8a4732355c411234e041a34fc6cf00191a0e171868284ef0bf413b469b9e3e0baa105c23704151a6630c847b09611a2620a913708e2043c47046878ade429207ec0fd1d851a0e29f928e8313045c0c44681958615cc564462584761fe230fc4b90ae613d22a8c1ab0ec114de4c881171081148e108821312e513f689e90d489f31dc416d44ed88ee47ea268c5b11f71102e10a83ba88130f9420443ef888243421f5c045069a1b0c04b43bb8b6e1cec2fa87170d522f7c268436f889247321b5cce51b0e32546958df5081637da167c38b059d0d760d481d2866f111c3b142ab98fe3552153c2a705562252173c09104ba26a2169d05d06d10b3e1e684cb13650aae44882a706862232153c88711210a761e083d6850b18648b2427785be4492133c7371f023fd211fc10302f908ce07580ab80a602aa118d05d06d908be24a91c108dd08b688a8470800b0014116852d0a4e2ad2116c5231579089e85384de840f081c71a8dfd047a315a103c23f181a092c6e941d788d2173c2f441cf827a478a0dfc3490edd06e62ca8f06836717ec1ef41af85fe06720d2c58d1f6d05be417855682cf023c1f89108826728142b28a9082130bd419141078b520b6207ecc0b071a30fa07ac3f5182103ce2b684e081bf169c2d48f428183105c45140bd8bf602d62fc83d480eb0be42de906080e7169c16b401581c60422005c2fd0649001e2fd89b6800b27747b489e880070004076827305650006000800718c10006633800118b200545e4807301a6002c62f803d00060a6c634829518c600147cf82e68017000c14d8c69051e319418c829519b1001600180151792001c630828f05360a5411e8c6518d2318c62f8c6706323342001c00307d631b405c800118b201cc06980c5017e00545e4800718c231c41f383e318f231bc19986871b023fec63b40038016000c6228c608007000c005800118b202d400281ad18b601d431a8f8d1ef6041a03ac073000231640d48c5d017a43e2002c0c118ca000c0008c5900e6034c0628015179201743688fa31eee25a431a8683000a01d4117837306ae13941b78c6c816b000462c807301a600545e480b50d0d0306001800118b201cc0698015179203cc62e81a90d0d000e0008c5900e6034c00a8bc900ba090463280f318e231740d480030da218d406040038002316403980f318ba06a400140c180e602f60698015037e2f22005c00118b231a40d8807301a600545e4805d18e2099c001c07318e2000462c80d3002a2f2400581670ca10006039800118da1fcc00a8bc9189a318400184e509e231e46558c2f18dd000e03980d3002a35d45e44001991a31c463987f300e6034c062801517922bd41cb800118f202f463280f318ba05bc00182c7059e31846348931053606ac27284ff036631da000c001017a3192000c015179231cc1cb800100e6034c06280c1017e2bd4079816f059e336c498905d0c6a1cfc01a803700e102f600a80730542324407a407398e2037c63680bd000e318414780151792090407e86351f1a08b4119800509ca1c8c637807318d503f66388015179206bc05e40df98e202f40038c61051e00545e4824101be1ab41c083e518f2187c27284f8817b34bc63240b3807e01ce1c68bf0800f00540038bc8805308c401e8072802b02f40148c7701e23194638813318da0dfc1f2801509ca02cc64486db0d92003463540b3818a03f464f4015826631b40148c77005a2bdc62e81a518c213ac05e80c501a603c46c08c6518e203dc14783e506fe02cc8d88014817b02f463c802918ee00b403280fd116a03420d2c02918ee00b457b8c5d00ca03f478f91131a26318c62f81a501a202f45fe41a5810a04cc6368063005231dc06980f118ca31c4146825b04920f947d24155871610ea099c29d017a31e41fb802918ee00b403280fd01a102f60148c77017a13942748c610266444c62f4133805231dc05e84e718da13a463084e50266081c11c4133805231dc05e84e509ce31b463884e918c23c7c631802d15ee317407e813306e60e7c6358c73092215441f79000826701f48738aa6817b02f4638410985263e8a05ec10918da00a405e410997c600a463b802d00ca0004099810918ca090c1248c6118be01440ff8035066e1d9a099c02918ee00b407e813318c2055463280f1200105560998c6115ee31746228c6903560c4463883e718e21e3c3c58772826700a463b802d034a2bdc62e8133017206ac0d38c690d02316a099c02918ee00b40d28af718ba042463280df02661d54634869f044d04ce030802918ee00b403280010d361a643419087045e45f463781f118be0ccc0288034821300a463b802d01fa337a07bc28f07ca0dfc2758c890db61b2434190408053042463c802918da0e84418836b18e900a607b8c650f3a13f462c8c7115ee31740dc8af3001f0f940d4837d086e00a400787b68213)) (q (ReplayFast.packedGroup 6 0xce60d4886301f233f2155c15902b63a52111c1d1016e0144622807d222607fc5e984e501a640cc4ca8dcd0556088c19c8375001a1b2c3668f2b0e0a0d7c0ac815b19750d7e28f84e5044a000429d80f90262194464781b10afe1d844f44339844631146e68cc102ca32ca111cc4500a2265403e80d32226139405b81d10102088c19c815b02ca0d7c8118dae86bf0f940d4886301f233ea19cc3e51b5a06a443180f91a0e056473e4223801a0d7c36384c70c86088c12c906285570144155815b1cda366c6578e61035202041ba8c5a8557089426382ab0002322c653836102610aae1f2808106be365c67a81a914d50746622911309ca40cc4ca8dcd03a20ce41558d1f18fa34f469f815b19ae061c69c899b210200321afc3cd008a0dd4196800d15720d3a155c1d106be059419c8d4503a20d7c0328051188a01f488980bf03fe2f4c11284d90a76074419c84fb0ba203146e68bef0b5a1044777846b1e2e26041558a23136a27cc50289fd0b8a0dd48a8869086bf0ce4622899500da35ac1af81591a8d0d7e0b482c505be25a46ac837513110ce60288c4500fa03140619033132a0b440a6814f0f0a24fc24684a91d2a26244cf83752221074660681d11ac205946a141d1988a40cc4ca8dcd05a205040a6814f127e34346648ea51b6e061c0e840b7988a40cc4ca8dcd016e30cc12c835f0cd20ce4168814f1d4a0a4473346698cd20a4c6658ecf1b7641f40ad8d108cd3399c6cc8ca902b631321afc051222607fc5e9913503c90ce66b282931a750796622805100fa444c03281ff17a613ec2e8899517de10fc05f85ad1dde26e405dd023095102de61980b7188a444c27289951b9a096419c81e5017604dc1af8dc502b6338407c8db306c219421afcc451b9a265412c8137222613941af815902b63a7a1afc35f20fa04c466283618d3e19a21afc0011a122fac00641379dbe3704667815b20fa345a05dc0bb016e10dc09b86690d9e0d848bf837d1d71079619c8c45222602dc27290330526079421b8c1506fa0ddc72f41e58672311412c9033132a37340f28051188a01f41628293018a030c819848d1ca10796149829f03ca365472d907d02b633ca19ccc4504b202dc8198c59053e0a4c19c835f05a2053c72d435f80a2311403e911300ca02fc0ff8bd309f6174481989951b9a2fbc69f8d1f18fa056c2d6822519ae3bbc29d8041030e11ac2478fdc86733164149829f00a2311403e9113017e07fc5e98c7504b202ec27d85d109ca40cc4ca8dcd17de10fc63b8d371a7a30fc162837d02d2267419c832b05560ba41af4c7785260a7c05b8c45206626546e682d10282079472c8d9519e6124402081871fb93166622903318b235040a68e5498b3096405d829118f23164168814d1ce9316663b8051188a01f488980bf03fe2f4c27d85d109ca034c4ca8dcd17de35b46438d5106fa0b140b4899d06720cac6b482ab18b241dc6ad4c79829e05946a64c779ae20b447534c7584b2311481989951b9a31dc63d8c7518f205340a78e9e98f731ec14c82931b1e326c71e907d02b633aa63dcc7b051a39146508d9102b641f46774c7b9cda32c46ce815b20fa33e263ccc45206631d4699828d1a8131de21f8051188a01f488984fb03fe174406280c3017e26545f78065044a16b429d848d1dde12a44dc4c75988a40cc14f8299052634c41688e3898e710dc60a4c7181063e7219cc08f0b5a0ce44ce4c6f9d660f346654c6d888a296a4d6c923054a26b22bfc3e7052615fa635c2f705d531a6152892081330f8c1e384071f820262633c5d310e5319623b843498c73bbc2194c5b865a3182622cc5b222525a6622896898b7316c62e4c6180c60fb47d04c5b83fe316c11c4c5f916a10c262dc05118b530fe69e8d1f092234fa1afc35f01b6039463d435f98b2101c36d86dd0d9219f41af8c3f1aa6320483b8d5c98bb07fc5934c5b83fe3e3a155cc7f0556320c1e68d6698b3191432486c90dbe0d7c2038d610922348262bc56f1e2d31561888872989b41f467b4c458622353a61fce671b3235e465484910f3930e6222844f114930be434856110992f4e0ff8bd3044930561f68d8d026d21ce4d188731355304e1f3840c981b09646194c0b80a208925f2cbe509c12ffe02a822497fb3bc45588a85088229625f8cab3159e26149128a5a97db16dc08b91ce91c7238c555415581ce05525f5d08120c52f8e0468d0e97bf16f48274bc985ea0baa4cec065009e26723d9cd1b1dca3afc6e38cd31dc212441e687b296272574222894c95ef0f9c8e14af587da380a579cf2d22dd2a9e042828d1f451a063408ace94cf42c48564a0385a61472500cf6b0b563c324eec4610fd5216e2d9885a938f181c1ef49b78b6247aa4d9ca092382295a4cac0ef20352646529856113e5261e25e80f292ff158449e40238062008409640198032008c032897e82930524255497f825a05aa4b4cbeb029a348a14bc29b052e37fa48ecab1213e21b2470c86512e6292c9118abc91bb0f1c39948b5824204a401a479d834e1e7230fc5c70c3d227622191ca81ef090c07b400f81ca003a306c5c90c190ad61bf82b4912b0f9c4ca489188b22372446c3e923491d9e2d2876683af0b8c0eb488787ca370a43ac47d14cd210604490048f2703543c941e988ca07a23dbc5d30f6d) (ReplayFast.packedGroup 6 0x297a00ec01d1372147c50b85bb005a136c2d585a705e52296016851f0f86136a44dc4611381226645288990892226a452c44f088a29a429488a48d3717f434d489b948214a444d4899945e14a444c494d81461fcc4a6499d805a147c4ce813b0f85271e5238449146d050e80381429383147c50b802d09b616ac26087f89373147c271499d8b4e0b6c11282388b23031406781ee88eb104c2c890cb08ea043c097919c932b159439249819e3e444c1414771820e1dc20b7c3091222437c8f8816e9177009c90e48a3988a0ea2445d01705ad222644c844911351ebe18680d08a5b11f4216847d08321f8c21a45178ba2446420c90c68987145c28a83f509850a1e1418bff050d1486445844511110c4e299852d11750bce3d784328287241c4ae413d8ba61eec2e981430446148486d84650a5e22a42d8851f062620cc857889f115a105c4648981027a228c179498186022684451c55f11810c4e29788a3088a47343a186e3062514862e987bb0ba6088c29081430a5e22a40a1852f116605fc2e8898118ce0b7c4af4981839a1ab2290c1430a5e22cc41988a90286174c86d84490b8a17643a186e30a5e1484451d22b113d14862248313a32a132426587f282930a447d241438ba61eec0a185210c320b7c0f581088287174c11189731146219455f89a30a4229d445b81491522105c232851f06260c0409e814305e62f844ee815907590bce2f685b10eba05c4179431392723d943b2876b0d421adc189831504920604161414388ca174428f813d02860b620a4c5d3149611144704109861204220a1d1f105e504f623b85d105ae0b740a1813d23e2297c17685ab0bfa28347b6814892d3106481e48a394ea174c1118abf15220be442b922b1495215e20b84451146473234cc4650d311486552852114ea215c6428abf06020eaa42bc1710b422a42290caa510ca148416f89a3039a1ab453a45218a42174442b895f861247cc488485790ca268c0e688570a42174445b85d3044611840e78a750b8a11247eb8da3049a07bc03d8c26927f174428a8a0d11af0d9c2c148b586160342458c4490cad215e4328a4b244a25ca422c605085912d64f284b52052223a005c61903ce002a41fc61922991a660f386988c57120431546ad88921ab2417c92f13d2277c334887f111d209e413882f078e0f14659482f9cf20f3465b482799723a341e48e7a90430d7c013481993aa11244e548118b56280a1afc12708ba0d7a405c5c509a1005e00b8c629003005c5f147f9802e317a3d7c0170f5d1f8e00b88b48377005c0dd4227802e089a0b3c01702cd1f0e00b90a68f73005c40047b3802e29923d4c017107d1e3600b87f883b7005c0ed4789802e442a3c2c01720111d8600b90848ebf005c82640d1802e034201ac01700691b5e00b8eee8d3f102c44746698abe2792315c2ff014e24940d083af2275184e4e0861313c1178e2f889d28aff15ac78b4511802e02244a28eef1ed5100e11b88b083b30cb41a641d58ac244e2058c23b15b501a62018f8880cf076405881d4802f019c00b878d1022209c29489010ae6206200bc01705c62082033c7c30ba2019c29e918a80cf005c171878d0f52404c405887f104101962f88626803315942598ac6802f005c03280670f8611940b681e3003201a40338773218d142e23b8ca488bf091c60442b5856a312c3c48ec6856b2f5c15a8c4287db15ac23e91de86d7150422f85e30bf217ec86143618b9e1b5a1afc47f08690b3e2d385a908be3d0a112c4c103fe13720fec1fd0902271a0f2c84510ad06d641b862d08f240ba07ac2250a2202dc09c8aa91b9a03d40788bcd00fa455c0278223036a053c18482d8836b08941b48139061e14441fa87b3028e0c6c16c40f5844a02dc09c8aa900ca079407a80ef02c206d403e8f190036088c06883f51d4103d611b82250a16144405b8139155203d40ad835f1e320a9e1118b8c81eb07946e68225027202dc16880f5054e394c65f8d011a96369c130907c854f3c8c1b540f585a205a45548223152618ac2318f230bf217f400380f507ae0a2c4178cbd054e37646718d851a520b9c83e42a78fc60d8415382cf049239321b0cd9f030e33ea19cc3391972039c651433981b2036c72641e5844a144409c81e506c23c620f2c0b706d2031403e804f07ea373419c81390a220894554822303ca0d860a782d886bf013c4ce80bf00f90ce611281470a220b62155c5f70c060ca2112c2c502ca057c0ac82df05c602dc09c8aa9179a088c6e6836907ea0792111c22311ae277c29988b6844727a43dc88c683cb257c3d941d184b6324a05bc1ff222602dc09c8b2681270de404941379d7a3b341ba8edc816f02dc889850118b902de02881ff22262f4c112853b03ca04dc05b815902b63a1205bc137188a373405b8cc902ca32d205bc13700a2311403e8995016e408c6dc40b7844604dc0e8805f00a231146e6807d016e034c0d482ab1a22340c1f383cd008a30343af42ab8352020407c8d7f10c60f9c6374223826e074462289951b9a331c7618db502b6342c606907c826f07440288c451b9a07fc4ca8223055604dc0b28dbd199a345410f825920f904de6228dcd044632e40288c4500fa265405b81d104460aac09b90231b7d04de0408c45132a014403e80d31b9a0ce41f68c0d026d))))) (q (q (q (ReplayFast.packedGroup 6 0x16cc7f14a6994d2288a527caa50aca282a4aad1f712a928566368a869277163c53848d791ae0f52429ca4f12411c5e221885288571f0c270442194b6475c5294383942a2af21bfc73b0856447c38b8420826f17b449d407f80fe0e646298c408127024c1c18beb1d6e0df47584093826e024c75a837f1d592fae1c483771d8d28562b28a22868b0d145268343068e28521a2c345068e27d2217c463085e17ec2f34bdd8c2a179a538c5b3242d29a61a48a58949f159c55e487994e2293a1cdc39b10f20e441cb8e5e90f3306c1c48c16873721e460e439597ba29a41cd838f072a30d25f1c38d070239725eeca6917ba0e441c48c4a97bb30ec1cb8eb697b7157c45b4bd79166100444b4bd39ad643dc5ee4a6994d22f4c1c5838d18a12f4e62383931db92bde7b58be90dad2b1e23b8f2e9577120c74d4ab9980a0ddc6014a7994f213a42758e8a94f338342738e1894e329c460383911c3d29c61cb8389180529a675e8eb5073230da22fc45f23262fe41208de088bf381422f8dce94cb143c882487990f239a2527cc091c420e347144a47948e3022281c50305a5291e710837b1c4929061e68732945f417479482d2856b305c1ba8c18818f031c15a49f7887e0e441c2906f048e37ba3b7c76f13ee461c6124a2d8ad62f7a506cc2b1d320e047444a078b9246f2501c401144527de8cc91a093c7023c1eb49e1a32e3a5a4eac1531fa1272e2da873b0e2e0d1c267859b223d271e4fb8be908fa15ac4f783df00aa005c48480a9018a0f047a549c197d227dc786812102521f0a2a9c553101126e6046808922590cfe6e6828a80d30cfc034499d93ee24242a9c21d002d01e604680890511016603c80588533293c2228a7883eb42fc2a9908d053207d24bfc521089626d24aaca33089626fa4a6c453089629a249fc56b08ca3fbc3aa8f170e4618b41d349338ac62342462c12705ee279c46287e2920f2fa4484852c91af1c8c1d348c584aa0bc43d6823e825715ac8da87f6824704ac09187c2917f039c60941b98b1a06e22dfc0e50b7d0b3e2a082ce917712fc52248af883246ba132c5b704c918961478624914b17bc89443378be20cda44cc3e31265222e1498af6837317cc0dc42e785420b9a014c23d005122061cc88ae8b7f0f942df48459d023a241ba8e9889bb15ac26e47f39e460f523eec5ef1476111454147738bf217f4141452f949614bc44f46a388ca18647de45d98bda2312299c8b3089222a2294ca4b088a29d2293c96b089e2522290c9fd0ac229fa28bc9c7089e29c2219d229145910962b18aba818f031c5ed8c31071630f2201c9e50ac62362192c5970849055e0ab815d06450bce2e285c312a907b63d981ed05f60c92113c97f12f9089602a80570345076e0ed81a284072b042b08a18828700b428f84df09c616ac25f84c10c0a1f8c219413d86fe1f7206fc56d1e5d007609e851f0286080c00e85270faa116442280df075a02dc0a0815905b5007609e82030286117425e8477005a147c00e822523fa390c09482270dad08962b684bd08ee147c91785171faa10d200ec477005a147c3d88a17003a100c11286d705e5080e10185290a422944562852912f229ec222922310ce0be442b8a948a43272c2ae8203028614cc29084650a3e1a8c09e4521937e273c2f189068407148429381430a3e11943b982030b4e17641d680b713aa222a101c7f30aba080a3f9c9b902791dce09e851f0fee23040ba82038bb2080a290c13d0a42050c28f84650d4722ec1d645218a42272a2ecc89f088a22a2101c20310f914862ae929904061484228889e844f08dc49f4203a46e23220a1c6a3044e050c293813d040611840ac89c10c0a47f2101c2270fe61a8c0a18527027a02dc02885bb0a3e11842ec899d01be181410191fd02821dca3f9c143027a147c29388810d47050c44c86a30a522b144bc8a512152488c43382f9152a230c56246a3828621f4452820d11321fcc2ae8227114a02dc0a18899027a147c26d86a30b4e0c0444548a5827a147c271855d028622644a6813d0a3e138c2ae8143113223042f788be844f050c2938227087e147c1d6484589be138c2d58844844f050c29382270a3e235a440c4df09c616ac30284610859176628f8880844f27840a1813d005a147c1138529158a25e452885c1244617644338741004e3bdc503821d114a1e348628a7a844f050c11389d586021a8a4cec51f0ada0874440c99d09b5089e09e851f0286149c11389d509b62784106855d1101278609e851f02861fdc4f083010d4614a45608a19158a491c4bc46a39192400c35149e1827a147c0a18527044e137c4eac5a712ee0eb2462c5ef1189089e0a19113044d229601880211ee215b4452494d8a52028c56248bf81464a042e188be844f04f428f8143005a08e400f802f044d1e4677588768a4f149c447852913c5149e29985271179050e09e87910286147c45d88d788c20eb2444cc391111050e3c8813d0a3e22ec1d6843f028522ee28f84bd09be174405b918911ae1452440c7f3014622020a1c51f027a12f426d84df041a15744a687f30146050a3c8c13d097a147c39e87910a3e04f44e589d51e76033c3038997117527567b884028f2348bc09e440386d21e42112c4bd0ba2089420183f72311272e09e84bd1373147c26d42f38fc6) (q (ReplayFast.packedGroup 6 0x11041f78a57038a212434489d28aa727ac54989d7139e18443b586b70f8e223c18a89d1039a23642a988488e331c644df4c5d95260b8c2418e728a77173429d4bd98d5e3bdc30889ce896b27ac2e089df125e19a425a47e78dc61a8426687e69663438c78044dd89ba04324d1cbd913451b0e48182a51159189610e821b00690cb61ba86450d7e1b24196800d069e139436141b38bf206ca0f9c1f30c4a08ec5984c5989d2090c45e4c538dbe1022628c5fd0bf20ac47e18785051131364d18865039a2a92625c9372015311e00e81a4988b00742e084d09887112490a4c418b6e473a61fc271044130f627f9104986b0f8c1e2875688130dd42044c17807e01c451a80dd1b1530164fb8c0506ee305a60cc6d7086130166028ddc97bb173c5ee49e193c230a202cc7f700b12fde7ef82c2903b0fe480c47db8fb6158440e453b8a7617925ecc8b7054a244a260c4c1129e390a105c2550415154e260847f024e154a406c9cf13ae20344f544c18ada130410d84e0929f16ac4a786d6955337341eb4a8b88ee117436b842c856b1fcc15a4a839c86152a45dc8bb09822912538c89d11f5229625c88a492cb111c2b484010b2d01fe03f8964917722ec3f183ec94c327040864a298b8a254a510c54103ad136e3b384da9407053c16d49f98b6a16dc4a449478b6a16dc4a346098c121a8a4cac5b3132926de31688d692bf0c2460c85d112bd20f64798117107921ae2b3886a934f0854494437f8b660dfa109c2131f2621da109c213042e21f24c6c56710ed1dc62e785b90ee20b524bfc5ed21e522ae8b683be8c0f17e43038328803316cc00c47638b9204da084c3091142042238cc9cf125e27ac5e588488b2f17b43b144cf8e32133a26acf2307b90dfe1bf85950b2e452c26a47198b2e22ac38c496d8802236a4b3c96d2022252a4a6c4631eb924f68c2842c92772ac450189e8924f11f41ea486b8bda21aa47fc1811f9d21ae10b85b310d50b362b382cc91eb47544be48e19b9a0f7a40cc94d103122ae3749252859308ac164433b88f60cea44cc51d073a1452435c62722c229c2285c4790a16116472187d5096231247ca83d6908b174c29488e083eb0ebc0fa44cd822e0b0c2668428844f09fc7fb8226859b085c1664511822e13164db858d0b323d8a105c4c504150dae20c8f6a859f0b3c1b544758b9211d20f6c0bf03d9076e94981da80a7014c288482d865e2262408c1ad18e11f762e288a88f87105c3a341b9803a1f743e181b90fe221fc46447f18aca28923eec7c3021a2afa3e1c5c10bda13440868be08f6f159493341b983722612113d1ab09a106e608685d321b63ed43a186fb127a25f44ac914912c106be2a68b8c834b06e449d84d08277424424a40c7818e0594422410d80b2261c02c8aa9003a20e408681a50b62189c268827f1e9a164c2e288ab11fe45044ae410d803a1fc2051c4510686089a050c0c521d6204202cc0a10146043407985ab17f601644fc87c2821b20b4050c0a1004e028a050c0a306be028c05082ff22460432050c13b003a1edc2eb874310721f7202cc0a1024a016209dc0a3003a28a43f8810d88f6078c08680f30f8604940d7410d85f205ec08f813b1dfa043204cc0db013120b62b685d3240106be17c81af034605ec05087c28fe30b0461f41a58bda17bc47a416f8be217bc5308a8a8147069400e80a30f6e21ac0b7855d107220b43f8486b858213423f8c97f0ac2148422589e48147069400e85db0e86028c3f88a2102de157441c882d89c22f642d584c1097e1fe23f8c7f102de00742ed874b0e1a1edc41682c1250120b62b089a7185e295c55547f1803a06940518e430b561edc16080f31879028e4168a25014620b41018a1d097215cc29087f1136920b600e85db0e8616c44168967159520b62e980a30aba4802335c48b1822249a192c5ed0bde2a0a113c5b1044e1d0c2ea858d2541089e3718324834b06943db801d0bae1d0c33587dc834b007411381a48fbb16c4392827f0fb906960d2909b131a17bc8038a3b186e21aa271c82d180a2fda0b7c16f1552138a091c5ab02460d2a271c309186a15b416f84e2986b30d40b78699004d30f641c909a986b0c2461a44f98b5613e261ac16f15520b7c60cd0df17cb244478f8c18942b0074335827f142919ae4c884450a41089e4c882270cd6232e08b8c2e82df174c61e816e8cd7264461a822682df05bc01388cb02df19ac25e80f302dd077e0ef8be482df05bc3354c19a3e20b52335c5d3187a3062271c4e109c619ac0394c198ba6437c12b84c1183130fe41c8fb68c530bf416f8628987b15b4900483f85be20fa4e2c9c51555202623f80f302462022348caa10d22296a61cc561159530de08b8c35a26641a42ea4c3383d612ba554c53d15511fe623087f8944316c4392898d0bde2882618ca5114660d5c4df4325864a1c9260ecf1f1f95306e30581a303c6186a60cc54b09bd303660688c6982b11ac07e4c1397b623025ecc08d011202fc5ec4c05905a301411d8c18981b31a44d5417d8f5a05f2603cc07116d302650c856515691b9e20984410dcd1eae3d58a4c93e715944f9401986920062603c565112d27be23b89ee97c721dc2b4889692df295c44142b592de2f8c15a4c039592157c55e4bf98542419a5f7c01f0151184e1a2861297d7) (ReplayFast.packedGroup 6 0x3842045c7bd1a5a022c2c28d770bc6123c1c887930c7619f43ce813f1b11022e3de8d2d02fe022c70683770f5201143938584811706446c4808b008a05fc2f1848f002a02e41e180970c8e19f40e981ab1c2a38241fa87ae817306446c4808b008a05fc2f1848f002a1e6c04b86410c8e1ae433e81d3017206ac70a8e0907ea0ee40dd875f1c1e456469347bd8bc601140bf848f0f52025c323867d06ba078c6c447a9879a38423cdc3c90f130ee470747278f26035482945278a4e259a080c10112891bce1fc80d0890b0fd40de84848d3f2bcc4434655802a0f0c1e6863d81563262207c40f00e9178e2418e14891328d431f86df186a12222c2c141180114e661a8e0f0e460ee427f83c31c320f9c3ab450987ae40bc31644f78922362479c8e1489133c8c707440f871a0fae0ad8c008733054c6c44183873201d2075c0db101e025a05fc3e71c321ea470a40b3879a0faa00ace0b0166384c0c18c01017e32640758d891c2212440768e011c2a195400a8c170c7e1b7c45f8c351c32383c1998f23207a13fc1d640bf8f7a02fc0628e15081e36243c48e010306300432a85e30e65103e7058183180200e432a876d0c6e190c70880c3079a266c25086f28307030c07480ef19323624207817f030e060c34f8ce6881f03a464c8e111c160f340598e1301de3624248865501a6266c32486df081d103621b81411a5902ce70880d3016638342068c9909ee03bc6c48e0b079a011420486d90c86122227bc40d193202cc7068c0109ee38441f2865501a643d43c944f7881a1ef464c448981a6030c25086f3012d10360598e151c1600560748c011c1a1954069803f0a1201c431f86390dbe38440758d8901da38041f280630caa034c5ad843b081a383c24784891aee020c0d3801509ee3862284c0e90caa140e1d480748167385432a8e11018a2d6c70585031c2e142464c80e901da30043cd8e0120f218f405987271c1e1c8c272801d0a7114260628e0b0caa384406983cd0f8a38040788c010f823e5c70c85851c1638441e68e150caa034c5ad85091892383c1f18407091e3cc23e0c7c10db51f1670a8091018a19541508075073e35ca281c39d0a0640ea3dec7bd1c211f0632a86390f25178e12c82610bc51ef61e68e0a8cab384432a87159c260e2470546f38de6339a32ace110caa385c1c58e0a8cab1ef41b98c3d1c3238441f387bd06e6034c7918e0b1c1e0e3404383c51802058407880e9029e36247008c991a5a1c54149805f035219523dece111c1a0dd47054719829e34b227bcc4909ee45ca38ac4a102b6339a379c17f03061a7e11f8d768d3738fc6bb46698e662a6c12c85e384ba372c79d8dfe8b372c5c305458b9ee2265c20e4207840e1bcc3c145598886466a2a9d16b130509de30c8276896b073435b8675062e2fe48f344758eb243cc38081c510e111be4dd892b022e211a04cce9922063a4404c8cbe854f1534153442b8b66251a212c183197d0d6e41e88d285df08845a782e185c21f22112c225043d0b8617087bd2512234a170c8b90f7a2452142c425122d081630a8c9c80eb11d44f5820513d212d414289b500ea262410289e913ca274c2b08fb50e861cac37d83b117aa11bc23983010b3605c42ac82ee850b01d44c485bb05c22124240856b050a009c053858a82f73c340864075840a27a47da87430d420b8442487c700ea0d6c2a98301190a05ec2f1810d1dda15ac21545e385c221241808c8502f6274c17c820513d21f1c10685e30c4a24bc16189cf021e215c4f789be8bc70c04170884905f23cec1754553840a2f544f44075840a27a47da874d0d6e0d6c497888f0b760814187861b05c221244f4855311b215b417f89d300ea230c4df4553840a0c3c30d89e905c221242d88211054a274418082f90e6a0bac4da89d3049e3c0a1adc205105d0b864978475040a27a417081b9041a16c42f1835b093317d492484d086b70b844da856113c90b8610289e905c20d6a23ac205003a27a2170c20513d200740bf82e113be11d410289e90f8e100c4e38909021e253c7b5843f11aa08344e04475840a27a42f184c51f6e043c1f7c43f0fd50d6e00e820513d20d6c4df43cb841a04aa1adc955186d0b862f1820513d227ac3348c44840b04241ad89df07962124497888f042a27ac10285e313120fbc0e289cf0c221d943b586a1132a1adc16189b513a2043c17043ef93d608145ec8314879705fc54989d7040a1c6454989d7040a0d6c4ef85b30bc6118c7ae89890cd24882102c3010b9e0d6c4ef87c70bc60b8c54982d705b2273c1e585e70bd217f428f82eb040a0fbc4df852d125e26d42b2869e87df275c4e7844115750f2e4f585c9025e0d6c4ef85e3087e118c0a58145137e104c497843d24aa1bbc4da87e714fa2124170d0dd11b104262e7861705c204221adc2e30b9e0d6c4c48617021304247ae435b9526275c4f589cf0b920fbc18085cf05c61f143e085e306060c1416b82d9025e11d421f8463137e16d4209843d0e2a1bbc37886e30e4a1c2c8ca8495092612641e5835a88eb179c932869a87df31741f7830913110fbe4f58a9313ae273c308876b0d6e173c17185530bce0d84447843f137e27441f7880d219611d483e8dcd090632f22a9c9eb1526275c4e786110ed21c343b286fb0dc617ec2fe8553137e))) (q (q (ReplayFast.packedGroup 6 0x260098e13011e383c0278ce700be00246968e111c16108c1e2808a817307040b440b59c2a004470c83f9012e38240098e13009e339c00a80d51932022405a81811aee06f406840b58356023c70780870da219dc39b8e108023382c04b8e09053e06ac0098e13011e383c043804f19ce108c05a8c010022017c0048d2d017e326405c808b078a3842045c08f1c1e0cbc0278ce700920d34360865d023a05fc0c0808a817f0f2481c4011811e383c04380131c26025c70481ab053e02d4600804f19ce004405c8c9901ae0f24566864c81730dcc6e640118026384c04b8e09002201360728e108023023c707808703560a7c05a8c01065e013c673842300923e8c32690870cb61afc3468677069a0f0c1e48c99009a20dc3fa817f04b202fc7fa8e010022443c1ec8dfe816b01741c880dd0cca03fa04bc0d51932004c7098e1101ca38540478e0f009e339c38a80971c1a382c1e280e3078a032a04bc01501121d7c70c81c3011e383c1fa87851bfe20b470540139c2a025c00980b501aa456c6e68c98816b38542418e0b011e383c04b8e0d07d2013c673848f1c2203941e280ab080e300436c86dd0c8619f42508c99036a05fc0a7835d1a59004e2328e0b011e383c04b8e0d1c2203941e280130746300451a8c530c7d004e705808f1c1e38441e280e506e6383470b80131aee06f420486db0d9200341288a78802700b40478e0f1c220f14072804f19ce012419883e900c6021c00a8b5916ba03ec0c08013193202e40aa8f97016a380470c8dcb0ebe1a1470486bb1f1618746ff81f104e6095a05cc181034e03ec1e280490662018c04386db0db21b2432d86bf0c4619b4066800d02360d3c15c84b702ee105c2e584c91e1102d60478e0f002a05547dd8e00812f023c7078e0b1c22039404b8373073e300451a80b38c7e1b7c21d4097809e0fd41b483350906297c04b408f809e339c0758d89011e02cc64c408f817203ac6c480db1c220f0c70580b51aee020c0d38105025a3854080808f002a03440e18e09052e0a44700827317de095a096c04f01d602d406d83d305f20672082c37507ca018c37f40b5820202d470a410187e23852075c01502ce3852071c6bf0db616fa06dc3d11c2903560278ce70167061c0094041880201d2009ce11009e339c7058eaf13363004322866300260e247098161029e36240988d2c802738447058eaf18020f340278ce7008202440718e130026107c06a8e0d073e025c79183d702c2210c0cc84851c29004e4cd86450cb6036c02080b300260472071c99b0c8a196c06d84231fea004c05940d587ca0f341ba80ea817f038c8074097812e02fc2518e14817f025c705848f1c22362405f8c010156064470740bf873e3c8c38c8e0b1c22383c1e283e301ca123c0278ce70352194c64c81b502fe0d741aa867e815728d47f48c34812f013c6738e0b1c22384c04b8d2d01f202ac6c484a903520fd413381811aee02d60de848c8157013c04b816b03c602ac7058e111c260e240278ce708463c8c70783c51c2a26bc24f85088157382c709804f19ce108c1d08e170bd6007452c4097812e051c7058e11091e300451a84890c7e0eb436f8538809f178c05a80d51c1a013c696813f012f4074254408ba3e235da027ce110116300402780d51c1a382c5ad809707ce143470c408b809e02ac0818d770bc602d4018802f01aa38347058e1301162d6c0a98d891c2212a432a80e5017e0e8470b850d207a38642728b271f2e372c36d804b0996198c35f870f06a245bc2228534817f035470685e3016a054c25483f5208d02ae70580b51c260e24708404f825e035470680b50116178c5ad80ab1b1202fc600804f025a11dc21685a9083208143ba84a90e7217e41fa903d1eda0b4c3d881c307422f347048e1718aa380205fc0b500da05b2055ce0b016a022c2f1801516b6385425281b7093e384432a8153180202fc04b8c9907ce445c0558e1904fa200452e893d00a503fe01f876c81ab382c05a8e130116178c247837701aa107c23b842d020a03fc696843708aa1bd432f916f0d36385207fc5e301aa02d420f8e0b1c260ddc045848f002a04fc8f88d891aee0504600803f01ba01c431b863b0d7a19f40ec879d078618f206ac08b01aa326407f81011a5903fe04585e3016a384c705837706a610dc4e78e11074e1a7c6bb8153020638fc25740d59c2202d47098e0b06ee022c2f1848f07ca195406d8097080e300436d81410d9203fc69640bf816a384c1cb87930c7e1b7c31d867d0c6e190c06a808b0bc6123c20383e31c2a383c71f808f0cd235dc700879d017e362205ace0b1c2202d4207419188ca3c8a05ac4650bc5025e04585e3091e195451a8fe90ead022e2f1848f02fe022c64c8197032a36246bb81a71c16384407281d30cf618e451a8c01012e056c70940978bc6022c64c80971c1638440cb8d89032a35dc0d3848f02fe03940e9867b0c7228d4600867f0dbe1b241c480b51c1a103444340b5816a0ee420383c51c1d02d61f18788812f38440458c99032e36240ca8d77034e178c247817f01ca074c33f86df0786025c70980b50b7e02e679b8e0c812f382c708808b1932065c6c481951aee069c2f1848f02fe03940e9867b0c7228d41f5408b9c16022c06a80d707323002045c08b1c26056c0bf8c011d5e) (ReplayFast.packedGroup 6 0x19cc0c786a90e9a1c3402b8149112e01941e7849680cb3d3443e85b700ca22b20a4c0b310fa23242f68199182602cc23e88c90ade0bec48490c915ee428c46340b3817220cc0d588b30032043c44181cd02921e440ba90ad02e2061435086b101660c520c2c0b910fa220c0a488330032043c0d588b302ea42b40b8879105ee157416182bf041a164c8c084b511920c043b58f2482eb05243c882f7118205d4609855d017221f444181ab116620cc0e68019021e19c43398f4d0d6a0b0c18b8315041a0a8418089c10516460408189448293220c0d588b3017220cc00c810f10fa4a448568171039a063c2db88c10bde48841328301230221da05cc019021e06ac05c889f0292231c46481850b9e22cc17188a921960c0424182d9028a3a6a0c2c1ab11661104454414990fa006408781ab1166487c093889e8173049c00cc019030a06ac45980b9112e22a445688c122921bf43a2836f153a231a05cc18505f2006423f85bd10fa16dc0d588b30e6a22b42f880b9118e21d44548075082e111c23a8149131a22dc1f685dd0869052686e80a7038a06840b8822c817306ac459818510fa052400e80b9116e0b3443b90dd038a1ab445440b9835622b400c88b3017222a20c2c185118e00740d58833003222cc45681a713ba052403a85db11521d2c2d0870d076e06f20c2c833003206ac45981090b9e220c0e682e3039e10bc77a848319fe36946bd81850b221d8465e4149835614ca00cc1ab10fa0064463889f1166489441988890b6e00742ed87430e8a1bec45685f1082a189c2ae873f033500660a48019032711a47ae40198356227c43e88b31106006441981cd022e065a00cc14900321a0c45e40198292006451088b6803321f446485ed0292227c00c8e3b131a084c0c983ba8033225c00c81938a3e075a0b9d0d3115105260a4810911050526456887d035622cc454889f00ea11343c7878b03da1a9c35a81ef1066073408b849b13660c5c18a82c3080a0ffc0b98193029107be43e85b70be201d445481ed0eb215740d588b3113e01d445486d5112e104c22681ef1ebe22f48e888b72352263437086f90c5507be37786fb0e7d07b60d588b3113e1b5444b8413089a1ba4380870d2352295c45b88330ad61cfa047c5cb011d07661a1896c836b169c0da41d58b7a2b1a0d9c619036504062e1810082632fa409841d397d222ea0e1c0db130501a61fe8068837b114c4b740c7818e024a0ddc15913a906d62d284f88367030c0f641ab919222b454988c7003a05dc13f88a901820bdc3c841a79192066c13f41a585be3a720cec34300e906662db87250e8605dc08488c6832f3d644544195896a1baa0c9c26104c6424a0b4c2e502d106462d88498830327b44ed884b244a270a0bbc01d1f6905ae25c81d482d3185c8924155923a49744d58695130502ee22c850b0366445c7ca80ba827f0b0c354874d0fba175a09ac9ad119104c623e899c825b1dbc03a412388f21a1a08ec2f70ea1046e1a189ce820b35f42128da68203171c2e58a8881ff15a431340fb85c22cfa075c2e11bd5038e5228be90245037e00e890081bb3bdc8d640db92fa00744b080db05ee26147da80c112b1036e00e8933044d03562dd80de819b25f400e8f048197271c2b5847d08ba04a41b58907017f0f7c0549213124d02e62e2801d18860ebc7a540979212253c04b40b582e202ce18091808137007413f409788ba3daa047c359097613ca045c47923f5018e6278ebb06f63b2a02fc01d1015013e86a871b0d520af42cc83ba809b013402482210562013c4d18913116e25cc1088b3d139a202c53a404f809a0124109804f11a22734136404f8092013410985670349013600e804992420ac4606822105c2012486d8b3d10a62a5c43988c70bea3c047be86b70d2e1aa412783011f9a09bc161818705d60be44364049957a0ac41108c0d05c22cf442983bb1305011e8b48aaa802b0acc30340139c563b8c2788ec6802338b42758ec8801338440478e0f1c16002460080ab091e178a004c0091c263844008808f1c1e013c6738e0b00920cbc1c483c508460d3436086f700260e8470b801d08ae123c27b4013809e339c705808f1c1e38441e280091c26108c1c48013155226ba009ce0b011e383c70880091c260e2402783c500221fac63284f71361002600481611b1100467088e0d002a384c00880091b12051c6008385002500560048d8902960042009c0131c15004670680091b1234b40268011086e058470940119c2a38340478e0f06620fa4696805f06c63fc4706808f1c1e0cc41f48d2d0022017c1b1808b0cc21b4c1da84b9111a199c19380cd06e601340278ce701f2018c043801516b22d7470c91590aea13bc2a785732036372c023862103ee025c2368d76812f018c0478e0f010e013c67380f90662011c31080091b1206dc00a82e91c1206c404b809b03de128c708837d1c25026e0278ce7008e196432180091b1205fc0c9811b1932083c04d4097861e0c1a045cd2d009e04d4673405f809e339c3658f2b026901366008e0b22b63844009c08f1c1e28d407080b2802338440478e0f078a382a004c08f1c1e00241f18e108013382c0088e190026384c004837306ee0e3c7068c3d1c2d00260088e19012e38240098e15038a013c00a804d001202d414b80b91001)) (q (ReplayFast.packedGroup 6 0x1d4087844b08a6319453642cd85662552164c47901a90aee2c5929e856714f425e873d01b612f40bd8fef0533083400e829790720642148c1690e8600742d8872504fe17c4550426d84ea0f72107c21d155a04320efc44d041e272a0c8c1910b1a16647d440b38b76077a001c0030165099e0018a6a84cb000c5184069800601a2131c00318b5095e0018c6084a3000c50d423f8006222a119c00310c501de03b8b88832715140c98546844f159c1dd420f868e16542f984ce840b00744b0890312ea2a4209dc05f1f6d041616f90df06120b244af409993520b9c12f8dd880ef1fa458740459b9a32fc09d80c301e203bc74c8e5300ee02640ad8141040a369c6a58e9d092232fc022817f047e0412022c1a91fba01147404099827601dc11380ef1b4e03c46e68cbf1a02083c04c907d1a95026674c814f1d3a12447918e8107120262113ce891d32089c74e822d86fa01d2113c13b00ee03bc6d380f11b9a32fc0a7815b1a96340483e820f9ca632fc102c25904c239047ec8dea82773a8403e8021040a04ec1b48e88840b0fd4744813b9d3204ec74041d983de302a0c5c3a70a9505de7868544810f03f41d3807480b7016c16140838b9e23b2001c0030106021c41481770e861bec0ec4169803a017c2ed4085842202e2001c169010a020c0438003031619bc37c81d988e61ff2042c0850f0105a64118a93100d000e00187b4810b208c549808482af16b4176916d02161072042c0271c7602143ec413b86ea01d2042c083010e021440d87fd0ac2162208dc2330961000e00188230103119c7ae4003900e208c3cc811b0f4a3d7423187e108d21efc3f782e50c2e16e404080851006120c0ec889d0fa21da4308830105ea3c4419081570ef6045c0018cec82373d74231879908d20b9421f86170b72020c0438081040a1c0c33a820f02761f7c8e3818d02363c443bc413b85ca185c7ae8463040a0bd437d8709087e020c0b487ed027624e20b4c4170c2e3d742348463040a1c0c17a86750dfa1bc4372843f010602040c6822710263d7c3bb87cd12ae05a2113c5b923a201d4929868f0efa1cd43e9420f840a1bf437886e50f461e7c3d0841724a615643d3853b10250816041808721163ba43ef411b82361f3a0d0c01d034107de05b800883df3f6c14541ed92e200d20bec17d0069073e1098912839700ec59441c7947238ec93b41b7961e182a0d5c1b70de5069e0ff8bfe82fb08040be8f3e82df084410a89128293085429284fc8253110c03a40cb85f60c841388bc88177291c55c8391070a387202fc16f025210fc00e805f064a02ec0a4820d019614840e540cb920e0d7c05f40bb817629fc2af8a74817705bc094843f003a09fc0d5405f81760b0402f40bb889604a40b7843f0ba601d405d8be10fb6130441c40bb88ee224406580ba82df069c2228a5302de069c2228a3b0abe017a0b7c1a7088a28ec0b78a49038e017a0d3c16f003a29fc0d381c704fd069e0d38b12838f157c29441a7853228dc2af885b084613120b7c01d12aa23a450a8fef0bae1d0477b816f14fe2a1c9278a7a82df111452d8a53249e2942094c16f1de102fe23e836b138e15ac09480be82df10fc00e816f021e069c4be84c514fe11240e3820d029206e4551836b118a159c48541a782de043c00e85ef034e157c13f84d1098a46aa0d3c1a70bde05bc087801d039e29d4224906c839f13442628a28834f17bc0b7810f087e00740a4820d038e069c0e5c27f032225720d3c563034d071e22485c517ee25aa0d3c521120e23ea0b7c43f02de08340d3416f8396071c4b5843f02de00740c887eb149d072e0e3896b087e05bc00e8149041a0fbc0c888df17f6087410d8c18838f10fc0b784530892273c0e38149041a072a0e3c44908a6273c4ee816f003a073c10681c6839f27740dc41c7839e06440e3892924e1073e4be892912a5072e4ee801d23fa148430284d103221ec417941c794e615944fd41bd8586070a0d5cc65021e13144ae41a78fd606e20d0c97501b502ee863841b0b5231942de80bb205e315c79b893700a60e945f98544833708ec5fa4199888e165a06cccad01ce03645e741979dea10c20c7c8ff09290616087851b02eb085405c41738abe31120a4ca01021904fe389821509a502ce2e285d50e961c3424a88350aa215ec2bc86ff0925006603280b31152015c43b887d035622cc00c810f0b6e118c6f98633119216a428f886b116e0b3c7b5807512ca225a05cc0b30212019602b887710fa06ac4598019021e231c90f889f003a13144ba8be3116e2704106813e80af22a446481ab116602e441980570396071c43e8019021e1e3c3c585c900ca231c1b783ab116211244f887411436451437686630b3e0aec328843c80cb01942b781ab116602e44198057038a02cc17d887d0c2e0b94191830117962f7c44f4065835622cc02b81c501660bec43e8019021e0194463861705ca0c8c18090cb129a227a032c5c90372112493a4057816621f40d588b30032043c02b82c3057e08342cc8109118e23044648c45243e2f6c530889e80af006408781ab11661a9c374805702e6227a02bc0190d521d3402b806502520522032c6a90d4e21f42db81b9118e019460385d90be901960d588b30e1a0b3c03a8bd7092d015e00c810f017220cc0d588b30d4e) (ReplayFast.packedGroup 6 0xa601a80cb009218042d285a30c0617dc0ed832300520e8428e86a303b900a60ed84e5006a0dcc07280c3018a034c0d6800915c200a459f40e58196076c01d8603006a17dc19184e502da415c1f08367165a2b845c18b87170a0394701416d8c0617dc19185a50b4605b444c81dd985a2e2a0edc2df006907465718e031721067e5928b33176a2d945ca8ba9162a039414d83e504cd05162dc85bd17f9049621987aa807718042fb9014806b032c30085f7202a01240a285b901960dcc2dd8603179a151415b804d1f9214040698259006a067c0928a5503a100d62dc85bb009a3f2412c8ff9179a03ec01a81cb0076074657f81d1170d00ee16282cb02ba2c445978ae300762c7a0e8cae114822e0a0e5cb95058a2e2201ac1d1041a16e415085bb060200d40e5838302a9074630085ff07bd072e30085ff07be06e201ac6010c0600d40ed419f96562cfc56c8b4915f22d4c16582c500ba1e4c58c8b410c7206a4128414580920dcc2dd85b9179a151415b8fc909ca07a47988145024a2bb45b38b6f160a07e414a82350f25051615b81e91e622d3415b81e901a616e402485bb0a8a13947fc8bcd06e616942d180fb028a160c44c414595d600a45b240cb81963efa03bc14707420e8c0a98b1d170a2e2421b807681970c6c18e85bb0bee051459f80cb044105160f5831b063a168c07d88a1171103ee2dd85b90b7a149c3258815042a10cc53b40498092072c105819f00920dcc2dd85a50b4616e43dd84e50a3248f407d83f307f22ec45d58bb70f2a1b1c35e814511462d320a2c685174103ee10580fb06e6180430185f70bfe00745c681d102ca058c0a241cb81e20ea207dc6030bee0b7c07d82ad0f6622d40ee8322833f0b7c5c6404986e6180430185f70bfe012402f801d171a2efc0b1839f028b05740a88b3715de072c2cd4049809216ec2dc836702890126024819f01a20c2c0ee86030bee407a0cfc5bb0b72030c06280ed055a06b4170819f16922be43dd8365053a0ee410b83c7168d01261b98ff9041603c407681e900920ee4199829c809318042dd85b90bfe0f6c1c186010bfe0f6c2de85b90b76012412c820f21b6296410b85b90b7601242de8057157a2ff410a834906fd085e2dc8a22841f2bbc5dc8bb311ba2c1a105cff91f8603420a2c7bb0289074602f801d177d06b62dd912b0f66088207dc5bb0b72088407d419f8b7616e417741458b7216043408bc6824b16ec61f411f956e15cc55f4035824a047c5e6817f0c0617fc12c89b91f921f9411b8035028a05740cf807506ca0e9a0cfc37317a20e520a2c5a305b22b845c38aff028a1d3c1cb8b888323056c0b08dcd0f9504562318082822324144b540038892000a071c54b01c501a60e685b70ace085c53e92211eaa31048aa86b1060a0c0c08a81110b3a164c15c831717d604dc034823e8303085494d840a82f7007402f8c36808b059402240eb8be21d7204cc9a9013207446514013844203aa008cac31276152c0088012808f011c227928682f3114461b41578ac621a209dc0550a95004600884e909ce388a097c165140504ae00e813a821700740c84105947626444fc872481fb085c11340f3803a14ac56140a188320cf202ac5d10b7612f42d6805504b2028407e856b097a138402a8259057602862e8805504b203642dd85d301e615ac05081690e861a8406d84bd02f60834161810f138e03ce25e817b041a015406d801d0322096441c40558b7612f42e885ad01e601545fd80b38166253a054c10f1061015602a80db097a0a640bd4055856616ec25e85d10b5a03cc0bd856b00a90286788835f0c35015623e85d107be015410f82370142208405440f381e6041423c80630ba212f44ec810b05f2078c1128f0c8217036c03182cd003a042c03188f0821730dc41d410580c617442dd84bd0b5a03f62c5810c81e7018c06d801d01e60434106829681e7018c15980db02d21d2c00e85d3025608340c891e1250e011c538840281b30b7c4e440638ba212f42dd82f70ada0b342d682b301b6036471d806308f203cc07e830d1dea0bc413a8f1681fb0bdc0ab826d18d502ce10d820a80c7174c235856d1c7602cc17b8169003a03f403181050216213c4618854821730dc519410590ba488c51b4063890615b471d80b30b7616b420881690e821bb43a186fb003a17140318aa1087a3a6c68c847101f206b40b882df2302194429b83010cc21acc3368fa680c7120c2e285bb0b5a10440b487410dda3bdc21e8be71e4a04bc1a9830105ba3c3405b806281fb120c2e9846b139e060468c80c108dd036615982d300ea043408280db021a09d42e884bd0b760834159856d0b5a42d416681690e861a8400e85d301b2141c05b8c150ede0b1416082f70ba646040858179100a355c60d40d981b6043413a82710ba212f41078bfb0b76086c15982f7059a16b400e85d30142406c16080d905ae25dc2ab878d20be03f206cc5d105d21ebc1f0881d033e11ac883887907360b1c14780d917a620446c142c185823edc4c88c37185d0b4e2e884bd0b76083c086821b056616b416681690e861b8c7998c6b02160c0451782d3018a406c03a876f058a3bec51286910686296a169cc6b0ba2160c28e80b7058a04b211acf8304690b3621f84bd0566036c0b487430d420b340bd820d0586)))) (q (q (q (ReplayFast.packedGroup 6 0x12e006816500b900f6000802d001a057c0ac803b01f62c2a000c00d0036180c2ff803d067e000201eca3f001900060068dcd001a00b40ac8165007a01d401b86010c0616e42de81a3009600040388b2b15f22d2c0c387170fd101c601b85bb0b720b82000c01b16162c341308000809701d42dc85bd11e60d6c58a844311f900f6016815f001900de016800d02be012c01b803d001a01ec1fc860310560342036c01b172a2df41888b32807b00f42b885bb00ea01840368657062501b601e807500c200b4006801b0b7616e40b28b7d177e15246e68a3f09ca14045818b4b03e62d92030c44b0fd100f600e803d005a018458a85bd0ae218042fb89010962145a01ec03d005901760ac8b14806f00b40068165005a00dc02e806d177a16f42118aaf148501b603085bd0b7616e458a8aaf12d622240928a2b0a2d01765cf8aaf00b901860ac800c80bb16f4779403d82ca003201bc02d001a18042fb8165095500b6006802d006e00f401f839f171a006c5b9800d0b7616942d185b90f7602e428c8249016e2cfa01fc03d171a006c5b9800d0b7216f45c4864b01f6090c0fb8b3e807b00345c183a317120e845c28b8700362dcc30086030bee16e42de85ff00ee2cb415584911486108c0db8141163a192c00784370546264a01bc037171a00f461e8b84807b2e1c03a8375170500de01685b900ea16f45c1838f08d62e22016cb87005a01d401b838b170500de01685bb0b7206ba016c00d0c0217dc0168b8d074601dc258402d80362dcc5c3848f001a16ec2dc802d073e2e145c180f7001202dc59f84cb003a2af2016c02d001a18042fb84b1094e03bc0d540358b7616e41534025871201d2006c5b900ca00dc01a84e5004a16ec2dc85bd007a083401f805d15a22b6c5708add00c201b4577854d15ca0034573839d15d6017c0e18a591806108c620400d95d2039c1a983e5001a0e9c364815102c62a9c56a81a915ad01762ff801b0c0616ec110828703e216e4126824116c62da45aa854d06e60a345b4825909ca16ec2dc85bd16be28d431a863f0d161b1436f8253001a2d8427f839d16d62d9444a88bf00be296455e86e7150900fe01b801b0b76009401a85b915be2db45ab889300da2dfc2a68b77007e0dcc27280710c6a3e346074037803616ec02e822104ea096401b8b7b15be2bf403e8b76806f030c02e85bb0442096413a8025006e09045b18afb16be01f61e6838d0e6500de02e82750186080483d80370b76088412c8035004a16e45748adb15a62b940369063079a2bbc324832d0a9a1b7c5738373112a13fc578405d804a16e4032803d807a017456c82411671017612380b0807b006c56f8b3b047a2d5a01ac025003616ec2dc85450f762bbc5bf8b6904820192012c01b0b76180c2dc85ff004a15143dd8f1f15de2dfc01e8035169e0a0c1238876806b006c2dd86030bfe07fc01a403d8b760964110801b16fe2d3c12d8b70804b16ec2dc805d019608840128ad9038605bc05c40258b7601740658221011a01f427280d30a0200940558ba6804b00f400d889309ca16ec2d285a30b72144c2a6837301c22ebc5d28b53001a403401240e187ce02e41238b451c062d0a02ec08d00fa16ec283850f15de2ee45e3805d0172091c5c68b4f1102069c16282cb17462c1c5cb80e11651032e12c808d00fa13942dd85b901962bbc280854d15e22ba4149837315ce0f940738ad10b5e2b941d3800d04c610fc36686c90d3a1c1436d82a90afa225445f8561039243ca065c08d00fa16ec2dc805d01962e9c5d685010a9a2ebc1b980b9048e2e145a281a7058a0b2c5cc8b0117262c8c070c3cd036208fa065c07d01961404069c8cd0a05032e12c808d09ca16ec2d285a30b72144c2a683730156032c5d2803f001a1b1c36786430c7e418c0128b09034e2d4a065c3e50036224c04684e50196380c5c140cb87ca0b1416580cb1c062c82065c3e503a20a4c02e81b1047e095c131875b17420f0c19588ef173502ae00d889317762bd45ce408d80fa139400d8b7f16f62b7c283850101c22de45c0838116e60b141658b7516360a7c0d8826316ed01f600d86010b7617fc03e8b7b0156069c5bb83df011a2bf2055c01b00fa2b7c2dc8b3b0496019203ec07d15d218042dd85ff0172092456c81a707be2b4c572808d879a007410b407d849a030a012c2470049012e30189e6807b00f4572804b15b101b600d824504862b7a024c4eb158500d6143822080531d7c16e401b806a006c2dd85b90a9a006c03e804914ca00a2024c06d003616942d1808d009244645778021090d023603e801b0b7616e48828549005300a45d6407d80da006c03a85bb0b7202342a4800515de03c403e8ba300420db45d68377177e05945c6408d809201b400d85bb0b4a168c2dc8515247a02341118aee811b03c403e802101e901b6024801b011a3c8c03680750b7616e42de839508d6123c1118bb3177202ac5d1408d803601d45e8806d011a229a01ec03f007a2d0a046c08d0c9e2b9a046c379070e2b92024c01b17a100d600d85bb0b72088a014c07517720dd45d1401b8052006c046802b01123f1c8904029819600d416f8b2d0052180c2fb832305a22c740d4804906e616ec0c984e50a02141c5c78b8518e62e248108b8a818716e40324029805200d402485bb0325) (ReplayFast.packedGroup 6 0x4600d801114461a041d94011803605a43a187410e8a1bec77b8a110022493c1d88a188023006c9378a108007000c505400d97f601c403d894f0ada262c00687f900e2437c78f856d03aa04244c5836d0a961fdc02c8581002100362b6898b17f601c403d894f05ee02e411c800d0516017403e87f91b9901f63c187f90a9501762e782cf00ea012c6e6892d0f06178402e400d8ada262c0388ff9179a0dc400682cf00ea0d8430a848313c2177c03f400d80e22f34150807b05ee08e45fd894f00fa0034516407d8172043451c807d098220240aa407d8a961a04103407b8ada0bdc03d407785ee2adc529856d00e201dc03dc21b04aa49ec86f8c1c80ef2fec4a7807d0262004c03b810f1592070c1e5807a80fb01c42b682f700fa0b3c2768ac114fe01d41ab85cf009628744e282e31d0501f653f8bfb1592070c086816900be083410e87430e961bec386807b021e01f44348a8b1556063c00d407d929e0d2a03dd1d302d101de2318f6a80e32fec059929e80db08340ca40698182006a030c4fb0a0a00ba02ec0bb08be138c60289f706ee066a029c05501c5000600088aa80a3000460d404b800208c2024c0010e6900fe0008930807b0004797403b800243ba01bc00104f900d6000860a805f00042d6401380021184915802f006a11f421685ab0b5227740098037046e312c1eb80bd1eea3d9c77a8911009900de1b581210fc6014c4f14013806a1184915802f006e17e41b0804d0f76151416f801300be069201bc461245611f44db83de806b2774230836b118900be48380be805b1864016401f8b9e179200dc961003600bc00f81d70a3e02e44d38a98803f006c54982e3005e01d401a8001003600dc5468aa10bda131c00f848314c6111c74d84630bba28f407e81df12060abc099403789063a8201ac01b15262a34550851f022a020c51e8a63087e0d1c46d85c9027900be00d8a931522006c0178a2100e900be00f802f120638ec50280350ac22a6201ac01f005e240c71d8a8d140a100455085b70332298a017c02f04b2009c00f402f9526006a014c211054a16dc59886308037006c54c401f803e2a7c549802880570d1c03a401f90be007c51e817b12c1007e014802f02d21d0c00f81b9041a00ac49a8565188d00ae054851a803f00a400f845d0ffe14b200fc02f0056131c014845d003e0812017c96100522a44017803517d2025a01ac02f005206e410e821b0ffe2a2a017c02f037208340b487430e8a1a8415e85990b62240c07f8a04805f00a42e981d3127e04ea00fc52d005e007c1b588c504aa07b43d68196805300dc481802913322a3442f81cd006a2a7c531803b00ea111c24a87110d6e1b0c18b403b8ff6217c4b08a8d0052266455085ed06e601a45108a90806f2a3401a8a9f0b9e2a8401b8301230247c417182d8806f00a44cc885f039a0c543578ef70c22298a01ac02910be2a340b4874b0e1a26640e690bb14c500b6000812280532a64084801b953e2a840b487411dee17b49278a9500aa05cc548400da35e242400684bf0fc5003694f8a451506186a000c00d0036057c3008001087e17dc25881450001006e2fb85ff0036000421f800d0c0216ec30185b90b7a00fc5c1803b067601dc0a981c3171a06dc8b584230a5d006e2dd85b917a2088c01a800d02b201d400086010b76180c2fb85b90b7a17fc5d1859b06ee01845d683451b9a1352000c5bb0b7200042a68001005200341d1814d17110006014801b006e2df45df802d005200dc5df8001001a16ec2d285a30b7202dc4124037829e0032014c5bb0b7200a401b803d04462efa01ecbd1006f0dcc00080291782006c5be8293164a00342dd85a50b4616e401b83a117522e7c5da80e70a8a139428e82630362072a01bc0290b722efc2dd87bb0002006c5be8bbf001a16942d18515016e00b65a58249017100a60168029000248f400685bb0b7205943dd8b8c805b00341d18bd0805300a400685a3073e40ec0b2815b005a04e416d402d8052000400685a3098602dc6e685ff0036180c145800d0c0216ec2fb8b89167e06dc57f8161165a068c59a4029977a00340b28b8a80030034016816500522ef4016800d02ca05640a68029000200f41d0881702be17dc30084ab006e16e4557890f14dd00f601e8029178500f628f800d007a16ec05b85a50b4616e43dd851907ee0122014c00d005a17fc301803d0b760884028907b003607bc0a680e9225602dc2d18028809300f4006805120f617fc30185bb0442006c0f780e922563eb4068403d805a00340b2803d000200dc00685bb0b7216f4024804b00ba0e845a78ba3084621ec4a5405d807a012c3f4810f005a003430085f702be05344b184b11029012e0248037007a1e1c0878001005a003400d85bb0c0616e42ff8b4b177e0e84170828b01d2057c0a68b33164a06a45de875f033e14044c04049806e00b4006801b0b72147c025805d16fa2d2c0248249058a057c16f806d11090176025803d006e00b4006814d0fd2043c4b1805d173210dc590404b807a00dc025807b1fc201c203dc5b90b7a108c52c4071803617dc00080370b7216f45af8b770486192c19d855280bb16ec2dc85bd0846132c526404b8b7616e402e8b4a807b00b401e804a80bb2e7c2658abc80932d945df85a50b4616e45d485190091)) (q (ReplayFast.packedGroup 6 0x2ae0008552814f000456140a5800245aa051c001127502760008a688137000450f409780020e0a04ac00110a5023e0008c0c811b000448e408b80021a02041c001041101fe000925c80fb000493b407b8002300a03bc0011e3901ce000881e80e30004542406f8002256a035c001135501a600089f480cf00044734063800227fa02fc0011445015e000886c80ab0004564405380022ac2028c001159d01260008a26808f000447e40438002296201ec00100760b24601403b800228e201cc001038d00de0008920803b15ac4c54019816e04ba00bc11f1569002e6e6903303b1000e48c82a51349000600080550006437c78f8309000202e416f807305aa017c005822b063e052c0a3897a8017174c01b81b880070a4400580030002174c0e1861b02d21d0477b801700a6001420f8019007200745f8886e803b05a43a08ef7003a00ec4718900807748949278866807315840248203249e289200cc2f71596230c00d400b8ba6000c00581c30032011c9439223004e055c41d4019801600ec41c400b803a09fc0b487430d4202e42d891e100861c92001c001007215ac78b809108f226f401e809d1e92006400180b90ba605a43a18693038601441508135001612b41f888b480a34784491821104dd00f600c8039007a0002021c5990bde247c8a09006803300e400180011c76006402f85d314b621bc91181c280730004086820d0006174c51281c31872042a001c01d0bda170400180391072134201cc003000200e401ec5d30ad611e401e8fef1e2e3d243168f37075211940c5403d88f200042b5801d0ba601d402a87f30a96031a001c001002e000c06d80b9007200747da8053007a0f0c3a4872102f621a43bf88670ae6187c114805f10b247bc50381fb011e044c08c8264807b2fec00e8fb50e861a842e085ed021a083401e80750982041426885d3037a232c0e1403d803a005c06d800302f230bc13f40398002005c01c803d00a201d40018053008600747da87411dee1d0c39580a3143a047450c405380e2018a028c03d000215b417f801113721304031805f08f600747da87430df61b8c0f180df08421a2400d404385fe00747da80690a4100f601e8039800238ec00d8039003a17042f682f900864a1c2684043803a230c7da403d9072026a01dc019000300040b48745002e250c2d8803b050a189a01dc01d139a09fa000c017156e00f401d80170002005c422403b807a00ec00b85d310ca010c91281c28087005c002403d803a005c01e80431f6a1d0c37d8051122205c400d8a0900090146467803c8087005c55f403d8ba6013400d82ff02d2005c55f88c3000900ee00b8aa48073174c0098052806f05dc26e40198026174c02a854b03a5005e00b8565006e036c43f8018802f005c01d4037806e005c01c803b91d6005c2638be1025500e60b487430e2600740df858f0b2a05a43a183490f6e033201bc01713e60a4200bc017008601d406d81690e861b8c350801d098e16c401e803b0072157c01b9098807705a43a285b108a228ec313855f14a500e685e8a3b0e49005e23e80390ade005c1ef80a700a1005e01c8e3b08fa00e417b8bfb01b605a43a1856f002e083428d810f115e46bc1ef841b014a05f200bc0390ade0bdc23e8bfb0086007426385d3051640c405282550dae005c7b5815b0fc601d401d815d0fe6015a028c56f05ee0f7c139805080af150c5064051a47e3ccc90d8ef5235d005e23e89bd002d010e01e801301b605a43a186e30d421c4c00e803900ae085460f8869006f00dc529403d807215bc2e9848105fe029c01e90dd03c2014201ec0db02d206143a14039834205a43a18713003a084c60f891a806f133428840118c3211ec17e862f06be1a64008802d006e184c0dc883f04f200d201bc0110d32186431781e708f6123c12c82fd02fe0c3c111854d1b62019c01e867b0cf218e43218037141e330c06b8095008600e46f881bb187500de6e6803704f630ec6f8806f1cc5004623d80d4801b16dc3a9400580ee000c525800514ea004403a8001154a111c4b985b7001a042455f807b00362a9420b897f00d608ba03dc1c512a23132035caa50b920ebc2a78a8f124a3132006ca7505ee01aa002ca75002201d4000897317c2284c55284010b6e0cdc00d4001802201d453a847700022ad41ab8005001a116c30a9162800b0bdc2b7808b0fe6150c0028581023e3b52000ca7505ee00042b7808b00d72af455f806902d100062e8801b142600441d880011526117455e801d00be153476b401194ea004c50980110d062af40b487430df601768a4801a8023004c5f08a75156a25cc55f811f0b6e1d8a006cab517c22af40b487430e821cac77b811d157d000e03b8003002201ac5108a59001a05a202cc3af0ab5004603b80030ada00448e885810842173c1718c3100963a2a008ca5902d2018c006c74114b6108406e40038ada17bc5fd82f700e20034001805921be0424488824f0a9605c450b862502060fb40084059843a01c403d8bfb151601c403d823917f6253c02c926b09ae045202cc4830b0201d405c856d05ee070c2a580f30c36136c7738bdf1c4e1a0440c820311d24302001c07100f600341068bfb129e15b42f7837300260b3c26081c30ff2118444d9179021e31042b08521040628e451287d70005) (ReplayFast.packedGroup 6 0x18203bc86100822132010c04d0071007e063822d184500160028371083210b2001c0210005000600f800080e7008409a407180423142037c021134501b60108c4c80d700847fc406980423f0a033cbdd000101963b8800080c7288400040618042164202fc0211799016e935800080af3c64000405588d20002029c4670001014630a8000809b173c00040498b9a0002023c0211349010e29f8000807b0084158403b8a82000201cc5e9000100de2f38000806b00844cf403185c60002016c02710a100460008a930021002e00582208053118c0004027817200040138a931485009e013802100020b8c51980c1131e07340148a5b0042000417180c1131e07342e785c901ae4344385870706021bc477b82d70d56183416c814f005a018421040298042123c6d185911e363a6a013c0011442075c4a48a4b0a3e269c52940238b8e172453d40218212000200ecdcd1281006e020890c802b000421c853a801b10dc53d4005800217ec1b040018002001400d807d0386005403885f1001a1be402a914900bd005600a801d0ad6004c23e8001011e238415880bc803b00f402680018002174400e80d88023120c74b4001804600040108011004e15b4053808b0052285c00a80550972004c01d807f06a6040428f84f300621c72014c021002a000400880270116160400980a7020200a400d4031a4ce070a011c581000200840088027002a004c053808b003600ec02a8015020200a405083af004500a601d8046804f15b4053854b01aa136c01380288043005439c802100020054045858100a6050a010c08b0b0200e401b8015014e0404000803500620084009861908ee116408d87d480430054009809b009200540098021014202b406283bc8063022400a80370026026c0008723073a015c0288033006200848bc87b9015d00d601c80350085014602880a680af11dc7218969217100d600a803700021364029861908ee182401a4053814e3dc400a80370026026c028c1010093006c023c055077e120c76c8bc5026e0ec40244043802a00dc00980a700aa12e4021804700ce1f0c00d4043814e005402a84b9006e004c04d81010086155439687310e3e1a5c27a805100a6070c042826880a7005402a80a7006e004c04d826116a22292028c055002a004c04d85550e621a5c64b826b196208ec03240438086325c12d8cb11fd63ff42468cd48087097c12e8de51fd63ff42468dfa807300dc01c801508c2024a01cc01501161604760801307723b6c77183c500bd00de00080a70a96035401b8581011637f401c876709bd00e605380d50a9602e476a80c300de084402340378a9600047b8836d004e00dc39c8014806f029c06a854b0053028c76380c300e1009e0e9801480031eec0e180010172269c02a40158172005400e8028802b070c02185b5007201442f685f50d5200a401b8211058602ac00a80268053001401c80290086015c0e180550bde00dc0428bec807b00740024039807a01542b1855d008601c401b803900a6015c03b806300d6070c05590d300da016a031c0550ac6007401b403d80aa158c01b803d0009017673f80751851016614381ff0ee500b6171802d18560b8c74c80751d0100b6171802d184a0334610402d85c6032c0c18e7a803b00742e8830912220964084806305be47ca00ec2df02120c2486f825900c62f92002c00500f601fc02a80010b6600b412c805700e601ac028873b0ea61c94313872f0df21c247a686e5038623dc00e80a5008602cc620842900a6086404e83410ade11e40fa83d4803b01ac01680570b6601c400e80d700a60164208801b134202d4075405988ee05d42bb401d80e20154009805d00bd00160e180050b6e015403f8043003a1c943a987650e5200b402b805117da04741068987014d0076021802d00ae02940288069230231ac1278071003a02340588052803b104c01d8055003a1bac398842702523fbc3aa8059014d007601d847902e200b402b82f713ce15b433a86a9031206340de81c50122083403c83dd003a033c1e0406980d600b4052803b00860bdc4f38301061a01a418a81c5011a01e623c856d0afe0f5404f83af01a2006c1f884a9087e1e5a034c0510d621abc3508ef7037a0afc10685930c1e261c0454005898e107c0024029805a233c035806303860be400d85f1007200a405c4063806e00b600d81c30b6e01542f78e3b0072017c1d887590e023ba40384023a4be0142008c011061202fa008c02d0ada0bec011807900c60344008882b1865008e01681c3041a0b2400a801b0586022c02a80a70d4a1cbc0114063814e015425c803d019200b400884c10592006c041808b0e8e012403480bb00c5008e0b5805e8023029c2a580d5005a0b242b68011002a022c2c081d50036347402a8023077e3b6c1d8805e805b025c01687bb014e000400a80950101025e00080970172029c00a814903850206259803711f2070a00ac0a9002a02040554015821e283c13b82fd03ce11ec30c8015063218a200ac329006a03b413d801481ab035405c40d78182295a03ac38d00e90356295807481a714c403a40cd871601d2065c39300e9031e1cb807481870d5c03a40c1888e01d205fc0c5036502f615a8074817716d43b140b394ce02d491040b1822e3d62049c3a5012601d2000c0011579))) (q (q (ReplayFast.packedGroup 5 0x3c21a8061006607944718dec801f003402680390a3e003c0104005809a00e401d851f001a0084002800e8007003402680390a3e00f4001801301123942009c06700c9003e4e68023002d000e02680390076147c033800d007a008401189cd001e0ebc0018013002d003e0338581001d005e2f6842b026e189c801801711ea3d340c0400f89060fea006c02500f616040268037001a01ac012807b0bf617e401c8067003e1c8c1d083f51d1e004475188d7001d007e033801f09063a8a00fc04d0042009403d8023003e0c047928765007200ec28f8067157600d40099003002e23d42108215027e108c28d4035801a01ac03380030022120c007401f809a007c16b400d806a00fc0208011004a013401c83a100f6019c55d801f001201448c88e87001a3522028c04d006e17ec0338abb028e050421a8033148633fc2118e7e8083019c00f866a807f009403d8586806b0134012807b007e021a012c067004900ce2488da4803f007c019806900d62102019c035009a00dc2fe85f90072019c0198058806b013401c80670069007e0268067006e00e455d85f90bfa007c01acf1f0086009200fc289016e444c8ba80110086007a00dc041003601e401a80b9054a3922027c06b00e10086010805100f62b1402880670076147c03180b9130a2afc5598a87042a110452d80130fe2013a028c05100c7019c55d405180ce2acc0608a86808f0144012403380760092007c571075e009403d8e510066003c0044033817215c462c82411d4230a41d091911cfe0f1450c400f9d46394478f807d222612740398de911ea400c108891a80072aec012807b00ea01fc00880030066002414780471e6240fc749816707e2020c245800f03823532023c5811d4500ce03d82390066160474988ef1d45000e0088abb004a01ec03a807f017202040428047001201f40458002808f13c40238ac512f217b42db8fd300c63022042c02500f602e4180808b0006021402682d68117009403d80110102020c27384f1001202140448f3102ce444c6f380630426047a044cea10076088403782131bd10216012807b00f9020e6d28da107e2019660880650915020603d8abb0922238a03fce4b1ca20fc47988167207e304424580111b26395472381c1053e003c69a407d9e3e444c0268773006d01ee021805680eb120c743402580ea2aec03d8011045a00946e68e771e46209c4fe80c1141501ee03a8dcd157601fc03e807a80ff3c8c1eb407d845a004203dcabb1cee0094008407580ea0042038c0f12066373403840658382019203ac075004a031c61040759cfa01d46134079833a01045214061824e) (ReplayFast.packedGroup 3 0xce405c80110016000c0b0815b029e006c00f800905ee001200dcdd919e2364c6518d350a4641f2004c01701723734001816102b6053c014804d003e001411d828b001215bc27d8077003600bc6d58190803f338c6948ded1b0a03e40d483e7052608ca005cdcd0006000402285f90bfa013c005828b01720014069806f1bb1006e0888077004e045c67f401780060154026804b000601540968003005201340a781b500b60b6c54082388027004400d809911c9003e02a8002801b014c00140058a46073a001c0030092015c0218047006d000e0128011001a0134033803700722aec2fd803b0442000c2c0800507ea)) (q (ReplayFast.packedGroup 2 0x1c0008009001613ec00982e9020e00ba009c2810025002e00b8003029e48d2002c00300aa005c00a8003005200b4005800510ca045c4b94005800a000c0a780170172034c02285012469002e00b8003005200b40b0815b002a3374036802b19f5001600b80150012017c0024009809a006400140059b9a) (ReplayFast.packedGroup 1 0x31001a000c02a80010022120c02e4001802e01340018005001e00a40a7815b02c2373402f801d03fa))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25774 : (runProg 6 (evenMask 217) (s25774,get4 s25774 0) p25774).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1.H2 := by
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
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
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
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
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
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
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
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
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
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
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
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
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
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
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
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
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
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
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
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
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
  have Z2666 := (m.sepC 51 (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2687 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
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
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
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
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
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
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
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
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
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
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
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
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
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
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3923 := (m.poolC true [31] [2, 4] 1 0 (by decide))
  have Z3963 := (m.poolC true [55] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4075 := (m.poolC true [13, 35] [4] 0 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4109 := (m.poolC true [13, 55] [2] 0 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4177 := (m.poolC true [19, 55] [2] 0 0 (by decide))
  have Z4178 := (m.poolC true [19, 55] [2] 1 0 (by decide))
  have Z4179 := (m.poolC true [19, 55] [4] 0 0 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4186 := (m.poolC true [19, 62] [2] 1 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4460 := (m.poolC true [31, 55] [4] 0 1 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4483 := (m.poolC true [35, 44] [4] 0 0 (by decide))
  have Z4501 := (m.poolC true [35, 55] [2] 0 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4503 := (m.poolC true [35, 55] [4] 0 0 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4511 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4519 := (m.poolC true [37, 42] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4541 := (m.poolC true [37, 55] [2] 0 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4634 := (m.poolC true [44, 52] [2] 1 0 (by decide))
  have Z4637 := (m.poolC true [44, 55] [2] 0 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4710 := (m.poolC true [52, 55] [2] 1 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4721 := (m.poolC true [55, 59] [2] 0 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 62] [2] 1 0 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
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
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5875 := (m.poolC false [3] [57, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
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
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [57] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6359 := (m.poolC false [17, 23] [60] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6397 := (m.poolC false [17, 54] [57] 0 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 20] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6482 := (m.poolC false [20, 46] [57] 1 0 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6662 := (m.poolC false [36, 46] [57] 1 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6678 := (m.poolC false [39, 46] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6705 := (m.poolC false [46, 54] [57] 0 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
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
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 20, 46] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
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
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 43, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [36, 46, 54] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h46 h47 h56 h64 h76 h84 h87 h90 h91 h93 h98 h104 h107 h109 h117 h120 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u27 := (R u91 Z1341 91)
  have u29 := (R u93 Z1447 93)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u89 := (R u121 (R u93 (R u91 Z1274 91) 93) 121)
  have u125 := (R u126 (R u121 (R u93 Z3157 93) 121) 126)
  have good : Claims4 f s25774 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z4646 u109 109) u127 127),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u65 Z843 65),(R (R Z5724 u107 107) u127 127),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z2041,(R Z6808 u28 28),Z2041,Z2041⟩,⟨(R u126 Z3205 126),(R Z7578 u28 28),(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R (R (R Z5087 u84 84) u90 90) u127 127),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1123,(R (R Z5812 u107 107) u117 117),Z1123,Z1123⟩,⟨(R u126 Z2394 126),Z6910,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3498,(R (R Z7746 u28 28) u98 98),Z3498,Z3498⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z5288 u109 109) u117 117),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1553,Z6074,Z1553,Z1553⟩,⟨Z2646,(R Z7135 u28 28),Z2646,Z2646⟩,Z3739⟩,⟨⟨Z653,(R (R (R Z5414 u90 90) u117 117) u127 127),Z653,Z653⟩,⟨Z1825,Z6530,Z1825,Z1825⟩,⟨(R (R (R (R Z2873 u87 87) u117 117) u120 120) u127 127),(R Z7378 u104 104),(R (R (R (R Z2873 u87 87) u117 117) u120 120) u127 127),(R (R (R (R Z2873 u87 87) u117 117) u120 120) u127 127)⟩,(R (R Z4111 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u65 Z23 65),(R (R Z4722 u56 56) u120 120),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R (R Z912 u84 84) u90 90),(R (R Z5749 u117 117) u127 127),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z2145,(R (R Z6840 u28 28) u98 98),Z2145,Z2145⟩,⟨Z3319,(R Z7608 u98 98),Z3319,Z3319⟩⟩,⟨⟨Z290,(R Z5155 u84 84),Z290,Z290⟩,⟨Z1182,(R (R (R (R Z5836 u56 56) u109 109) u120 120) u127 127),Z1182,Z1182⟩,⟨Z2486,Z6981,Z2486,Z2486⟩,⟨Z3564,(R (R Z7766 u28 28) u47 47),Z3564,Z3564⟩⟩,⟨⟨(R u76 Z470 76),(R (R Z5310 u56 56) u120 120),(R u76 Z470 76),(R u76 Z470 76)⟩,⟨Z1654,(R Z6202 u98 98),Z1654,Z1654⟩,⟨Z2668,Z7195,Z2668,Z2668⟩,Z3789⟩,⟨⟨Z703,(R Z5639 u117 117),Z703,Z703⟩,⟨Z1854,(R (R Z6618 u47 47) u98 98),Z1854,Z1854⟩,⟨(R u57 Z2948 57),(R Z7447 u28 28),(R u57 Z2948 57),(R u57 Z2948 57)⟩,(R Z4275 u90 90)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4990 u127 127),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z976,Z5769,Z976,Z976⟩,⟨Z2243,(R Z6866 u47 47),Z2243,Z2243⟩,⟨Z3372,(R Z7650 u28 28),Z3372,Z3372⟩⟩,⟨⟨(R u71 Z319 71),(R (R (R (R Z5187 u56 56) u84 84) u117 117) u120 120),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R Z1312 u28 28),(R (R (R Z5863 u56 56) u117 117) u120 120),(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨(R u121 Z2542 121),(R Z7012 u98 98),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3637,(R Z7817 u98 98),Z3637,Z3637⟩⟩,⟨⟨(R u76 Z574 76),(R (R Z5373 u90 90) u107 107),(R u76 Z574 76),(R u76 Z574 76)⟩,⟨Z1720,Z6366,Z1720,Z1720⟩,⟨Z2706,Z7247,Z2706,Z2706⟩,Z3858⟩,⟨⟨(R u71 Z749 71),Z5670,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R (R Z1923 u109 109) u117 117),Z6698,(R (R Z1923 u109 109) u117 117),(R (R Z1923 u109 109) u117 117)⟩,⟨(R u57 Z3019 57),(R Z7482 u104 104),(R u57 Z3019 57),(R u57 Z3019 57)⟩,(R (R Z4501 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z5039 u56 56) u120 120),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1088,(R (R (R Z5792 u107 107) u109 109) u117 117),Z1088,Z1088⟩,⟨(R u76 Z2283 76),Z6888,(R u76 Z2283 76),(R u76 Z2283 76)⟩,⟨Z3424,(R Z7708 u98 98),Z3424,Z3424⟩⟩,⟨⟨(R u7 Z341 7),Z5262,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u91 Z1427 91),(R Z5990 u28 28),(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R Z2611 u98 98),Z7081,(R Z2611 u98 98),(R Z2611 u98 98)⟩,⟨Z3707,(R (R Z7846 u47 47) u104 104),Z3707,Z3707⟩⟩,⟨⟨(R u76 Z590 76),(R (R (R (R Z5394 u56 56) u90 90) u109 109) u120 120),(R u76 Z590 76),(R u76 Z590 76)⟩,⟨Z1790,Z6422,Z1790,Z1790⟩,⟨(R u62 Z2780 62),Z7274,(R u62 Z2780 62),(R u62 Z2780 62)⟩,Z3880⟩,⟨⟨(R u76 Z796 76),Z5696,(R u76 Z796 76),(R u76 Z796 76)⟩,⟨Z1977,(R Z6771 u98 98),Z1977,Z1977⟩,⟨Z3117,Z7518,Z3117,Z3117⟩,(R Z4559 u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z4666,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u65 Z856 65),(R Z5734 u117 117),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R Z2053 u56 56),Z6814,(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨(R u126 Z3209 126),(R Z7588 u28 28),(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z5128 u84 84),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1127,(R (R Z5816 u107 107) u127 127),Z1127,Z1127⟩,⟨(R (R Z2451 u109 109) u127 127),(R Z6922 u28 28),(R (R Z2451 u109 109) u127 127),(R (R Z2451 u109 109) u127 127)⟩,⟨Z3506,(R Z7752 u28 28),Z3506,Z3506⟩⟩,⟨⟨(R u65 Z428 65),Z5292,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u93 (R u91 Z1580 91) 93),Z6098,(R u93 (R u91 Z1580 91) 93),(R u93 (R u91 Z1580 91) 93)⟩,⟨Z2651,(R Z7151 u98 98),Z2651,Z2651⟩,Z3759⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R (R Z5595 u56 56) u120 120),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨Z1829,(R Z6554 u28 28),Z1829,Z1829⟩,⟨(R u57 Z2935 57),(R Z7413 u28 28),(R u57 Z2935 57),(R u57 Z2935 57)⟩,(R (R Z4154 u84 84) u107 107)⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R (R Z4727 u56 56) u120 120) u127 127),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z921,(R (R Z5753 u107 107) u109 109),Z921,Z921⟩,⟨(R Z2161 u46 46),(R (R Z6845 u28 28) u47 47),(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨Z3324,(R Z7623 u104 104),Z3324,Z3324⟩⟩,⟨⟨Z294,(R (R (R (R Z5162 u56 56) u84 84) u107 107) u120 120),Z294,Z294⟩,⟨(R Z1206 u56 56),(R (R Z5844 u56 56) u120 120),(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨(R Z2502 u104 104),Z6985,(R Z2502 u104 104),(R Z2502 u104 104)⟩,⟨Z3570,(R Z7794 u47 47),Z3570,Z3570⟩⟩,⟨⟨(R u76 Z481 76),(R Z5352 u90 90),(R u76 Z481 76),(R u76 Z481 76)⟩,⟨Z1658,Z6226,Z1658,Z1658⟩,⟨Z2675,(R Z7205 u28 28),Z2675,Z2675⟩,Z3801⟩,⟨⟨(R u7 Z710 7),(R (R Z5649 u117 117) u127 127),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R (R Z1867 u98 98) u104 104),Z6638,(R (R Z1867 u98 98) u104 104),(R (R Z1867 u98 98) u104 104)⟩,⟨(R u121 Z2956 121),(R Z7461 u98 98),(R u121 Z2956 121),(R u121 Z2956 121)⟩,(R (R (R Z4302 u56 56) u90 90) u120 120)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4999 u56 56) u120 120),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z983,(R Z5775 u117 117),Z983,Z983⟩,⟨Z2248,(R (R Z6875 u47 47) u104 104),Z2248,Z2248⟩,⟨Z3380,(R (R Z7689 u28 28) u98 98),Z3380,Z3380⟩⟩,⟨⟨(R u71 Z326 71),(R (R (R (R Z5191 u56 56) u84 84) u120 120) u127 127),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u91 Z1374 91),(R (R (R Z5869 u56 56) u117 117) u120 120),(R u91 Z1374 91),(R u91 Z1374 91)⟩,⟨Z2572,Z7018,Z2572,Z2572⟩,⟨Z3645,(R Z7826 u104 104),Z3645,Z3645⟩⟩,⟨⟨(R u76 Z578 76),(R (R (R Z5379 u56 56) u90 90) u120 120),(R u76 Z578 76),(R u76 Z578 76)⟩,⟨Z1729,(R Z6382 u104 104),Z1729,Z1729⟩,⟨(R Z2716 u84 84),(R (R Z7254 u28 28) u47 47),(R Z2716 u84 84),(R Z2716 u84 84)⟩,Z3862⟩,⟨⟨Z768,(R Z5674 u107 107),Z768,Z768⟩,⟨Z1931,Z6713,Z1931,Z1931⟩,⟨(R u57 Z3030 57),Z7490,(R u57 Z3030 57),(R u57 Z3030 57)⟩,Z4506⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R (R Z5051 u56 56) u117 117) u120 120),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z1098 u30 30),(R Z5797 u107 107),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨(R u76 Z2288 76),Z6892,(R u76 Z2288 76),(R u76 Z2288 76)⟩,⟨Z3430,(R Z7723 u104 104),Z3430,Z3430⟩⟩,⟨⟨(R u71 Z361 71),(R Z5268 u107 107),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u93 Z1487 93),(R Z6010 u104 104),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨Z2620,(R Z7104 u47 47),Z2620,Z2620⟩,Z3713⟩,⟨⟨(R u76 Z595 76),(R (R Z5399 u90 90) u117 117),(R u76 Z595 76),(R u76 Z595 76)⟩,⟨(R Z1813 u107 107),Z6442,(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨(R u62 Z2792 62),Z7282,(R u62 Z2792 62),(R u62 Z2792 62)⟩,Z3885⟩,⟨⟨(R u76 Z802 76),(R (R Z5705 u56 56) u120 120),(R u76 Z802 76),(R u76 Z802 76)⟩,⟨(R u7 Z1990 7),(R Z6788 u104 104),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z3121,(R (R Z7528 u28 28) u47 47),Z3121,Z3121⟩,Z4584⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4698 u56 56) u120 120),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z875,(R Z5739 u117 117),Z875,Z875⟩,⟨Z2083,(R Z6824 u104 104),Z2083,Z2083⟩,⟨(R (R Z3234 u47 47) u64 64),(R (R Z7592 u28 28) u104 104),(R (R Z3234 u47 47) u64 64),(R (R Z3234 u47 47) u64 64)⟩⟩,⟨⟨Z247,(R Z5138 u84 84),Z247,Z247⟩,⟨(R u7 Z1137 7),(R (R (R Z5825 u56 56) u109 109) u120 120),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2472,Z6948,Z2472,Z2472⟩,⟨Z3524,(R Z7757 u28 28),Z3524,Z3524⟩⟩,⟨⟨Z446,(R Z5299 u117 117),Z446,Z446⟩,⟨Z1614,Z6134,Z1614,Z1614⟩,⟨Z2659,Z7157,Z2659,Z2659⟩,Z3764⟩,⟨⟨Z679,(R Z5616 u127 127),Z679,Z679⟩,⟨Z1833,(R Z6570 u98 98),Z1833,Z1833⟩,⟨(R u57 Z2940 57),Z7433,(R u57 Z2940 57),(R u57 Z2940 57)⟩,(R (R (R Z4180 u56 56) u84 84) u120 120)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4915 u84 84),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z941 u27 27),(R (R Z5757 u107 107) u117 117),(R Z941 u27 27),(R Z941 u27 27)⟩,⟨(R Z2186 u98 98),(R Z6856 u98 98),(R Z2186 u98 98),(R Z2186 u98 98)⟩,⟨Z3333,(R Z7630 u47 47),Z3333,Z3333⟩⟩,⟨⟨(R u7 Z304 7),(R (R Z5174 u84 84) u117 117),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R (R (R Z1230 u84 84) u87 87) u120 120),(R (R Z5850 u56 56) u120 120),(R (R (R Z1230 u84 84) u87 87) u120 120),(R (R (R Z1230 u84 84) u87 87) u120 120)⟩,⟨(R Z2506 u104 104),Z6991,(R Z2506 u104 104),(R Z2506 u104 104)⟩,⟨Z3615,(R Z7801 u98 98),Z3615,Z3615⟩⟩,⟨⟨(R (R Z514 u12 12) u27 27),(R (R Z5362 u90 90) u127 127),(R (R Z514 u12 12) u27 27),(R (R Z514 u12 12) u27 27)⟩,⟨(R u1 Z1672 1),(R Z6330 u104 104),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2682,Z7227,Z2682,Z2682⟩,Z3809⟩,⟨⟨(R u7 Z722 7),Z5656,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1879,(R Z6662 u47 47),Z1879,Z1879⟩,⟨(R u62 (R u57 Z2966 57) 62),(R Z7466 u98 98),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩,(R Z4308 u90 90)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z5018 u56 56) u120 120),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z1044 u29 29),(R (R Z5780 u56 56) u120 120),(R Z1044 u29 29),(R Z1044 u29 29)⟩,⟨Z2256,Z6879,Z2256,Z2256⟩,⟨Z3386,(R (R Z7694 u28 28) u47 47),Z3386,Z3386⟩⟩,⟨⟨(R (R u71 Z333 71) u87 87),(R (R (R Z5205 u56 56) u90 90) u120 120),(R (R u71 Z333 71) u87 87),(R (R u71 Z333 71) u87 87)⟩,⟨(R u91 Z1384 91),Z5875,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2582,(R Z7031 u47 47),Z2582,Z2582⟩,⟨Z3661,(R Z7830 u47 47),Z3661,Z3661⟩⟩,⟨⟨(R u76 Z582 76),(R (R Z5383 u90 90) u107 107),(R u76 Z582 76),(R u76 Z582 76)⟩,⟨Z1738,Z6397,Z1738,Z1738⟩,⟨Z2735,Z7264,Z2735,Z2735⟩,Z3868⟩,⟨⟨(R Z779 u12 12),(R Z5678 u107 107),(R Z779 u12 12),(R Z779 u12 12)⟩,⟨(R Z1945 u46 46),(R Z6740 u98 98),(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R u121 (R u91 Z3059 91) 121),Z7499,(R u121 (R u91 Z3059 91) 121),(R u121 (R u91 Z3059 91) 121)⟩,(R Z4523 u109 109)⟩⟩,⟨⟨⟨(R Z163 u12 12),(R (R Z5065 u84 84) u109 109),(R Z163 u12 12),(R Z163 u12 12)⟩,⟨Z1103,(R (R Z5801 u107 107) u127 127),Z1103,Z1103⟩,⟨(R (R Z2318 u46 46) u47 47),(R Z6896 u104 104),(R (R Z2318 u46 46) u47 47),(R (R Z2318 u46 46) u47 47)⟩,⟨Z3454,(R Z7737 u28 28),Z3454,Z3454⟩⟩,⟨⟨(R u71 Z366 71),(R (R Z5274 u56 56) u120 120),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R (R u93 (R Z1498 u89 89) 93) u125 125),Z6026,(R (R u93 (R Z1498 u89 89) 93) u125 125),(R (R u93 (R Z1498 u89 89) 93) u125 125)⟩,⟨Z2632,(R Z7118 u28 28),Z2632,Z2632⟩,Z3719⟩,⟨⟨Z599,(R (R Z5404 u90 90) u117 117),Z599,Z599⟩,⟨(R Z1817 u107 107),Z6486,(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨Z2825,Z7289,Z2825,Z2825⟩,(R (R Z3963 u56 56) u120 120)⟩,⟨⟨Z811,(R Z5713 u117 117),Z811,Z811⟩,⟨(R u71 Z2018 71),Z6795,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u62 (R u57 Z3130 57) 62),(R Z7544 u98 98),(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩,(R Z4594 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R (R Z4710 u56 56) u117 117) u120 120),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z884,(R (R Z5744 u56 56) u120 120),Z884,Z884⟩,⟨(R u121 Z2117 121),Z6832,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u126 Z3306 126),(R Z7596 u28 28),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨Z270,(R (R Z5148 u84 84) u107 107),Z270,Z270⟩,⟨(R u7 Z1145 7),(R (R (R (R Z5832 u56 56) u109 109) u117 117) u120 120),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R (R Z2479 u47 47) u64 64),(R Z6961 u28 28),(R (R Z2479 u47 47) u64 64),(R (R Z2479 u47 47) u64 64)⟩,⟨Z3545,(R (R Z7761 u28 28) u104 104),Z3545,Z3545⟩⟩,⟨⟨Z460,(R (R Z5304 u56 56) u120 120),Z460,Z460⟩,⟨Z1637,Z6178,Z1637,Z1637⟩,⟨Z2663,(R Z7167 u47 47),Z2663,Z2663⟩,Z3782⟩,⟨⟨Z699,(R (R (R Z5629 u56 56) u109 109) u120 120),Z699,Z699⟩,⟨Z1837,(R Z6602 u98 98),Z1837,Z1837⟩,⟨(R u57 Z2944 57),Z7437,(R u57 Z2944 57),(R u57 Z2944 57)⟩,(R (R Z4243 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4933 u117 117),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R (R Z966 u84 84) u87 87),(R Z5761 u109 109),(R (R Z966 u84 84) u87 87),(R (R Z966 u84 84) u87 87)⟩,⟨Z2204,(R (R Z6860 u47 47) u98 98),Z2204,Z2204⟩,⟨Z3353,Z7634,Z3353,Z3353⟩⟩,⟨⟨(R u7 Z315 7),(R Z5181 u84 84),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u57 Z1244 57),(R Z5858 u117 117),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R u57 Z2518 57),(R (R Z6996 u28 28) u104 104),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3620,(R (R Z7811 u98 98) u104 104),Z3620,Z3620⟩⟩,⟨⟨(R Z519 u27 27),(R Z5367 u90 90),(R Z519 u27 27),(R Z519 u27 27)⟩,⟨(R u65 Z1703 65),Z6350,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R Z2691 u56 56),(R Z7240 u98 98),(R Z2691 u56 56),(R Z2691 u56 56)⟩,Z3830⟩,⟨⟨(R u71 Z742 71),(R Z5663 u107 107),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R Z1919 u109 109),(R Z6682 u104 104),(R Z1919 u109 109),(R Z1919 u109 109)⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z7471 u47 47),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩,Z4462⟩⟩,⟨⟨⟨(R Z87 u98 98),(R (R (R Z5026 u56 56) u107 107) u120 120),(R Z87 u98 98),(R Z87 u98 98)⟩,⟨Z1076,(R (R Z5786 u56 56) u120 120),Z1076,Z1076⟩,⟨Z2279,Z6884,Z2279,Z2279⟩,⟨Z3413,(R Z7700 u104 104),Z3413,Z3413⟩⟩,⟨⟨(R u7 Z337 7),(R (R Z5255 u56 56) u120 120),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u91 (R Z1390 u89 89) 91),Z5974,(R u91 (R Z1390 u89 89) 91),(R u91 (R Z1390 u89 89) 91)⟩,⟨Z2599,(R Z7050 u47 47),Z2599,Z2599⟩,⟨Z3690,(R Z7841 u47 47),Z3690,Z3690⟩⟩,⟨⟨(R u76 Z586 76),(R (R (R (R Z5387 u56 56) u90 90) u107 107) u120 120),(R u76 Z586 76),(R u76 Z586 76)⟩,⟨Z1779,(R Z6409 u28 28),Z1779,Z1779⟩,⟨Z2744,(R Z7268 u98 98),Z2744,Z2744⟩,Z3876⟩,⟨⟨(R Z784 u12 12),Z5691,(R Z784 u12 12),(R Z784 u12 12)⟩,⟨(R (R Z1973 u98 98) u104 104),Z6757,(R (R Z1973 u98 98) u104 104),(R (R Z1973 u98 98) u104 104)⟩,⟨(R (R Z3094 u28 28) u64 64),(R Z7512 u28 28),(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩,(R (R Z4543 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u76 Z182 76),(R Z5071 u84 84),(R u76 Z182 76),(R u76 Z182 76)⟩,⟨Z1115,(R (R Z5806 u107 107) u127 127),Z1115,Z1115⟩,⟨(R u126 Z2388 126),Z6900,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3470,(R (R Z7742 u28 28) u98 98),Z3470,Z3470⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z5281 u107 107) u117 117),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u126 (R u93 Z1536 93) 126),Z6046,(R u126 (R u93 Z1536 93) 126),(R u126 (R u93 Z1536 93) 126)⟩,⟨Z2642,Z7127,Z2642,Z2642⟩,Z3733⟩,⟨⟨(R u93 Z628 93),(R (R (R Z5409 u56 56) u90 90) u120 120),(R u93 Z628 93),(R u93 Z628 93)⟩,⟨Z1821,Z6506,Z1821,Z1821⟩,⟨Z2842,Z7346,Z2842,Z2842⟩,(R Z4087 u107 107)⟩,⟨⟨(R u1 Z823 1),(R Z5719 u107 107),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u71 Z2023 71),Z6802,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u126 Z3201 126),(R Z7561 u47 47),(R u126 Z3201 126),(R u126 Z3201 126)⟩,(R (R Z4634 u109 109) u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z4647 u109 109) u127 127),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u65 Z847 65),(R (R Z5728 u109 109) u117 117),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z2045,(R Z6810 u98 98),Z2045,Z2045⟩,⟨(R u126 Z3206 126),Z7581,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R (R (R Z5124 u56 56) u84 84) u120 120),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1124,(R (R (R Z5813 u107 107) u117 117) u127 127),Z1124,Z1124⟩,⟨(R (R (R Z2448 u107 107) u109 109) u127 127),Z6911,(R (R (R Z2448 u107 107) u109 109) u127 127),(R (R (R Z2448 u107 107) u109 109) u127 127)⟩,⟨Z3501,(R (R Z7749 u28 28) u104 104),Z3501,Z3501⟩⟩,⟨⟨(R u65 Z418 65),(R (R (R Z5289 u56 56) u109 109) u120 120),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1562,Z6086,Z1562,Z1562⟩,⟨Z2647,(R Z7145 u98 98),Z2647,Z2647⟩,Z3741⟩,⟨⟨Z654,(R (R (R Z5415 u56 56) u90 90) u120 120),Z654,Z654⟩,⟨Z1826,(R (R Z6538 u28 28) u98 98),Z1826,Z1826⟩,⟨(R (R (R (R Z2875 u87 87) u117 117) u120 120) u127 127),(R Z7392 u47 47),(R (R (R (R Z2875 u87 87) u117 117) u120 120) u127 127),(R (R (R (R Z2875 u87 87) u117 117) u120 120) u127 127)⟩,(R (R Z4112 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u65 Z25 65),(R (R Z4723 u56 56) u120 120),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z913 u84 84),(R (R Z5750 u56 56) u120 120),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z2151,(R Z6841 u28 28),Z2151,Z2151⟩,⟨Z3321,(R Z7613 u104 104),Z3321,Z3321⟩⟩,⟨⟨Z291,(R (R Z5156 u84 84) u127 127),Z291,Z291⟩,⟨Z1187,(R Z5839 u117 117),Z1187,Z1187⟩,⟨Z2487,(R Z6982 u28 28),Z2487,Z2487⟩,⟨Z3566,(R (R Z7767 u28 28) u47 47),Z3566,Z3566⟩⟩,⟨⟨Z473,(R (R (R Z5311 u56 56) u120 120) u127 127),Z473,Z473⟩,⟨Z1655,Z6206,Z1655,Z1655⟩,⟨Z2669,Z7198,Z2669,Z2669⟩,Z3794⟩,⟨⟨Z704,(R (R Z5640 u56 56) u120 120),Z704,Z704⟩,⟨Z1864,(R Z6622 u98 98),Z1864,Z1864⟩,⟨(R u121 Z2949 121),(R Z7449 u28 28),(R u121 Z2949 121),(R u121 Z2949 121)⟩,(R (R Z4279 u90 90) u107 107)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4991,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z977,(R (R Z5771 u56 56) u120 120),Z977,Z977⟩,⟨Z2244,Z6867,Z2244,Z2244⟩,⟨Z3373,(R Z7668 u104 104),Z3373,Z3373⟩⟩,⟨⟨(R u71 Z320 71),(R (R Z5188 u84 84) u117 117),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R (R Z1314 u28 28) u30 30),(R (R Z5866 u56 56) u120 120),(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨(R u121 Z2547 121),(R Z7014 u98 98),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3641,(R Z7823 u104 104),Z3641,Z3641⟩⟩,⟨⟨(R u76 Z575 76),(R (R Z5374 u90 90) u109 109),(R u76 Z575 76),(R u76 Z575 76)⟩,⟨Z1723,(R Z6370 u98 98),Z1723,Z1723⟩,⟨(R Z2713 u120 120),(R Z7250 u28 28),(R Z2713 u120 120),(R Z2713 u120 120)⟩,Z3859⟩,⟨⟨(R u71 Z751 71),(R Z5671 u127 127),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1924,(R Z6702 u47 47),Z1924,Z1924⟩,⟨(R u57 Z3020 57),(R Z7483 u47 47),(R u57 Z3020 57),(R u57 Z3020 57)⟩,(R (R Z4502 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z5043 u117 117),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1089,(R (R (R (R Z5793 u56 56) u107 107) u109 109) u120 120),Z1089,Z1089⟩,⟨(R u76 Z2284 76),Z6889,(R u76 Z2284 76),(R u76 Z2284 76)⟩,⟨Z3425,(R Z7710 u98 98),Z3425,Z3425⟩⟩,⟨⟨(R u7 Z342 7),(R Z5264 u117 117),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u91 (R u76 Z1430 76) 91),Z5994,(R u91 (R u76 Z1430 76) 91),(R u91 (R u76 Z1430 76) 91)⟩,⟨(R Z2612 u98 98),(R Z7085 u28 28),(R Z2612 u98 98),(R Z2612 u98 98)⟩,⟨Z3708,(R Z7848 u104 104),Z3708,Z3708⟩⟩,⟨⟨(R u76 Z591 76),(R (R Z5395 u90 90) u109 109),(R u76 Z591 76),(R u76 Z591 76)⟩,⟨Z1791,(R Z6430 u104 104),Z1791,Z1791⟩,⟨(R u62 Z2781 62),(R Z7275 u47 47),(R u62 Z2781 62),(R u62 Z2781 62)⟩,Z3881⟩,⟨⟨(R u76 Z797 76),(R (R Z5699 u56 56) u120 120),(R u76 Z797 76),(R u76 Z797 76)⟩,⟨(R u7 Z1981 7),(R Z6774 u104 104),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z3118,Z7520,Z3118,Z3118⟩,Z4562⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R Z4682 u56 56) u120 120),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R Z859 u89 89),(R (R Z5735 u56 56) u120 120),(R Z859 u89 89),(R Z859 u89 89)⟩,⟨(R Z2054 u56 56),Z6816,(R Z2054 u56 56),(R Z2054 u56 56)⟩,⟨(R u126 (R Z3210 u125 125) 126),(R (R Z7589 u28 28) u98 98),(R u126 (R Z3210 u125 125) 126),(R u126 (R Z3210 u125 125) 126)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z5129 u84 84) u107 107),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1128,(R (R Z5819 u109 109) u117 117),Z1128,Z1128⟩,⟨(R (R Z2452 u107 107) u127 127),Z6935,(R (R Z2452 u107 107) u127 127),(R (R Z2452 u107 107) u127 127)⟩,⟨Z3517,(R Z7753 u28 28),Z3517,Z3517⟩⟩,⟨⟨(R u65 Z431 65),(R Z5294 u117 117),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u91 Z1585 91),Z6114,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2655,(R Z7153 u104 104),Z2655,Z2655⟩,Z3760⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R Z5599 u107 107),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨Z1830,(R (R Z6558 u28 28) u47 47),Z1830,Z1830⟩,⟨(R u57 Z2936 57),(R Z7418 u104 104),(R u57 Z2936 57),(R u57 Z2936 57)⟩,(R (R (R Z4177 u56 56) u84 84) u120 120)⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4730 u127 127),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z924,(R Z5754 u107 107),Z924,Z924⟩,⟨(R Z2162 u46 46),(R Z6846 u28 28),(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨Z3326,(R Z7625 u104 104),Z3326,Z3326⟩⟩,⟨⟨Z295,(R (R (R Z5164 u84 84) u107 107) u127 127),Z295,Z295⟩,⟨(R Z1207 u56 56),(R (R (R Z5847 u56 56) u117 117) u120 120),(R Z1207 u56 56),(R Z1207 u56 56)⟩,⟨Z2503,Z6986,Z2503,Z2503⟩,⟨Z3611,(R (R Z7798 u98 98) u104 104),Z3611,Z3611⟩⟩,⟨⟨Z484,(R (R Z5355 u90 90) u109 109),Z484,Z484⟩,⟨Z1659,Z6294,Z1659,Z1659⟩,⟨Z2676,Z7213,Z2676,Z2676⟩,Z3803⟩,⟨⟨(R u7 Z713 7),(R (R Z5650 u56 56) u120 120),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R Z1869 u104 104),(R Z6642 u47 47),(R Z1869 u104 104),(R Z1869 u104 104)⟩,⟨(R u121 Z2961 121),(R (R Z7463 u98 98) u104 104),(R u121 Z2961 121),(R u121 Z2961 121)⟩,(R (R (R Z4303 u56 56) u90 90) u120 120)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z5001 u127 127),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z986,(R (R Z5776 u56 56) u120 120),Z986,Z986⟩,⟨Z2250,(R Z6876 u104 104),Z2250,Z2250⟩,⟨Z3382,(R Z7691 u28 28),Z3382,Z3382⟩⟩,⟨⟨(R u71 Z327 71),(R Z5197 u90 90),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u91 Z1375 91),(R (R (R (R Z5870 u56 56) u117 117) u120 120) u127 127),(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨Z2576,Z7021,Z2576,Z2576⟩,⟨Z3647,(R Z7827 u47 47),Z3647,Z3647⟩⟩,⟨⟨(R u76 Z579 76),(R Z5380 u90 90),(R u76 Z579 76),(R u76 Z579 76)⟩,⟨Z1732,Z6386,Z1732,Z1732⟩,⟨(R (R Z2717 u84 84) u120 120),(R Z7255 u28 28),(R (R Z2717 u84 84) u120 120),(R (R Z2717 u84 84) u120 120)⟩,Z3863⟩,⟨⟨Z773,(R Z5675 u107 107),Z773,Z773⟩,⟨Z1936,(R Z6723 u98 98),Z1936,Z1936⟩,⟨(R u57 Z3032 57),(R Z7491 u28 28),(R u57 Z3032 57),(R u57 Z3032 57)⟩,(R Z4510 u127 127)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z5053 u117 117) u127 127),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R Z1100 u30 30),(R (R Z5798 u107 107) u117 117),(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨(R Z2289 u107 107),(R Z6893 u98 98),(R Z2289 u107 107),(R Z2289 u107 107)⟩,⟨Z3441,(R Z7727 u47 47),Z3441,Z3441⟩⟩,⟨⟨(R u71 Z362 71),(R Z5269 u109 109),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R (R u93 (R Z1495 u89 89) 93) u125 125),Z6014,(R (R u93 (R Z1495 u89 89) 93) u125 125),(R (R u93 (R Z1495 u89 89) 93) u125 125)⟩,⟨Z2623,Z7107,Z2623,Z2623⟩,Z3715⟩,⟨⟨(R u76 Z596 76),(R (R (R Z5400 u56 56) u90 90) u120 120),(R u76 Z596 76),(R u76 Z596 76)⟩,⟨Z1814,Z6446,Z1814,Z1814⟩,⟨(R u126 Z2815 126),(R Z7283 u104 104),(R u126 Z2815 126),(R u126 Z2815 126)⟩,Z3886⟩,⟨⟨(R u76 Z803 76),(R (R (R Z5706 u56 56) u120 120) u127 127),(R u76 Z803 76),(R u76 Z803 76)⟩,⟨(R u7 Z1993 7),Z6789,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z3123,(R Z7529 u28 28),Z3123,Z3123⟩,(R Z4586 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z4699 u56 56) u120 120),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z877,(R (R Z5740 u56 56) u120 120),Z877,Z877⟩,⟨(R u57 Z2086 57),(R Z6826 u47 47),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R (R Z3235 u47 47) u64 64),(R Z7593 u28 28),(R (R Z3235 u47 47) u64 64),(R (R Z3235 u47 47) u64 64)⟩⟩,⟨⟨Z267,(R (R Z5139 u84 84) u107 107),Z267,Z267⟩,⟨(R u7 Z1139 7),(R (R Z5827 u109 109) u127 127),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R (R (R Z2475 u46 46) u47 47) u64 64),(R Z6949 u28 28),(R (R (R Z2475 u46 46) u47 47) u64 64),(R (R (R Z2475 u46 46) u47 47) u64 64)⟩,⟨Z3528,(R Z7758 u28 28),Z3528,Z3528⟩⟩,⟨⟨Z450,(R (R Z5300 u56 56) u120 120),Z450,Z450⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z6142,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2660,(R Z7158 u104 104),Z2660,Z2660⟩,Z3776⟩,⟨⟨Z680,(R Z5618 u107 107),Z680,Z680⟩,⟨Z1834,Z6574,Z1834,Z1834⟩,⟨(R u57 Z2941 57),(R Z7434 u28 28),(R u57 Z2941 57),(R u57 Z2941 57)⟩,(R Z4182 u84 84)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R (R Z4918 u56 56) u84 84) u120 120),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z942 u27 27),(R (R (R Z5758 u56 56) u107 107) u120 120),(R Z942 u27 27),(R Z942 u27 27)⟩,⟨(R Z2187 u98 98),(R Z6857 u98 98),(R Z2187 u98 98),(R Z2187 u98 98)⟩,⟨Z3341,(R Z7631 u47 47),Z3341,Z3341⟩⟩,⟨⟨(R u7 Z306 7),(R (R (R Z5175 u56 56) u84 84) u120 120),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R (R (R Z1231 u84 84) u87 87) u120 120),(R (R (R Z5851 u56 56) u120 120) u127 127),(R (R (R Z1231 u84 84) u87 87) u120 120),(R (R (R Z1231 u84 84) u87 87) u120 120)⟩,⟨(R u57 Z2509 57),(R (R Z6993 u28 28) u98 98),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3616,(R Z7802 u98 98),Z3616,Z3616⟩⟩,⟨⟨(R Z515 u12 12),(R Z5363 u90 90),(R Z515 u12 12),(R Z515 u12 12)⟩,⟨(R u65 Z1698 65),Z6334,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2686,Z7237,Z2686,Z2686⟩,Z3823⟩,⟨⟨(R u71 Z733 71),Z5657,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1893,Z6666,Z1893,Z1893⟩,⟨(R u62 (R u57 Z2970 57) 62),(R Z7467 u98 98),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩,(R (R Z4458 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z5019,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1046,(R (R (R Z5783 u56 56) u117 117) u120 120),Z1046,Z1046⟩,⟨Z2259,(R Z6881 u47 47),Z2259,Z2259⟩,⟨Z3388,(R Z7695 u28 28),Z3388,Z3388⟩⟩,⟨⟨Z334,(R Z5206 u90 90),Z334,Z334⟩,⟨(R u91 Z1387 91),Z5954,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2584,(R Z7034 u47 47),Z2584,Z2584⟩,⟨Z3663,(R Z7831 u47 47),Z3663,Z3663⟩⟩,⟨⟨(R u76 Z583 76),(R (R Z5384 u90 90) u107 107),(R u76 Z583 76),(R u76 Z583 76)⟩,⟨Z1765,Z6398,Z1765,Z1765⟩,⟨Z2740,(R Z7265 u98 98),Z2740,Z2740⟩,Z3873⟩,⟨⟨(R Z780 u12 12),(R (R (R Z5684 u56 56) u109 109) u120 120),(R Z780 u12 12),(R Z780 u12 12)⟩,⟨Z1959,Z6741,Z1959,Z1959⟩,⟨Z3071,Z7500,Z3071,Z3071⟩,Z4531⟩⟩,⟨⟨⟨Z164,(R Z5066 u84 84),Z164,Z164⟩,⟨Z1105,(R (R Z5803 u107 107) u117 117),Z1105,Z1105⟩,⟨(R (R Z2319 u46 46) u47 47),Z6897,(R (R Z2319 u46 46) u47 47),(R (R Z2319 u46 46) u47 47)⟩,⟨Z3456,(R (R Z7738 u28 28) u47 47),Z3456,Z3456⟩⟩,⟨⟨(R u71 Z368 71),Z5275,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R (R u93 (R Z1499 u89 89) 93) u125 125),Z6029,(R (R u93 (R Z1499 u89 89) 93) u125 125),(R (R u93 (R Z1499 u89 89) 93) u125 125)⟩,⟨Z2634,Z7119,Z2634,Z2634⟩,Z3722⟩,⟨⟨Z603,(R (R (R Z5405 u56 56) u90 90) u120 120),Z603,Z603⟩,⟨Z1818,(R Z6494 u28 28),Z1818,Z1818⟩,⟨Z2836,(R Z7297 u28 28),Z2836,Z2836⟩,Z3967⟩,⟨⟨(R u1 Z814 1),(R (R Z5714 u56 56) u120 120),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u71 Z2019 71),(R Z6796 u28 28),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u62 Z3181 62),(R Z7547 u104 104),(R u62 Z3181 62),(R u62 Z3181 62)⟩,(R (R (R Z4610 u56 56) u107 107) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R (R Z4711 u56 56) u117 117) u120 120),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z897,Z5745,Z897,Z897⟩,⟨(R u121 Z2119 121),(R Z6834 u104 104),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R (R Z3315 u120 120) u127 127),(R Z7602 u47 47),(R (R Z3315 u120 120) u127 127),(R (R Z3315 u120 120) u127 127)⟩⟩,⟨⟨Z272,(R Z5150 u84 84),Z272,Z272⟩,⟨(R u7 Z1146 7),(R (R Z5833 u109 109) u117 117),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R (R Z2480 u46 46) u64 64),Z6971,(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,⟨Z3547,(R (R Z7763 u28 28) u47 47),Z3547,Z3547⟩⟩,⟨⟨(R Z461 u12 12),(R (R (R Z5307 u56 56) u117 117) u120 120),(R Z461 u12 12),(R Z461 u12 12)⟩,⟨Z1640,Z6190,Z1640,Z1640⟩,⟨Z2664,(R Z7170 u47 47),Z2664,Z2664⟩,Z3783⟩,⟨⟨Z700,(R Z5630 u109 109),Z700,Z700⟩,⟨Z1838,(R Z6606 u98 98),Z1838,Z1838⟩,⟨(R u57 Z2945 57),Z7440,(R u57 Z2945 57),(R u57 Z2945 57)⟩,(R (R Z4244 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4934 u56 56) u120 120),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z971,(R (R Z5764 u109 109) u117 117),Z971,Z971⟩,⟨(R Z2210 u47 47),(R Z6861 u98 98),(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨Z3355,Z7636,Z3355,Z3355⟩⟩,⟨⟨(R u7 Z316 7),(R (R Z5182 u84 84) u127 127),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u57 Z1245 57),(R (R Z5859 u117 117) u127 127),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u57 Z2521 57),(R Z6997 u28 28),(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3632,(R (R Z7812 u47 47) u98 98),Z3632,Z3632⟩⟩,⟨⟨(R u91 (R u76 Z522 76) 91),(R (R Z5369 u90 90) u117 117),(R u91 (R u76 Z522 76) 91),(R u91 (R u76 Z522 76) 91)⟩,⟨(R u65 Z1704 65),Z6358,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2694,Z7241,Z2694,Z2694⟩,Z3833⟩,⟨⟨(R u71 Z745 71),(R Z5664 u109 109),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R Z1920 u117 117),(R Z6686 u104 104),(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z7473,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩,(R Z4466 u127 127)⟩⟩,⟨⟨⟨Z88,(R Z5027 u107 107),Z88,Z88⟩,⟨Z1077,(R (R (R Z5787 u56 56) u120 120) u127 127),Z1077,Z1077⟩,⟨Z2280,Z6885,Z2280,Z2280⟩,⟨Z3415,Z7701,Z3415,Z3415⟩⟩,⟨⟨(R u7 Z338 7),Z5258,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u91 (R Z1391 u89 89) 91),Z5978,(R u91 (R Z1391 u89 89) 91),(R u91 (R Z1391 u89 89) 91)⟩,⟨(R Z2607 u98 98),(R Z7058 u28 28),(R Z2607 u98 98),(R Z2607 u98 98)⟩,⟨Z3691,Z7842,Z3691,Z3691⟩⟩,⟨⟨(R u76 Z587 76),(R (R Z5388 u90 90) u107 107),(R u76 Z587 76),(R u76 Z587 76)⟩,⟨Z1782,(R Z6410 u28 28),Z1782,Z1782⟩,⟨Z2745,(R Z7271 u98 98),Z2745,Z2745⟩,Z3877⟩,⟨⟨(R u76 Z785 76),(R Z5692 u127 127),(R u76 Z785 76),(R u76 Z785 76)⟩,⟨(R Z1974 u104 104),(R Z6759 u104 104),(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R (R Z3097 u28 28) u64 64),Z7513,(R (R Z3097 u28 28) u64 64),(R (R Z3097 u28 28) u64 64)⟩,(R (R Z4544 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u76 Z185 76),(R (R Z5081 u84 84) u90 90),(R u76 Z185 76),(R u76 Z185 76)⟩,⟨Z1118,(R (R (R Z5808 u56 56) u107 107) u120 120),Z1118,Z1118⟩,⟨(R u126 Z2390 126),Z6902,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3471,(R (R (R Z7743 u28 28) u98 98) u104 104),Z3471,Z3471⟩⟩,⟨⟨(R u1 Z392 1),(R (R (R Z5282 u56 56) u107 107) u120 120),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u126 Z1541 126),Z6050,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2643,(R (R Z7129 u28 28) u98 98),Z2643,Z2643⟩,Z3735⟩,⟨⟨(R u93 Z631 93),(R Z5410 u90 90),(R u93 Z631 93),(R u93 Z631 93)⟩,⟨Z1822,(R Z6514 u104 104),Z1822,Z1822⟩,⟨Z2843,(R (R Z7359 u28 28) u47 47),Z2843,Z2843⟩,(R Z4091 u109 109)⟩,⟨⟨(R u1 Z825 1),(R (R Z5721 u107 107) u117 117),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R Z2024 u104 104),Z6804,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u126 Z3202 126),(R Z7565 u47 47),(R u126 Z3202 126),(R u126 Z3202 126)⟩,(R (R (R Z4637 u56 56) u109 109) u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z4662 u56 56) u120 120),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u65 Z849 65),(R (R (R Z5729 u56 56) u109 109) u120 120),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z2048,Z6811,Z2048,Z2048⟩,⟨(R u126 Z3207 126),Z7584,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R Z5125 u84 84),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1125,(R (R (R Z5814 u56 56) u107 107) u120 120),Z1125,Z1125⟩,⟨(R (R Z2449 u107 107) u109 109),(R Z6912 u104 104),(R (R Z2449 u107 107) u109 109),(R (R Z2449 u107 107) u109 109)⟩,⟨Z3503,(R Z7750 u28 28),Z3503,Z3503⟩⟩,⟨⟨(R u65 Z422 65),(R Z5290 u109 109),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1563,(R Z6090 u47 47),Z1563,Z1563⟩,⟨Z2648,(R (R Z7147 u98 98) u104 104),Z2648,Z2648⟩,Z3756⟩,⟨⟨Z657,(R (R (R (R Z5416 u56 56) u90 90) u120 120) u127 127),Z657,Z657⟩,⟨Z1827,(R Z6542 u28 28),Z1827,Z1827⟩,⟨(R (R (R Z2876 u87 87) u120 120) u127 127),(R Z7401 u28 28),(R (R (R Z2876 u87 87) u120 120) u127 127),(R (R (R Z2876 u87 87) u120 120) u127 127)⟩,Z4114⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R Z4724 u56 56) u120 120),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R (R Z914 u84 84) u90 90),(R (R (R Z5751 u56 56) u120 120) u127 127),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R Z2157 u46 46),(R (R Z6843 u28 28) u104 104),(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨Z3322,Z7614,Z3322,Z3322⟩⟩,⟨⟨Z292,(R (R Z5158 u84 84) u107 107),Z292,Z292⟩,⟨Z1193,(R (R Z5840 u56 56) u120 120),Z1193,Z1193⟩,⟨Z2490,Z6983,Z2490,Z2490⟩,⟨Z3568,Z7778,Z3568,Z3568⟩⟩,⟨⟨(R u76 Z477 76),(R Z5312 u127 127),(R u76 Z477 76),(R u76 Z477 76)⟩,⟨Z1656,Z6218,Z1656,Z1656⟩,⟨Z2670,(R Z7199 u47 47),Z2670,Z2670⟩,Z3795⟩,⟨⟨Z705,(R (R Z5644 u56 56) u120 120),Z705,Z705⟩,⟨(R (R Z1865 u98 98) u104 104),(R Z6626 u98 98),(R (R Z1865 u98 98) u104 104),(R (R Z1865 u98 98) u104 104)⟩,⟨(R u121 Z2951 121),(R (R Z7450 u28 28) u47 47),(R u121 Z2951 121),(R u121 Z2951 121)⟩,(R (R Z4283 u90 90) u109 109)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4993 u107 107),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z980,Z5772,Z980,Z980⟩,⟨Z2245,(R Z6871 u47 47),Z2245,Z2245⟩,⟨Z3375,Z7684,Z3375,Z3375⟩⟩,⟨⟨(R u71 Z322 71),(R (R (R Z5189 u84 84) u117 117) u127 127),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u91 Z1372 91),(R (R (R Z5867 u56 56) u120 120) u127 127),(R u91 Z1372 91),(R u91 Z1372 91)⟩,⟨(R u121 Z2548 121),(R Z7015 u98 98),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3642,(R (R Z7824 u47 47) u104 104),Z3642,Z3642⟩⟩,⟨⟨(R u76 Z576 76),(R Z5375 u90 90),(R u76 Z576 76),(R u76 Z576 76)⟩,⟨Z1724,Z6374,Z1724,Z1724⟩,⟨(R (R Z2714 u84 84) u120 120),(R (R Z7252 u28 28) u104 104),(R (R Z2714 u84 84) u120 120),(R (R Z2714 u84 84) u120 120)⟩,Z3860⟩,⟨⟨Z758,(R (R Z5672 u107 107) u109 109),Z758,Z758⟩,⟨Z1925,(R Z6705 u47 47),Z1925,Z1925⟩,⟨(R u57 Z3021 57),Z7485,(R u57 Z3021 57),(R u57 Z3021 57)⟩,(R (R Z4503 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z5044 u56 56) u120 120),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1092,(R (R Z5794 u107 107) u109 109),Z1092,Z1092⟩,⟨(R u76 Z2286 76),Z6890,(R u76 Z2286 76),(R u76 Z2286 76)⟩,⟨Z3427,(R Z7713 u104 104),Z3427,Z3427⟩⟩,⟨⟨(R u7 Z343 7),(R (R Z5265 u56 56) u120 120),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u76 Z1439 76),(R Z5998 u98 98),(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨Z2613,Z7093,Z2613,Z2613⟩,⟨Z3710,(R Z7849 u47 47),Z3710,Z3710⟩⟩,⟨⟨(R u76 Z592 76),(R (R (R Z5396 u90 90) u109 109) u127 127),(R u76 Z592 76),(R u76 Z592 76)⟩,⟨Z1794,Z6434,Z1794,Z1794⟩,⟨(R u62 Z2789 62),Z7277,(R u62 Z2789 62),(R u62 Z2789 62)⟩,Z3882⟩,⟨⟨Z799,(R (R (R Z5702 u56 56) u117 117) u120 120),Z799,Z799⟩,⟨(R u7 Z1984 7),(R Z6785 u98 98),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z3119,Z7521,Z3119,Z3119⟩,(R (R Z4580 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R (R Z4683 u56 56) u120 120),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z864,Z5736,Z864,Z864⟩,⟨(R Z2055 u56 56),Z6817,(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨(R (R Z3232 u47 47) u64 64),(R Z7590 u28 28),(R (R Z3232 u47 47) u64 64),(R (R Z3232 u47 47) u64 64)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z5132 u84 84),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u7 Z1132 7),(R (R (R Z5820 u56 56) u109 109) u120 120),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R (R (R Z2453 u107 107) u109 109) u127 127),(R Z6936 u28 28),(R (R (R Z2453 u107 107) u109 109) u127 127),(R (R (R Z2453 u107 107) u109 109) u127 127)⟩,⟨Z3519,(R (R Z7754 u28 28) u104 104),Z3519,Z3519⟩⟩,⟨⟨(R Z436 u89 89),(R (R Z5295 u56 56) u120 120),(R Z436 u89 89),(R Z436 u89 89)⟩,⟨(R u93 (R u91 Z1591 91) 93),Z6126,(R u93 (R u91 Z1591 91) 93),(R u93 (R u91 Z1591 91) 93)⟩,⟨Z2656,Z7154,Z2656,Z2656⟩,Z3762⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R Z5607 u127 127),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨Z1831,(R Z6562 u28 28),Z1831,Z1831⟩,⟨(R u57 Z2938 57),(R Z7420 u47 47),(R u57 Z2938 57),(R u57 Z2938 57)⟩,(R (R (R Z4178 u56 56) u84 84) u120 120)⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4904 u84 84),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z938 u27 27),(R Z5755 u107 107),(R Z938 u27 27),(R Z938 u27 27)⟩,⟨(R Z2183 u98 98),(R Z6848 u98 98),(R Z2183 u98 98),(R Z2183 u98 98)⟩,⟨Z3328,(R Z7626 u104 104),Z3328,Z3328⟩⟩,⟨⟨Z296,(R (R (R (R Z5169 u56 56) u84 84) u109 109) u120 120),Z296,Z296⟩,⟨Z1222,(R Z5848 u117 117),Z1222,Z1222⟩,⟨(R Z2504 u104 104),(R Z6987 u104 104),(R Z2504 u104 104),(R Z2504 u104 104)⟩,⟨Z3613,(R Z7799 u98 98),Z3613,Z3613⟩⟩,⟨⟨(R Z491 u90 90),(R (R Z5359 u90 90) u117 117),(R Z491 u90 90),(R Z491 u90 90)⟩,⟨(R u1 Z1663 1),(R Z6310 u28 28),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2680,(R Z7217 u28 28),Z2680,Z2680⟩,Z3805⟩,⟨⟨(R u7 Z716 7),(R (R (R Z5651 u56 56) u120 120) u127 127),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R (R Z1870 u98 98) u104 104),Z6646,(R (R Z1870 u98 98) u104 104),(R (R Z1870 u98 98) u104 104)⟩,⟨(R (R u121 (R Z2964 u89 89) 121) u125 125),(R Z7464 u98 98),(R (R u121 (R Z2964 u89 89) 121) u125 125),(R (R u121 (R Z2964 u89 89) 121) u125 125)⟩,(R (R (R Z4304 u56 56) u90 90) u120 120)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z5009 u56 56) u120 120),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z989,Z5777,Z989,Z989⟩,⟨Z2253,(R Z6877 u104 104),Z2253,Z2253⟩,⟨Z3384,(R (R Z7692 u28 28) u104 104),Z3384,Z3384⟩⟩,⟨⟨(R u71 Z329 71),(R Z5201 u90 90),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u91 Z1376 91),(R (R Z5871 u117 117) u127 127),(R u91 Z1376 91),(R u91 Z1376 91)⟩,⟨Z2579,(R Z7027 u104 104),Z2579,Z2579⟩,⟨Z3649,Z7828,Z3649,Z3649⟩⟩,⟨⟨(R u76 Z580 76),(R (R Z5381 u90 90) u127 127),(R u76 Z580 76),(R u76 Z580 76)⟩,⟨Z1734,(R Z6390 u47 47),Z1734,Z1734⟩,⟨(R (R Z2718 u84 84) u120 120),(R Z7256 u28 28),(R (R Z2718 u84 84) u120 120),(R (R Z2718 u84 84) u120 120)⟩,Z3864⟩,⟨⟨Z774,(R (R Z5676 u107 107) u117 117),Z774,Z774⟩,⟨Z1937,Z6724,Z1937,Z1937⟩,⟨(R u121 Z3046 121),Z7494,(R u121 Z3046 121),(R u121 Z3046 121)⟩,(R Z4511 u127 127)⟩⟩,⟨⟨⟨Z141,(R (R Z5054 u56 56) u120 120),Z141,Z141⟩,⟨(R Z1101 u30 30),(R (R (R Z5799 u56 56) u107 107) u120 120),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨Z2313,Z6894,Z2313,Z2313⟩,⟨Z3443,Z7729,Z3443,Z3443⟩⟩,⟨⟨(R u71 Z363 71),Z5272,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R (R u93 (R Z1496 u89 89) 93) u125 125),(R Z6018 u47 47),(R (R u93 (R Z1496 u89 89) 93) u125 125),(R (R u93 (R Z1496 u89 89) 93) u125 125)⟩,⟨Z2629,(R Z7115 u47 47),Z2629,Z2629⟩,Z3716⟩,⟨⟨(R u76 Z597 76),(R Z5401 u90 90),(R u76 Z597 76),(R u76 Z597 76)⟩,⟨(R Z1815 u107 107),Z6450,(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨(R u126 Z2816 126),(R Z7286 u104 104),(R u126 Z2816 126),(R u126 Z2816 126)⟩,(R Z3903 u84 84)⟩,⟨⟨Z804,(R Z5707 u127 127),Z804,Z804⟩,⟨(R u7 Z1996 7),(R Z6790 u47 47),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u62 (R u57 Z3125 57) 62),(R Z7530 u28 28),(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩,(R Z4587 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z4700 u56 56) u120 120),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z879,Z5741,Z879,Z879⟩,⟨(R u57 Z2089 57),(R Z6829 u28 28),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u126 Z3302 126),(R (R Z7594 u28 28) u47 47),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨Z268,(R Z5142 u84 84),Z268,Z268⟩,⟨(R u7 Z1141 7),(R (R (R Z5829 u56 56) u109 109) u120 120),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R (R (R Z2477 u46 46) u47 47) u64 64),Z6957,(R (R (R Z2477 u46 46) u47 47) u64 64),(R (R (R Z2477 u46 46) u47 47) u64 64)⟩,⟨Z3531,(R (R Z7759 u28 28) u104 104),Z3531,Z3531⟩⟩,⟨⟨Z457,Z5301,Z457,Z457⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z6154,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2661,(R Z7163 u104 104),Z2661,Z2661⟩,Z3778⟩,⟨⟨Z683,(R (R Z5621 u107 107) u117 117),Z683,Z683⟩,⟨Z1835,Z6586,Z1835,Z1835⟩,⟨(R u57 Z2942 57),Z7435,(R u57 Z2942 57),(R u57 Z2942 57)⟩,(R (R Z4186 u84 84) u127 127)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4921 u90 90),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z943 u27 27),(R Z5759 u107 107),(R Z943 u27 27),(R Z943 u27 27)⟩,⟨(R Z2188 u98 98),(R (R Z6858 u98 98) u104 104),(R Z2188 u98 98),(R Z2188 u98 98)⟩,⟨Z3351,Z7632,Z3351,Z3351⟩⟩,⟨⟨(R u7 Z308 7),(R Z5176 u84 84),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R (R Z1232 u87 87) u120 120),(R (R Z5854 u56 56) u120 120),(R (R Z1232 u87 87) u120 120),(R (R Z1232 u87 87) u120 120)⟩,⟨(R u57 Z2512 57),(R Z6994 u28 28),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3618,(R (R Z7808 u98 98) u104 104),Z3618,Z3618⟩⟩,⟨⟨(R (R Z517 u12 12) u27 27),(R (R Z5365 u90 90) u109 109),(R (R Z517 u12 12) u27 27),(R (R Z517 u12 12) u27 27)⟩,⟨(R u65 Z1700 65),(R Z6338 u47 47),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R Z2687 u56 56),(R Z7238 u28 28),(R Z2687 u56 56),(R Z2687 u56 56)⟩,Z3824⟩,⟨⟨(R u71 Z739 71),(R (R Z5660 u56 56) u120 120),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1894,(R Z6674 u104 104),Z1894,Z1894⟩,⟨(R u62 (R u57 Z2971 57) 62),(R Z7469 u104 104),(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩,(R (R Z4459 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z5021 u107 107) u109 109),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u93 Z1054 93),(R Z5784 u117 117),(R u93 Z1054 93),(R u93 Z1054 93)⟩,⟨(R Z2264 u12 12),(R Z6882 u47 47),(R Z2264 u12 12),(R Z2264 u12 12)⟩,⟨Z3390,(R Z7696 u28 28),Z3390,Z3390⟩⟩,⟨⟨(R u7 Z335 7),(R Z5243 u117 117),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u91 (R Z1388 u89 89) 91),Z5962,(R u91 (R Z1388 u89 89) 91),(R u91 (R Z1388 u89 89) 91)⟩,⟨Z2585,(R Z7035 u47 47),Z2585,Z2585⟩,⟨Z3675,Z7832,Z3675,Z3675⟩⟩,⟨⟨(R u76 Z584 76),(R (R Z5385 u90 90) u107 107),(R u76 Z584 76),(R u76 Z584 76)⟩,⟨Z1770,Z6402,Z1770,Z1770⟩,⟨Z2741,(R Z7266 u98 98),Z2741,Z2741⟩,Z3874⟩,⟨⟨(R Z781 u12 12),Z5688,(R Z781 u12 12),(R Z781 u12 12)⟩,⟨(R (R Z1971 u98 98) u104 104),(R Z6743 u104 104),(R (R Z1971 u98 98) u104 104),(R (R Z1971 u98 98) u104 104)⟩,⟨(R Z3092 u64 64),Z7501,(R Z3092 u64 64),(R Z3092 u64 64)⟩,(R Z4540 u117 117)⟩⟩,⟨⟨⟨(R Z166 u12 12),(R Z5067 u84 84),(R Z166 u12 12),(R Z166 u12 12)⟩,⟨Z1108,(R (R (R Z5804 u56 56) u107 107) u120 120),Z1108,Z1108⟩,⟨(R Z2320 u46 46),(R Z6898 u47 47),(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨Z3458,(R Z7740 u28 28),Z3458,Z3458⟩⟩,⟨⟨(R Z386 u104 104),(R Z5276 u127 127),(R Z386 u104 104),(R Z386 u104 104)⟩,⟨(R u126 (R u93 Z1530 93) 126),Z6030,(R u126 (R u93 Z1530 93) 126),(R u126 (R u93 Z1530 93) 126)⟩,⟨Z2635,(R Z7120 u98 98),Z2635,Z2635⟩,Z3725⟩,⟨⟨(R Z620 u29 29),(R Z5406 u90 90),(R Z620 u29 29),(R Z620 u29 29)⟩,⟨Z1819,Z6498,Z1819,Z1819⟩,⟨Z2838,Z7309,Z2838,Z2838⟩,(R Z4058 u90 90)⟩,⟨⟨(R u1 Z817 1),Z5715,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u71 Z2021 71),(R Z6798 u98 98),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64),Z7555,(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64),(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64)⟩,(R Z4614 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R (R Z4712 u56 56) u117 117) u120 120),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z909,(R (R (R Z5747 u56 56) u117 117) u120 120),Z909,Z909⟩,⟨(R (R Z2131 u107 107) u109 109),Z6835,(R (R Z2131 u107 107) u109 109),(R (R Z2131 u107 107) u109 109)⟩,⟨Z3317,(R Z7605 u98 98),Z3317,Z3317⟩⟩,⟨⟨Z288,(R Z5151 u84 84),Z288,Z288⟩,⟨(R u7 Z1148 7),(R (R (R Z5834 u109 109) u117 117) u127 127),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2481,(R Z6972 u28 28),Z2481,Z2481⟩,⟨Z3550,(R Z7764 u28 28),Z3550,Z3550⟩⟩,⟨⟨(R Z462 u12 12),(R Z5308 u117 117),(R Z462 u12 12),(R Z462 u12 12)⟩,⟨Z1649,(R Z6194 u28 28),Z1649,Z1649⟩,⟨Z2665,Z7172,Z2665,Z2665⟩,Z3786⟩,⟨⟨Z701,(R (R Z5631 u109 109) u127 127),Z701,Z701⟩,⟨Z1852,(R (R Z6610 u98 98) u104 104),Z1852,Z1852⟩,⟨(R u57 Z2946 57),Z7443,(R u57 Z2946 57),(R u57 Z2946 57)⟩,(R Z4262 u90 90)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4935,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z973,(R (R (R Z5765 u56 56) u109 109) u120 120),Z973,Z973⟩,⟨(R Z2212 u47 47),(R Z6864 u104 104),(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨Z3357,Z7639,Z3357,Z3357⟩⟩,⟨⟨(R u7 Z317 7),(R (R (R Z5184 u56 56) u84 84) u120 120),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R (R Z1310 u28 28) u30 30),(R (R Z5860 u56 56) u120 120),(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨(R u121 Z2535 121),(R (R Z6998 u28 28) u47 47),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3633,(R Z7813 u98 98),Z3633,Z3633⟩⟩,⟨⟨(R u91 (R u76 Z525 76) 91),(R (R (R Z5370 u56 56) u90 90) u120 120),(R u91 (R u76 Z525 76) 91),(R u91 (R u76 Z525 76) 91)⟩,⟨(R Z1706 u98 98),Z6359,(R Z1706 u98 98),(R Z1706 u98 98)⟩,⟨Z2695,(R Z7243 u104 104),Z2695,Z2695⟩,Z3835⟩,⟨⟨(R u71 Z746 71),Z5665,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R (R Z1921 u109 109) u117 117),(R Z6690 u47 47),(R (R Z1921 u109 109) u117 117),(R (R Z1921 u109 109) u117 117)⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z7479 u104 104),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩,(R Z4478 u107 107)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z5028 u107 107) u127 127),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1079,(R (R Z5789 u107 107) u109 109),Z1079,Z1079⟩,⟨(R u76 Z2281 76),Z6886,(R u76 Z2281 76),(R u76 Z2281 76)⟩,⟨Z3417,(R Z7705 u98 98),Z3417,Z3417⟩⟩,⟨⟨(R u7 Z339 7),(R Z5259 u107 107),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u91 (R Z1393 u89 89) 91),Z5982,(R u91 (R Z1393 u89 89) 91),(R u91 (R Z1393 u89 89) 91)⟩,⟨Z2608,(R Z7072 u28 28),Z2608,Z2608⟩,⟨Z3692,(R Z7844 u104 104),Z3692,Z3692⟩⟩,⟨⟨(R u76 Z588 76),(R (R (R Z5389 u90 90) u107 107) u127 127),(R u76 Z588 76),(R u76 Z588 76)⟩,⟨Z1787,(R Z6411 u28 28),Z1787,Z1787⟩,⟨Z2772,Z7272,Z2772,Z2772⟩,Z3878⟩,⟨⟨(R u76 Z790 76),Z5693,(R u76 Z790 76),(R u76 Z790 76)⟩,⟨(R Z1975 u98 98),Z6760,(R Z1975 u98 98),(R Z1975 u98 98)⟩,⟨Z3114,Z7515,Z3114,Z3114⟩,(R Z4554 u107 107)⟩⟩,⟨⟨⟨(R Z190 u84 84),(R (R (R (R Z5085 u56 56) u84 84) u90 90) u120 120),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z1119,(R (R Z5810 u107 107) u127 127),Z1119,Z1119⟩,⟨(R u126 Z2391 126),Z6906,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3472,(R (R Z7744 u28 28) u98 98),Z3472,Z3472⟩⟩,⟨⟨(R u1 Z398 1),(R Z5283 u107 107),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u126 Z1542 126),Z6058,(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨Z2644,(R (R Z7132 u28 28) u104 104),Z2644,Z2644⟩,Z3737⟩,⟨⟨(R Z647 u109 109),(R (R (R (R Z5412 u56 56) u90 90) u117 117) u120 120),(R Z647 u109 109),(R Z647 u109 109)⟩,⟨Z1823,Z6518,Z1823,Z1823⟩,⟨(R Z2848 u56 56),(R Z7360 u28 28),(R Z2848 u56 56),(R Z2848 u56 56)⟩,Z4099⟩,⟨⟨(R u1 Z827 1),(R (R (R Z5722 u56 56) u107 107) u120 120),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z2032,Z6805,Z2032,Z2032⟩,⟨(R u126 Z3203 126),Z7566,(R u126 Z3203 126),(R u126 Z3203 126)⟩,(R (R (R Z4639 u56 56) u109 109) u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z4663 u56 56) u120 120),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u65 Z853 65),(R Z5730 u109 109),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z2052,(R Z6813 u104 104),Z2052,Z2052⟩,⟨(R u126 Z3208 126),Z7586,(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z5127 u84 84),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1126,(R (R (R (R Z5815 u56 56) u107 107) u120 120) u127 127),Z1126,Z1126⟩,⟨(R (R (R Z2450 u107 107) u109 109) u127 127),Z6916,(R (R (R Z2450 u107 107) u109 109) u127 127),(R (R (R Z2450 u107 107) u109 109) u127 127)⟩,⟨Z3505,(R (R Z7751 u28 28) u47 47),Z3505,Z3505⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z5291 u109 109) u127 127),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R Z1577 u29 29),Z6094,(R Z1577 u29 29),(R Z1577 u29 29)⟩,⟨Z2649,(R Z7148 u98 98),Z2649,Z2649⟩,Z3758⟩,⟨⟨Z663,(R (R Z5417 u90 90) u127 127),Z663,Z663⟩,⟨Z1828,(R (R Z6550 u28 28) u104 104),Z1828,Z1828⟩,⟨(R (R (R Z2877 u87 87) u117 117) u127 127),Z7409,(R (R (R Z2877 u87 87) u117 117) u127 127),(R (R (R Z2877 u87 87) u117 117) u127 127)⟩,Z4116⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R (R Z4726 u56 56) u120 120) u127 127),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R (R Z916 u84 84) u90 90),(R Z5752 u127 127),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R Z2159 u46 46),(R Z6844 u28 28),(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨Z3323,(R Z7615 u47 47),Z3323,Z3323⟩⟩,⟨⟨Z293,(R (R (R Z5161 u84 84) u107 107) u117 117),Z293,Z293⟩,⟨(R Z1205 u56 56),Z5841,(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨(R Z2501 u104 104),(R Z6984 u98 98),(R Z2501 u104 104),(R Z2501 u104 104)⟩,⟨Z3569,Z7793,Z3569,Z3569⟩⟩,⟨⟨(R u76 Z479 76),(R (R (R Z5349 u56 56) u90 90) u120 120),(R u76 Z479 76),(R u76 Z479 76)⟩,⟨Z1657,(R Z6222 u47 47),Z1657,Z1657⟩,⟨Z2674,Z7204,Z2674,Z2674⟩,Z3799⟩,⟨⟨(R u7 Z707 7),(R (R (R Z5647 u56 56) u117 117) u120 120),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R (R Z1866 u98 98) u104 104),(R Z6634 u104 104),(R (R Z1866 u98 98) u104 104),(R (R Z1866 u98 98) u104 104)⟩,⟨(R u121 Z2955 121),(R Z7451 u28 28),(R u121 Z2955 121),(R u121 Z2955 121)⟩,(R Z4291 u90 90)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4994 u109 109),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z982,(R Z5773 u127 127),Z982,Z982⟩,⟨Z2247,(R Z6874 u104 104),Z2247,Z2247⟩,⟨Z3376,(R Z7688 u28 28),Z3376,Z3376⟩⟩,⟨⟨(R u71 Z324 71),(R (R (R Z5190 u56 56) u84 84) u120 120),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u91 Z1373 91),(R Z5868 u127 127),(R u91 Z1373 91),(R u91 Z1373 91)⟩,⟨Z2560,(R Z7017 u104 104),Z2560,Z2560⟩,⟨Z3644,(R Z7825 u104 104),Z3644,Z3644⟩⟩,⟨⟨(R u76 Z577 76),(R Z5376 u90 90),(R u76 Z577 76),(R u76 Z577 76)⟩,⟨Z1726,Z6378,Z1726,Z1726⟩,⟨(R (R Z2715 u84 84) u120 120),(R Z7253 u28 28),(R (R Z2715 u84 84) u120 120),(R (R Z2715 u84 84) u120 120)⟩,Z3861⟩,⟨⟨Z762,(R Z5673 u107 107),Z762,Z762⟩,⟨Z1928,Z6710,Z1928,Z1928⟩,⟨(R u57 Z3029 57),(R Z7486 u47 47),(R u57 Z3029 57),(R u57 Z3029 57)⟩,(R (R Z4504 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z5048 u56 56) u120 120),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1095,(R Z5796 u107 107),Z1095,Z1095⟩,⟨(R u76 Z2287 76),(R Z6891 u28 28),(R u76 Z2287 76),(R u76 Z2287 76)⟩,⟨Z3428,Z7714,Z3428,Z3428⟩⟩,⟨⟨(R u7 Z344 7),Z5266,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u93 Z1475 93),Z6002,(R u93 Z1475 93),(R u93 Z1475 93)⟩,⟨Z2619,(R Z7097 u28 28),Z2619,Z2619⟩,⟨Z3712,(R Z7852 u47 47),Z3712,Z3712⟩⟩,⟨⟨(R u76 Z593 76),(R Z5397 u90 90),(R u76 Z593 76),(R u76 Z593 76)⟩,⟨Z1797,(R Z6438 u47 47),Z1797,Z1797⟩,⟨(R u62 Z2790 62),(R Z7278 u104 104),(R u62 Z2790 62),(R u62 Z2790 62)⟩,Z3883⟩,⟨⟨Z800,(R (R Z5704 u117 117) u127 127),Z800,Z800⟩,⟨(R u7 Z1987 7),Z6786,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z3120,(R Z7525 u28 28),Z3120,Z3120⟩,Z4582⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R Z4684 u56 56) u120 120),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z869,(R Z5737 u127 127),Z869,Z869⟩,⟨(R Z2056 u56 56),(R Z6821 u98 98),(R Z2056 u56 56),(R Z2056 u56 56)⟩,⟨(R Z3233 u64 64),(R Z7591 u28 28),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R (R (R Z5135 u56 56) u84 84) u120 120),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u7 Z1135 7),(R (R Z5824 u109 109) u117 117),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2454,Z6945,Z2454,Z2454⟩,⟨Z3521,(R (R Z7756 u28 28) u47 47),Z3521,Z3521⟩⟩,⟨⟨Z440,(R Z5297 u127 127),Z440,Z440⟩,⟨Z1606,(R Z6130 u28 28),Z1606,Z1606⟩,⟨Z2658,(R Z7155 u47 47),Z2658,Z2658⟩,Z3763⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R (R Z5614 u56 56) u120 120),(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨Z1832,(R Z6566 u28 28),Z1832,Z1832⟩,⟨(R u57 Z2939 57),Z7423,(R u57 Z2939 57),(R u57 Z2939 57)⟩,(R (R (R Z4179 u56 56) u84 84) u120 120)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4905 u84 84) u90 90),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z940,(R Z5756 u107 107),Z940,Z940⟩,⟨Z2185,(R Z6851 u104 104),Z2185,Z2185⟩,⟨Z3331,(R Z7627 u47 47),Z3331,Z3331⟩⟩,⟨⟨Z298,(R Z5172 u84 84),Z298,Z298⟩,⟨(R (R Z1229 u84 84) u87 87),(R (R Z5849 u117 117) u127 127),(R (R Z1229 u84 84) u87 87),(R (R Z1229 u84 84) u87 87)⟩,⟨(R Z2505 u104 104),Z6988,(R Z2505 u104 104),(R Z2505 u104 104)⟩,⟨Z3614,(R (R Z7800 u47 47) u98 98),Z3614,Z3614⟩⟩,⟨⟨Z493,(R (R (R Z5360 u56 56) u90 90) u120 120),Z493,Z493⟩,⟨(R u1 Z1666 1),Z6314,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2681,(R Z7224 u47 47),Z2681,Z2681⟩,Z3806⟩,⟨⟨(R u7 Z719 7),Z5653,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1871,Z6650,Z1871,Z1871⟩,⟨Z2965,(R (R Z7465 u47 47) u98 98),Z2965,Z2965⟩,(R Z4306 u90 90)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z5012 u107 107),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1023,(R Z5778 u127 127),Z1023,Z1023⟩,⟨Z2254,(R Z6878 u47 47),Z2254,Z2254⟩,⟨Z3385,(R Z7693 u28 28),Z3385,Z3385⟩⟩,⟨⟨(R u71 Z331 71),(R (R Z5204 u90 90) u117 117),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u91 Z1377 91),(R (R (R Z5872 u56 56) u120 120) u127 127),(R u91 Z1377 91),(R u91 Z1377 91)⟩,⟨Z2581,(R Z7030 u104 104),Z2581,Z2581⟩,⟨Z3651,Z7829,Z3651,Z3651⟩⟩,⟨⟨(R u76 Z581 76),(R (R (R Z5382 u90 90) u107 107) u109 109),(R u76 Z581 76),(R u76 Z581 76)⟩,⟨Z1735,Z6394,Z1735,Z1735⟩,⟨Z2722,Z7261,Z2722,Z2722⟩,Z3866⟩,⟨⟨Z778,(R (R (R Z5677 u56 56) u107 107) u120 120),Z778,Z778⟩,⟨Z1940,(R Z6726 u104 104),Z1940,Z1940⟩,⟨(R u121 (R u91 Z3048 91) 121),Z7497,(R u121 (R u91 Z3048 91) 121),(R u121 (R u91 Z3048 91) 121)⟩,(R Z4519 u107 107)⟩⟩,⟨⟨⟨(R Z162 u12 12),(R (R (R Z5055 u56 56) u120 120) u127 127),(R Z162 u12 12),(R Z162 u12 12)⟩,⟨(R Z1102 u30 30),(R Z5800 u107 107),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨(R (R Z2316 u46 46) u47 47),Z6895,(R (R Z2316 u46 46) u47 47),(R (R Z2316 u46 46) u47 47)⟩,⟨Z3451,(R Z7730 u47 47),Z3451,Z3451⟩⟩,⟨⟨(R u71 Z365 71),(R Z5273 u117 117),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R (R u93 Z1497 93) u125 125),Z6022,(R (R u93 Z1497 93) u125 125),(R (R u93 Z1497 93) u125 125)⟩,⟨Z2630,Z7117,Z2630,Z2630⟩,Z3718⟩,⟨⟨(R u76 Z598 76),(R (R Z5402 u90 90) u127 127),(R u76 Z598 76),(R u76 Z598 76)⟩,⟨(R Z1816 u107 107),(R Z6482 u47 47),(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨(R u126 Z2818 126),(R Z7287 u47 47),(R u126 Z2818 126),(R u126 Z2818 126)⟩,Z3923⟩,⟨⟨Z808,Z5712,Z808,Z808⟩,⟨(R u71 Z2016 71),Z6793,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u62 (R u57 Z3129 57) 62),(R Z7539 u98 98),(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩,(R (R Z4591 u107 107) u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4702,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z882,(R Z5742 u127 127),Z882,Z882⟩,⟨(R u57 Z2095 57),(R Z6831 u98 98),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u126 Z3303 126),(R Z7595 u28 28),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨Z269,(R (R (R Z5145 u56 56) u84 84) u120 120),Z269,Z269⟩,⟨(R u7 Z1143 7),(R (R Z5831 u109 109) u127 127),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R (R (R Z2478 u46 46) u47 47) u64 64),Z6958,(R (R (R Z2478 u46 46) u47 47) u64 64),(R (R (R Z2478 u46 46) u47 47) u64 64)⟩,⟨Z3534,(R (R (R Z7760 u28 28) u47 47) u104 104),Z3534,Z3534⟩⟩,⟨⟨Z459,(R Z5302 u127 127),Z459,Z459⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z6162,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2662,(R Z7166 u104 104),Z2662,Z2662⟩,Z3780⟩,⟨⟨Z689,(R (R Z5624 u107 107) u127 127),Z689,Z689⟩,⟨Z1836,Z6594,Z1836,Z1836⟩,⟨(R u57 Z2943 57),(R Z7436 u98 98),(R u57 Z2943 57),(R u57 Z2943 57)⟩,(R Z4240 u117 117)⟩⟩,⟨⟨⟨Z35,Z4931,Z35,Z35⟩,⟨(R u91 Z958 91),(R (R Z5760 u107 107) u127 127),(R u91 Z958 91),(R u91 Z958 91)⟩,⟨Z2198,(R Z6859 u98 98),Z2198,Z2198⟩,⟨Z3352,(R Z7633 u28 28),Z3352,Z3352⟩⟩,⟨⟨(R u7 Z314 7),(R (R (R Z5180 u56 56) u84 84) u120 120),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R (R (R Z1233 u84 84) u87 87) u120 120),(R (R (R Z5857 u56 56) u117 117) u120 120),(R (R (R Z1233 u84 84) u87 87) u120 120),(R (R (R Z1233 u84 84) u87 87) u120 120)⟩,⟨(R u57 Z2516 57),(R Z6995 u28 28),(R u57 Z2516 57),(R u57 Z2516 57)⟩,⟨Z3619,(R (R Z7810 u98 98) u104 104),Z3619,Z3619⟩⟩,⟨⟨(R (R Z518 u12 12) u27 27),(R Z5366 u90 90),(R (R Z518 u12 12) u27 27),(R (R Z518 u12 12) u27 27)⟩,⟨(R u65 Z1701 65),Z6342,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R Z2689 u56 56),Z7239,(R Z2689 u56 56),(R Z2689 u56 56)⟩,Z3825⟩,⟨⟨(R u71 Z740 71),Z5661,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1898,(R (R Z6678 u47 47) u104 104),Z1898,Z1898⟩,⟨(R u62 (R u57 Z2972 57) 62),Z7470,(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩,(R (R Z4460 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z5022 u107 107),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R (R Z1072 u87 87) u117 117),(R (R Z5785 u117 117) u127 127),(R (R Z1072 u87 87) u117 117),(R (R Z1072 u87 87) u117 117)⟩,⟨(R Z2268 u12 12),Z6883,(R Z2268 u12 12),(R Z2268 u12 12)⟩,⟨Z3412,Z7698,Z3412,Z3412⟩⟩,⟨⟨(R u7 Z336 7),(R Z5249 u107 107),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u91 (R Z1389 u89 89) 91),Z5970,(R u91 (R Z1389 u89 89) 91),(R u91 (R Z1389 u89 89) 91)⟩,⟨Z2590,Z7042,Z2590,Z2590⟩,⟨Z3689,Z7838,Z3689,Z3689⟩⟩,⟨⟨(R u76 Z585 76),(R (R (R Z5386 u90 90) u107 107) u117 117),(R u76 Z585 76),(R u76 Z585 76)⟩,⟨Z1773,Z6406,Z1773,Z1773⟩,⟨Z2743,(R (R Z7267 u98 98) u104 104),Z2743,Z2743⟩,Z3875⟩,⟨⟨(R Z783 u12 12),(R (R Z5690 u56 56) u120 120),(R Z783 u12 12),(R Z783 u12 12)⟩,⟨(R (R Z1972 u98 98) u104 104),(R Z6756 u98 98),(R (R Z1972 u98 98) u104 104),(R (R Z1972 u98 98) u104 104)⟩,⟨(R (R Z3093 u28 28) u64 64),(R Z7502 u28 28),(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩,(R (R Z4541 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u76 Z178 76),(R (R (R Z5070 u56 56) u84 84) u120 120),(R u76 Z178 76),(R u76 Z178 76)⟩,⟨Z1114,(R Z5805 u107 107),Z1114,Z1114⟩,⟨(R u126 Z2386 126),Z6899,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3469,(R (R Z7741 u28 28) u98 98),Z3469,Z3469⟩⟩,⟨⟨Z387,(R Z5278 u107 107),Z387,Z387⟩,⟨(R u126 (R u93 Z1535 93) 126),Z6031,(R u126 (R u93 Z1535 93) 126),(R u126 (R u93 Z1535 93) 126)⟩,⟨Z2640,Z7121,Z2640,Z2640⟩,Z3729⟩,⟨⟨Z621,(R (R Z5407 u90 90) u127 127),Z621,Z621⟩,⟨Z1820,(R Z6502 u98 98),Z1820,Z1820⟩,⟨Z2839,(R Z7322 u28 28),Z2839,Z2839⟩,Z4075⟩,⟨⟨(R u1 Z819 1),(R Z5718 u107 107),(R u1 Z819 1),(R u1 Z819 1)⟩,⟨(R u71 Z2022 71),Z6799,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u126 Z3200 126),(R Z7559 u104 104),(R u126 Z3200 126),(R u126 Z3200 126)⟩,(R Z4630 u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4721 u56 56) u120 120),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R (R Z911 u84 84) u90 90),(R Z5748 u117 117),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z2136,Z6837,Z2136,Z2136⟩,⟨Z3318,(R (R Z7607 u98 98) u104 104),Z3318,Z3318⟩⟩,⟨⟨Z289,(R (R (R Z5154 u56 56) u84 84) u120 120),Z289,Z289⟩,⟨(R u7 Z1149 7),(R (R (R Z5835 u56 56) u109 109) u120 120),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2484,Z6976,Z2484,Z2484⟩,⟨Z3551,(R Z7765 u28 28),Z3551,Z3551⟩⟩,⟨⟨(R u76 Z467 76),(R (R Z5309 u117 117) u127 127),(R u76 Z467 76),(R u76 Z467 76)⟩,⟨Z1653,Z6198,Z1653,Z1653⟩,⟨Z2666,Z7191,Z2666,Z2666⟩,Z3787⟩,⟨⟨Z702,(R (R Z5635 u56 56) u120 120),Z702,Z702⟩,⟨Z1853,(R Z6614 u98 98),Z1853,Z1853⟩,⟨(R u57 Z2947 57),(R (R Z7445 u28 28) u98 98),(R u57 Z2947 57),(R u57 Z2947 57)⟩,(R Z4267 u90 90)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4946 u90 90),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z974,Z5768,Z974,Z974⟩,⟨Z2242,Z6865,Z2242,Z2242⟩,⟨Z3359,(R (R Z7649 u28 28) u47 47),Z3359,Z3359⟩⟩,⟨⟨(R u71 Z318 71),(R (R Z5186 u84 84) u127 127),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R (R Z1311 u28 28) u30 30),(R (R (R Z5861 u56 56) u120 120) u127 127),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨(R u121 Z2541 121),(R Z6999 u28 28),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3635,(R (R Z7815 u47 47) u98 98),Z3635,Z3635⟩⟩,⟨⟨(R u76 Z573 76),(R Z5371 u90 90),(R u76 Z573 76),(R u76 Z573 76)⟩,⟨Z1718,(R Z6362 u28 28),Z1718,Z1718⟩,⟨Z2700,Z7244,Z2700,Z2700⟩,Z3854⟩,⟨⟨(R u71 Z748 71),(R (R Z5669 u56 56) u120 120),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R (R Z1922 u109 109) u117 117),Z6694,(R (R Z1922 u109 109) u117 117),(R (R Z1922 u109 109) u117 117)⟩,⟨Z3018,(R (R Z7480 u47 47) u104 104),Z3018,Z3018⟩,(R Z4483 u109 109)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R (R Z5033 u56 56) u109 109) u120 120),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1082,(R (R Z5790 u107 107) u109 109),Z1082,Z1082⟩,⟨Z2282,Z6887,Z2282,Z2282⟩,⟨Z3422,(R (R Z7707 u98 98) u104 104),Z3422,Z3422⟩⟩,⟨⟨(R u7 Z340 7),Z5261,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u91 (R u76 Z1426 76) 91),Z5986,(R u91 (R u76 Z1426 76) 91),(R u91 (R u76 Z1426 76) 91)⟩,⟨(R Z2610 u98 98),(R Z7079 u47 47),(R Z2610 u98 98),(R Z2610 u98 98)⟩,⟨Z3696,(R Z7845 u104 104),Z3696,Z3696⟩⟩,⟨⟨(R u76 Z589 76),(R (R Z5391 u90 90) u109 109),(R u76 Z589 76),(R u76 Z589 76)⟩,⟨Z1788,(R Z6418 u98 98),Z1788,Z1788⟩,⟨(R u62 Z2777 62),(R Z7273 u104 104),(R u62 Z2777 62),(R u62 Z2777 62)⟩,Z3879⟩,⟨⟨(R u76 Z795 76),(R (R Z5695 u56 56) u120 120),(R u76 Z795 76),(R u76 Z795 76)⟩,⟨(R (R Z1976 u98 98) u104 104),(R Z6761 u47 47),(R (R Z1976 u98 98) u104 104),(R (R Z1976 u98 98) u104 104)⟩,⟨Z3115,Z7516,Z3115,Z3115⟩,(R Z4555 u107 107)⟩⟩,⟨⟨⟨Z194,(R (R Z5086 u84 84) u90 90),Z194,Z194⟩,⟨Z1121,(R (R (R (R Z5811 u56 56) u107 107) u117 117) u120 120),Z1121,Z1121⟩,⟨(R u126 Z2393 126),(R Z6909 u98 98),(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3475,(R (R (R Z7745 u28 28) u47 47) u98 98),Z3475,Z3475⟩⟩,⟨⟨(R u1 Z402 1),(R (R Z5284 u107 107) u127 127),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R u126 Z1546 126),(R Z6062 u28 28),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨Z2645,(R (R Z7134 u28 28) u47 47),Z2645,Z2645⟩,Z3738⟩,⟨⟨Z652,(R (R Z5413 u90 90) u117 117),Z652,Z652⟩,⟨Z1824,Z6526,Z1824,Z1824⟩,⟨(R Z2850 u56 56),(R Z7370 u98 98),(R Z2850 u56 56),(R Z2850 u56 56)⟩,(R (R Z4109 u56 56) u120 120)⟩,⟨⟨(R u65 Z840 65),(R Z5723 u107 107),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z2035,Z6807,Z2035,Z2035⟩,⟨(R u126 Z3204 126),(R Z7568 u28 28),(R u126 Z3204 126),(R u126 Z3204 126)⟩,(R (R (R Z4640 u56 56) u109 109) u120 120)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25774 ok25774)
