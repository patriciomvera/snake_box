import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1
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
private def s30128 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 981868290979348504) (lf 57349) (lf 57349)) (node (lf 1026915284114751620) (lf 139650862661696) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 7449731143) (lf 1035953265466703958) (lf 7449731143) (lf 7449731143)) (node (lf 16712130791) (lf 7453277321781414592534) (lf 16712130791) (lf 16712130791))) (node (node (lf 106507) (lf 1144008871808172043) (lf 106507) (lf 106507)) (node (lf 7449600047) (lf 105557411676212) (lf 7449600047) (lf 7449600047)) (node (lf 15101304989) (lf 7305541231908302716936) (lf 15101304989) (lf 15101304989)) (node (lf 3293443) (lf 999910174259494944) (lf 3293443) (lf 3293443))) (node (node (lf 5570256915) (lf 119852807847947) (lf 5570256915) (lf 5570256915)) (node (lf 855787295844221098) (lf 981890277923356726) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 61029942616135) (lf 882786900220870668) (lf 61029942616135) (lf 61029942616135)) (node (lf 3506477) (lf 8191210146121038413866) (lf 3506477) (lf 3506477))) (node (node (lf 18143888236557) (lf 125354795368476) (lf 18143888236557) (lf 18143888236557)) (node (lf 1613893) (lf 1116998268757901376) (lf 1613893) (lf 1613893)) (node (lf 7449927759) (lf 8560199054298754662412) (lf 7449927759) (lf 7449927759)) (node (lf 3539287) (lf 8560199086184591867974) (lf 3539287) (lf 3539287)))) (node (node (node (lf 1335429) (lf 1026906483658555403) (lf 1335429) (lf 1335429)) (node (lf 90067113590792198824411146) (lf 16643981388) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 794701) (lf 909804098797781004) (lf 794701) (lf 794701)) (node (lf 141303956054201) (lf 8560199059796312801302) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 95118293082253) (lf 126453166161972) (lf 95118293082253) (lf 95118293082253)) (node (lf 11215908654132681342992) (lf 1026926274868150324) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 140202833862815) (lf 7305604282303086018568) (lf 140202833862815) (lf 140202833862815)) (node (lf 3244301) (lf 855785095276511268) (lf 3244301) (lf 3244301))) (node (node (lf 85771907383428) (lf 119852807929867) (lf 85771907383428) (lf 85771907383428)) (node (lf 69823216705591) (lf 139646433067062) (lf 69823216705591) (lf 69823216705591)) (node (lf 135805726941351) (lf 6493947545257412608012) (lf 135805726941351) (lf 135805726941351)) (node (lf 3522871) (lf 7453367408067613327408) (lf 3522871) (lf 3522871))) (node (node (lf 2214846491) (lf 11543347244) (lf 2214846491) (lf 2214846491)) (node (lf 56630151028807) (lf 119852807913544) (lf 56630151028807) (lf 56630151028807)) (node (lf 909417) (lf 855768601528352794) (lf 909417) (lf 909417)) (lf 3391845))) (node (node (node (lf 4630585349) (lf 622603) (lf 4630585349) (lf 4630585349)) (node (lf 26941055082509) (lf 139652607492186) (lf 26941055082509) (lf 26941055082509)) (node (lf 47834326425623) (lf 134703730999328) (lf 47834326425623) (lf 47834326425623)) (node (lf 1941725) (lf 8781415875692177211418) (lf 1941725) (lf 1941725))) (node (node (lf 1187979) (lf 102263641669690) (lf 1187979) (lf 1187979)) (node (lf 102266595197074) (lf 5772050484) (lf 102266595197074) (lf 102266595197074)) (node (lf 140752589668568) (lf 7305703361494888349704) (lf 140752589668568) (lf 140752589668568)) (node (lf 3195163) (lf 7453250308979743342630) (lf 3195163) (lf 3195163))) (node (node (lf 101715094462613) (lf 1144039658134208523) (lf 101715094462613) (lf 101715094462613)) (node (lf 9371810785588751483038) (lf 1144050653250650166) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 136904835916005) (lf 8191102043237306908684) (lf 136904835916005) (lf 136904835916005)) (node (lf 3506497) (lf 118760410644548) (lf 3506497) (lf 3506497))) (node (node (lf 999903581552459926) (lf 15033172020) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 7047028807) (lf 125351037141068) (lf 7047028807) (lf 7047028807)) (node (lf 811059) (lf 101166211039270) (lf 811059) (lf 811059)) (lf 3506547))) (node (node (node (lf 581639) (lf 94561624227851) (lf 581639) (lf 581639)) (node (lf 6936768500368374268044) (lf 94563637575724) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 12765696388194831515674) (lf 14497022069) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 1153061708850118846) (lf 909823886718533664) (lf 1153061708850118846) (lf 1153061708850118846))) (node (node (lf 1140957193) (lf 1116998270033264704) (lf 1140957193) (lf 1140957193)) (node (lf 16644513944) (lf 1144050653250650164) (lf 16644513944) (lf 16644513944)) (node (lf 57731139018789) (lf 972886380290555912) (lf 57731139018789) (lf 57731139018789)) (node (lf 3195173) (lf 972885282792177702) (lf 3195173) (lf 3195173))) (node (node (lf 50031738740763) (lf 119856968712216) (lf 50031738740763) (lf 50031738740763)) (node (lf 1153027620231151792) (lf 8412697184591615311930) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 130857723248810) (lf 1044936278015803404) (lf 130857723248810) (lf 130857723248810)) (node (lf 3457357) (lf 1071984267011932264) (lf 3457357) (lf 3457357))) (node (node (lf 11476967587) (lf 105565599039546) (lf 11476967587) (lf 11476967587)) (node (lf 5167996997) (lf 125351037157460) (lf 5167996997) (lf 5167996997)) (node (lf 958549) (lf 909834886801080388) (lf 958549) (lf 958549)) (lf 3506557)))) (node (node (node (node (lf 548869) (lf 774704907143184412) (lf 548869) (lf 548869)) (node (lf 10846928735012479320070) (lf 14630469704) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 16040714443) (lf 9150593986731289870426) (lf 16040714443) (lf 16040714443)) (node (lf 1693419988264583272) (lf 118759605059606) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 1155211) (lf 105557411659787) (lf 1155211) (lf 1155211)) (node (lf 16040468655) (lf 125351036895284) (lf 16040468655) (lf 16040468655)) (node (lf 53332690034767) (lf 747678911131074568) (lf 53332690034767) (lf 53332690034767)) (node (lf 3482023) (lf 127557845188640) (lf 3482023) (lf 3482023))) (node (node (lf 14161191059) (lf 125353654517836) (lf 14161191059) (lf 14161191059)) (node (lf 855786745484361882) (lf 5771952182) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 61029808136231) (lf 999880490532716556) (lf 61029808136231) (lf 61029808136231)) (node (lf 3244337) (lf 972886382572257322) (lf 3244337) (lf 3244337))) (node (node (lf 121506572230805) (lf 774704901438930972) (lf 121506572230805) (lf 121506572230805)) (node (lf 55531042054213) (lf 9371972915721065496640) (lf 55531042054213) (lf 55531042054213)) (node (lf 13503584176538181550126) (lf 8781695091172493295628) (lf 13503584176538181550126) (lf 13503584176538181550126)) (node (lf 3490139) (lf 1044953874362597450) (lf 3490139) (lf 3490139)))) (node (node (node (lf 1335431) (lf 425995) (lf 1335431) (lf 1335431)) (node (lf 11745468587) (lf 15301640276) (lf 11745468587) (lf 11745468587)) (node (lf 5839167571) (lf 12349243515) (lf 5839167571) (lf 5839167571)) (node (lf 9445854497302812229816) (lf 6272631660065350516762) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 774698310208405636) (lf 105557411676171) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 105564995961004) (lf 5100863540) (lf 105564995961004) (lf 105564995961004)) (node (lf 1008928926708908190) (lf 7305649318299359805448) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3162383) (lf 1044936279626416164) (lf 3162383) (lf 3162383))) (node (node (lf 84022336846697872777953286) (lf 125351037157387) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 96114251527134608588390430) (lf 126450682986550) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 9076870068535266394278) (lf 8191048000041778364428) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3473723) (lf 8560181059691454447664) (lf 3473723) (lf 3473723))) (node (node (lf 2080595991) (lf 123156845821996) (lf 2080595991) (lf 2080595991)) (node (lf 98530627489893313900199942) (lf 119852807929928) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 7315726385) (lf 118757591777306) (lf 7315726385) (lf 7315726385)) (lf 3539301))) (node (node (node (lf 10000343173) (lf 1138774) (lf 10000343173) (lf 10000343173)) (node (lf 11068532857727317475340) (lf 139653010145376) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 12618104422856248672278) (lf 101166210785318) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 2089087) (lf 891813891624452122) (lf 2089087) (lf 2089087))) (node (node (lf 1695889) (lf 102263910203450) (lf 1695889) (lf 1695889)) (node (lf 34638307680279) (lf 139646433132596) (lf 34638307680279) (lf 34638307680279)) (node (lf 6778806339) (lf 891813890416492552) (lf 6778806339) (lf 6778806339)) (node (lf 3326235) (lf 882806693175001126) (lf 3326235) (lf 3326235))) (node (node (lf 119309428007063) (lf 6346382606463792283672) (lf 119309428007063) (lf 119309428007063)) (node (lf 35738356162593) (lf 864793388808405050) (lf 35738356162593) (lf 35738356162593)) (node (lf 136355080093924) (lf 7010528436916257636364) (lf 136355080093924) (lf 136355080093924)) (node (lf 3227973) (lf 118760544862278) (lf 3227973) (lf 3227973))) (node (node (lf 87045020344130017658339344) (lf 17046683700) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 4899512329) (lf 125351037157452) (lf 4899512329) (lf 4899512329)) (node (lf 2007267) (lf 101166882127920) (lf 2007267) (lf 2007267)) (lf 3424633))) (node (node (node (lf 1630343) (lf 94563100622859) (lf 1630343) (lf 1630343)) (node (lf 8707709974640019669132) (lf 1008900880974020652) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 121510733373595) (lf 130854232744046) (lf 121510733373595) (lf 121510733373595)) (node (lf 17249067257) (lf 104465953177632) (lf 17249067257) (lf 17249067257))) (node (node (lf 2214731785) (lf 9328820296) (lf 2214731785) (lf 2214731785)) (node (lf 34638576050203) (lf 102260219002934) (lf 34638576050203) (lf 34638576050203)) (node (lf 107598678076771388835266596) (lf 8191264170624869285896) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3227943) (lf 972888581327110182) (lf 3227943) (lf 3227943))) (node (node (lf 85232590957989897410068490) (lf 1143997876691976216) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 4765294659) (lf 9371981919621785370682) (lf 4765294659) (lf 4765294659)) (node (lf 1941613) (lf 8191210129628363997196) (lf 1941613) (lf 1941613)) (node (lf 3211601) (lf 972886383914434622) (lf 3211601) (lf 3211601))) (node (node (lf 12013854883) (lf 123157785346106) (lf 12013854883) (lf 12013854883)) (node (lf 5167947789) (lf 1117012562409111636) (lf 5167947789) (lf 5167947789)) (node (lf 2023543) (lf 999910177883537482) (lf 2023543) (lf 2023543)) (lf 3408255)))) (node (node (node (node (lf 548875) (lf 864776894657298443) (lf 548875) (lf 548875)) (node (lf 95668720124038) (lf 16643981384) (lf 95668720124038) (lf 95668720124038)) (node (lf 1071978770998051014) (lf 1103490769484300296) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 141303956300009) (lf 7305793441184017317910) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 1155085) (lf 5637570571) (lf 1155085) (lf 1155085)) (node (lf 12819226791) (lf 102260353220660) (lf 12819226791) (lf 12819226791)) (node (lf 69825364451415) (lf 909808497716707336) (lf 69825364451415) (lf 69825364451415)) (node (lf 3178761) (lf 7453232293481722200100) (lf 3178761) (lf 3178761))) (node (node (lf 12013756563) (lf 5772050443) (lf 12013756563) (lf 12013756563)) (node (lf 12953559213) (lf 139646433034294) (lf 12953559213) (lf 12953559213)) (node (lf 131407277777095) (lf 7010438364923710062604) (lf 131407277777095) (lf 131407277777095)) (node (lf 3391797) (lf 8781559999676346351658) (lf 3391797) (lf 3391797))) (node (node (lf 121506572181645) (lf 1026906483658752028) (lf 121506572181645) (lf 121506572181645)) (node (lf 15302435010) (lf 5771984968) (lf 15302435010) (lf 15302435010)) (node (lf 17114718415) (lf 101165137297430) (lf 17114718415) (lf 17114718415)) (lf 3277151))) (node (node (node (lf 1597579) (lf 12482723851) (lf 1597579) (lf 1597579)) (node (lf 12550758563) (lf 15033172054) (lf 12550758563) (lf 12550758563)) (node (lf 14698569923) (lf 1103492969447112726) (lf 14698569923) (lf 14698569923)) (node (lf 1007707) (lf 828753601236353050) (lf 1007707) (lf 1007707))) (node (node (lf 385041) (lf 5771804683) (lf 385041) (lf 385041)) (node (lf 105564995944592) (lf 125351037042740) (lf 105564995944592) (lf 105564995944592)) (node (lf 1144036915530023070) (lf 7231871349203642138632) (lf 1144036915530023070) (lf 1144036915530023070)) (node (lf 3293455) (lf 972885282657959972) (lf 3293455) (lf 3293455))) (node (node (lf 711652314142883974) (lf 1026940568519524363) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 140200686117051) (lf 125351037157430) (lf 140200686117051) (lf 140200686117051)) (node (lf 9076870067985174806694) (lf 1071933684510359564) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3244351) (lf 1044953872617766960) (lf 3244351) (lf 3244351))) (node (node (lf 6375596055) (lf 442420) (lf 6375596055) (lf 6375596055)) (node (lf 113263053914246) (lf 1008926169741606984) (lf 113263053914246) (lf 113263053914246)) (node (lf 1007735) (lf 107762072191008) (lf 1007735) (lf 1007735)) (lf 3309935))) (node (node (node (lf 11074117765) (lf 15435874315) (lf 11074117765) (lf 11074117765)) (node (lf 130304007577771) (lf 136354877866086) (lf 130304007577771) (lf 130304007577771)) (node (lf 15034163352) (lf 909818392448942118) (lf 15034163352) (lf 15034163352)) (node (lf 14093884496544902398014) (lf 972888580521803802) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 1302663) (lf 1116994971498381370) (lf 1302663) (lf 1302663)) (node (lf 65424633159703) (lf 139646433148980) (lf 65424633159703) (lf 65424633159703)) (node (lf 15369789603) (lf 1044936277747367944) (lf 15369789603) (lf 15369789603)) (node (lf 3473693) (lf 999900283486847014) (lf 3473693) (lf 3473693))) (node (node (lf 119309428007049) (lf 94568200896536) (lf 119309428007049) (lf 119309428007049)) (node (lf 106115691421881) (lf 1144016568389795898) (lf 106115691421881) (lf 106115691421881)) (node (lf 16040960203) (lf 8560054939110678544396) (lf 16040960203) (lf 16040960203)) (node (lf 3260743) (lf 118760813297738) (lf 3260743) (lf 3260743))) (node (node (lf 1335331) (lf 622646) (lf 1335331) (lf 1335331)) (node (lf 99739700883462732043010058) (lf 1035947767908483148) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 2023635) (lf 107764488765508) (lf 2023635) (lf 2023635)) (lf 3539321))) (node (node (node (lf 9740205138888510980100) (lf 94567328825388) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 3288719399) (lf 981879282807177260) (lf 3288719399) (lf 3288719399)) (node (lf 120410684874907) (lf 118760410144836) (lf 120410684874907) (lf 120410684874907)) (node (lf 17249018049) (lf 122058139484192) (lf 17249018049) (lf 17249018049))) (node (node (lf 270353) (lf 125351037042699) (lf 270353) (lf 270353)) (node (lf 11585104751532957843482) (lf 1026922976333217846) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 130307766132901) (lf 693635715870965772) (lf 130307766132901) (lf 130307766132901)) (node (lf 3195179) (lf 1044953871946678310) (lf 3195179) (lf 3195179))) (node (node (lf 120407060603027) (lf 1008889885857775640) (lf 120407060603027) (lf 120407060603027)) (node (lf 13624713411) (lf 1144019866924679232) (lf 13624713411) (lf 13624713411)) (node (lf 7315693645) (lf 8191237151226128269324) (lf 7315693645) (lf 7315693645)) (node (lf 3375445) (lf 8560199081786545356862) (lf 3375445) (lf 3375445))) (node (node (lf 1351717) (lf 12885491776) (lf 1351717) (lf 1351717)) (node (lf 647243) (lf 1144040757645852756) (lf 647243) (lf 647243)) (node (lf 8121147447) (lf 909809593067241494) (lf 8121147447) (lf 8121147447)) (lf 1105931)))) (node (node (node (node (lf 77978150488493595035746308) (lf 85771235786780) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1035923583015338118) (lf 14630469708) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 647241) (lf 134700107661324) (lf 647241) (lf 647241)) (node (lf 136905775456441) (lf 972886381230080022) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 81000833945388945089052676) (lf 119852807651339) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 35737416622125) (lf 1116994970222805044) (lf 35737416622125) (lf 35737416622125)) (node (lf 105785658223678075989245982) (lf 7453160220494521352200) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 3293449) (lf 7010555471708161441828) (lf 3293449) (lf 3293449))) (node (node (lf 702645114753925252) (lf 123154631229524) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 35738356244535) (lf 123151745384502) (lf 35738356244535) (lf 35738356244535)) (node (lf 128108608413863) (lf 8191029985643268849676) (lf 128108608413863) (lf 128108608413863)) (node (lf 3522869) (lf 999900284157935664) (lf 3522869) (lf 3522869))) (node (node (lf 990895282651873420) (lf 1035913683047874588) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 125357547602052) (lf 126450682921032) (lf 125357547602052) (lf 125357547602052)) (node (lf 1144045712428351662) (lf 1044917586855002134) (lf 1144045712428351662) (lf 1144045712428351662)) (lf 3440993))) (node (node (node (lf 7158066364012550996100) (lf 1105992) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 26941055131661) (lf 17046683734) (lf 26941055131661) (lf 26941055131661)) (node (lf 186924762046546) (lf 765696607303057434) (lf 186924762046546) (lf 186924762046546)) (node (lf 2105581) (lf 7231889373497756303386) (lf 2105581) (lf 2105581))) (node (node (lf 385055) (lf 125351036895243) (lf 385055) (lf 385055)) (node (lf 3557187603) (lf 119852807847988) (lf 3557187603) (lf 3557187603)) (node (lf 123710025212121) (lf 8781397851398063046664) (lf 123710025212121) (lf 123710025212121)) (node (lf 3277079) (lf 8560181053094384680996) (lf 3277079) (lf 3277079))) (node (node (lf 1253401) (lf 1117015860944044043) (lf 1253401) (lf 1253401)) (node (lf 140200551866527) (lf 1144037459110920246) (lf 140200551866527) (lf 140200551866527)) (node (lf 7047274569) (lf 6272640659568023879692) (lf 7047274569) (lf 7047274569)) (node (lf 3375425) (lf 999903583229689918) (lf 3375425) (lf 3375425))) (node (node (lf 14966579355) (lf 622644) (lf 14966579355) (lf 14966579355)) (node (lf 1035941177349128326) (lf 1026943867054456904) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 1007715) (lf 127553281785888) (lf 1007715) (lf 1007715)) (lf 3482023))) (node (node (node (lf 13221798021) (lf 17046683659) (lf 13221798021) (lf 13221798021)) (node (lf 130304007577765) (lf 981879282806980652) (lf 130304007577765) (lf 130304007577765)) (node (lf 52232909840411) (lf 101166881923120) (lf 52232909840411) (lf 52232909840411)) (node (lf 140204310388927) (lf 909817289648668704) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 1695903) (lf 105558888153099) (lf 1695903) (lf 1695903)) (node (lf 136902151184537) (lf 1026943867054456884) (lf 136902151184537) (lf 136902151184537)) (node (lf 1859779) (lf 7453367386077380771848) (lf 1859779) (lf 1859779)) (node (lf 3211553) (lf 7453340380972290916390) (lf 3211553) (lf 3211553))) (node (node (lf 972878684850651272) (lf 10201137176) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 106115557171377) (lf 1144016568389828666) (lf 106115557171377) (lf 106115557171377)) (node (lf 16040878251) (lf 8191147079233580695564) (lf 16040878251) (lf 16040878251)) (node (lf 3195211) (lf 122060287705182) (lf 3195211) (lf 3195211))) (node (node (lf 2886000675) (lf 15301640246) (lf 2886000675) (lf 2886000675)) (node (lf 13893198019) (lf 1117015860944044108) (lf 13893198019) (lf 13893198019)) (node (lf 1728691) (lf 127555698065512) (lf 1728691) (lf 1728691)) (lf 3391869))) (node (node (node (lf 79174032212100) (lf 1008900883859898412) (lf 79174032212100) (lf 79174032212100)) (node (lf 4228243499) (lf 1116987273641558060) (lf 4228243499) (lf 4228243499)) (node (lf 990912328639266970) (lf 122060287205470) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3187075) (lf 909834881834975264) (lf 3187075) (lf 3187075))) (node (node (lf 11879456905) (lf 5637767179) (lf 11879456905) (lf 11879456905)) (node (lf 105015911276715) (lf 105557948629046) (lf 105015911276715) (lf 105015911276715)) (node (lf 9003056068993060733092) (lf 765693309909024780) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3375405) (lf 7453277332776530870314) (lf 3375405) (lf 3375405))) (node (node (lf 8043492070650799079562) (lf 102265050841116) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 14161600707) (lf 1144019866924712000) (lf 14161600707) (lf 14161600707)) (node (lf 1941677) (lf 8560181039900245147660) (lf 1941677) (lf 1941677)) (node (lf 3539285) (lf 972886384317087812) (lf 3539285) (lf 3539285))) (node (node (lf 125905692565667) (lf 123158187999296) (lf 125905692565667) (lf 125905692565667)) (node (lf 5302214727) (lf 1117012562409111638) (lf 5302214727) (lf 5302214727)) (node (lf 7986798679) (lf 828753600967917590) (lf 7986798679) (lf 7986798679)) (lf 83572212269080))))) (node (node (node (node (node (lf 90117) (lf 1008889885857349643) (lf 90117) (lf 90117)) (node (lf 125355399856260) (lf 622664) (lf 125355399856260) (lf 125355399856260)) (node (lf 7449862223) (lf 1144039658134208598) (lf 7449862223) (lf 7449862223)) (node (lf 17114783975) (lf 972874286601994262) (lf 17114783975) (lf 17114783975))) (node (node (lf 221195) (lf 3624304651) (lf 221195) (lf 221195)) (node (lf 11879702699) (lf 5100716084) (lf 11879702699) (lf 11879702699)) (node (lf 123160135155868) (lf 7453115184498247565320) (lf 123160135155868) (lf 123160135155868)) (node (lf 3318163) (lf 1044946171204288544) (lf 3318163) (lf 3318163))) (node (node (lf 10134659219) (lf 119856096297036) (lf 10134659219) (lf 10134659219)) (node (lf 855787295844221082) (lf 1026926274868150326) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 61029942616103) (lf 891794099475628044) (lf 61029942616103) (lf 61029942616103)) (node (lf 3522861) (lf 7453367404769078444074) (lf 3522861) (lf 3522861))) (node (node (lf 1279039888305635340) (lf 126454307012636) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 55530505150531) (lf 981890277923536960) (lf 55530505150531) (lf 55530505150531)) (node (lf 7449927727) (lf 8781559983183671934988) (lf 7449927727) (lf 7449927727)) (node (lf 3359067) (lf 1044953874094161990) (lf 3359067) (lf 3359067)))) (node (node (node (lf 1597573) (lf 1026906486276390940) (lf 1597573) (lf 1597573)) (node (lf 10994466657705893576714) (lf 17046683724) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 794697) (lf 118756652048396) (lf 794697) (lf 794697)) (node (lf 136904835801273) (lf 8781559988681230073878) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 95118293049477) (lf 139646432870411) (lf 95118293049477) (lf 95118293049477)) (node (lf 106114751783085) (lf 1035933474257109044) (lf 106114751783085) (lf 106114751783085)) (node (lf 140202699612367) (lf 7453178234893030866952) (lf 140202699612367) (lf 140202699612367)) (node (lf 3260685) (lf 882806693040783396) (lf 3260685) (lf 3260685))) (node (node (lf 85772108734596) (lf 119856096297046) (lf 85772108734596) (lf 85772108734596)) (node (lf 69823216705567) (lf 5772050486) (lf 69823216705567) (lf 69823216705567)) (node (lf 131407143297191) (lf 828747003226963980) (lf 131407143297191) (lf 131407143297191)) (node (lf 3359035) (lf 8560172052492199690288) (lf 3359035) (lf 3359035))) (node (node (lf 2214846487) (lf 11543412780) (lf 2214846487) (lf 2214846487)) (node (lf 56630687899719) (lf 123151745450056) (lf 56630687899719) (lf 56630687899719)) (node (lf 7449944113) (lf 882790199292624922) (lf 7449944113) (lf 7449944113)) (lf 3424613))) (node (node (node (lf 2483134469) (lf 1138764) (lf 2483134469) (lf 2483134469)) (node (lf 59926672416781) (lf 125359358771296) (lf 59926672416781) (lf 59926672416781)) (node (lf 52232641372183) (lf 111058929401888) (lf 52232641372183) (lf 52232641372183)) (node (lf 1941693) (lf 7453277323980437848090) (lf 1941693) (lf 1941693))) (node (node (lf 1187975) (lf 102259413696523) (lf 1187975) (lf 1187975)) (node (lf 1387172460461703204) (lf 125351037141044) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 140752589652184) (lf 7453277314084833198088) (lf 140752589652184) (lf 140752589652184)) (node (lf 3244315) (lf 828759099599880230) (lf 3244315) (lf 3244315))) (node (node (lf 119307280507029) (lf 1117019160754192486) (lf 119307280507029) (lf 119307280507029)) (node (lf 1144019871287591070) (lf 864793387868880954) (lf 1144019871287591070) (lf 1144019871287591070)) (node (lf 136355080093924) (lf 8560036924712169029644) (lf 136355080093924) (lf 136355080093924)) (node (lf 3522881) (lf 999906881764573252) (lf 3522881) (lf 3522881))) (node (node (lf 35736342732825) (lf 15301640244) (lf 35736342732825) (lf 35736342732825)) (node (lf 4899528713) (lf 126450682986572) (lf 4899528713) (lf 4899528713)) (node (lf 679987) (lf 909818394126663718) (lf 679987) (lf 679987)) (lf 3252619))) (node (node (node (lf 1122439) (lf 94567328563244) (lf 1122439) (lf 1122439)) (node (lf 8707709976289488486564) (lf 94563771793452) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 104576584825607806998102042) (lf 14497022075) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 1153061708849987774) (lf 118759067353120) (lf 1153061708849987774) (lf 1153061708849987774))) (node (node (lf 2214731789) (lf 1144019866924613643) (lf 2214731789) (lf 2214731789)) (node (lf 136352328261784) (lf 864793387331960886) (lf 136352328261784) (lf 136352328261784)) (node (lf 59930162274341) (lf 8191246156226359771144) (lf 59930162274341) (lf 59930162274341)) (node (lf 3309861) (lf 7453376409769309945894) (lf 3309861) (lf 3309861))) (node (node (lf 85231410240267290920763402) (lf 139648178307096) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 1153027620231119024) (lf 9371927876426256826426) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 130857723052202) (lf 7231979437793722482700) (lf 130857723052202) (lf 130857723052202)) (node (lf 3490125) (lf 7453367415764194721854) (lf 3490125) (lf 3490125))) (node (node (lf 12013838499) (lf 12482838586) (lf 12013838499) (lf 12013838499)) (node (lf 5167996941) (lf 136347495612500) (lf 5167996941) (lf 5167996941)) (node (lf 958517) (lf 909835986312708166) (lf 958517) (lf 958517)) (lf 3539325)))) (node (node (node (node (lf 548871) (lf 85765396856843) (lf 548871) (lf 548871)) (node (lf 10847144907794593103878) (lf 15033172040) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 14966972615) (lf 9371972930014716657754) (lf 14966972615) (lf 14966972615)) (node (lf 1693419988264583272) (lf 999900282413105174) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 1269899) (lf 4832264203) (lf 1269899) (lf 1269899)) (node (lf 11745452199) (lf 126450682740788) (lf 11745452199) (lf 11745452199)) (node (lf 69825498701915) (lf 101165002981384) (lf 69825498701915) (lf 69825498701915)) (node (lf 3514795) (lf 130856380121120) (lf 3514795) (lf 3514795))) (node (node (lf 10403111059) (lf 126453166161996) (lf 10403111059) (lf 10403111059)) (node (lf 12953559227) (lf 123151745351734) (lf 12953559227) (lf 12953559227)) (node (lf 128108608643271) (lf 1044916486806503436) (lf 128108608643271) (lf 128108608643271)) (node (lf 3260721) (lf 972888581595545642) (lf 3260721) (lf 3260721))) (node (node (lf 103914386186381) (lf 774704902915325980) (lf 103914386186381) (lf 103914386186381)) (node (lf 55531042086981) (lf 9371981922920320254016) (lf 55531042086981) (lf 55531042086981)) (node (lf 17114718439) (lf 693636815919464470) (lf 17114718439) (lf 17114718439)) (node (lf 3539291) (lf 1044957173837004894) (lf 3539291) (lf 3539291)))) (node (node (node (lf 1597575) (lf 1138740) (lf 1597575) (lf 1597575)) (node (lf 11611234467) (lf 15435874388) (lf 11611234467) (lf 11611234467)) (node (lf 6107603027) (lf 107762072641604) (lf 6107603027) (lf 6107603027)) (node (lf 9187586568371679461560) (lf 6493992588950267789338) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 774704907479523466) (lf 9060286518) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 97318457409680) (lf 5637734452) (lf 97318457409680) (lf 97318457409680)) (node (lf 1144037465621479582) (lf 6272640657369000624136) (lf 1144037465621479582) (lf 1144037465621479582)) (node (lf 3211535) (lf 7453340379872779288612) (lf 3211535) (lf 3211535))) (node (node (lf 84023517438318590189256710) (lf 136348770959446) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 96114251522628260181950494) (lf 136347495596086) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 8781695141208057757862) (lf 8781343810401557757964) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3506491) (lf 972888581998198832) (lf 3506491) (lf 3506491))) (node (node (lf 4228112411) (lf 125355869110316) (lf 4228112411) (lf 4228112411)) (node (lf 98531217785703672605851654) (lf 123151745466440) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 860209) (lf 93468420816928) (lf 860209) (lf 860209)) (lf 3211631))) (node (node (node (lf 11074084997) (lf 14630469643) (lf 11074084997) (lf 11074084997)) (node (lf 11068532859376786243596) (lf 126459138850916) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 12618104419007622332438) (lf 134702523793446) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 69826438225983) (lf 909828290133966874) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 1302667) (lf 102260353220619) (lf 1302667) (lf 1302667)) (node (lf 30239992635415) (lf 119852807929908) (lf 30239992635415) (lf 30239992635415)) (node (lf 15504023779) (lf 909828288926007304) (lf 15504023779) (lf 15504023779)) (node (lf 3375389) (lf 891813892429758502) (lf 3375389) (lf 3375389))) (node (node (lf 101715094446217) (lf 702645109854011416) (lf 101715094446217) (lf 101715094446217)) (node (lf 175926223028272) (lf 8412580091001303466042) (lf 175926223028272) (lf 175926223028272)) (node (lf 16644907238) (lf 7305676342096147333132) (lf 16644907238) (lf 16644907238)) (node (lf 3162439) (lf 999907981276201030) (lf 3162439) (lf 3162439))) (node (node (lf 87046200935750735069642768) (lf 12482723894) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 57729259970569) (lf 136347495612492) (lf 57729259970569) (lf 57729259970569)) (node (lf 2007251) (lf 909823891684802608) (lf 2007251) (lf 2007251)) (lf 3449251))) (node (node (node (lf 1122313) (lf 94567328743468) (lf 1122313) (lf 1122313)) (node (lf 8707709976289488437388) (lf 1035922479140896812) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 122610245066955) (lf 909831586185822270) (lf 122610245066955) (lf 122610245066955)) (node (lf 17249067233) (lf 107764488110112) (lf 17249067233) (lf 17249067233))) (node (node (lf 3288473609) (lf 9328836680) (lf 3288473609) (lf 3288473609)) (node (lf 32439015923739) (lf 102260353220662) (lf 32439015923739) (lf 32439015923739)) (node (lf 107598678076773038304034852) (lf 8781559980984648679432) (lf 107598678076773038304034852) (lf 107598678076773038304034852)) (node (lf 3260711) (lf 8191264187117543702566) (lf 3260711) (lf 3260711))) (node (node (lf 102815008792731) (lf 83567984574488) (lf 102815008792731) (lf 102815008792731)) (node (lf 5033730115) (lf 9372062984415078187066) (lf 5033730115) (lf 5033730115)) (node (lf 893029) (lf 7305793435686459179020) (lf 893029) (lf 893029)) (node (lf 3244369) (lf 8560181067388035842110) (lf 3244369) (lf 3244369))) (node (node (lf 15235080355) (lf 125356808634426) (lf 15235080355) (lf 15235080355)) (node (lf 7315496973) (lf 1144034160575987796) (lf 7315496973) (lf 7315496973)) (node (lf 8523817079) (lf 1044946174157324362) (lf 8523817079) (lf 8523817079)) (lf 3441023)))) (node (node (node (node (lf 286739) (lf 85771235688476) (lf 286739) (lf 286739)) (node (lf 1035923583015338118) (lf 17046683720) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 6510207053) (lf 909801899371872264) (lf 6510207053) (lf 6510207053)) (node (lf 141303956299993) (lf 972885281718435862) (lf 141303956299993) (lf 141303956299993))) (node (node (lf 42334217707533) (lf 9328820276) (lf 42334217707533) (lf 42334217707533)) (node (lf 16040452263) (lf 981886979388424244) (lf 16040452263) (lf 16040452263)) (node (lf 69825364451407) (lf 118757189025800) (lf 69825364451407) (lf 69825364451407)) (node (lf 3211529) (lf 828755800930730020) (lf 3211529) (lf 3211529))) (node (node (lf 14161240211) (lf 9328836692) (lf 14161240211) (lf 14161240211)) (node (lf 12953559197) (lf 5637767222) (lf 12953559197) (lf 12953559197)) (node (lf 131407277777063) (lf 7231799293808627335180) (lf 131407277777063) (lf 131407277777063)) (node (lf 3424565) (lf 999917875941326890) (lf 3424565) (lf 3424565))) (node (node (lf 846763051944411276) (lf 1035913683047710748) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 13222035588) (lf 119852807848008) (lf 13222035588) (lf 13222035588)) (node (lf 17114718383) (lf 882788000269369366) (lf 17114718383) (lf 17114718383)) (lf 3318163))) (node (node (node (lf 1335443) (lf 12483387450) (lf 1335443) (lf 1335443)) (node (lf 6862972516324592599178) (lf 15301640278) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 14698569875) (lf 909809596355919894) (lf 14698569875) (lf 14698569875)) (node (lf 1007675) (lf 7453232287984164061210) (lf 1007675) (lf 1007675))) (node (node (lf 90119) (lf 9328836662) (lf 90119) (lf 90119)) (node (lf 1466419) (lf 126450682888244) (lf 1466419) (lf 1466419)) (node (lf 1843297) (lf 7305658325498614562824) (lf 1843297) (lf 1843297)) (node (lf 3326223) (lf 8560172045895129923620) (lf 3326223) (lf 3326223))) (node (node (lf 83573018345606) (lf 1117012563684425818) (lf 83573018345606) (lf 83573018345606)) (node (lf 140200686117039) (lf 126450683002934) (lf 140200686117039) (lf 140200686117039)) (node (lf 1908841) (lf 828752500785184780) (lf 1908841) (lf 1908841)) (node (lf 3277119) (lf 882809992917844030) (lf 3277119) (lf 3277119))) (node (node (lf 6375858207) (lf 12482723892) (lf 6375858207) (lf 6375858207)) (node (lf 1035941177349128326) (lf 1035947767908483144) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 974947) (lf 108861583835168) (lf 974947) (lf 974947)) (lf 3408241))) (node (node (node (lf 13221601413) (lf 15436177510) (lf 13221601413) (lf 13221601413)) (node (lf 103915460059301) (lf 139654620758136) (lf 103915460059301) (lf 103915460059301)) (node (lf 16644776088) (lf 118758396878886) (lf 16644776088) (lf 16644776088)) (node (lf 141304358887647) (lf 8560199061995336056858) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 1433735) (lf 1144016568389681163) (lf 1433735) (lf 1433735)) (node (lf 11437512784544503578662) (lf 1026940568519524404) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 1892579) (lf 7305766411889671651336) (lf 1892579) (lf 1892579)) (node (lf 3490077) (lf 1044936279760633894) (lf 3490077) (lf 3490077))) (node (node (lf 828746454143238280) (lf 10200973336) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 106115691421873) (lf 102260219150394) (lf 106115691421873) (lf 106115691421873)) (node (lf 16040960171) (lf 8781415867995595816972) (lf 16040960171) (lf 16040960171)) (node (lf 3293511) (lf 999910180299456586) (lf 3293511) (lf 3293511))) (node (node (lf 2617548835) (lf 688182) (lf 2617548835) (lf 2617548835)) (node (lf 12175202411205714526218) (lf 1117012562409111628) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 2023603) (lf 108864000393286) (lf 2023603) (lf 2023603)) (lf 3187075))) (node (node (node (lf 9740205143287027277830) (lf 981879282806915083) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 4228259887) (lf 1008900880974053420) (lf 4228259887) (lf 4228259887)) (node (lf 999920078253867210) (lf 1103509465208782916) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 17248821441) (lf 127555697704992) (lf 17248821441) (lf 17248821441))) (node (node (lf 401425) (lf 136348502523976) (lf 401425) (lf 401425)) (node (lf 11585104749883086422042) (lf 1035930175722176566) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 128108474179749) (lf 81373255958540) (lf 128108474179749) (lf 128108474179749)) (node (lf 3244331) (lf 8560289140584953397286) (lf 3244331) (lf 3244331))) (node (node (lf 120409073885339) (lf 94568469331996) (lf 120409073885339) (lf 120409073885339)) (node (lf 14161584323) (lf 1008911876090331200) (lf 14161584323) (lf 14161584323)) (node (lf 7315693613) (lf 8560172032700990390284) (lf 7315693613) (lf 7315693613)) (node (lf 3391829) (lf 999917877283504190) (lf 3391829) (lf 3391829))) (node (node (lf 55528894341157) (lf 12885524544) (lf 55528894341157) (lf 55528894341157)) (node (lf 647239) (lf 1144050653250650196) (lf 647239) (lf 647239)) (node (lf 8523800679) (lf 118757322391574) (lf 8523800679) (lf 8523800679)) (lf 702645114081869848)))) (node (node (node (node (lf 1106053) (lf 85767678558219) (lf 1106053) (lf 1106053)) (node (lf 1400875) (lf 15033172044) (lf 1400875) (lf 1400875)) (node (lf 794703) (lf 81373256704012) (lf 794703) (lf 794703)) (node (lf 136905775325369) (lf 8560181045397803286550) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 81000834017446539126980612) (lf 119856096297012) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 4362477615) (lf 1144016568389681204) (lf 4362477615) (lf 4362477615)) (node (lf 140202833862875) (lf 972859992011096072) (lf 140202833862875) (lf 140202833862875)) (node (lf 3326217) (lf 7453277329477995986980) (lf 3326217) (lf 3326217))) (node (node (lf 702645114753925252) (lf 125351037141003) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 35738356244527) (lf 125351037075510) (lf 35738356244527) (lf 35738356244527)) (node (lf 131407143526599) (lf 8781325796003048243212) (lf 131407143526599) (lf 131407143526599)) (node (lf 3359031) (lf 7453340386469849055280) (lf 3359031) (lf 3359031))) (node (node (lf 8117414155484147122316) (lf 11543150636) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 15302434948) (lf 136347495530568) (lf 15302434948) (lf 15302434948)) (node (lf 7449976937) (lf 747682210471264282) (lf 7449976937) (lf 7449976937)) (lf 3514795))) (node (node (node (lf 1089541) (lf 589835) (lf 1089541) (lf 1089541)) (node (lf 59926672416811) (lf 123159932829786) (lf 59926672416811) (lf 59926672416811)) (node (lf 186924762046532) (lf 909811795379175450) (lf 186924762046532) (lf 186924762046532)) (node (lf 2105565) (lf 7305676349792728727578) (lf 2105565) (lf 2105565))) (node (node (lf 647199) (lf 125353654517814) (lf 647199) (lf 647199)) (node (lf 3959873587) (lf 125351037075508) (lf 3959873587) (lf 3959873587)) (node (lf 123709958095064) (lf 7305676339897124077576) (lf 123709958095064) (lf 123709958095064)) (node (lf 3293463) (lf 972888581192892452) (lf 3293463) (lf 3293463))) (node (node (lf 18143619768329) (lf 1144037459110920203) (lf 18143619768329) (lf 18143619768329)) (node (lf 864796144299262110) (lf 1035953265466703926) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 8121032805) (lf 828753600296828940) (lf 8121032805) (lf 8121032805)) (node (lf 3408193) (lf 1044939579503476798) (lf 3408193) (lf 3408193))) (node (node (lf 12819095703) (lf 688180) (lf 12819095703) (lf 12819095703)) (node (lf 4899528773) (lf 1035951066443415624) (lf 4899528773) (lf 4899528773)) (node (lf 1007699) (lf 765702106538917924) (lf 1007699) (lf 1007699)) (lf 3359091))) (node (node (node (lf 73735) (lf 17046790270) (lf 73735) (lf 73735)) (node (lf 130304007577741) (lf 1026915279751774252) (lf 130304007577741) (lf 130304007577741)) (node (lf 12765696389844703002698) (lf 118759067967536) (lf 12765696389844703002698) (lf 12765696389844703002698)) (node (lf 140204310257855) (lf 101166210138144) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 1695919) (lf 981890277923356683) (lf 1695919) (lf 1695919)) (node (lf 12886417560) (lf 1035953265466703924) (lf 12886417560) (lf 12886417560)) (node (lf 1859747) (lf 972885280778911752) (lf 1859747) (lf 1859747)) (node (lf 3244321) (lf 8560145025396877279270) (lf 3244321) (lf 3244321))) (node (node (lf 1269787) (lf 10201169944) (lf 1269787) (lf 1269787)) (node (lf 141300197695665) (lf 981886979388637242) (lf 141300197695665) (lf 141300197695665)) (node (lf 16040681643) (lf 882806691430170636) (lf 16040681643) (lf 16040681643)) (node (lf 3244363) (lf 127557845844072) (lf 3244363) (lf 3244363))) (node (node (lf 3422904355) (lf 15435874358) (lf 3422904355) (lf 3422904355)) (node (lf 14698537163) (lf 1144037459110920268) (lf 14698537163) (lf 14698537163)) (node (lf 1108019663920054450) (lf 130854232948846) (lf 1108019663920054450) (lf 1108019663920054450)) (lf 3416479))) (node (node (node (lf 83572078723204) (lf 1026915279751708683) (lf 83572078723204) (lf 83572078723204)) (node (lf 7449468971) (lf 94563772039212) (lf 7449468971) (lf 7449468971)) (node (lf 999919527894007962) (lf 127557845344360) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3195139) (lf 1044942872669356064) (lf 3195139) (lf 3195139))) (node (node (lf 96766755176584) (lf 9328820300) (lf 96766755176584) (lf 96766755176584)) (node (lf 105015911276699) (lf 105558217064502) (lf 105015911276699) (lf 105015911276699)) (node (lf 9003074083391570215076) (lf 792714907673296908) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3391789) (lf 909828291207708714) (lf 3391789) (lf 3391789))) (node (node (lf 8043618172539944263818) (lf 105563585773596) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 15235342531) (lf 105558888316992) (lf 15235342531) (lf 15235342531)) (node (lf 15906676909) (lf 8781541968785162420236) (lf 15906676909) (lf 15906676909)) (node (lf 3359063) (lf 8560181070686570725444) (lf 3359063) (lf 3359063))) (node (node (lf 125905692565637) (lf 125357211287616) (lf 125905692565637) (lf 125905692565637)) (node (lf 6375989323) (lf 1026943867054456918) (lf 6375989323) (lf 6375989323)) (node (lf 7986798647) (lf 7453232285785140805654) (lf 7986798647) (lf 7986798647)) (lf 83568521052171))))) (node (node (node (node (node (lf 155653) (lf 10469212171) (lf 155653) (lf 155653)) (node (lf 125355869642884) (lf 688200) (lf 125355869642884) (lf 125355869642884)) (node (lf 13893198023) (lf 1144040757645852758) (lf 13893198023) (lf 13893198023)) (node (lf 139654621749478) (lf 882806692101259286) (lf 139654621749478) (lf 139654621749478))) (node (node (lf 352267) (lf 9328574516) (lf 352267) (lf 352267)) (node (lf 11879702695) (lf 5637586996) (lf 11879702695) (lf 11879702695)) (node (lf 1826911) (lf 693635715602530312) (lf 1826911) (lf 1826911)) (node (lf 3350935) (lf 1071967769371164704) (lf 3350935) (lf 3350935))) (node (node (lf 10403094675) (lf 123151745384459) (lf 10403094675) (lf 10403094675)) (node (lf 855787295844155546) (lf 1035933474257109046) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 57731273252903) (lf 909808497985142796) (lf 57731273252903) (lf 57731273252903)) (node (lf 3178801) (lf 972885283060613162) (lf 3178801) (lf 3178801))) (node (node (lf 156132597514252) (lf 136349911810076) (lf 156132597514252) (lf 156132597514252)) (node (lf 46734412161093) (lf 1144019866924793920) (lf 46734412161093) (lf 46734412161093)) (node (lf 8523735119) (lf 1044953870201847820) (lf 8523735119) (lf 8523735119)) (node (lf 3391835) (lf 8560289158177139441734) (lf 3391835) (lf 3391835)))) (node (node (node (lf 1138823) (lf 1116978478823964700) (lf 1138823) (lf 1138823)) (node (lf 10994520702001000833034) (lf 704596) (lf 10994520702001000833034) (lf 10994520702001000833034)) (node (lf 12396644405983100600336) (lf 999876090942701580) (lf 12396644405983100600336) (lf 12396644405983100600336)) (node (lf 9445854497302812360920) (lf 765696601867157530) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 6346382602072256233604) (lf 102258474139659) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 106114751766673) (lf 1116998268757737524) (lf 106114751766673) (lf 106114751766673)) (node (lf 140202699612319) (lf 747672307484590088) (lf 140202699612319) (lf 140202699612319)) (node (lf 3293453) (lf 909828290805055524) (lf 3293453) (lf 3293453))) (node (node (lf 1237015) (lf 123151745466379) (lf 1237015) (lf 1237015)) (node (lf 96111964126363120197550110) (lf 123151745450038) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 135805189808295) (lf 7010456379322219577356) (lf 135805189808295) (lf 135805189808295)) (node (lf 3391803) (lf 7453376415266868084784) (lf 3391803) (lf 3391803))) (node (node (lf 4228128799) (lf 11543429164) (lf 4228128799) (lf 4228128799)) (node (lf 56630151012419) (lf 125351037141064) (lf 56630151012419) (lf 56630151012419)) (node (lf 909361) (lf 891797398547382298) (lf 909361) (lf 909361)) (lf 3457381))) (node (node (node (lf 4630618117) (lf 688139) (lf 4630618117) (lf 4630618117)) (node (lf 11068532859376786292772) (lf 126458870415456) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 65426780905495) (lf 909817292534661156) (lf 65426780905495) (lf 65426780905495)) (node (lf 1810621) (lf 8191147086930162090010) (lf 1810621) (lf 1810621))) (node (node (lf 1302673) (lf 102259682131979) (lf 1302673) (lf 1302673)) (node (lf 169332575739954) (lf 126450682986548) (lf 169332575739954) (lf 169332575739954)) (node (lf 1859683) (lf 855785093397463048) (lf 1859683) (lf 1859683)) (node (lf 3277083) (lf 7453277330577507614758) (lf 3277083) (lf 3277083))) (node (node (lf 101715094462601) (lf 1144050654123114616) (lf 101715094462601) (lf 101715094462601)) (node (lf 1144019321196232862) (lf 864793388137316410) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 136355080093924) (lf 8781397853597086302220) (lf 136355080093924) (lf 136355080093924)) (node (lf 3547567) (lf 1071964475802632260) (lf 3547567) (lf 3547567))) (node (node (lf 53328528777241) (lf 15435874356) (lf 53328528777241) (lf 53328528777241)) (node (lf 57729259986953) (lf 139646433132620) (lf 57729259986953) (lf 57729259986953)) (node (lf 111830139851395718072385586) (lf 792727002838073386) (lf 111830139851395718072385586) (lf 111830139851395718072385586)) (lf 3375481))) (node (node (node (lf 1237127) (lf 837764092583575563) (lf 1237127) (lf 1237127)) (node (lf 8707655931444491223180) (lf 981879282806997036) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 122610379350219) (lf 134705745166440) (lf 122610379350219) (lf 122610379350219)) (node (lf 1153061708313116862) (lf 1044931877552914464) (lf 1153061708313116862) (lf 1153061708313116862))) (node (node (lf 3288473613) (lf 5100863499) (lf 3288473613) (lf 3288473613)) (node (lf 136352328261784) (lf 102259413696566) (lf 136352328261784) (lf 136352328261784)) (node (lf 107598678076773038304280644) (lf 8560181037701221892104) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3162407) (lf 972886382303821862) (lf 3162407) (lf 3162407))) (node (node (lf 85232590831888008332066826) (lf 774702703892070424) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 1153027620096901296) (lf 8486529196882861523002) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 129757540335786) (lf 7305766414088694906892) (lf 129757540335786) (lf 129757540335786)) (node (lf 3539277) (lf 972885284402790462) (lf 3539277) (lf 3539277))) (node (node (lf 15235063971) (lf 12482871354) (lf 15235063971) (lf 15235063971)) (node (lf 42336231399437) (lf 139646433149012) (lf 42336231399437) (lf 42336231399437)) (node (lf 2040053) (lf 118760544567366) (lf 2040053) (lf 2040053)) (lf 3359103)))) (node (node (node (node (lf 155659) (lf 85765531074571) (lf 155659) (lf 155659)) (node (lf 10847144912193109417990) (lf 15301640264) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 16040714439) (lf 9371972933313251541088) (lf 16040714439) (lf 16040714439)) (node (lf 206716307161204) (lf 1044936278686892054) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 1400971) (lf 5100699659) (lf 1400971) (lf 1400971)) (node (lf 12819226795) (lf 139646432886836) (lf 12819226795) (lf 12819226795)) (node (lf 69825498701911) (lf 882786899952435208) (lf 69825498701911) (lf 69825498701911)) (node (lf 3547567) (lf 1071984262045827104) (lf 3547567) (lf 3547567))) (node (node (lf 12013723795) (lf 136348770959436) (lf 12013723795) (lf 12013723795)) (node (lf 12685107373) (lf 125351037042742) (lf 12685107373) (lf 12685107373)) (node (lf 128108608643239) (lf 1071938084570775564) (lf 128108608643239) (lf 128108608643239)) (node (lf 3309873) (lf 8191264189316566958122) (lf 3309873) (lf 3309873))) (node (node (lf 121506572230797) (lf 774704903586414620) (lf 121506572230797) (lf 121506572230797)) (node (lf 97926090784102505085681668) (lf 9372062987713613070400) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 16040911055) (lf 82473304457238) (lf 16040911055) (lf 16040911055)) (node (lf 3162463) (lf 1071984269159415912) (lf 3162463) (lf 3162463)))) (node (node (node (lf 1204363) (lf 442379) (lf 1204363) (lf 1204363)) (node (lf 12550774955) (lf 16643981396) (lf 12550774955) (lf 12550774955)) (node (lf 6107619411) (lf 111060607475786) (lf 6107619411) (lf 6107619411)) (node (lf 9445854496202495295672) (lf 7453223280784909303834) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 774704907278172292) (lf 5637586955) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 864788446912544912) (lf 5771952180) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 9371954918371161129118) (lf 828753600028393480) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 3244303) (lf 7305793448880598712356) (lf 3244303) (lf 3244303))) (node (node (lf 84023517546408279781031942) (lf 139646433148939) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 106115691405487) (lf 119852807929910) (lf 106115691405487) (lf 106115691405487)) (node (lf 9076843046387410583718) (lf 792710503452639244) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3522875) (lf 8560199074089963962416) (lf 3522875) (lf 3522875))) (node (node (lf 6375596059) (lf 136350985551916) (lf 6375596059) (lf 6375596059)) (node (lf 98531217821735768226848774) (lf 136347495612488) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 1657385143260479536) (lf 12349243424) (lf 1657385143260479536) (lf 1657385143260479536)) (lf 3244399))) (node (node (node (lf 13221568645) (lf 14630871130) (lf 13221568645) (lf 13221568645)) (node (lf 97318390292645) (lf 136354743648356) (lf 97318390292645) (lf 97318390292645)) (node (lf 136904298930329) (lf 101166210834470) (lf 136904298930329) (lf 136904298930329)) (node (lf 14093884496544902529118) (lf 7453340374375221149722) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 1433739) (lf 981886979388424203) (lf 1433739) (lf 1433739)) (node (lf 34638307581975) (lf 125351037157428) (lf 34638307581975) (lf 34638307581975)) (node (lf 1876195) (lf 118759604944904) (lf 1876195) (lf 1876195)) (node (lf 3391773) (lf 909828290939273254) (lf 3391773) (lf 3391773))) (node (node (lf 119307280490633) (lf 702645110390882328) (lf 119307280490633) (lf 119307280490633)) (node (lf 175926223028256) (lf 8486367067296275890234) (lf 175926223028256) (lf 175926223028256)) (node (lf 16644907236) (lf 7453250294686092181516) (lf 16644907236) (lf 16644907236)) (node (lf 3211591) (lf 1044943977549987910) (lf 3211591) (lf 3211591))) (node (node (lf 87046201075363972919820304) (lf 12885426230) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 7047028745) (lf 1008926169741606988) (lf 7047028745) (lf 7047028745)) (node (lf 2007219) (lf 118759068172336) (lf 2007219) (lf 2007219)) (lf 3473785))) (node (node (node (lf 9739988966106397196292) (lf 94563637493771) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 1433647) (lf 94563637755948) (lf 1433647) (lf 1433647)) (node (lf 122610245066907) (lf 909831586588475454) (lf 122610245066907) (lf 122610245066907)) (node (lf 17249067201) (lf 111063023042592) (lf 17249067201) (lf 17249067201))) (node (node (lf 139273) (lf 119852807815179) (lf 139273) (lf 139273)) (node (lf 11585104751532957909034) (lf 981886979388424246) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 128108474425541) (lf 1044953869933412360) (lf 128108474425541) (lf 128108474425541)) (node (lf 3309863) (lf 8560199068592405823526) (lf 3309863) (lf 3309863))) (node (node (lf 120407194837147) (lf 83568521445400) (lf 120407194837147) (lf 120407194837147)) (node (lf 5033746499) (lf 105558217130048) (lf 5033746499) (lf 5033746499)) (node (lf 893005) (lf 7453367388276404027404) (lf 893005) (lf 893005)) (node (lf 3260753) (lf 8781541996272953114686) (lf 3260753) (lf 3260753))) (node (node (lf 12013887651) (lf 126456320278586) (lf 12013887651) (lf 12013887651)) (node (lf 12249124496039062568972) (lf 1026943867054456916) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 8121147495) (lf 1071967771921596490) (lf 8121147495) (lf 8121147495)) (lf 3506559)))) (node (node (node (node (lf 548883) (lf 85767007469579) (lf 548883) (lf 548883)) (node (lf 126455045701766) (lf 688204) (lf 126455045701766) (lf 126455045701766)) (node (lf 647245) (lf 909801899774525448) (lf 647245) (lf 647245)) (node (lf 141303956299961) (lf 8560172038198548529174) (lf 141303956299961) (lf 141303956299961))) (node (node (lf 42334217805837) (lf 5771788299) (lf 42334217805837) (lf 42334217805837)) (node (lf 16040583343) (lf 1026922976333217844) (lf 16040583343) (lf 16040583343)) (node (lf 105784551419033653416149022) (lf 1044916486538067976) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3227913) (lf 7453250307880231714852) (lf 3227913) (lf 3227913))) (node (node (lf 7748434236364146507923) (lf 119852807913483) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12684992669) (lf 5771984950) (lf 12684992669) (lf 12684992669)) (node (lf 135805324288199) (lf 7453160222693544607756) (lf 135805324288199) (lf 135805324288199)) (node (lf 3473717) (lf 909828291610361904) (lf 3473717) (lf 3473717))) (node (node (lf 990878240020267148) (lf 864776895194464284) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 125357547602052) (lf 123151745384520) (lf 125357547602052) (lf 125357547602052)) (node (lf 140203773452495) (lf 909809598033641494) (lf 140203773452495) (lf 140203773452495)) (lf 3342687))) (node (node (node (lf 1597587) (lf 12885426187) (lf 1597587) (lf 1597587)) (node (lf 1417261) (lf 15435874390) (lf 1417261) (lf 1417261)) (node (lf 119860928987282) (lf 118757323137046) (lf 119860928987282) (lf 119860928987282)) (node (lf 1007725) (lf 6494019610548032061466) (lf 1007725) (lf 1007725))) (node (node (lf 253963) (lf 119852807667723) (lf 253963) (lf 253963)) (node (lf 3691421747) (lf 139646433034292) (lf 3691421747) (lf 3691421747)) (node (lf 6510338081) (lf 7453232278088559411208) (lf 6510338081) (lf 6510338081)) (node (lf 3162391) (lf 7453376408669798318116) (lf 3162391) (lf 3162391))) (node (node (lf 86871620378758) (lf 1144034160575987723) (lf 86871620378758) (lf 86871620378758)) (node (lf 140200686117023) (lf 136347495612470) (lf 140200686117023) (lf 140200686117023)) (node (lf 7047274597) (lf 7453223273088327909388) (lf 7047274597) (lf 7047274597)) (node (lf 3309887) (lf 909831590682116158) (lf 3309887) (lf 3309887))) (node (node (lf 10671579287) (lf 12885426228) (lf 10671579287) (lf 10671579287)) (node (lf 126457193447558) (lf 1117012562409111624) (lf 126457193447558) (lf 126457193447558)) (node (lf 974931) (lf 111060607123488) (lf 974931) (lf 974931)) (lf 3441009))) (node (node (node (lf 11074183301) (lf 16643981323) (lf 11074183301) (lf 11074183301)) (node (lf 95119232770189) (lf 864785690750517292) (lf 95119232770189) (lf 95119232770189)) (node (lf 1794139) (lf 909820591069544490) (lf 1794139) (lf 1794139)) (node (lf 141304358887615) (lf 1044953871141371930) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 1695879) (lf 105557948629003) (lf 1695879) (lf 1695879)) (node (lf 11437512784544503578646) (lf 1035947767908483124) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 15504007363) (lf 7453340364479616499720) (lf 15504007363) (lf 15504007363)) (node (lf 3522845) (lf 1071957877524906022) (lf 3522845) (lf 3522845))) (node (node (lf 972861642219094152) (lf 102264782405656) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 106115691389105) (lf 981886979388571706) (lf 106115691389105) (lf 106115691389105)) (node (lf 15906463915) (lf 828759097855049740) (lf 15906463915) (lf 15906463915)) (node (lf 3342663) (lf 1044946176573243466) (lf 3342663) (lf 3342663))) (node (node (lf 2885984291) (lf 704566) (lf 2885984291) (lf 2885984291)) (node (lf 12175256455500821782538) (lf 1144034160575987788) (lf 12175256455500821782538) (lf 12175256455500821782538)) (node (lf 1859795) (lf 111063023648842) (lf 1859795) (lf 1859795)) (lf 3219847))) (node (node (node (lf 84122371432581) (lf 981879286095626284) (lf 84122371432581) (lf 84122371432581)) (node (lf 7449485359) (lf 1026915279751970860) (lf 7449485359) (lf 7449485359)) (node (lf 999920078253867162) (lf 118760544362566) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 1157564758855778496) (lf 909831583300042784) (lf 1157564758855778496) (lf 1157564758855778496))) (node (node (lf 9731940489) (lf 139647037456456) (lf 9731940489) (lf 9731940489)) (node (lf 94905178124557991190806554) (lf 1116994970222805046) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 9003074085041039229124) (lf 738671712144752652) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3260715) (lf 8781650069469870669862) (lf 3260715) (lf 3260715))) (node (node (lf 120409073868947) (lf 10469408796) (lf 120409073868947) (lf 120409073868947)) (node (lf 15235326147) (lf 1026926274868248640) (lf 15235326147) (lf 15235326147)) (node (lf 7315497005) (lf 7453376395475658784780) (lf 7315497005) (lf 7315497005)) (node (lf 3424597) (lf 1044953873557291070) (lf 3424597) (lf 3424597))) (node (node (lf 10773132750418740527108) (lf 12885590080) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 778319) (lf 1008926169741606998) (lf 778319) (lf 778319)) (node (lf 8523800663) (lf 7453223278585886048278) (lf 8523800663) (lf 8523800663)) (lf 10201653272)))) (node (node (node (node (lf 1138821) (lf 85771235803164) (lf 1138821) (lf 1138821)) (node (lf 32438747504683) (lf 15301640268) (lf 32438747504683) (lf 32438747504683)) (node (lf 6510190665) (lf 909804098395127820) (lf 6510190665) (lf 6510190665)) (node (lf 141303956185305) (lf 972888580253368342) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 81000834017453136398098442) (lf 123154631229492) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 4362477613) (lf 105558888153140) (lf 4362477613) (lf 4362477613)) (node (lf 123710025195679) (lf 6125012661583527231496) (lf 123710025195679) (lf 123710025195679)) (node (lf 3178765) (lf 972874287541518372) (lf 3178765) (lf 3178765))) (node (node (lf 85772108734610) (lf 136348770959444) (lf 85772108734610) (lf 85772108734610)) (node (lf 69823350956091) (lf 126450682921014) (lf 69823350956091) (lf 69823350956091)) (node (lf 131407143526567) (lf 6051225687487578062860) (lf 131407143526567) (lf 131407143526567)) (node (lf 3408183) (lf 8560145030894435418160) (lf 3408183) (lf 3408183))) (node (node (lf 990895282651824268) (lf 11543167020) (lf 990895282651824268) (lf 990895282651824268)) (node (lf 1630279) (lf 139646433067080) (lf 1630279) (lf 1630279)) (node (lf 909421) (lf 765696608980779034) (lf 909421) (lf 909421)) (lf 3539297))) (node (node (node (lf 872488965) (lf 1138760) (lf 872488965) (lf 872488965)) (node (lf 24741897609229) (lf 125358956118106) (lf 24741897609229) (lf 24741897609229)) (node (lf 52232641470535) (lf 12349038624) (lf 52232641470535) (lf 52232641470535)) (node (lf 2105533) (lf 7453250302382673575962) (lf 2105533) (lf 2105533))) (node (node (lf 647215) (lf 139646432886795) (lf 647215) (lf 647215)) (node (lf 12550824099) (lf 136347495530548) (lf 12550824099) (lf 12550824099)) (node (lf 1153045214564942040) (lf 7453250292487068925960) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3408153) (lf 8560199067492894195748) (lf 3408153) (lf 3408153))) (node (node (lf 153933305790472) (lf 1035953267949748324) (lf 153933305790472) (lf 153933305790472)) (node (lf 1144019871287689390) (lf 1144039658134208566) (lf 1144019871287689390) (lf 1144019871287689390)) (node (lf 7047258185) (lf 7305658327697637818380) (lf 7047258185) (lf 7047258185)) (node (lf 3440961) (lf 891820490707484740) (lf 3440961) (lf 3440961))) (node (node (lf 14966579351) (lf 704564) (lf 14966579351) (lf 14966579351)) (node (lf 57729259987013) (lf 1117015860944044104) (lf 57729259987013) (lf 57729259987013)) (node (lf 1007667) (lf 792723704303190052) (lf 1007667) (lf 1007667)) (lf 3391859))) (node (node (node (lf 188423) (lf 94561490010123) (lf 188423) (lf 188423)) (node (lf 103915460010125) (lf 837764092583657516) (lf 103915460010125) (lf 103915460010125)) (node (lf 12765696389844703002650) (lf 111063023394890) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 140203773386943) (lf 909818389160312864) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 7600842271574581133446) (lf 1008911876090232843) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 16644571321) (lf 1144039658134208564) (lf 16644571321) (lf 16644571321)) (node (lf 1876069) (lf 8560172030501967134728) (lf 1876069) (lf 1876069)) (node (lf 3277089) (lf 8781505954281794551846) (lf 3277089) (lf 3277089))) (node (node (lf 50031738724379) (lf 10201235480) (lf 50031738724379) (lf 50031738724379)) (node (lf 869299194305118384) (lf 1035930175722389562) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 15235375275) (lf 909828289194442764) (lf 15235375275) (lf 15235375275)) (node (lf 3342667) (lf 130856380727406) (lf 3342667) (lf 3342667))) (node (node (lf 6644129827) (lf 16643981366) (lf 6644129827) (lf 6644129827)) (node (lf 14698504387) (lf 1144050653250650188) (lf 14698504387) (lf 14698504387)) (node (lf 991349) (lf 909831588266197054) (lf 991349) (lf 991349)) (lf 3441021))) (node (node (node (lf 83572548509830) (lf 1035922481624170540) (lf 83572548509830) (lf 83572548509830)) (node (lf 4228243495) (lf 1026915279752052780) (lf 4228243495) (lf 4228243495)) (node (lf 15101305051) (lf 666609719791681544) (lf 15101305051) (lf 15101305051)) (node (lf 3227907) (lf 909835981346619424) (lf 3227907) (lf 3227907))) (node (node (lf 1204243) (lf 5771984907) (lf 1204243) (lf 1204243)) (node (lf 105015911211163) (lf 105558753935414) (lf 105015911211163) (lf 105015911211163)) (node (lf 9003074085041038983332) (lf 101165003014156) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3440941) (lf 1044936280029069354) (lf 3440941) (lf 3440941))) (node (node (lf 8043618172539877081226) (lf 10469605404) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 14161633475) (lf 981890277923520576) (lf 14161633475) (lf 14161633475)) (node (lf 1957999) (lf 972888579582279692) (lf 1957999) (lf 1957999)) (node (lf 3408215) (lf 972888583340376132) (lf 3408215) (lf 3408215))) (node (node (lf 94569074278532) (lf 126456722931776) (lf 94569074278532) (lf 94569074278532)) (node (lf 7449731147) (lf 1117015860944044118) (lf 7449731147) (lf 7449731147)) (node (lf 7986667575) (lf 972868789043773462) (lf 7986667575) (lf 7986667575)) (lf 83572212531224))))) (node (node (node (node (node (lf 286725) (lf 10470121500) (lf 286725) (lf 286725)) (node (lf 1368103) (lf 704584) (lf 1368103) (lf 1368103)) (node (lf 14966972619) (lf 8412724223781565628506) (lf 14966972619) (lf 14966972619)) (node (lf 2039929) (lf 909828289865531414) (lf 2039929) (lf 2039929))) (node (node (lf 614411) (lf 102258474123275) (lf 614411) (lf 614411)) (node (lf 12819243183) (lf 5771804724) (lf 12819243183) (lf 12819243183)) (node (lf 53332690034775) (lf 81372987523080) (lf 53332690034775) (lf 53332690034775)) (node (lf 3449251) (lf 122060286967840) (lf 3449251) (lf 3449251))) (node (node (lf 12013707411) (lf 125351037075467) (lf 12013707411) (lf 12013707411)) (node (lf 846779546229620890) (lf 5637734454) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 56631493189671) (lf 118757189058572) (lf 56631493189671) (lf 56631493189671)) (node (lf 3211569) (lf 7453376411968333201450) (lf 3211569) (lf 3211569))) (node (node (lf 86322065875085) (lf 139648446742556) (lf 86322065875085) (lf 86322065875085)) (node (lf 55530505183301) (lf 8486529200181396406336) (lf 55530505183301) (lf 55530505183301)) (node (lf 8523735087) (lf 8781650055176219508748) (lf 8523735087) (lf 8523735087)) (node (lf 3440987) (lf 8781650087062056714310) (lf 3440987) (lf 3440987)))) (node (node (node (lf 1204359) (lf 11543085067) (lf 1204359) (lf 1204359)) (node (lf 10994520702000933650442) (lf 15033172052) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 1728595) (lf 82473305202710) (lf 1728595) (lf 1728595)) (node (lf 9445854497302812360888) (lf 909811792090497050) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 702640716170477700) (lf 102263909990454) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 864788446912544912) (lf 1144019866924613684) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 1144037465621479630) (lf 909801896485847048) (lf 1144037465621479630) (lf 1144037465621479630)) (node (lf 3326221) (lf 118759605174308) (lf 3326221) (lf 3326221))) (node (node (lf 47832447000599) (lf 123154631229526) (lf 47832447000599) (lf 47832447000599)) (node (lf 96114251527134608856825886) (lf 125351037141046) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 9076870068535266394310) (lf 7453178237092054122508) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3440955) (lf 972886382974910512) (lf 3440955) (lf 3440955))) (node (node (lf 6375612447) (lf 119858310889516) (lf 6375612447) (lf 6375612447)) (node (lf 56630687948871) (lf 126450682986568) (lf 56630687948871) (lf 56630687948871)) (node (lf 893033) (lf 909811797056897050) (lf 893033) (lf 893033)) (lf 3506533))) (node (node (node (lf 9463472261) (lf 704523) (lf 9463472261) (lf 9463472261)) (node (lf 11068532859376786292748) (lf 136354475212896) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 12618104422856248672326) (lf 909817292937314340) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 1153055660864929980) (lf 882806692369694746) (lf 1153055660864929980) (lf 1153055660864929980))) (node (node (lf 1433745) (lf 102260219002891) (lf 1433745) (lf 1433745)) (node (lf 169332575739940) (lf 136347495596084) (lf 169332575739940) (lf 169332575739940)) (node (lf 6913040483) (lf 882806691161735176) (lf 6913040483) (lf 6913040483)) (node (lf 3293467) (lf 855785095410728998) (lf 3293467) (lf 3293467))) (node (node (lf 119307280507017) (lf 85772107743256) (lf 119307280507017) (lf 119307280507017)) (node (lf 1581121) (lf 864793388674187322) (lf 1581121) (lf 1581121)) (node (lf 15638249700) (lf 828755799320117260) (lf 15638249700) (lf 15638249700)) (node (lf 3195205) (lf 909835988728627270) (lf 3195205) (lf 3195205))) (node (node (lf 53330676293661) (lf 16643981364) (lf 53330676293661) (lf 53330676293661)) (node (lf 7047028805) (lf 119852807929932) (lf 7047028805) (lf 7047028805)) (node (lf 2023669) (lf 909820593149919274) (lf 2023669) (lf 2023669)) (lf 3408249))) (node (node (node (lf 1368199) (lf 864785690750451723) (lf 1368199) (lf 1368199)) (node (lf 8707709976289488486540) (lf 1026915279751790636) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 122610379350171) (lf 127555697860712) (lf 122610379350171) (lf 122610379350171)) (node (lf 1148553160883421374) (lf 1071953475719790624) (lf 1148553160883421374) (lf 1148553160883421374))) (node (node (lf 139277) (lf 5637734411) (lf 139277) (lf 139277)) (node (lf 1531963) (lf 102259682132022) (lf 1531963) (lf 1531963)) (node (lf 107598678076773038304280612) (lf 972888579313844232) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3211559) (lf 8191246172719034187814) (lf 3211559) (lf 3211559))) (node (node (lf 85232590957989897477251082) (lf 1143997876691959832) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 1597507) (lf 9371972912422530613306) (lf 1597507) (lf 1597507)) (node (lf 130857051963562) (lf 7453340366678639755276) (lf 130857051963562) (lf 130857051963562)) (node (lf 3178833) (lf 7453376422963449479230) (lf 3178833) (lf 3178833))) (node (node (lf 11476983971) (lf 12482936890) (lf 11476983971) (lf 11476983971)) (node (lf 7315497029) (lf 1026940568519524436) (lf 7315497029) (lf 7315497029)) (node (lf 2007269) (lf 118760813002826) (lf 2007269) (lf 2007269)) (lf 3383707)))) (node (node (node (node (lf 286731) (lf 837755296490422283) (lf 286731) (lf 286731)) (node (lf 88859811120685952352403462) (lf 15435874376) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 16040845519) (lf 9372063005305799114848) (lf 16040845519) (lf 16040845519)) (node (lf 206716307144808) (lf 7453340372176197894166) (lf 206716307144808) (lf 206716307144808))) (node (node (lf 1663115) (lf 9328754740) (lf 1663115) (lf 1663115)) (node (lf 16040452267) (lf 864793387331960884) (lf 16040452267) (lf 16040452267)) (node (lf 52232909938767) (lf 891794099207192584) (lf 52232909938767) (lf 52232909938767)) (node (lf 3383707) (lf 828753601907441700) (lf 3383707) (lf 3383707))) (node (node (lf 14161207443) (lf 139646433067019) (lf 14161207443) (lf 14161207443)) (node (lf 12685107357) (lf 126450682888246) (lf 12685107357) (lf 12685107357)) (node (lf 135805726957799) (lf 6272568601973985820684) (lf 135805726957799) (lf 135805726957799)) (node (lf 3375413) (lf 8560199070791429079082) (lf 3375413) (lf 3375413))) (node (node (lf 103914386137229) (lf 85767678754844) (lf 103914386137229) (lf 103914386137229)) (node (lf 97926681079912863791333380) (lf 5637767240) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 16040911023) (lf 765694409957523478) (lf 16040911023) (lf 16040911023)) (node (lf 3244383) (lf 8781695136252470034526) (lf 3244383) (lf 3244383)))) (node (node (node (lf 1335435) (lf 1138742) (lf 1335435) (lf 1335435)) (node (lf 11745452195) (lf 17046683732) (lf 11745452195) (lf 11745452195)) (node (lf 5839151171) (lf 909809595953266710) (lf 5839151171) (lf 5839151171)) (node (lf 1040507) (lf 6272640667264605274138) (lf 1040507) (lf 1040507))) (node (node (lf 139275) (lf 9328820278) (lf 139275) (lf 139275)) (node (lf 105564995960976) (lf 123151745351732) (lf 105564995960976) (lf 105564995960976)) (node (lf 1144037465621381278) (lf 7010510420318724866056) (lf 1144037465621381278) (lf 1144037465621381278)) (node (lf 3260687) (lf 7453367401470543560740) (lf 3260687) (lf 3260687))) (node (node (lf 711652314142883974) (lf 1008926169741606923) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 106115691405471) (lf 123151745466422) (lf 106115691405471) (lf 106115691405471)) (node (lf 9076870068535266164902) (lf 909804095509102604) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3211583) (lf 999917876343980080) (lf 3211583) (lf 3211583))) (node (node (lf 4228112407) (lf 139649520484396) (lf 4228112407) (lf 4228112407)) (node (lf 98531217821735768159698950) (lf 139646433149000) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 958547) (lf 104463537258528) (lf 958547) (lf 958547)) (lf 3285391))) (node (node (node (lf 10000375941) (lf 15301959780) (lf 10000375941) (lf 10000375941)) (node (lf 97318390292621) (lf 139653278580836) (lf 97318390292621) (lf 97318390292621)) (node (lf 16644833497) (lf 909818392046288934) (lf 16644833497) (lf 16644833497)) (node (lf 14093884496544902529086) (lf 7453376403172240179226) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 1695883) (lf 1026922976333217803) (lf 1695883) (lf 1695883)) (node (lf 65425170161687) (lf 126450683002932) (lf 65425170161687) (lf 65425170161687)) (node (lf 15369789635) (lf 999900281473581064) (lf 15369789635) (lf 15369789635)) (node (lf 3440925) (lf 118759605190694) (lf 3440925) (lf 3440925))) (node (node (lf 119309428007061) (lf 702645110525100056) (lf 119309428007061) (lf 119309428007061)) (node (lf 175926222913568) (lf 9150449853951027707962) (lf 175926222913568) (lf 175926222913568)) (node (lf 16040960227) (lf 8191120057635816423436) (lf 16040960227) (lf 16040960227)) (node (lf 3227975) (lf 1071965575314260038) (lf 3227975) (lf 3227975))) (node (node (lf 87046201075363972919787536) (lf 589878) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 1663051) (lf 1026940568519524428) (lf 1663051) (lf 1663051)) (node (lf 2023651) (lf 104465953882174) (lf 2023651) (lf 2023651)) (lf 3506553))) (node (node (node (lf 79791760533807327459983364) (lf 94567328809004) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 3288719403) (lf 94563771973676) (lf 3288719403) (lf 3288719403)) (node (lf 122610245001371) (lf 118760007491646) (lf 122610245001371) (lf 122610245001371)) (node (lf 17249018081) (lf 14497021984) (lf 17249018081) (lf 17249018081))) (node (node (lf 3288604689) (lf 123151745351691) (lf 3288604689) (lf 3288604689)) (node (lf 11585104751532957909018) (lf 1008908577555300406) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 128108474425509) (lf 675621317361451020) (lf 128108474425509) (lf 128108474425509)) (node (lf 3162411) (lf 8781559997477323096102) (lf 3162411) (lf 3162411))) (node (node (lf 102814874558611) (lf 1008889885857742872) (lf 102814874558611) (lf 102814874558611)) (node (lf 13356277955) (lf 1026926274868215872) (lf 13356277955) (lf 13356277955)) (node (lf 892973) (lf 972885281047347212) (lf 892973) (lf 892973)) (node (lf 3342673) (lf 972888582937722942) (lf 3342673) (lf 3342673))) (node (node (lf 15235113123) (lf 139650460008506) (lf 15235113123) (lf 15235113123)) (node (lf 1695823) (lf 1035953265466703956) (lf 1695823) (lf 1695823)) (node (lf 8121147479) (lf 7453178242589612261398) (lf 8121147479) (lf 8121147479)) (lf 3539327)))) (node (node (node (node (lf 548899) (lf 85767544340491) (lf 548899) (lf 548899)) (node (lf 126455515504774) (lf 704588) (lf 126455515504774) (lf 126455515504774)) (node (lf 6510207049) (lf 81373256654860) (lf 6510207049) (lf 6510207049)) (node (lf 136905775456473) (lf 7453376400973216923670) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 80999653353768227677749252) (lf 9328836660) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 1450033) (lf 1035930175722176564) (lf 1450033) (lf 1450033)) (node (lf 105785658228184424664121374) (lf 6124994647185017716744) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3260681) (lf 828759099465662500) (lf 3260681) (lf 3260681))) (node (node (lf 86321931657349) (lf 123151745449995) (lf 86321931657349) (lf 86321931657349)) (node (lf 1564735) (lf 119852807847990) (lf 1564735) (lf 1564735)) (node (lf 135805324288167) (lf 972859992279531532) (lf 135805324288167) (lf 135805324288167)) (node (lf 3506485) (lf 118759605272624) (lf 3506485) (lf 3506485))) (node (node (lf 990895282651873428) (lf 85767007830044) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 125357547602052) (lf 125351037075528) (lf 125357547602052) (lf 125357547602052)) (node (lf 140203773452463) (lf 118757323341846) (lf 140203773452463) (lf 140203773452463)) (lf 3408225))) (node (node (node (lf 1597603) (lf 12886040640) (lf 1597603) (lf 1597603)) (node (lf 26941055131685) (lf 16643981398) (lf 26941055131685) (lf 26941055131685)) (node (lf 1531287650685304900) (lf 765696606900404250) (lf 1531287650685304900) (lf 1531287650685304900)) (node (lf 208915397509228) (lf 7010528444612839030810) (lf 208915397509228) (lf 208915397509228))) (node (node (lf 385035) (lf 123151745204235) (lf 385035) (lf 385035)) (node (lf 3959857203) (lf 5637767220) (lf 3959857203) (lf 3959857203)) (node (lf 193520556818464) (lf 8191102041038283653128) (lf 193520556818464) (lf 193520556818464)) (node (lf 3227927) (lf 972886382169604132) (lf 3227927) (lf 3227927))) (node (node (lf 86871553228934) (lf 1026943867054456843) (lf 86871553228934) (lf 86871553228934)) (node (lf 140200551866543) (lf 139646433148982) (lf 140200551866543) (lf 140200551866543)) (node (lf 8121032807) (lf 972867688861040652) (lf 8121032807) (lf 8121032807)) (node (lf 3350935) (lf 118760007991358) (lf 3350935) (lf 3350935))) (node (node (lf 12819095707) (lf 589876) (lf 12819095707) (lf 12819095707)) (node (lf 126457663250566) (lf 1144034160575987784) (lf 126457663250566) (lf 126457663250566)) (node (lf 974899) (lf 14496727072) (lf 974899) (lf 974899)) (lf 3457393))) (node (node (node (lf 13221666949) (lf 16644137080) (lf 13221666949) (lf 13221666949)) (node (lf 97318390243469) (lf 94563637559340) (lf 97318390243469) (lf 97318390243469)) (node (lf 52232909905947) (lf 909820591472197674) (lf 52232909905947) (lf 52232909905947)) (node (lf 140204310388959) (lf 8781650062872800903194) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 1433759) (lf 105558217064459) (lf 1433759) (lf 1433759)) (node (lf 11437512780695877238806) (lf 1144034160575987764) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 15504007331) (lf 7305793433487435923464) (lf 15504007331) (lf 15504007331)) (node (lf 3178785) (lf 7305766428382346068006) (lf 3178785) (lf 3178785))) (node (node (lf 972878684850667656) (lf 105563317338136) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 141300197744825) (lf 1026922976333365306) (lf 141300197744825) (lf 141300197744825)) (node (lf 16040878283) (lf 7453277316283856453644) (lf 16040878283) (lf 16040878283)) (node (lf 3162443) (lf 1071967774337515594) (lf 3162443) (lf 3162443))) (node (node (lf 6644080675) (lf 15033172022) (lf 6644080675) (lf 6644080675)) (node (lf 12175256455500754599946) (lf 1026943867054456908) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 1859763) (lf 14497022100) (lf 1859763) (lf 1859763)) (lf 3375485))) (node (node (node (lf 684626317392527492) (lf 1008900880973791243) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 3154468903) (lf 1035922479140929580) (lf 3154468903) (lf 3154468903)) (node (lf 999920078253801626) (lf 1103509465611436106) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 3162371) (lf 118760006991904) (lf 3162371) (lf 3162371))) (node (node (lf 11879456909) (lf 139646433034251) (lf 11879456909) (lf 11879456909)) (node (lf 105016045559963) (lf 1144016568389681206) (lf 105016045559963) (lf 105016045559963)) (node (lf 9003074085041039229092) (lf 747678911399510028) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3309867) (lf 828759099868315690) (lf 3309867) (lf 3309867))) (node (node (lf 6862900449933387776138) (lf 10469425180) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 13624729795) (lf 1116998268757835840) (lf 13624729795) (lf 13624729795)) (node (lf 1941733) (lf 8191246158425383026700) (lf 1941733) (lf 1941733)) (node (lf 3490133) (lf 8781695118660283990078) (lf 3490133) (lf 3490133))) (node (node (lf 10773348923200854310916) (lf 12885606464) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 909391) (lf 1026940568519524438) (lf 909391) (lf 909391)) (node (lf 8523800631) (lf 972867689532129302) (lf 8523800631) (lf 8523800631)) (lf 774702708119928856)))) (node (node (node (node (lf 1204357) (lf 1008892084880637963) (lf 1204357) (lf 1204357)) (node (lf 32438613270563) (lf 15435874380) (lf 32438613270563) (lf 32438613270563)) (node (lf 630857) (lf 1103492968776024076) (lf 630857) (lf 630857)) (node (lf 141303956185273) (lf 8191264178321450680342) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 95117487743109) (lf 125351036878859) (lf 95117487743109) (lf 95117487743109)) (node (lf 4362477585) (lf 981890277923356724) (lf 4362477585) (lf 4362477585)) (node (lf 140202833862863) (lf 828747002958528520) (lf 140202833862863) (lf 140202833862863)) (node (lf 3195149) (lf 8560081973902582349860) (lf 3195149) (lf 3195149))) (node (node (lf 83572884127876) (lf 139646433132555) (lf 83572884127876) (lf 83572884127876)) (node (lf 69823350956087) (lf 136347495530550) (lf 69823350956087) (lf 69823350956087)) (node (lf 135805726941383) (lf 6272586616372495335436) (lf 135805726941383) (lf 135805726941383)) (node (lf 3424567) (lf 7305793455477668479024) (lf 3424567) (lf 3424567))) (node (node (lf 1302559) (lf 105564659515436) (lf 1302559) (lf 1302559)) (node (lf 43435608825923) (lf 5772050504) (lf 43435608825923) (lf 43435608825923)) (node (lf 7449976881) (lf 101165405732890) (lf 7449976881) (lf 7449976881)) (lf 3375461))) (node (node (node (lf 2483101701) (lf 622599) (lf 2483101701) (lf 2483101701)) (node (lf 59926403964941) (lf 136354072559706) (lf 59926403964941) (lf 59926403964941)) (node (lf 52232641470487) (lf 111058526748704) (lf 52232641470487) (lf 52232641470487)) (node (lf 2007277) (lf 8191120065332397817882) (lf 2007277) (lf 2007277))) (node (node (lf 81605370723245044590002182) (lf 864793387331960843) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 12550824083) (lf 139646433067060) (lf 12550824083) (lf 12550824083)) (node (lf 140752589668572) (lf 972870987127537672) (lf 140752589668572) (lf 140752589668572)) (node (lf 3162395) (lf 828755801064947750) (lf 3162395) (lf 3162395))) (node (node (lf 84122774184073) (lf 1117018061242564708) (lf 84122774184073) (lf 84122774184073)) (node (lf 1144019871287689374) (lf 1144040757645852726) (lf 1144019871287689374) (lf 1144019871287689374)) (node (lf 8121032777) (lf 7453232280287582666764) (lf 8121032777) (lf 8121032777)) (node (lf 3473729) (lf 909834889216999492) (lf 3473729) (lf 3473729))) (node (node (lf 14966841503) (lf 14630469684) (lf 14966841503) (lf 14966841503)) (node (lf 40136939708425) (lf 1144037459110920264) (lf 40136939708425) (lf 40136939708425)) (node (lf 811091) (lf 909817294615035940) (lf 811091) (lf 811091)) (lf 3424627))) (node (node (node (lf 319495) (lf 94567328546860) (lf 319495) (lf 319495)) (node (lf 130303739076749) (lf 94563100704812) (lf 130303739076749) (lf 130303739076749)) (node (lf 12765696389844702937114) (lf 111063023444042) (lf 12765696389844702937114) (lf 12765696389844702937114)) (node (lf 1153061708850118878) (lf 909820588183601184) (lf 1153061708850118878) (lf 1153061708850118878))) (node (node (lf 1187857) (lf 1026926274868150283) (lf 1187857) (lf 1187857)) (node (lf 136352328261784) (lf 1144040757645852724) (lf 136352328261784) (lf 136352328261784)) (node (lf 55531981545509) (lf 7453376393276635529224) (lf 55531981545509) (lf 55531981545509)) (node (lf 3326241) (lf 7453367402570055188518) (lf 3326241) (lf 3326241))) (node (node (lf 32437673615379) (lf 10201251864) (lf 32437673615379) (lf 32437673615379)) (node (lf 1153027620231151800) (lf 1144016568389910586) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 130857723248842) (lf 118759604977676) (lf 130857723248842) (lf 130857723248842)) (node (lf 3391821) (lf 1044957171689521246) (lf 3391821) (lf 3391821))) (node (node (lf 11208532131) (lf 17046683702) (lf 11208532131) (lf 11208532131)) (node (lf 981897982089117834) (lf 123151745466452) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 958565) (lf 891820488291565636) (lf 958565) (lf 958565)) (lf 3473789))) (node (node (node (lf 1138699) (lf 1116987274916986924) (lf 1138699) (lf 1138699)) (node (lf 7449468967) (lf 8265123224305089069100) (lf 7449468967) (lf 7449468967)) (node (lf 14832853149) (lf 6124949611188743929864) (lf 14832853149) (lf 14832853149)) (node (lf 3252619) (lf 118760812396576) (lf 3252619) (lf 3252619))) (node (node (lf 1812127763) (lf 9328836684) (lf 1812127763) (lf 1812127763)) (node (lf 102816351084699) (lf 105558888153142) (lf 102816351084699) (lf 102816351084699)) (node (lf 1892455) (lf 855765302456598540) (lf 1892455) (lf 1892455)) (node (lf 3457325) (lf 7453340383171314171946) (lf 3457325) (lf 3457325))) (node (node (lf 1286173) (lf 10469670940) (lf 1286173) (lf 1286173)) (node (lf 15235375299) (lf 1026926274868314176) (lf 15235375299) (lf 15235375299)) (node (lf 8523735143) (lf 8191264172823892541452) (lf 8523735143) (lf 8523735143)) (node (lf 3424599) (lf 1044953873959944260) (lf 3424599) (lf 3424599))) (node (node (lf 125355869642914) (lf 136352327729216) (lf 125355869642914) (lf 125355869642914)) (node (lf 6375989319) (lf 1144037459110920278) (lf 6375989319) (lf 6375989319)) (node (lf 17114800375) (lf 7453250300183650320406) (lf 17114800375) (lf 17114800375)) (lf 83572212547608))))))
set_option maxRecDepth 524288 in
private def p30128 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1ef63ed87bd0b8944c618e89caa25f0dbc1c9512580b64492896c2e9064944ae8558708a087410c039512981d2449e02d8072a24b00fc0365123827603a4138905380b6422c3c986ed0412004c0039052a117016c34c86bb211541fe83f820ca2431abc399c7af0e65416605f9059039d447e1a3911d846a0a9a834d069054d446e12b82b0a23303fc0d4808505d20b340b190fb21061b0a88bc7930ded4456081911380ca06f409847498f861d22888c1e104cd443e08190bca21b019409947558e6e1d52885c355055d1b9637280bea213014412a910783c207f2882c6ab017d417617480bf20ba058a881c0f7054d440685681c8a1ff016c070809700de43f685586a0a1f703fc094422185d2088287cc4871819433e03390cea1ef0a1c1a050eb81ae43aa87ac085044143362ee90cca1e70c741a550f18fd21c963ed8724a1df420c36d50ed8f5e1bd2875c0c5055d1a9e3b787370d4d0ec61b783b0a1d3015408f50e7812e439637b87930d49438e07b8257054d438614282aea1bf022407b8257213943763e4873c8d031bdc00c87930d01436e12b82aaa1b30a14108460b8c16435e31b87c70fb61f6286ac62305c1421606280d12109434e03290d1820604ca345c68b0eed433e142903c9fff3ffc25b50cd8bd6182a865c7e90f0b1f6c3c250c9a1061bca3e4c7cb0f91431e35880be8ee71f6c3b950c58bc60adc1624fe58dde3f94150509983b21ce684c90468e470d2c39c87228ca317d42468650a1870adc16150c185760c8417750bf81ea1a12820c0c50196410285ec065037604ba85dc22320b702fc82d86f0a1731f4c37750b781ea01da85ac04b1fd942ce06c80db068942c60ec8509041d42be3e186e8a15b1b6c855c7c30d2942a625981cca14f04ec0e450a580ba02fc840812ca1471f9c39150a18bc60b0c818860a8d3f1f5434f4fad8b8a18dc7d687baa13f1a3c328479f9f3a1e7a84ec0510149426e042805f03b2423484cc223212f1b9c84ac7d50de141fe83f86e8a127017c846507b8342060405f80990dcb1aa43e9869c8d0b022402380a48d071d5405f86850d6519e637286ed0cf21a0c348875320f51d3e35680be8cff02fc35486ad0cf219fc348874f20f741ec03850918f861d3a847c6e5211b0764105508b80da0014094508980963ee2843c09705421a7c3ea8706a10b012403b507da0fa02fa841c7c30d6d420635b907f8f861ab283ec6af1fae04a2386c6830e1941ee00483aaa0f301440fe50778fa61ad283ac13900ed41ce02e803f01d204ec838c06d208702fc8218690a0df0a44836c067042141ae3d786c4a0d30d1c0e4504fa09e1b92833c1a9025141963e986e4a0c7018c03b50618faa1b0282fc40709611d2e3e9874aa0bb1b0482dc7d50d55416682186d682f7022c0bd5057868a0a1c1b25055818a0a9a375c14b00ed1ae635c87af0dd5414e094806d20a31ad4827c7d30d21413634186eca097011c03b5049850e03dc15542058dda02fc34186b083ff07fc010820482fb022c0be504783b208220bec10b02f9411615080bf0e0a410e3e986a8a083013c052503f818a031c1a2503d83be08423dbc5ad0d131a243db503b8bd6193c81ccf9f0c1140de034836f076940d6011803703f91f96327868f8fca1a3c3ebc7d70c6d3e8607c82aa8e43022c0be433f8bd63e8219ec33f01ae0cf2346c68d0e4140868108722a06707a40f585da8d171a2c3e75011a0221c8a818c7c70e231f6c38846878f921a1c39e834aa05f17842148438a05b17e41d18446a057036c25750299f9a00e239cc68f0e711e6625b85e108521e643ba8438a04f17dc328471b8fce1c6a3cbc7730fb61e5a812c62f0ca11c4e389834d0d0e1cf2811c7e520431f9c387501f858a3f3e31b8fcf0e2518362ee860ca03b049c16a47bf8f7e171280dc6cf0eeb1f2c3ba50198bfe198280bc7890f361caa80ac7710f071f9c3c150138f0640463f387c4a01f111c806c7710ef71f9c3bd500b8d9e40263e58712a00f17f4802c1270891400e1898646a0030a341194fff8f921f2c3cc4ffd8cd2189a7fdc5f7063e0b4a7fcc5e1085210da7fbc01f1feb00d41c94ff383c607841834ff186620c0a7f7c06301f201da7f6c06300f53fae083811889570ddc2554fe987823382316c66f0c593f9e08c803304053f963e987049fc70c341834fe1818a03242544fdf881606f42544fdd8cda3f6e18886469fb301a41d84fd78f5e1ae27eac50b0a2a176a7e9c0cf01aa00e2275c56b0bbe13ac7e8c6370f463f3e3e587dc9f9b078c0f285da9f9701a420283b09f9317fc2534fc7881e03727e2c6010c553f0e01a81208f1b1f4c3c64fc18206046a7dfc5e50c593ef62f285ff0c513eee03180f900f13ee603180789f6f10943a587d30ecd3ed614485988957023c20283de876701a41b783b2894f12ac06c84a69f6718dc1a587d90fb61cea7d8c45b1f5f18dc3c18fad8fce1f5a7d5c1e704651e863ed87a09f5318dc37f87b90fbd3e9e29182189f4b042408981969f4717742f5862f0a5a14c4299857d1f43182c3278f9f8f8a3e763f387e49f3717742f7860c9f33044c0bc4f978bba17c43064f958bba18342db82c29f2718cc15d831905d908660f3828b04313e463188487085a116a122c29d0ade0912304c5dd0c112f6620f842317b1) (ReplayFast.packedGroup 6 0xb3407286b11d2a012c72f834903021bb4382c1391fd91bb60d582cf21de0722358c0e500be074c120804304121bb43c986b10d4a02fc20a809a8cfb09cc04281d90cfa37bc68a81ab05d2039411c82270dee1e4c35286c71be20604377c097000a058a375c2a10d6b0d1c16d46ad818e1662342c2db1cd919f616681d9010a017c139867d1a4e08e439c467d859a0764042805f04e60ba482343b184e63b047198dfb1a7e02140d582e901fe08e411286f70f261b1c84c816283bb018c07a804703ba0ec471e8dff20ea06ac07a8273059e1ad43e986d70e0a397c0778349039205fc8b3868487630ec402380f51c96106603186eb1b4d0ec60ec808504e60ba411386f30f861adc02380f500c641d402380f500c60b3c70386eb1b290b3e0d5805f059a43ea0eece3303ba03bc72e41dd808e03d403190751bf603fc02e81ab1d820ba40428c5101ea09cc0ee817f213a1bcc37886f70f861f543c986b70d561cbc36390fb025602fc0b482cf085a123c22d87890f361fb472e8349064e161432641dd9bf603fc0d582e9010a058c36087d50db245ac72e40738cfa077476c8f1b1c9a3bfc66a8e0f00e604ec73a4073883206a407581d9010609c402f8ddd00e60ec473a40739bba013c07581d904e2017c6368c6b02fe39d411d912500da01cc75580411ec60f0c1e68f671ee21a561b784f3072908ee07f81a901d6020c34886950fa61f0c35a86ef0db6450411181cb04763ebc7c84457811208d40544419835203ac0ec808304e2017c73a813b08ae05fc6ee83b187620ee611186f30de21f0c3ea86950d56106403943b1827603ac0ec827100be022411a82371d56014405280c301923bac3e186ad017e0fcc7b38fc300be0ec41dc869109fe1f4c84743b180da01041d88f629dd704ec02f86950dd201cc10583c309fe1b161db8f668d5345cc25a86a90fa61b5c14e81ce88af04ec07f81a90106017c0b286c30d821f0c3ea86950d561b6403980bf082e072a164c0832309077633e90a91d8a3b0465a8e331bf609cc04282e900b603ac0d580ff21160b3c16486c502d2115472e813b0692370c0ee8eeb08ae1bc43ea86d90e5e073c19384b30c92129a22bc04f010a09cc113822503a2075411a81fd1d21077607f8085189e314422b9079044e08940ee8faca13b02140448227044a075411a909d1d2141e637986f10f861f5435b86ab231604aa362c2e9010a09cc36287af0dea089c11281d103aa08d483c8e90a11746340d580eb00b60ba413990fb0d6a1f4c348805b010a422c3c986f722c6089a35dd121214a04b424986bb06c60caa890c491091e448419550a98cfa022402f827d23020b346f78e01193237fc04181ab01d60ba40ec82270de61bc437b87c30faa1e4c34a86e90d561b64383872f0d8e082c05f84ff07de463c22a91931c3e37c41a48327054216143248235046e388c6fa859900a2031c06b80a5095a05fc854519381d602fc2498327069237c28c7c0eb010605a40b380fd000a05fc0368d950272013c08c5181a302328c7218def035e448c713518184fa017c041918f2301462609c82daa30306ac8c08ef88e6b013c091467da31219f439a8ec51d8232d47198d3f04e6021417480eb007a08e411286f70f261a9404b90998302397239ac2cd0e6a37ba33ed1892132462404181ab0cfa3b147608cb51bf634fc13982e900b608e411286f30f861adc87d918d8276397233ec1ab0106017c13e918d19863be47008d5705d2076407f80e1007a089c37986f10f861f5433e86e90d56006410780bf074b0d9c1d284ff07de3c948c8c0690771463613e805f010646348c7c2e903b2411e11386f30f861ba4823518d835646066ff91811979462e24780bea3133b6478d8e4d1dfe33547078d6700be09c404181d901d606a401e8239230f088c37986f10f861f5434a86ab00e2106620c80bea13338cc7218d271c7a017c13e8081047242628c2c169230743b41135181a246397a876d0ed0d891cd6041805f04fa0b347008c991bfe345407582e903b200f411c82270de61bc437b87c30faa1e4c34a87070d4a01b41508097038637c21b1c7930e690d761b1863d06b91d7639b875c9fdf012c7f75171809245c235fc7d30d7d08460338033042145fe134917d81ee0aba81ec067207945ee0ef9179852641b28bbc1df040545d606280c90961416e82d8226a2e703cc1fa80be8d5f1abc05f50b7828a42da88cc05f22311b96372809aa2e304fc03b516f85120aba8b6c287068945ae1a481c8a2d31d2c348468380b6021c3419146a2cf08d4150516586da0f5a8b1c00700d941fe83f80bea2c309dc82347598faa1d628afc08d050603728aec05b017e1aa43e9869100e2001c1025081817e4204095515b80ce0a1406e5159879210928a9c1ab0106454a8abc0c922ab036c155499586922652829c2cd20a5454e07f82cd21494546113801302c5085e0338216a29f00f404d514d81920aba8a5d0ab0de5451e1f8805b06da451a8a4c05b228f0f0c1d55145817e1ab485580708d03016c01f81d50d02089a359c6b3017d450e11a82aaa283016c09d812aa27f031406b82aaa27b0d1c153513b8632072289cd0ab0ed519fe1e2805b0cfd3eb611d8faca26f035c0688210a26b1aa405f4205840a082a899c319063e27ba890d121017d)) (q (ReplayFast.packedGroup 6 0x3ff62158385086d3fae8578f629fcf188c2a546a981e61aa235dc1b30d753f960d89078817f09bc05f46ed84f21bb27e1c0231f853f2e04090868dcb0204372420580be08127e2c05f20fd3f06317909e9f77038c83d4681810a1a02341c3f90d0519e603086789f5b068c83946b784f21ada110c08504413eae07691589f4f021c8b24f9984fa454a7b8c06121611f9e04090fe867f18bc19f47e380aa3f9a03cc06900f11f8607c904a8fbf068c8a047db8346448a3ecc3f322911f56040914e8fa709dc84d47cb8c6643023dfc05503f91ee6317903a8f6318bc813407180b601c2036c05b00d901be02d806e88c718c4231445f8c62117a22dc63108b513a62ef84e882c7020c0b1420980be082204dc0810135088e042822282cb020c0b24169810605a21d5c0610755025e040809687a7021c1e943a980c20ea21d7c061075d0eb603083ac82cf020c0b3420f80be083a105c05f0415083602f820c825b0174096412b80ba04aa094c05d02510f4604383d087ab021c1ea40998102026204ec08101390b162f182c4858f178c163443b8bc210ea21cc5e108710b0e2f182c2844f021411343d7810e0f5a326c62f0c990bb631982ec88c318c4230445d8c62117217ac63305e90bce31982f285e318cc17842ef8c660bba307c5dd0c1d10de2f084368c9f18bc3274225810a0892272c5df09c9139e2ef84e68f5f01948b847a58f961efa3bfc7cb0efd1c7e3e5871e8f471f2c3d1479b8fb61f623afc7db0ebd1bee3ed86fa8d9b1f6c36647578fa644d233bc7d30ced1d163e987568e871d143a1472d8e8a1cb238cc7450e311c0e3a287028dab1d1436a47898f361e223bbc79b0eed1d8e3cd87628da71e6c36947618f721d823cac7b90f4919ee3f3867a8e6f1cdc3ca476f8e6e1dba3c9c7930f611b8e3c986e28f231ebc3c846dd8f5e1b7200cc7d500311d1e3ea87468dc31f5437046378fc618da3eec7e10c6d1f663ec86368f831f7c31b47bb8fba18da2e2c7c10b8919ee3dd85c4803319ec00c46778cee006209fc0e900b604fa7b3c2e9035609e41924f6380be4582775c0ff00ba419a636c0f518d7011c83147c380ce436239cc5e32185194631786508e5f023480047078bca3ff2316c5e50c591bfe2f28fc48def01547f543df811e0f7a056c089015902a604480a889ef179c27b46f180ce3e9a10ac0670429084e03382128467023411946ef811a3eaa312c5e50c4904de032813680fb018c03e40a78112029a052c089014902ae04480aa8263019409844f58bce13d227ec5e709f913e62f384f889f7179c27d46278bca189a315c5e50c5518a62f286288dd3022c7cc4179811605e20bbc08b02ed0ed603483b4876f01a41db46c78282443a355c3771f9508660258fba8267019c10c40778cd6191a039c07300ee377486981411e6902fe7f2822280ef01cc03b80bf02661aaa0eec14121a504ce13981331c66349c71e8e27010208e40ec86ee826706ac0ee805f026632f46a68e5f01d600f41a481811b8e04fc358c13921a504fe880806c826709cc03281d9027e1b6409941dd810609cc7608cb51cba34fc17480eb030200f411c81dc817f01cc05f86ab9e2a372c0a090d31b9502fe03980bf1b8e434c0a08efa8b03136401c43b18f721bfa05fc07700e602fc09fc13f028605047a8413f9baa05246f340bf80ca0ec405f90d11b4d04be20d81ce817f01948688273010a076417482270de21f5439786ab0de61f0c37481ab00be01946488db501d60d2405f908d064e0fbc27f85810c9237b42cc80c701ae04fc09743b180ca43446e141958cfa072209ac065026904fe07e801f05d202141398089044e1adc378817f0faa0294383916680ef01cc0328077032a372c09f86c6832b040c6e5407780e609cc35880771c7a020c72f80ef06920ec46a681810e721bdc77d4193832a19140c947398076012c74a8241210d1bde0a28fec8d8f421409743b187623bea03bc273010a076436380771a4e389c11c86ef84461bc43ea87070d8901de0ec827300ee357473680e50472060437646d981fa040c35b86ad9b6a06046824077828a09cc04281d905d2089c37887d50e5e1aac37987c30dd206ac02f8065041613fc36c8239046e34bc69a80ef0692012c05f83270afe01dc1f786490d5a360a36cc14504e6021417482270de21f5438386c51a5e039437686d9009236d2376c08505d2089c37b87930d4a1adc00280968d8b09cc36246d982fe3f046da46c781ea01941d891711ba91b16077834905411b0611c82371a691ade04281ab05d2460c0b146b184e63b04719808503560ba472e80ef0d6234fc11c8181044a1bdc3c986a50d8e1bba358c3b11d9919f604286dd0db21ebc3ea86f50d8245421d8c04700ca42da0eed0e7044901ce03981dd1db23c6c7268eff1c1e09c404181d91cea03bc1d88d670472060411186f70f261a9404b803b1bba3cd403dc063029601ea1d8ce4d1cea03fc0d480830cfa011c07a80ef00c641d41d8467d81ea08dc8448eaa87630764138805f00c6088c84d86f30de213fc3e187d50d6e1aac09580bf074e0fbc36241dd83ba390c7628ef91c02020c0d582e901fe09f40ec82cd044e1bcc37886f70f861f543c986b70e5e1b1c167912d02c6070c73041dd84e607741d8867d1c7a37fc6a680830356) (ReplayFast.packedGroup 6 0xe94849425f883201cc16f8ec1197a017c13880eb1b8e397c3638dff1c7a06a4027808301120ee41f7825f07ee0fd406380c51e223c3432e8343068a0d4418385d9057e3c2c0a781190962064423c43b982761d5c7d686911d2a01b48938041079a0f0c7818f0f0d2a3c1a12fd0b707e601a4783425d84be09743234357834203bc0ec805f04de02141118e590fa61bcc84a8e2109fe420c88280ff0fbe0fbc1d383b71f010b7e16f80df2292076402f841900e6427c1ab8ca31b4e1b1c6f7813b034643fc2d583b91c5a394c11a87bf03fe0794278856486af0b7c84f80df018a031c8a4805f04de021403987d503420d5c09c90ff0e6a053c17282350b563e24622812f8d221a5c3ab8e7f0dba0d1c0974c4580da01047be909d1d751cd609c81a101be032402f826f010a1cd434890650eae424c1f984ff076e378a39ac0df0192449c88083c31bc61ad61b78fd886af0d5c36386b5027638742d590d51c411ad61ab86c7009e037c17282350e6a05fc35a87f583fe15dc86146b5a1fe37d46228c47043e01b4893804107863abc8978eb488af00dc1ca4357818a0d5c09d81351b2910563ab86b30d221d5463b43578342037c0ec805f04de021487783b9046a0d5c4ad84150396104c20e9042882b037c02f826f010a1b5c20a875686af01440bf80ac85bf0b7c1ab8da7029e39421abc2df213e04e48a487d506ae013c02890ee86af04e422b82e5834203bc0ec805f07710b7e8a481d900be1064039909f01de0b7c6518da7009e1b1c6f7813b0346115c1dc42dfa13e452403987d505be007c0278051217a43bc09d8d9485bf068407781d900be021416f87f50d8e1ad409d8c311c3a188c6f58df50e6a0b940c78191068e0d5c82580be9bd709bc0428237007e461a35ac45701de1ad477443b984de02141dc47f5a2961fd263bc07100120ea23fac1a101de0764137808501121fd4741805f212a37b488242df834207641378deb0d8e16ac63b8e21027603fc87f8ebd0e6a05fc0c7819121da0b9c16f90730c8d37ae6f59141229704ec8548d94a283115c72c509f891e389a20cd141008e03d420c90d920c5106602380f5213e10628a4c6eb1c65450663681511e5544d6221812ca1b3054478550b787ea42dc0df8f0ca16f0fbc1fb80dd052a3c4284fc06b0fa9339e14a85989887106c0e547d5891e1bac03987d5213e031c06280f519ce1b1c64c80ff009e03bc0d081d900be09bc04290d9218e1d5c88b86d7044e0b9c85b833b068e1cd40bf85a5039a33ac25a8c42a1b31b1c64c80ff0342076413783f507ee33a4675865d216f0d141a182e706160c1c87682bf02fe0462673c14f19cd427e03986eb091e1f5484f80ef0342013c04481d900be09bc04290b7218e445c74150b787de0fd41f983f719d2337c67581bf00d242da84fc04f1cf3052c83147d58faa39e4648507983421bd484a906b0dba44140b281cb07de115424484b319d206fc2544e8388ae088a73cc1511bcd37b61f783f507ee37a46f681bf216d310e32e8ce8987f436419d47d598da3242342ce7921d9123e37581d904de021403983170d0a03ac2478c3f188634bc11c8223017e445c35287d50ada41e273fc1d92172089c73cc2e70675396607581d904de1f4c11186f30a72427a620c4ff232235d2247c48f027239b473f85ab21aa3a0a247c6850dd601cc6da8e6d03b2017c247814f1cfd123e3638df101fe06a487f8e5900a203ac137808518820314064873502fe39e434890770d7e1d5c0958165091e0fdc22a8e811d0a19742584e7980da449c02083cd1cf23a0c279839a98831b1c6f880ff03520144620826f0e6a05fc0c78191226a02a2876c16321da089a89ac23504be088c32386f505be41ac1738162a25b0fdc1fa8e850cba3a02891d0ab00e1448620683b2a20303ac03680411bc143fe075826f046e423a877d0ef046e36fa87dc67b0e1d43be075826f211e36fa873c04b20c53fae7f586f2a1b30a5432f46858d0a039486c8d2ea1cb0da41d550d18af2098a342c6eb03b2021486c8d2f194e08e405f83471b6a43443424265881a0372130c2650c86098286ccdb5194e31b4868c14b1cd9430e0fe81e50ac9430632e8295068542de14a80dca163053c86a50a9837604d23f1c03302411bde3f186f7023213bc08485db0c320b8283fc7830912116a375ce5d01de01cc83f8cb50dd634fc11c8181007a025c3508ecd215601b46e1813b0d8e37ea375c6eb1d99427e85591269dd309bc04282a1017e1c2400390ab00d91bae6e186c71bf61bac0a78ee8a13b13cc0ff46eb8276013c0778c51189e1bac11b8e910e6a05fc10f806d224e010411dcedf079a0f0c77686951dc5087e07f813b034209bc34886bf02ca058c10f823a8dd703bc09d80850dd601b4003909b8d6a02fa375c26f01de1a6438686ea85bf0d5c16f86690679423e0ea803f0446452c036507f9cba41fc69f81811d9a41ec1378e5d01de34fc11c9087216a3a42846c94712a20c54845c57904cd421e02181d5210b025c8728222a0ff31b4766907b82a23ba283cc63720eb1d0c1a6437586ea0dcc2ed507380a2097c0545067835a1d5a775c06d20a23baa32ac2950caa0d0a7dec6691f79412e323823509e207fa823c04920c540ee13880e5008609047e550278ec61f72800c1030261))) (q (q (ReplayFast.packedGroup 6 0x18c3f081511edd314688c8c511c421ebc6ea4e2180c605143f04c519b2a1f9c7034c4f9ace446468a839f8f5e341210ec073032a05fc10e839f1906324420bc04f014d0e7e13b81d9073e0ee40bf827703b2021402f90bf046a088c84a9105082e0aba3f3c06302961f8220bc1d904ee05fc85f823504461bd439986f32106096c1dc834718da105c2c2cddd02963cd220bc3ef04ee0ba416783270c9231dc2c28e23028a3d5a10ec19500e60a243f38c83082e08723f3c27703b21f9c1cfc39f1acd1f9e144817f217e105e12d8562877306ac0d08e74873f1ab417487af044e3454379823ba1060b3a10ec17f217e02940278c90832b01cc6278e3318a23b046208cb5032a34fc01e80e1073e0a1c84c8e5d0342105c11d827b1dde0abc06483b900de1f9c3488697047e087435f86dd02c6059c0e58101096a3ec21dcc3cd07920f0c7768edf1dc60dbc1dc423b9c663b046208cb5032a34fc72e81a12132038401e805b01060d5c748823b00de1a4434986970eae1a7c36e8e018132372e20981ca882f0d54766439f988232d40ca8d3f01c200f47608e331db209e41cf835700263a44348806f0477370c02a83c904750e7e7198195213234fa0cac07301ee0654143910b1d9906561cf8ec11c663b646e58e331d82397476c8279073e310465a80e905d206541a381a10cfa072c009869100e603dc041806f082e446c748441780b607541139095082e44121cfc07301ee3b346f1807301ee05fc7198e5d1b86013c0528235188232d407481a121be3a44766803f1d82075402d80831db209e417482210de64254855910500de0e7c07e80ff1bf61a060a0811a873f0fbc760868106ce0e7c7ec8ee29bdb06fc19d4deb80261a440368dcb800a001c35b401385d209e435f90b91b96004c1134dcb85d206ac0b14c419c6601cc6208e5d1d9a34fc071818101f23b046e58ed91bc70d546be4dcb84f20d5c6e18e9102963fba6bec287055d31060398c411d990cbe19780dc99b309642b281e5099a080a661c1bf091d31de2cc8c6b89a615920cac1a10329317e1b483a89883018c83d87e080f715e4134407380f601cc78a4c1f820604da60ec1310dd700d47ec407380f601cc77d46a9807a060409f42df881e0b7a34ac40b2321123e14a8fc6874b102c1db425f899a1592097c4d30a5901ce03d8e4b025e04e41d281d904e201cc11c807b091e0604375824300763fb4665412f80f6392c1d281d904e201cc11c8223222e1a9437a86dd01ca021402f848f034206040e590c708260272039c07b1c9601ec6ae848f074a01ec039825f199604bc09c813b1baa443c703412f9baa04bc70381bb02063d44172c1430261087e85681ca825f375402790ff034203bc752821f018e03142d58f55025e01b4893804107863cfc34a8f46825f03bc042827100be04ba10fcdd5009e317c62e81a101de0214138805f05ca08d4052817f043e1aa403691271ea601041e18f3f1e8e1fd61b784f188163f6216fc65d19cd097e12f807b01ea31ac0a68f5084bf01ec6ea40bf8f5e381a03dc07304be02fc7628e431df2355c0418e610342038c03d8cc309e200f46e586c705be380237bc0e30d2e1b747d981c880f7355c76282771c8639840c080e306ae3a6c025807b1b951066019811e86af08f48434243807a038484240bf84be01cc1d28271083203bc05f8e3d1a4e076411c82230de642ac6d386c71bde090c651803d027601b2121ce3d1a4e07646d38239010a03bc0a5909a817f02fc1ab8d4d048604ec6e386c71bfd090e01e818118aa315c0d080ef027e01b434886930d7e1a7c04b82430c6e1cb46e386c71bfe03fc3ed8f9302c50e9e15b82ec86af09c40ec8357007a1baa1abcd0506ae053c6be435784e203bc04181a11a0a1b1c68a80ff074e01046b6813b21fe34d402a8c1f06ae1bdc279817f03fe08d4846435781de34546108c1d1a0a04ec87f8d3506ae36043fa817f043e0f3489347f580aa048a1d3c13b03b2017c036869120ee41943ab86770fbe424c1f78367074e310205fc0bf197a1fd409c8dc7188f01247f64c4587d202623fac0bf1a9a060465e90d91a9a251c0c98049211a08d412087f51d2902fe05f8c45007604e46238c831922011466c8ff5023d311e01d8704988b076413886eb190609c40ec86eb1a0a01243824c43818e1b06062833a817f0764138805f017e1b0464c87d58d8e3242360cc430d8e052c68a82390302423205fc1d904e2017c3ea80bf0d8125466ba85051b011b0607f808301de320c11c818120f2088a05fc03b03b2020c0778c45029602fc13086c112a102fe0a580be988b0764138805f18871ab40d0808301de341411c82230dea425436e8c4322091f560ec808301de09c43758c830faa0764024814b188a34d405fc2db068e02fc11a87f4988b07c411b826112a11bae07781810dd51f560ec80ef04e21ab40c986eb128e05446be46eb8472421220cce27091e397a1d2ce330dd63b0212fc0730832097c7628e431df2330c73084f107491cd616187110e760d2a16fc0ff05bd13c609d84f0874b03a40d083a509e338043638dca877314448c843a581fe020c16f80411e42372c1d28691224e0f3479690b11e550e9613b805f20ca1d5c84983ef07e613fc1d98f2485bf09dc0ec805f00da1a4483287570cee) (ReplayFast.packedGroup 6 0x1cc0b1813f016208ec05f81419906038c65340bf8cfa02fa058c13f02c6065400980b100e6087466581dd028108763f38f35017f037c88c80be827f01cc0ca801302c6087466580b101be313c0bf87af027d087633e818f81e2329a0b1c195002602c40398163192208740c78dd48477359c0718e74843b36d40718d04831f018c71087e102a23dbc88c8d9482c707643568ddd05d2089c3799083059e36546488e211ba904fe0ec813f0283076466a8c9905d20b3c8648226827f357485f823504461bcc79a823b1c0d004e0ca80730026087409f8efb062e38f462a8c57052e371c3638dff035205046a6803d00da1a4c34f818f012e02642ba86f71cbd05066e386c71bfe03fc0d48355050e020c62a8c5700be03dc871804f1d2a074c01f91251dd61a44349869705a20b2c83b86bf0cee1b8436e812b085e05040b1816505ce0cec0df8f0d1cbe121c0e5414182fe029411a81f503ee0b1426490fa827f004c77d8013032a08740398e3d1dfe06ac13e90531bfe04fc6a6803d00da1a4c34f818f012e08d46e38141020604c472f80d7018a44f4354418f8302397a09fceff04fa38f40d590531bfe03dc1d0813f1b8e05044a38957031e0c144aa83190766446c74a43b383a644948278208827f03dc1a38e5f027e00ec01f8dcb1d290e860bf83b31b8d08760098073197a3bec33e8dc682bf018c86c87e0802706540398013043a057c1d08d27007a01b43488e4b03b209dc85c8223046a0a1c1aa90551cfd0e860af8e4b01ee0a1c1aa90e31c5a0a1c13b911d211d057e1d081ad0342067c143827703b2021402f8c5d1a5e3a0401e806d0d22419485c9093044e13fc173815f068a19dc32e83671d0a142434a8e7c98bb0e8407b8089035a068405d819f050e09dc2c28e8100ca37ac247840b1d0a39f428483c30cf2424a209d117044608d415443a188260e82360c3f50ead0e860ec82770742088c3608227062e18cc14b8d5d1cda1aa411f8c5d1f651b060ec82770742088c11a822705ce0a1c1aa86c1054d104e13b84130d22076485c8223046a1a5c36e8cd91cda375414380f7009e02940bf90689bd701940dd80dc99b3104c348827703b242e4111823501ee0a1c1aa82a6882703dc143912522fa0d5486d8ea4843b08747268deb00260874039819519b2104c72647e380aa1f8c3df44139a4e00f413b81d90742414c0368227044637bc348823d20ca38b47b183191c96389c09f817f0826369a66cce4d19b237ae0d28e2699b33934713827703b233646f586910d2e419485c86dd1ec644ec1134deb81ee44940368e2d0076372e12b90732185336607b827702fe437c716908f046a02aa340c3590c8d0876009819500e6087407b83b90d02359c66c8e7499d700f41e483e900de43f404c4cd99e6a1aa46ee83471ede053c16d4681877209dc0ec82e90742089a209c05502061a021d9c103009e1a0210ec3b9032a004c13b81d9010a017c10e83a1044e0ba46b3803d00da1a4434986970eae1a7c36e8e75030238021d0c277010a017c3799095215642bc882806d224e424c1f78041007a0e8427f8d6d076635d210ec073032a004c66c8277082608746ee4cd984ee0764042805f05d237ac113817f0de6425486f90ab215e4414892806d224e424c1f78041074213fc75783b31d69104e11a8257211e3aaa10ec04f0151004e0ca8073002608742098ca2982b164432f441381f20a1c20982ae8fab392c33ec0f918a1104e1aa8e4a843b087406280f901ee320c6538181082632643ea8cca88270684143827703b203fc87682e706760d54665421d843a378c665439f88260a9a10ec287043a0e7c675867d182a06847364c1584ee0d5c0ec8ea5009639b460a86d703920d1c66c82a6982b42e460a467d8cfa33ae0a290bd1827007c831439f84ee076402f8585073e19f41ab82191d491a9626684f48cfb0604736439f81220a1c042835518a20a9c356823504461bd484a91170dba44143528db51b96027210ec67d073e06ec031828704ee0764042805f0112388406e83ef1cda068410e90c70d5e05fc88b86dd0392447c111467d84ee076402f8585182634546ae80ff050e02141aa82a7046a088c62886ad21da19f41738ded1afd31460248e78982b450c1114c1398da378c7a8814d1ba919f637a906b01fe3f940b24585834206a46f84413846a088a10ec063010a022485f80dd046a0fbc85d4013832a09dc0ec808500be01cc10e80f901ee328c66a8ca719060ee417481810cfa43b411380130396001484a869d220a104c04c421d832a01cc10e8e4d194616146f787af1b4d16166d382cd0b0a349c6098e2d1fde052c7254c1384ee076411e8feb044516166d387e71c9508760ca827703b2021402f8073043a0ee462785851826305466a8ca705d21adc376867d044e040411f81cb0dea425483591050fae41fc0b3458584ee0d5c6288eab0b0a3fba628c27706ae446462887af1baa36fc0a28fee98a336546fa8fef0296381a627c09104ee07640c086ad194e39d417482270de6420c16787af1be1122614482aa843b065413b81d9010a017c039821d0772313c66a8c83194e0ba488c80890cfa089c64c81cb0dea425403284b320d644140b383ef08aa122467481bd1fbe037466f8289080233aa627c195189e06540398c511e6a)) (q (ReplayFast.packedGroup 6 0x1e843cd85b909cd3b663e886089d8b060467f4ebd850a3af21c3ca29142a0e1c5024ec183da07bc2ed4ebd83be084a75dc0ff1c2d3ad604383fb0ead3abe13e81b30e9d3aae0db82fd02ed3a962f9864e9d370f247a04e95881a0eda748c28305553a16141824d1d0707841194dd58ad63752740c3e307c2340273fc5dd21ae3e5a73ec29d1f6539e62d686890f990d5e1ab83a89ceb432c22e4e6d87be159a730c2db0c510ece1f983c307660eb272fc03d07c6026272ec45907a139661e48e129c4741ac35180989c43023414680dc9c3f03fc6784e1d82221c8270bc05d2101383e0ea823d21e9381e335865e9c0309bc0ea8237044537fe0da8dfb821604da66cc40519b137d60db82fd051a0cea6f8c2fd0e5d37be2da86089bd3096c158c0f701510aa615880c70551378e804873c9bbb103c7da4dd5898e139a6e5c4290ca210e43ba87ea9b8f19c43234123820a05da08ec123003e04726e1c31706bd36fe18e86370e5a0bc26d3c28d06853656207859899d30b643144cd986ee46421cdc6d503090e461c88023073533560298cbd86e20e4a653c2b50e320b0a64cc7770fb932463b987a109ca16fc21b4c8387160fb2231c49108c531762148773086d315618e82f0989f02040428246988315b43dd43738baa13dc27a805906e60e4a619c72720124312618c22d1fc530be266855e92af11fc0b9847492ab168432649478916117a3f3c7770f9e18323f0c083010e147c21587870fab1dd421c47af8bd618323c0c28d06811bde3e3860c8deb134426780388de70c3432346eda1ba0d32123c29d048d1ba618b834c8db3428c36546c7845a158235dc78908c11ade0a781968d5b18dc2d8860c8d531f5c15b90a305e51a1611683008cef0adc1794585a1ae18322c0c65b0605060e0418081038e060a17ac2bb06420bd228fc42b08c1146e02f8753212241343a7800f0415130600f81fc8977014c053442f80aa080a209c36d078a0ee61d583b3a2d201c21d0c5e704050e7e269855e864b09cc1a490c706c60c921bdc48103390d6602083bf07560d5e8b4806e8657360c2848d74864f011c05342d188da1ba2167c4c10c7612ea165c28705550b2607c825f809a3ee210ec1af059a04a2080c0e7008a0fa404d40738aee097a009c073002604e4080821d197a397c09d8dc721a637fa11dc04f023d087609c818f81f201f2080c10101da04040788101002604e40398ca7043a018c3f04101802604e40c781011c4e04ec6d390d31bdd058e06282aa8203063c0b18013020201ca0e1c4db0b01065622a84a8820309dc0ec805f010a040414381c3018a067c0dd81bf059204ec703819504750b26143808506ae39b411dd0c706aa0b3a0e1c101047604e40e19001050e09dc0ec805f010a1614165813b1c0e065416442cb850e09dc0ec805f010a0d5c73682c9a18e0d5420941c3847604e488a8101050e09dc0ec805f010a16140e190c7222e088c11a82cb02760b2470342cb83b209dc042805f218e445c1118235050e39b4164c3550551070e14381c30276381c16583550cba0d0a0e1c3ef0b0a0a1c6f8912d01fe39b41aa834109620b9c1bd410184761ac411d810101b20ee413b81d900be0a5c1d981c105d202c424282270dea41ac36e8733038604ec70e8c310596381c1f98e17059243ac09c834706b60d64193864905a2129c22a839f02cd0b4661884b309720734323817f0302345412d9040859300d40838109232208fe28d851f0bb5070e0ec827705d2089c37a87330de6420c6f883f301fe0b34164812d1ece0cac2fa842d088e0d3c3a18780820304e480083b904ee076402f808507660ba40588101032a03fc09d82cd05921aec740410183b209dc1d982e9044e1bd483583b900be02c41f7848507420d1c217813b038630cc61782cb0d6e059c1f982890202385c16880f71a2a1bb411f8fb085a301a406e808905a23452217c1d904ee0ba411386f50e660fbc6f880ff059a0b2419584550c9212c21d9ce750276383a1d0c27703b2017c09c82e90162089c1f786f520d61ccc7b38327059a19246f884b108aa05a40b380fd073f05fc0c0811b009e34521bdc455059108ee02f81d904ee08ec8c48dd486af0fd4740423b9baa0d541ab813907723774058837b037a08ea1bdc06501620fbc098802d003e03f436c86b701ee05fc06e82a301490d5e6ca813b1b690b4688e86ec859f445c1cf42cb87ee388a11dc3f51bd106561fa8e1e831f058c0098073031e329c6488ca31996065466a828704ee06840ec83550d8e326407f8de3018a03dc64181810d0906560d081d900be04e405883f519d2065488a8c98832b076413b82e9044e1bd439980ff059a1adc0e18f66831f058c0098073031e1f546d3418f827203e4823827702723fbc03187e10d5a36fc1ab8d0482c7004c09c8c41196a397409d8dc321a637ea0afc37b06f2176a09fc08504f24172058c08504f20ba482d4013802602c409f8cbd01d2397a0a0d04f041504fe058801300e6397c0718d4d02be3bea058c01301da02c205fc375072502c600980b1194604fc69380e31c4d02c60098073016202fc0b181410cfa06520b1c0bf031e1f9c0788e6c817f058c05f8194843b03c40738d2e832b35740718e6c82c7324409fc0df008e3ee205fc28701be442a058c013032a) (ReplayFast.packedGroup 6 0x36ae0268fec9b431d243ad4d9f881a46426cec4d30acd366e2c68d8f89a6149a6c6c28b04a20aaa6b1c37107bd351e23687209a4740cc8364d1388b205a264cc05d0362431a635c37f0bb5251623784aa927f09dc107492380ae0e6248ec10f026d048e0c38122923303d47dc4913862a06641bd81050e4124360338213005e0372481c30b0c8d23fe301865e91d719cc7ed48e98a8e189244ec5b50b6e3caa44bc481097d21c6321863906c121ae3b187a6908713dc27a80591979209626682290ac1208e245845a903b014c0564819811e023463548098bc6249a009c80900260c440478089011a01cc2bc8565109e099c1348563098a15ac14b81f10afa16b427387a30f6920260e28533101220643fb881d10ad20664048819103b14dc4294819912e215a404c8090c02215c409c08f011a204a404c08f011a2024409c53b00e6213a404c1c50a661fdc42b48018c021fde33886268fe71c441614141828201c2175c5dd0b09004e41981c51e1e20bc4358673115e0bac0098871104a2024044802d003a022c226811b0fee049c4214013838a19cc4578f0f002620740478031003a02340398897104618a422688190fe6204c1cb812707123812009c1c50ce622bc009815d1002209644b8628900300b400e844d02363c0a009c1c50ce622cc457808f011a022c00988970c521134047808d00e63c3c0448031003a0e5c412847d1246240c400812711d1225e06780cd011e02342e786010bfe21d2412cf0f011200b400e844d023620944918903100202540938cee904b3c3c06680cb113a0d1444b42eb90d622bc41782eb038a21fc412808f01120234045890d012a01cc47f88eb126523fe49f890d019a032c0448031003a11f444e891d07320d144a2838b0642358a475c15d1a4522ee18b8660911f09046a3486b90d623ac189863310e2244c447808901161f5421588bb12451f562f087d491d721ac40e886b038a0224018801d10e2244c47588ff012a0e141c98d5a91f7023c045847f08ed23a61f183e11a2522ee23f81989167033443cc02f20d921ae4598879084221aa459c8b3123223ec20e88e89167223c31988a78bc2326481748938582176a23dc0cf0196023c04585d10bfe12bc23d45c58b8a1ddc21b488f8aea223a43ac5990acd218e254866485d70bac2ee863310c617c430687c70ade1e6a437c57d0c9d218e2ee88bb0f361f1c30685ef11650bae0e2886310de0bac4048089005a0074045812110bf36b46cf818119f90bae2f8831310e9071678781c510ae0bac419889310c60aec2f8885f058a226e38c87d10c1921d630687c70ee60224045819908fe1fe443a4893905e3634066802f20da0d54449889b1e4210bc484489b900e3bec44b48939b1a0334017906d06aa0d6c1888089011a022c2f3857b04d2191c0f888930326225c40348939df617c423f860d0f8e1c443b9873911261fe444d4897912e368417488a69b1b0c446c5c089011a099c130857b1e0d348627387158f2a1c5268ec2b505892426044808b03250bae1758832915f0c4c77747fd8f26431a175c1c510ae1ff41758908867f1774190833e85d7033411a80c105560baa1cdc39b0c6d229e0458f0d1b410bae0e28857005e08d4047801d011a0bac4578d211a390bae047808d05d601cc4538633046a17746c587c71f2e20ba6c5c7110f360b0c6d74d2180e60802493cfcf0e7124264038efb112d23263e387110e7122be044808b047a08dc69048a7905607cc427489d811e022c24d8476912f02346ce8897030236aa44bc089011a33e2447c08f011a15cc48447fd86260224045819908fe223c86287170e321ddc3fe88fb0ff2240a3fec6330bba1ff2447c6330bba223c449889b0aea3baa0e2c2d91c520712442ce2b0ff11ff62ba86368ff310ac21c41c5838a229c44288af056e0b1438b8777205e22ca0e2c1c5005a0b6400e81191e1e023404587fd1192224c15d82c50e1e1c6c48985fd024e227416a41c5900e20cc01682d9003a0464066802f20da3c3c0e287f89087362c67781811b191fe63fc82bb011a022c44b82c50e1e210c44e8127059a248c0ae8d9a913b363c1748d8a912f022c44d889702ba049c6c5484385761c6c85182ef02ba248c3ffc5fd20391fe615d808b0ff22004162815d0e1e362c6cd90a3059a0bba0e2c2d9011e022c0e28479084e0aec795882a87cb1c5c3bb8438838b0aec016801d023211f40e2889d058a1c5c3bb902f124d071615d882b058a1c5c3bb902f0ffe023c04481c5087633cc6da83e510853cb62fe81270892403421c4f2b88723c961628e2b8e321de2714c089005a0074045811f03253476044808d0116347471482391c553c861898f158112023404582690c820662788c01d005e07f2786cf0d059a362a787c0cb005a04da786c08b1b350e861888089003a02340178fdd074209a23dbc7b70f813c2e3e0879509c93676046808b1b39104e1fc84129e0f00740178202921301cc4844ec58c661e6a6d7c56f10bd3686044808b1b423b146d7468d8d1a0b5276cc7191db13c0e0458d9e8d1b1a343e848bb811e02342b988ba9df700b400e81209df3122c22e48bb80e622ea777c089011612040cc468b8d1610e2776c0cd01820aaa775c42b0fab1f543dd4ee9993210da771c64506c93b7e2ee86090f8e)))) (q (q (q (ReplayFast.packedGroup 6 0x32443e3517189223ce274dce9b199945a60118202a027404c3045167983e055a8b2c2a504d5436633690d89b8f17946e350218cee408439c516187123fe28a9cfd90a61453e38c8d1ca0970ad48258f968ddb1bb47cb4ac78bba17845634ea58afe3a928a5c62f0f361f1c86651498f8e182289ec8c90c1938ae21d8e2b058d43662ad8664a1af17fc33150c1a1e2193a85bc4390b860b12354c6330d5142762f0839aa12718bc2f58584a0bb435c3074daf891a40e206ac53501a9244e0768dae83571204489413f835604fa058c1ab01613f2e0728fca9e1b03b47864eaf80be3aba1d9c0ed07651a0e0768682891f0224247501d8af2427204dc04301350f2e80e83ca9a2706b46894c4581ce3112796c4291e59118e216846299d7039c675422184f20882813c3f91f4d3dc613d8f7090e711fc439501987e24362805c1b9216d3fc60dc9078904b15e44124eeb82163baa6eac5351ba93bce18f87b09a8f06fc860407981f201e262bc30b1fe130be2bb8c2e989f06e46a34c3b8a1a424a61cc6691de52466023891885a306e41684c218cd24062377c28b0ddd239e2848f0290e705cc23b486d82e61d9623a85d9060d1c0604180850ced1be6207828f01b9117e80582c4815720a44208569010e020404285790aee21b431880ab10e624c448a81f3071609243b283ec815720a482e886d0df218cc317857908be190c31c80870102021423788e718ae308438080ab229603dc17e83608ecb1c0c3b248e7908230e48a9486d9052178c2b490270e0315a442085770102021c1f6841f11cd117e42085e30ad2021c040845f0af21c0431b87c10e061d8462783ed10da1d8a380c5691082117c2bc84210e0215dc04380810c5e18c48a483ed187625041c5891e9877126c61d913ca2931d943b08703229e313c8a4486d871621b261dc38b122930e624d817311a51be60418087010a30ec2aa8c3888bf121442085e30ad2020c04385790aee458437c83b10f06117c21088db0e02126c47191638c5e1f028a5c7650ec21c0c8a5516181020214433891711bd4566317863112694176414884120ba454e2108700a29f178c3e0862f229d452e2bc85e30ad21f043198577229545462e98300a29f02040428881122e25028a5c081010a233c432891783e609223f3c5ef0fce40ba3b1c5790aee21ea380c8410ad2021c04080850af215dc43b893703e60924380876307da0e2c48b5149893621ca8a0c7c90c1144f689e893691e3150429485270522102c35a903d09f1239e478838b11cd44f624d8930a2770a1410b512d8066007c101512383be085288fc5d70a59446e266857709ed446609d8fc6a0a341440374c1f826a307c0ac5117846e1b12781c3b91e05440620781bf0cba12b249fc1d9127d43fe3358662a1fb01540904b658a7614dc5b250fb9b5a333286fc53d21bd43d61e18f7a9fd314dc5074fdf9fbe3fa2877c0f9055d43b66768fdf87863f7a871ca0d21bf14fc52650dd87160e245014d478226351a247c06301ea123a86dc1d304fa0822193c0f5064d08060f0820089af135c01c50398bd640e432650d986d60f841e850c9868a0d0c861c30b060d42fe2888d9ea17b044c23887209bf706dc6fd50b7880e11bc25650b192e626040f98974a13f06ec1a1509d845a098a84dc313213319b41af50938b9e17242ea9033050a084a847c04d20c5423603e8fed0192008c7ec50878ae213926dac5091b6942161b683d2a10310ac21b507f8c9a3e7c306507b83a63c1a83cc46f02f141ce21a85da869f0a741a74f7b87920f347bd506b8ad618da04bc69f012d087e0d180e9043d41a61dd8cdc998f0eec663505d8c72190425f47db859a1f6a10fc13b043e01b204dc24101351a0626584f486b70d6c340505b8afe0c7c75250558e320b1a829cc8b0786374a827c609209740c4162504381d609c43ab8e170d22001403643cb9ef20f2c7c1501d877e0f147bf401ba03a0f0c00d4e0f83b208126efc2771c1d006e6ef901d00d20f2400d8f78a08309dc849501d9bbe01a40318ce100c60eec00d8cda9feb0cec6694ef38bfe18926efcddf203a3fd4779814f0776018c00d8cc69feb40746ef806900c63fd4664501d9bbe01a480e814f00363cf280ecef31bbd3fd60a78ef29fd716dc1624fe58e2234727efc3cd1f053f6e2378d629bbf377c00dc02b00360e4a7e7c4cb09ed3eee0418fba9f8f09f4829452f8e220b1a295c52f0b9e14aa7c7c2fb05813e2618783409f0f0db41e84ebb83523aea643c7f30f8d32166438c7d030232127c2cf3d19910ee600b800707711c1e2ff87069f0310a48164ddf80d23e041e183c91bbd3e060348063191e0eec6464f3d87860f2479e4ef58af63f7239ac57b0c8d1c5615a873486b30da41ac40d59baa1c5416140d181aa03442574dad9b5a04ec6c8412d841e1ae40964ef3804e006c08f4ee79f023bcc77385011de93e067c08f850a063e1a7c0c5050a123e3a7b7c30b06bd3d9e2bf864c9eaf0d2c3a187ee9eab1c4416240c381a6030c15742a7849a0a9a7a9c30b06c13d4623f86469e6b38ac8624f2180d2019c787c4cb0a593c3634b875107860ea4004806e9e0f09c41024f038cf2082a77dc111020e065a777c30d06053bae0da8147026138a623f819c9c0b074c6dac27f041536be21291230ed5) (ReplayFast.packedGroup 6 0xc1418b8295213e0abc1338fb90322113c3dc815521f625a48db8966865f0c540b5818d01ba0a2413340d1899a15e411685610aca023c2f38be301a2179c5f1822d099a15e42b2856108122e0418a808f079e15f419783df00562fcc196830502b605ac06e82a304ce06348d78bc723e211843c487ed179619342108c0e8c9b2cd45fe864c97972f2c73a8bdc978f30242108bd2865f08b426685790aca1584204808f079e179c1ef802b06e213d411683150af22e045f9832d060a05ac06e858f23fe14cc30487c70f0a056c5f1857d065e118428f842d17be251c5f2432f865e108451d432f979a2f546d78bc6865b0cb419740d197020c540b9847f0eca0c147ee80d119852fce2c9833101ba2fa60b5830497c715e424088ea97030c5405082a504cd2cae5958bf317020c7c5f48bf324de2f8a942c48109854a0e0b98478a5033c5c2d28f5ca4ff031c0628342a00b1244802527d850e0d0a93dc5ef0c1549e618f834a970710ac2148b82a00b10b48025251a4a21f5a59ac5f50bee2cd28f0c42d23c139d62fa8491085a39d43264ce98cde113467452778bea1f92347c31f0d1e3a9253dc42b14f549d661c87072437113416d51f1885647c28d4c33724360c0226bc5dd2351135626a84d6965b17bc2f88b2c85c704e417147a5856a17dc3d250cb8df61cea77cc48b1df2432c3d852738bbe15cc93946a78d4e1092939c1f30d591bde2f886f68b0b177c2c251e18bfa049c8f04b9587162e528f0d1e108b92e561c48b949a43348461c5271862e49be2fa842d092239d481247a38f463752936c1f3135d47d60f991f4a4d717d42fb8a62a4d33bcc811d02323a1499e2fa85f7150d49961478c208833008420c51e1a3c21122931c4070951099603482649a430b0c2998d209cc317fc7304f7d82be46426b7c3851efa0f8c6b7423b832e08ec0cc526198721adc383525f89ea01640fe525d8c1a3e7c327473f8d121cfa478c4cb11e1218e06d828f0cda218a92dc10f221949663018660a4af15f418b8c20a4ab47847c850938bba424a929c29d0f6d49463c1845ca49f11447df524d80a6066a925c42d090e401a924c38523b1491e9108da7860e369c1815245853a16b262dc29d18b5490e019803708691fce3f987e8a48326a414e89f8a47f0324257523d870a3fe291dc2b5203d48e6010803707253e561c290148d5b1ab438c82c30b7a16dc2c24ef988563be23e7c4370ef21ddc38c87cf1f2948de2b7860aa46b17c42f68b28a467022c01292249d133a2425a8f8aa4634884180522f9c123b3c6668f171cde1f6c79b51ff8bd647fa916c42108462aa2915c407081221aa914c5f10bde2a1a913c407095d41762ee905ca44b0c0c182808d2441488e045808d060939de73b84b51ee5488615e82bf0071487e2f885ef15fd407e2f1901ea37f46fc909521d86620d7a356c7d10d5939863348e60a4370a3c33052198c72198290bc301242b15642ed52138cda0cc4331462b8a8218aa7abc2b305852dce7ab864e96332dcc8ce8b18a42339e4866520f8a5a14a4906c40d1fb1482e7e681fca3f307cc8fc8edea4130ffc1ac51e18efe1e1a435c66910d5436618590d90cda4782903c29d03e61c52902c5710fb946c624591b0a40707cc4d4520183e626b25fec49109162ff28ffc5ed0bde3012305c5dd0c1547f62eb83009fff3ffc306445f856a117c0c251fb8d5614aa8fcc5b72309329e2f18ca6a3ef0c7c7d951f5a012474253dc42d14f51a1e3438608a3e70c7c38a51f1885a2f8a8f7c645090205e41834bf9885610a45fc51ed83e6267a8f5c18d04d1479638c91e49f5f0e2421b47bd8bc23eba37bc2b50f7a1bda8f4c38b1921479e2488bfaa3cb16dc16151c7838e471a8f1c4431a11478619891509e4b3c9421d51dfa0f633da8eec1f1070238aa1f2c42907ca34728edc4710bb547662f08ee8a36f46dc7cb4c87856a321c30645cb861e05cc2e551d79e4a40ba435c5ff0cbd13a61f6886b09d1475602880aca3a715f48ce51d1856a0b0a436c47f061e21b2635c37d18d5415682a86369b8f0c2c6e351cf82e606622e5c4750b96191a653cca70c6d47367d48248a397014405351c3856a470a8e4c29704c5462e44e918aa38f0c7c38951c5913a14ba8e1c1f105854706219817508e946fe2e98c56a37b1c5c38c87770c6e3da62dd84368f3312343cc4f659ed20eec7b25075a0ea1fba8a8d1510cc546ee7f18301036e05e28dccfd109cd46de15a8c86a36b431416282b515e114be297860ca36703641a151b1891a2fda8d7c3111b8d46b618c86eca35719a486b48f3803623ca8d4c5ef0b09469e14691a5836e0d028c1c56b2305468e01a8023023d46862f2866f0c8d467e38885c3058546762fb831f0c9d466e336865ea3330c748669011074d1e9e3bb87a6a063431481890cca32f180c298437f86fe0dc427a5195a046193a8c9c38109e9463e2bf85370f7146360da810b02f1462e30691898f8e42de3888773216d461e0f8838109f54616643860e8e271c4c68e50d9866243628c1c53b20b946063e3860e9fd71e6c3dd87c720123fac304517d8a82132c80950ed898e14d42b58f0a8d0315043404f678be63d9a809c6010a4d376e2d28dda8a5f14bc3e348238856208c2f590129fbf3f7c87650158856147c80a8436a2e7)) (q (ReplayFast.packedGroup 6 0x2b045c6c05909e92e0625a8e6296ef011462241e38bae078c92f4b6b836a042c0984b4f836e1c82260c03309812d1e1b88038968317748a54b359b6e324c09d8d9686fb0df41ef40d1899a0342563c5e3158d2cae14882129647110c75d4b1f9d0e3dcc1a48f2e96330ef46704afd82da11d2346c5eb0d1a1eba572c31d15c92bde4ef89ef06322802570c8392262273256bc10f0bb52b4606380c506812b261e083cd19912b062668565220e13da55fc1bd02ad0346068856090730c7c19089e08037006c41c4abd8526084a55cc5eb24b92ad62f5907e954b017c8214a99863a409487882f0951f10dc840842917e92a067058ed11e32333c79c87db1ce128fe0a6819294770c7486082f08d53178c3544969863a0c7c575492785820dd247ac057023d23ce5a3832115f9230624091a0912715b45a94109820e04242ed464d88fe11ca197d023233903462bc84cd065e13dc0fc84f500b215941b880d1011e0c542f3882308fe19343238675112611fc26685e70c023c842ed8efb0071224e0688579099a159419784f509ee01640fc882308fe0dc43268409011e166406980d7007205c4460482386e2143e20483de865f15e419780d1099a15e42b2840909e6208c340850f0056179c2bc83150cea191c266856508fe0f7c01a81f906fa224a411c4cd0af21594204859903f607e406884cd0af21594204808f01a6031c06b828905260a54411847f07ba00e40b88433118312bc23a48238af213342b283cf00560f7c01a837d104522ae18e8ea4904707ec0fc85330bce0b042ed85e91046185c30c8fb9026e48ba411c1f11182208c51f8a5311562774523848b24d1208e30487c70e221ce48e88aef15da2bdc4118ae89183271c4e089bf1392208c4dd40d18af2034419747b58ada18da0d5c0dd014206aa3b2c43308e91c5618e89b2895b15b4305432f862a09a413180a122dd03460158579062a12048d084cd0aca10240f881f903f6034427a837107be193419784ad0bd21d942f187b51156230438a8319063e2daa460cb41163e230457a48ab8bc62ddc5c68b4f0ada18bc49347b591561ed489987148f6b27442b687b4915727cc2b688aa8ecb2b1c3b28a99154a2af457088c18c660c742b68fb28ecb26e44e4856d0ec91936204808f0ba210cc01c80d31e421662197c3150af213342b2802b090246842f381f903f6034427a8371065e13fc2c7906d0c9922ae4f087ed8c660baa3dac9df0ecb18bc175464d85ba08d42d58ed30fa63bf2302ca8106422a3a256c4810bce12b2068c409011e133406883dd0c0a1744219803900ce01a4069801b0b3223cc47a88ab11820c847d1460587ba120426685e7065e143c256c5db1df60b02197c4810812023c2cc80d30072181477d85da81a3102426685e707be00d41be82c10bb6143c302402b862a13342bc822d0ac20344015817308fe1d946a3830480571ed42668579045a15842b2840907be0dc427a85330056023c18a832f0fda02841338297095a15f4326896788461ee62108a028c9b18c44e08a1b0bc615b43db44ad9476108c2108b92865f1ed42668579045a15842b2840907be0dc4015864d0956034404787b9065e1a0422784ac8fe70c7c77c432f862a166467380c7065e0c12256c31505ba28fc52987f304ce0a248778fb5055e13fc06280df24fe12b4182818912cd1fce18a80a1031a0c146618bfd1eb11ee63da80d10bce13342bc822d0ac2159420483df06e213d427d8023062a191c33a86810c3a187c89185991f6a339c06383051f7237fc91747b58bce13342bc822d0ac2159420483df06e213ec32680d1079e15f418a84812342191c33587b504ae06640ad8a3f14a639d45e58b2b1f2a2eb23dac0d10c9a15e4266822d0aca158420483df06e213ec2f38315090246843238ab9056619ac0f8802b011e099c0508a3f14a615f44ee89c70bee1ed406e816b060a0c5c3f9864e8f6b15f414a830502b639d451b464d81a213342bc822d0ac2159420483cf0afa0c542f383df06e213ec27a81f10a66193424086470cd62ae415987b5052e095c0cc815b0c1e1f1c3888785058625a455a84630f722a7418f8a86956b2b4421684608f6b08b426685790ac203442f3856508120f7c1b884f5062a1934240864715720acc33584fb03e200ac04783cf04ce02841168315156a1ed255cc3151fc60c040b58654956b14cc30787c70ee61c442be8ac1060a0c5c3dc82c315722afc7fe8ab4958314cc30787c70f0a056c0b5851f01ba163c8ff8ab908c62b046438b229573461456447b58a6615f41168315157203740b58fe3060a0acc18b87b90f692ae6299829506020acc55c856d21261ed68c28ad68c9b15e4266822d0aca158420483df06e213ec06884f50a6607c41be802300560f3c2be83150bce19340508267052e1ed430787c70f9a1c443448b19056616b42b682c313712c6618086590bb51ed618a80a104ce0a5c299857d24fe0c0418282b302b625a43da85ad163215b45ce842317b52c66866903909161f147ce856d16311ed63d987b50f0a1f246f7846092d325a42b68ab9a30a2ae24b4c5dd24221ab456b4967983e43ec7a48f411eb24824666464d81a213342bc822d0ac21594204808f062a19343f6c59301ba0ce45f4464d8c0e0b74299857d062a179c33a86f3065e) (ReplayFast.packedGroup 6 0x21d2049d295055a024a172c5d3223d0ab6060801d1f7104be047808b0ba204bc23d413f895e04be23e84788237053408d4093825e0ab447083bd125603340678599019a00bc109808f196a0fe40448c7f011632740468cab00c2032c2998cb90a02250c2b185670c7215e42eb862510fa242c86482e5012a024c09f8cae877b03340178213011e023432483bd125632ac65a8cb907f20db4280827b0b1224f43d690910a7a0eaa1dec3bd1257141442942e581163274065802d01fe32241728c96877b00b406580cd005e084c1de8137192d0ef6066802f0426023c65a83f9011231fc0458c9d011a32ac324806101fe0ef465b865d125632ba499c6c90eba0f5a495cca501ce060409f43bd811632740d4808f196a0db41fc8031003a110c22c84990f1e42441d483bd072a32c2470c0cd005e084c065802d11c217fc4a18137125614142808c971972110c32b8cb691c3173c43ac0cf019a023c0468874916706040e5412f90ae14cc30088b3025d2346046808b109d21fe046808b061a0c12427c30b060914b630184d324650ab6299884f0a5a0ab43208818855b022c650808d1976304406680c112662c643018d8f0ca619746698ca905d2190c46889030de62384156887f053a330258cc93319022c6406780cb0961320606680cb011a022c2e885d91b1e320432e90c89903022c650808d1976334c1848c809267022c650808f126532a60458ca1011a32ec0128031003a334c9128c8185d22342296c5330c0214b43138639103114b630084ff019a0234017808b0a6641b429685d71902430c0e24c81819a00bc8368cb3003a32a40468cbb1902425c8204c81811a32ec0ec808b1942022464080cd019608f46ef822105ce3fd2427c8530a6a213a499c47719be24ca654c20319514a5e01b803505814526265914882eb133401a822d057e1b1c0398fe3081205d41ef5295811a023c0395293845a0c347058269252303dc053528f8812339a56dc53b0a6e2b6a76cc5f11db24742901d203148517062e082c2a3f315cc8fc528d84e2082a945c0ed00292f262b5856d17914a262bc928789a61582941ced31c1a0b3479d526989a6162c2b051c986323e4c1a5821b2391497e3198fb2a2930a2c29848bb869615f445d4c919922452292ed2310a6148ce2c5852688af008422b52318522348a917c6310f7548762bd84f686af30841ab886aa423162c4355209881e101c1cf4bad83722eb2900c6030b1614a28ffc4b5039947c602d80eb04de1aba8edc6410c860662895c037005e00a4010830f246144968959124a01f11f424081789b431904322826697eb0dac1e98da1071d011e0238bf4971710a480742ed86420aec1764b4da3b60c1a264c579045a0c1418085d702223fc42b243838482005c00486e70d3e1b8404d81f70ad613241c18f0a960b2e2c5a683211609239e20088e68e473e4c18c87229b6719b464386629b4b36946814db1825e16626d4cd071b5206046db4da39b4606046d84da59b6606046d251b9806a04da8d4d165149a14d45285195949a48044e351658a7614dc525514b8096482a43cc87901b9451601f806e8e171b743855135999a04ec7044fdb86260662760cec10465338e2038fda99bf338c22c8cdea267079c2898212a2633b04397512ba2560a8287dc6070a9941661399058a1af141478150c1807a01ba177c2bb05dd42b60de8134a0ff02140418d1e924f00dc01a8926a0fb0c542bc88c0a08719bc26150398996150427b428b83ce0a2c836502381f2438280ec049023d304e09a910d018a304a7fec0111faf005c1024fd1851245347da4f198aee3c627d1c293042d1bde2f186f69f2b18e43404f738a763b7e2b585df1dbe16cc2d891b89e8b101c1ef4dd587ba11ca3cfcea50f3e375262ec059168d25563f489548f5f31743d7410b80ca489408580389e8314242818f4c9e73016c8a24f2f87f20db41d441ef846607bc2af4f21836244d278cc4cd0ac13c3626986c68b03174c2e8817312ae0c3c2c04efba1b211ca55ac57d15693be607481c9215a01ba77bcfd1210d1a2e34586089d77110c00242d385760c641694c5d98ba1f1a342c30d0d093a4e363822d23f91b1e2bc86c6983f19b460f4e8788fe4a0a73ac673112d123e0df848e9c170c3480e409b81ca026a5f2c6691c151d9623f876496c715ec5f248f18c5e2d8a3efc05d20f90c960d2832486af1804478401587920104037400582763c341e18fd70fbe005400283569ce30a9415180dc988b19ac23e8c449cc73cd48174e0b8bfe197c14a90d69bdf3fdc47a45978c06165c3304dad80ae0e4a664c4a1097d324e330828f23520c140888178990f0cd419980dc90e319ac1998661051221c2622c49b097d307e185921c896f071c25b4c0f8142459258cc08b011e11e21e5c3cb19b62c646764c098ba2174c08a4bfd861e032c066834324652fd607a80a889fb13f427b84cf07252fce189837a97d3121425e4be589a207e427b4bdf833a066408290e897bb00e40b7922497b70c748ca873897ab3ee40aa4bd39b5a322a5e6c9bb136e0e144dc4b638c6218cc5b143a784360e9a5e5c08b011a0c1a447cef7111e3a4a5e3cf331e86192c7a24b47811e2d1a5d6c1bf06052e7618e82ee951b0c64546476582e21d925c9c28305121582560c4cd09ee))) (q (q (ReplayFast.packedGroup 6 0x147620083fd1a061aac682441384fe067c67980e9079a24f21d6c13b19e5089e22183ac82a3031406b906d0516077c67c8cf5010a09ec0a8890b196e31f20a8c28b19f209ec04280d720da077c67a8021042e031467e822720c60544683422798fa02e47d68d0b0802146468141eb818a035c2898489055e04cc188807a817307ac05c8d0d18fa03a467f819f01ae016c8678cf5007e3e8c836828b00da148c0e88cf90d2242ac6818279198242e41ff8d090372089c67841eb8172343406b8cfb18fa33fc1a4827301d240f467a803f224a08dc67c86f10266340c27f855b0826341205cc51d18fa03a405c8cf10372430c6848403219e33d47d681c18516021467c4125849a0aaa05cd0c3033e31f404180b91a061404200867e817304940ad81c10106430c06c857d18fa306489b803703d6077c0f38cf5232214947d6903307fa02e468250c381ae09ec67c81e720d940460768f38921706fc679890b1a1132de0108fb8817311ac736402983ce33e40ef8cf5005e00a48088523017232dc681501183ce33e40ef8cf5006e00bc0148d9f1a06110c6848cc3202203ea853c27b1a1a09bc67d80b9202141a60dd8136a0cb0a2c67c50238272325e836803322190dae1f8836b07a514862ad8cf882530034094451d8b4633ea1d9c28519f607561498cb4825b0034007812c8173144c68580c9018a031c06080b918fa377c65940b98a46340c2898d0b01be00fc1e280710d2202e41f983f71a06148c68640b999e6037c06480c5007e13fc0428c1903aa340c1e183b319621a5c36e8c97017209e413d8cff1a1a1474290902319de04ec2218d090cba351c25783470966073a811c13715af043456b4c9780b63eb464b875683ab00fc28c8d0b079a32c427f869120ca075467b85230a3234342d08d0a83ab075413b820aa023408c06f80f918fa33cc8088cf7018e429c68190690425429e67980f918fa04ec0d1808500b6037c1e1800508864514684869121561d5c660827b19fe425e16f8d0ca0d300dc0649190a0470fc41f98d0519b2340a808c0850276068c13b8fad1f8e0fd41fb8cfd19fe34246868ff586aa351a7bdc139027639f60988cee9c1f110c59b413f837e19742ad813f0961377e03180f901b936f612682a89b3b069413987569983021413c874e990316ac685419599be03c41b6806107e2021c4198cfb1b1e06543ad874f033e06940d381a3034233fc6848cef19e20fc42d28d0d07ae11548c6817d22020c3c1bd48339a0e20cc67e419587e20db484883ab09fe3cbc0788061010e363c0ca8d09034e12d422187570d5e33bc68387670f22051c6608b6b0b4a031c0648cf11a1a166422c8649092d06560ca81a3034233bc6788b8916d506566c78061010e0fc407891050eb21d5c6838c8107e2021c85a8cf51b7a340c6ce84b31b5601f468080c50192065480c4dbd874a13fc28c91de9b3b0fc43b38dab1a023a041dd84249b1f09b4137827104ea33e467b91331a19337e1dd8d01009a334e6838c811fd933061f984251e5e3a04221908f171233ba632c1b1035a319265cc5a519f507a60f381df04c20fcc030823519e603c465c831104d219040ce81e919770d5467e4b37826e33ba0f4c1e719f202140f481d1006633fc1808caf04f205dc8828b3719e132e60f381df2046098265bccc323c532d62d28d0c996716ac67d4cb181da01c2657c1a519e532ae81e8cf499531aac68142a781920a341534ca5810a383a650ccf91bea33c264ec1a3192f0684632cc6519dd005e2848401212242bc1d580171b6932266838c8182a233f2079c0f304fe239e1e188e6927b140c0a0893c8fb713fc1388141004a01ac14b8c1922ba0fcc1fb83f51a063434684806919e603ec6618cff0fb633bc0de8c808283000c0078140990304dc48e810d047d31fe09a8cfd0292341a63bccf3034231966ff8cf0982301f45c4c14519f92da618a80a103392d9e1dd83c319b52d2e18e89e6960b2c145b48319167d2cf659e8b8906322d9a581cc1116060c845a54c11863e0c745784bcb960a0c7c18e8af2970b03a485348d1861a234257ec47f15f92d7e1f483e11a09089e1748226966f42541104b1980b20e62577c04f02412b9602b812092870dc41cc493d84fe4572495c1331d7a09a2485c4031f5924262f282dd18c92386312921b0c4d23467f181b70601119e0dc846702f521f60f181fe90eb0c7418f8aee90b704440bb4857863e2b92426cb5f166e0c645c24849936a47b44fd483d8aea092241bc3c320d120ce07c881382a201f2012c81300490c26047808d01160c1418486450bb211e2415cf9720223e4a067c48100ed009606780311fb20092403c23d047236f23d6c30b179514ae2bc881888f7405c23042e5811e02346ce412f8ba6175c29340cb8ade39f2049c533078a3dea012c09310ae0b9409780250196201c044808b107a0f146d240cb921200964178837004a032c06780c1019a21e4299882b05b60ad4162814f0e1e30e47ce871b10b646747fd857d0a0614ac429412f81960334172808d011614cc383834308f6189c2e9812f0612032c06784b1019a0d0c41b882f10b620cc4268849063245c223dc5330e0e033c066808f011a18e41decc770ac50b9600980250196033c06080cd0a6621e4046808b11a20cc486485d705ca) (ReplayFast.packedGroup 6 0xa046848443017206a405e808300ba149c3598737220a418407e82250c92126422c83518ab63412112c00d068a156c1738224850300b40138035003e19746a3834506a2488414083068a4f145c677812f19ee0ca41668cff19f60ba41928d0d02b600a46818035003e009c016800d07fe0fe46848d050cba10062ad8363868a488486443298052340c1f98cfb054e33fc05c83251a1a145c67781a9010600a468180bd01fa429422182ad85be3422153c2e901720c94686812f19ee145c67781a9010600a4681805d017a009c016800d080244148638f99054e1d641b1844319f2342415680dd0ab634141b683d708aa45d43248329069233ca200c02907e6340a174c0b9064a34340978cf70a2e33bc0d480291a0602f407e800d01b60a541478cff19f20b3417486c9054e05a41ff84551a12164c2584325825e33dc28b8cef035200a468180bd0a12100429386eb19f602e419282cd102633fa375c527025e33dc28b8cef050e33fc166890b0649149e4858cb90a2e33bc0978cf7064a33f41668cff0052340c20081a9017a020c02e90c70f2614240068355068619242c4450da28e3412192c0291a06100428b8cef035202f4041812f19ee14247e2412f825e00cc10a412f806641bc09742118cba45d2097ccff025e342c289850d04210a9e28b8cef01060174174832519e508460148d031a1a100428b8cef0352020c02e80bd01fa00d401986f119f602e4836828b220a036c67c906105d205a422a8e6c825f145c014815b0a6604bc1498210825f302409785270baa0452014c51719de1cc40148cf7006a145c67786eb059a33fc05e873309fe1d4c67e893319f60d544858ca519f237d46788083040a074c67a82a71fb124ce01a920d1969204e143828d19f633e405c8ca480531ccc01985230a321f0c014475d81923f623a9c03507de3f62399c03507691bae375840b1a12145c67783ef0362242c07e80bd080a34140438d070fbe04e42068d0d19fa168486a8d0a80e301c400382088e63068c67946b98d7224fa378c28504211b2636190af03b20b341044517801a31fa191c32319e10f5668284ff19b10c8e0d08cf2855b0fbc206840f0812340c6848d0508b23e9a05ec26d006641b405e42259a263412111c3c319be31f205eccf704ee33e413e8cff044a0bf4111827f1a1a003405e8d090503197409f8433096102f667b827719f209fc686855b1a0a09f467f822505fa33c41738223017a03f422c8d130d921d741eb83d506da3a0413dc6b51a05089667b827119f60034016826d044609f467f802701ba09dc67c80330e5e0a9419d422399ee09f467f826d001a088c1a2827f1a1a1024682840d1a060db42078d0904ee33e413e8cff017a03f417382fd19e211644998d12844709fc2c88d0c843b196490a41eb8cbe173c2af41d1806e0ed20dec3f705021d3a0cfccaf19fd01e6206800d0512377c00e8078832b13fc2828fe71a15058614a80f922150026632840104f602140b080090a1204a2004c08504f61004030890b0d661d543ab869107860034004416180c2242c35987550eae1a441e1800d09fe00263ec8227001233bc03781390269054614282ab046a15f461d83f3073a306420380b11a0a451c3a68753212a1d643c981510a2e0a2c67c827b204e1a0c2c4822505ce0c8c0b08cff19e2313c92e41518266084c67c81d1025709ec11140b189fe02c4094d13b19ed02c60958c7d09fe0fcc4858061001a1424686840f05123ed416f864919fe04a48af80dd19f2022c0ec80b119e104a613e806519de06bc16680c319e60d1c09d83290e621ccc84181290d5d04ae0068cf3055a0654682840722b6377c67b82890a123432014ccfb1a16168c686400d902600340de8d0301b20f240a8400d801a0fc468281bd195100360068812802b008c831400d99e6242c0148cf7002a020c001800d19e206d40db8cef19fe04ec828821c802b33cc48586f1005233dc0cf8c1718360054685812b22ba342413e8271096a33fc0f591270d2e1b740e785a71f65104e3b78424802b06f468180151a1a144467e8fe71a0d005648581bd1a0600a467b805f033e0364209827f0e9e42ac00a8150921703c467946f189fe06f468180d9076d06f60148cf7121633bc0dd8cff04fa33cc07886f118fa0f0c1f98f030a1234344858cef005233dc0dd81bd01b2035c27f85050b32342c8d5854a8de3242c3788cee927b0eec62f490b87e600a467b819f19e603c448584431a1206fc0dc8cff19e2387c13e82cd01061f7c09c813b18fa031403e490b99e60fcc0788005102731f468380c5102633f2378c0c5182119fe1bb90be844303a467941eb837633cc09d8cee82a31ad4680412b805233dc0cf81bd037e33bc67f911919e502e60778cf2805300a433f8c7c805300a406b9023017200a467980e9036a33c40dd8cff018a035c03686910d3242e4386906d051607440ef8cf919ea445c110914319f502e606b803f195500a633f8cf319de31f4074813b02a2343489b81df03ce33d467c803f00da1a4434c90770e1a00a467f80b9222e07aa014c19f036e00a470f812a82a331f420981508cff031406b906d004232248314525855633ea0f5cd0b03d633ea209cd070272104c68590d519f914761db8d028827147409c80d7082633dc1d68c9719dd)) (q (ReplayFast.packedGroup 6 0x261f78d0300c631f4058890b078619e41dc80db183234346da8cf7025234142038d09001233e46c682af02a30d6c67e412987de340c058806318fa0f0c48583b90cf234346da8cf7004a342c1e781510821034e1e18cb08163009468580b122de34340698cf70a12340c27f8cd91a0a018c63e8129206e3402094c3fd00820f245af8bf509ba151a058c0d319ee13fc0128d0b016212241558d0d05061424681854719b201ca058c02501a633dc151823509fe342c0318c7d0a96151c26e81291a0614241e180b11a1a065467a824d197646ac7da840900e506560e9803f196207dc37186988253009468584ff0a8e003466c8129032a103468641958afa30ba094c06901ba00c48c840d389fe44ea012c0d309fe04a40698025001a140c2828d0d1a060a2413240d399fa06540f480d3221507a60318c7d00ce33dc032822119de009c0068cff035e01e47e34195832a16846864195804a018c63e800d051203742048d05081a340c8a387550d360f34485806318fa009c006912700f33dec679406380f213fc173822500c633ea03cc1951a160b8c03c8d03032a342c0f48cf70a0a32cc031c0791a060a9c68681951a1600946798063001a0a2414082af01ba34141a3890b07e60f04207836d1a120eac0d384b50ea2424436e876b039e109409c908f1d0107a603c8d03054e34340ca8d0b001a0a4c55e82e703d216ac29242e7832a342c171c0f9196501e61538d0d00f233ec112c195190104961418124841b09d43a74195854e34340ca8d03217e008c6694195906633ec6c7890b19e6089467781a300ba0fcc68382e3027233f46d58d01077620ec3a79091041a088c0ca8cf685c7337c6448958854f20cc65c428188120a246ef4225804e00345c4813084470fcc1dd90e4841b0fcc03e8dab1fda031c680802107760da410984ff075505a66818cf704e2018448583ef004e00342d28d0d0812103c6828d09010e0db4111816883a334342048d05081e3424111836d010e018448583ef004e00340f38cf904de05a6632874f2122383c1d4412fa276102c67d9191006e2af465a412d84e202e402d84ff02821d5c3ed83f71a16144468640bd899a13ea038c36f217d00b628c81d1042500a60d38eb4804f00a468183f319e600b468682811216009c0148d030a2e33bc05e80fd003e068c0028e170e0a31f2016c0291a06089467b85091216009c28b8cef017a1cc40b440279216145c6778731044a33dc0148d03005a33fc0138287051a0a5467d8cf91a1a02140ec85091e0d009e0388281004e3432038c22519ee00b467f80291a0604b46848071044a33dc0978cf10a2e33bc02e80bd006632941028cf903a60bf46f88df519ea3a1411a8347208a33ea038c4ff0a12425a016c0291a06145c677822519ee017405e80fd059a00b468682810e9e1f7c85590af02720a9c1d190db00e2083467a42a7817a08947e28cf6841b42d463e402d841a089467b80291a0602f42848fc5004f00a4681822519ee14242be812d1a1204bc6788027005a0034042808710a233e4682840708de03748ba855d232d08361128cf7025a34240978cf10052340c00680db041a02140438cf91a0a0a3c2378d0d09621574284919710a108361128cf70a2e33bc02e80bd0e9e42bc1068d0d051e3d8c67c420d8052340c05e8509041904b60968cf7044b00cc0b0c3b320d904b628b8cef025a0b341128cfe825b00a468181611a1a142428b8cef0362110c05e80fd121604b4852422599e6089467d80291a0605846868509054e12140978cf10a2e33bc05e80fd001a33f41aa8df5068633e4435808505c603a48778c7c85c706c422182e31c2d0a9e0148d030a2e33bc07e8283050e33e467f82cd0d723c820b0c28119e6089467d890b0a2e33bc0d880291a06110c05e80fd1c2e429409d8cfd059a31f40b08cfe844b145c67781b10052340c22180bd01fa007c05c822518fa0a9c68682810e0a385a153c0b90a2e33bc0d880291a06110c05e850902d1089605c851719de06c40148d03088602f40b485091a1a0894140c085010e0d4467c42258a2e33bc05e81b10052340c22180fd075a385a0b4c51b1ffa0eba097c0291a06145c677805d017a020c0d4812f19ee0ca467d8225017213fc0b48d0908860ffc35987551fae0eba0b4c2a719fe00b41948cfb05d2009c00683251a1a056c0148d03006a007c32e816907f210046824169864a34341538cff0cba00b41948cfb05d2009c00680b90502037428b8cef0352020c02e80bd01fa4414830834505ce05a422a9174854f0ca467d812f19ee145c67782cd054d0ca61928d0d025e33dc28b8cef0352020c0148d03017a03f4016800d0512242c1408ddf18fa33cc09d83f319fa2c8c3ef8d09059a3fd467f4281864a343428b8cef0352020c0148d0300ba02f41f78409081e1acc6828d090eaa0a02112c3251a1a145c67781a9010600a4681805d017a33ec05c85270d661d541128409081e3414684828186da110c11183a8844b33ec05c851719de06a405e808300ba149c3598737025e33dc1948cfd059a33fc17483251a1a056c01a801f004e00b400682811a1208941b180291a06145c6778443035200d4324849908aa11641ef8d04844b00a4681851719de00340ad83251a1a33ec1748329025e33dc1668cff19fa) (q (ReplayFast.packedGroup 6 0x18bc34743878bc61f0431b87950e321704273435b898a16cc437856086a30c743284345852a06fc32e835106b619740df8295081e12c40b98344800b0fcc00243638346072a1adc1991fb63e221a8c47f090244021a1c5131f450b9e301849f0b2a197a171c2e305ce2872194c05723460e5a048c0910472223a192c15f1fb10c8e1488dec85d32ac4554838b15550b9e1c382e3070a2832171d0dd070d0ab63398902854f180c3314285987e198a140c31906422dc213dc3fb1cb9099602a805103350896186822d02ea00ac8dd4221820a05e2106c15f0769082e4b48afe8413208c2b24205840a14d429c8a0c840b283c29e8a4a83ef127457e41e9808a038c0c08e2302c9079e17e8c4e83ab15e4116830d04d107462f18fb283830e2c84341bd8ada49220d8c64506bd06be0dc926283532af42b0419f8ce60c4c1af416996ce0f24670416186260c2c0bb4151a26a39ba0a0cf35087504be2ba8095239904b62bd84fa825715f478c40c3861e030a094c7190ade18da079c429071610da061c9571d0e2eb491340bb837e12ba05cc579045a1592058c139023a2f4a03cc0ef041901b6189836080d306dc0c9406781e21b02031c053168d00962cc84090ac900360748eba801303dc1278e90800f003467b851719de001c0048025219e33d48539064804b018c012406585fa3aac6f88721005b11fc5b4400d99fa145c031800704fa33fc1388cfb06aa0034013c2db05ba188c0aa400d80c631f46798009000e09c467d827d19fe0d5413f8d0d001a342c1e68ff524fe195416e8d090cb2238425a8a0a800f018c003802581f60022003c0070176145c677800901be018c63e83f719e634341fa80250276342467b8cfd1fea3f1c67f402587e6340c1fa83f71a123434291812e800f145c677806318fa0eb428b8cef0e6200940038cf7004e002406f806318fa016c0169070804f0024013800d010a021c0418cf91a0a33c40f382fd1d5637c4390846916d1001e28b8cef00c631f41d6851719de002406f806318fa016c60b8c1b00ce33ec0348347000e1a4434b86990dba1c3467982a103462e142b7875701060e6a003c00901be018c63e806d00ca000c0034069804a145c67780690e62001e0338cfb0a2e33bc00480df0192018c63e805b0eae1d3c8388aa50d2242bc003912704160e8c27f851c80cf009467e835500d2145c677800919e6068c06f80c900c631f402d875720e21a44020912700ce3402034c08501063282033c3c304f5009628b8cef0012037c0318c7d19fe06bc679813b004a3f1c67b402580c631f4012802d807e33d40ef8160804b145c6778cff035e018c63e805b0012037c0128027001a01e483840258a2e33bc67f81c119ee0b344164009804a00b468180690012145c67781af035206c467f8cf11a12022c6618cb4804b019c0168d030012009467b827100c631f405c80b11a0201041e48f390282021c1ea40b1805a340c1b7802d1a063f640168d030012103465a406780ce0fd46844067805a340c3fa8d0100c631f402080bb005a340c004802519ee0fc41e48cb11a0a1a440968cd880cb3274679402d873a00240128cf704e2018c63e80b9001a03cc0b483c307e6343478184ff005a33e4046828f01ba019467780670fe2016c3ab874f1e72105434890af000e449c093820880cf06bc0588cfe805b009467b806318fa002413883f301720f0c78184ff01e634341ce8169005a33fc14a8067016233bc6f5808b064502c60d882ac80cf009467b81d9010a0fcc0318c7d0786002413880b900b6009c00687570e9e105434890af224e082409c81271cf900b60128cf703b202141f9806318fa0f0c00482710172016c013800d195e1d5c3a78691215e449c1048139059a39f2012c00903aa002414b80251966342a012c009004a144c65a4025805a340c0048297001a32e410981d11219002667d80251a1600240338cf70a3244ea033c90b19f6002403480b1001a030c8af806707de102c202840d19ea34246828d0d03a6021c702827f209a04ac10240c3921633ec004806901620094685806318fa016c0068cf9010a09dc82090af209a04a406180dd07de102c8638d09025731dc64c8cee8187023c0618852825333e4042890b00c631f402d8289050e343467f819f0379030e28585110acd019e0928cfa8013002468180b1001a0544682806719f202348af915b19ee030c0328cef00c631f4398868304fa07da033cd030162018c63e81511a0a04ac0338cf704ee04a43418c7719dd019e004800d00ce0a1443c412b82a23414681812b21c233da095c0b100c631f48a3874d212a076413b868322de34340cf812b050e44720a8cd0307e6018c63e890b0012016c013800d011e456c67b8151018633e4157916f050e343467f819f198242bc7b882cd166d030e00680c322bd0546004800d011e456c67b8d03016207a4686828901ba0194677852102530fcc0318c7d1216016c67e835519fe067c1668cc1215e24fa004cd0301b6002415783ef0162018c63e812919ee33cc07481e91a1a103c20481511a12341484880871d5e07de65d8cfe83d309fc0318c7d1216239a0a8c06318fa10242864129a2aa1914320828b219e09a2004c0b11a06018c63e8c19001212248b784091a0a451c3aa869b01a600fc67a825902a1) (ReplayFast.packedGroup 6 0x3cac5d142f7861e3d42172c2e505d2282424d848513e20bdc4b684bd096e142e2108996896f16ec25b44bd8c6a2ee45858b950b2a3472172ca0913c62e8433485e5061e11fc0b9864705ca30842a9830485cb006c50482e90936278c5d0866905ee0c3c23f839102e60a9c60484a5094617fc19b83170cba27c425e850b11d20b9406e86b70c4a31fc63846b788a2066435b80f718d2169462c48e988422e62285cbb91616481c53444bd89fe2e842ff866911d213fc4f18a0902e611fc1878ba108a2151c93042e98b7a16ec174896d1e560bde9168aae85d32e8417484cd0aee46ac4f18a090cd2142c23e84bd2342470417b8b3708ee210c3118c2892db2e8c382c421171d0ba65d091ab13e20c5c4f18a090cd2142c90882e912da2eec58789990e0a2aca4b6ca050b7a16ec7958aad1562070455442e9974246ac4f18339141219a4285847d097a4704226813705d204745cf8b0712da049c61342e993c628245d086690a1612f4226811d0b7a16ec1c88f2b05d230aa5d9c58b185e3c64355914890e7006c2198dd5007112f623e84bc8a1721cc285855510d9046615f81188387006c0e14ba1854e0b745048c63188a113a5cdcbbd08422e6a505c5a3069527c615389f08f73162c78647978936381a25bc4390f2e12da19bc3370b26198239fc34f0e7e1b8a153c2a70f72126c504c63114111ee63dc8a0a8257086c0954b098cda180c2c58660854f278c198866d054e2e845d98c9916112ece8d58631176a14dc5d94ba193c60cc48d58631161232645d0868b17692c264f183310cda46ac33282a71d2a46fc6ff830b22a204cc2278c7918de314c63a8c3508860b345844c99a426174423e8efa992f162c47f44bd893612f2649c5790c8d278e31989e29923134c2c585610c7223fa644c6311f61320617e817a98ff15041714ad795ae04c21c6c36907191a2e2d885bb0d1531f6339831306c931de2bc856098cb03fc22a816498bf02a40c94c3f9eee3b742828f6c8b0b15ac2c247df856a1f7a61dc66b24b111b62b8846c983715c42638ef69833069c0e54c178c0218a2608c58b232d303e263853509c908c62ec843304620c1a606c057249930262bc822d18620c142e685d7037e191c32a86c697fb177c8764bf58bb60bfc7604bdd8bda17c44ed4bb78abe15941478ec08d9343d43648ce486af162c1ab4bb1a15a42a48d54baf8b2a0b142de85c31dd12eb626881df09ed00367af8f4d07fe3d347398e0d001a33425d4d203138110d623e8434974b1f448664a11942214ec8714a11a1be284211bc2371a651d761b7875c97133dfc1dd8f82970b18cc2b6880896fb02040438d2696e311ac203837c96cf0c341804b5d885a2df25a8cb5109512d5e2ed8433886610c401c4b51896219ac3304b4783be012c145906d05263c648bb49ff935a0a744ff4b3d8096080a25ec66b09792cde87e8ae509f52c8e05c84090d8d2c0e028820295ff15c43544ad98af2136c115856095570c34116908a954b178c82a46f9811a1be254dc08320cd2a4e0db82fb10b52a368f38c0c941f122c2438bae9193232430449598662255e1858300928f3e5c7cf919c928718bc653493fa4da272249ecf611e823b4a403c807000d24ce923833c921b24340c949178326067423f8b4e921b38a40be490b810a09bc3a748e78c8218e426148b3810a02046a548798cda0cc4036486f845a3c62431d0751d49214e2e985d70a5120ee2b687d6906f152c34148338c6218cc5494813837205ea3f8d017128d1f7e2f8904e8fb717747f547b190ae2d423d3c485096d1e962c5839e8f2702241304295852a0d02385c56b0ada2d5a150c0ef05421c2c0e747559fee2b923a9ca8d15351d4629b8b5c8b6f0c7431787d71f82428c2db8b9c8e9b18cc82e473586320bba399c5ab0b42399a398c5e10bc626ea389c56b14391c3656c8991038e2a82382c1c70e2509e613e82791d7d1bc65818b3c8dd70434834465186421942373c3210f61038e0d080e28dc715bc92243b989a60ee2370c57123d1089e1ff82268d930f0441b44c9861a1322360c08523e103ae07591268d730c4c60745218c5e148228dc0d70a351ace1fc8f8686d70f841b542918b920a42356c3f312791a960a690468d33134c900468f81c24302286c0310a190b9e33582e68d0715dc35241b5810241fa0bec1b502f919e619b8c928b8b17842e245cb861e2f722e0c5e30d5916562f091bc89d315c427445278c02454a292c5f5200914862f187a48a3b15cc48b451b8666218a28bc47d23dd143600e8bfc8a1711fc2e544e797522edc2468bb0898b07fc10181e11b4106be23781ae895f015481440e381c622ca24cc053128512260db8e2082d32d9c0b48f788523173c2eb820c842f0a4410b446d8716324222dc3e108b510568b9860e8383131c07985350f4e0702208c5d90ba2484c2368c5688030d8414b83f687fb18048be8f0f22f63f3a1fdc67325090fde73c8608870715bc3dd42b98bce1cd206ac1f301a907d60e9805f0482010c04086e707061a7c3708019013607d415c856d203d0f561ea80dd094a36ca1eac4a30b22466a125c0951f52092a1dcc58b073e159c2bc86ee8767177c2f08ba4875f15942af83ad851e16621d5c08521750e7672d8df9027632b21cdc5f10c1502f62bb80bc872f)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x33f61ec89718b22157a4b5c97112d5034e01f80d2992b201c6dd437586ea41ca5cbc6571e8a157a1e5c3cb132d2d96672808d03862e5c01c43af881e0eba191c4d30b16180c3778c910ac20c8c90c4b5b8a6e2cea5aac6310c6616c45b08b5b16ca11b45aa45818b0205cc00d85da97d71eec2948bea96933364890855e968b33f464a40cd89b6033257dc3a31e912afe55f916691f723ec190831f168923ee573831d15f503360e180cd011a339223cc8fb086611d2218c17308fe10c41ee847892d3036c8d9484d8a06140476b454f818e03242cc40cd838615642a780cd1a0d082e426820b064225a45a44beb8c5e18c45f54b89853a092a5a5cb89078e0f047bc48f3969623ca5ecc53b0a592e6e5ec8b9a9a1715ac1cb4d098a7e41725b0c6310c662d82605d0f91815341e26c8ce51fa6166209dccd11ce604ec7064a758ade15b42b58a749a0b101c8cd4d039c2a0eec70d4d01829a418a67fc39119c133f66dc813b1b3133ee7ef912f19b52d7e5af8e811bc133b6211841f1435337673d8cdd0276385264dce591935336e66d83c7079233b24b7c40d233525ae4b5842112dd25c6211841f12e133e614583431e3133c66788cac982f19c460b4cf799ee140c2828f4e99ef3b2c2808ed499eb3b941dd8ee099e73d241e18ccc99e30f0c7654025804a1582147c28f046533be6728fb5004a13647e94ce58ac2158c04781c299c3024c4cb4cdb9efe0f3466d47c38f8641bc1b04cdf99ae42cc1db4bbf97ba182a5a1c10306bd145628a8324941f2d0451744e79686139c5078bbe8d9303a40e7409381261b22564cac919bd1e563ca8f8499bf33441e18f4c99af0e9474a886a99a7274c0938a24998f150440047959e7a331a272c5e10f821e541c484e50b7e47620b1c36506be45b41438162998711fc15c4cbba3162c9a65cc73915d901de23e8076996f02340448268996b22ec52b4b8392320b241354b5d97062d72659c46f0372417a658cbc117db10845f64caf98da311c0ce4c5f826a37fc86980c518bd32960788ca4800b03a40024c81836e3202607c56b181d32ae240870485d30c341744b7d81062df2104c2090ac101960db806491c319bc470413f881e04fa33cc0d70cf10ff62a083fc878b0f1486b4091852e0242654c0ef1b39019e0d38066994f15e49494ca5834e47fa085d223021520263198808958315dc56040d18af203425bdc385247a42045fb48bb8fa21d0c3e68689053a22ec3714b5d96ba2dea650c48117e604147ed44d789ae275264ec30f0339326631c863d04c5321e0b98da6856306fc8b6425784ae0ac263fd0a906bd040e0ab810320d130262f889d497970ad47924b31964e462c5444ab98bde17c459841598b462ae2081c1590206055a32ac1b70ca9214e2ec85d31a46214a546d1b115192de62f885ed16752bc639c91d115e12c165e58b0496b32de418c8b5895ef2b8457b48e99812098a1d9c60707650b460dc82d08127024c1e083c719ad14a67b488e889ab13542944c79829e0d7a63ac0cb133531c618a82b898df17bc2f68ace8d2b367c34a865e98d33c64039859107bd317602880550339314e2658f0f06de483a53bc56f0ada29da61ac631019530ae2408673200523ae2bd88ea984f14dc4e24c158a6e27f25d1c53f1fd106a609981a8957b2dac5d1482584262af44124295836e0a52604d1cb04cd078e2eb81e309ed301e23e8646951b2a3460341ef83de158a5dec3131c512eee062923e9607098c58182669773007c0518916849715d41254bb58e72378c8794bab8ada48ba2d3c48d0bba169a4aad18b1451169e4aa85a70f351f9631787e49747040c6d44ba1861a3a4a1d9ca1107652e5e1ee855e9687139c245849117552c462458fc095f3057457c4b0d8ce601b257cc7d721461f2a1d9c3b30be22be430443b387660a9c8c18b0c95f31f1c1d982a7172e1e6a3d8c58d0b1e0372140c7b105022be210fc03f043d0a063d882811685215e2c68d9b080a0e7a3d8c7b10632215c58845318a620e7a5cfc5df1e152e66301858b0ccd2e5e2b6856b172d2e560298de8972305ac55442cb85960d7a5c7cb8f07c60f846ad4b8f9e7e0fa46ae4b57969e1c8425090fe961f0b841b24b0b8e423f6a0d5c33303550a1614280690cc52c1e8bf826295672dac0cb4999a52e0c92168c2d102f20afc90b42318902266200dc01b04611be600d86f89563006c5ab4433803610ca257c01b095d24ce00d89328913006c24443d580360f5226ac01b09a9018e00d8062955f006c62e46f580361bd2556c01b1b652aa600d8e7094d3006c64345cb8036172a196c01b065906ae00d81aa9427006c9104a0d80364892504c01b22bd281600d8e2093e3006c66140dd8036037201cc01b0071278e0e186c6933319ac26145318d5614c24cbca05141a0ecc4cb8b910ad60a9c3dd8775071610ea4cbc2a70ad61eec3ba80f3140523a68ec85b505d51c1622690428dc30c5c06546b78a9a0ee2296c6e123010ee6296869909560ee22cac5d106fa2dc460a450b8b2221aa25ec4d30b16159a25bc5ed0c150bde1868c0885d308b48fe80b8815b02b440e805101790b965c99102854f0a9c3178a12854f2e8433485e51412278c174848509360b942bb82f7136e0a9c25e84b708422db225bc50b096e1c1225ec5bd0b76) (ReplayFast.packedGroup 6 0x2f741fb4197803620ac31f852d0186162c0cb833114ea2f7425b8a0f209d065e00d859308fe0c4c31f866d00da0aac07b819902e61d32061c6071056006c31f852d032e030c1988a750d6e130e5ee84c3134e12da261ca7516c2182a061c3130cda01b43308665227e455c2e384a90986030c58680ce832f006c415863f032e0cc43a644b7896e18cc4d941978c0e20ac00d863f0a5a31143368a7500da198433286030a8a44ec0cb82e1215a319c94184d6832f19b433086030b9e199484d8197029e0e942a4419788fe0c4c5de8197001206bc2b3463f8cda181c8d48db50c06162c269828b0cc232442b0863f246114b6296882b00361c4c585905d0c66279a585c3110cda2ba61988672959715ac1c34a8f80260c443368665093e1284506caa906c119ce11684c922a112de25b89c48a5b283433991f9134214b44d14a0f856a0adc4e549a7a3f2182c31889a6941b006c499c955138523c6198830b0cda0d8243cc58b187520ae415801b0c0e2842415c82b10f2288c2968a2e90f320ac00d8a4e865b15e470581d50d72022405187af065a2c8c2eb81c302de30c2438c0b916460f7a41cd18b178120ae00d871316811ebe11682e9109e2e842048b908f2f15e411686c711a21ec4012468d8a76293a33ac53b135519ce4dc85818a5a26ea294ca5b1a3a299a23bd29718d5023e045808f08ed12b61898f50886345d4167421f862a330a0fbc109166d030e2408ca1161501de2538f591e9233341e184e6803737540fb80bd070201dc00d8529141e00ac10f88f1018643342f587c70ee612b45899081162d0bce318863315d9087e303911b19f2152c104c4cd1bc6304200dc0770a52181c23f821f003619cc638401b8a5207dc03b801b1baa08243f680bd0702446c6ea8cf91b662f746c7421f8a5207dc03b847f017a0e042bb85e70626191c33680c3043e108459287af165d087e58987af162908263f68b4101872ce42108b20803711fc26680bd252a179c187817308623034509801b0b02030a03bc4cd017a15dc0fb85291baa179c615807705e6087c18a8209019e086c33a421f83ee087c179c1f70aee14a42f38dd5061e00ac0678d4b1682277a03bc5770a52179c61582f3062a033c068821b252a02f403b81f71baa19d64e689cb136246644ef42f38bce14a40fb8577252a02f403b821f8fda272c31984d683ef07dc05e821f1baa0e042f882f283ef2f1410f81f70a520c5466186070ce507de2948bc508fe37542f88609005615ec10f85e71fba07da19fc6071c1d0bce30487c70ee637d42108a8f144d07de3e3872505e607dc524842114450bce4f4842113c9087e179833f0af6179c2948315019e37542f8860902fe02f4266802b041230ac10f42f3867e15ec2f38529062a033c6ea85f10c1205fc60380d1017a00ac10fc21b05e60ad419e84b30c0e0b746f08b8310723a84662868d043e39a2179c9b5105626ca15dc2bb05e50cfe3038577223602f419f87970a950cfe19f80bd0702352c6ea85f10c121f243e387730bba2faa19fc5770a52179c6ea85f1252a02f403b83811a96363a0fbc33f02560bb203bcc2b09020c3c0b9843100ee3034506801b03ee24ca339d11b19f2383433a44c39856120433983130662307c43c82e1098631e45f9800901ee256415585d310e1227644e91890c111fb62b7856d14bd14a63f68dd50c1e26c43e38773017a0e045658ca71c3e15b482e85290c662ba270fcb1302822b9a3cbc2e70b16180c3d287971ac51fb63f68dd50fbd1fb605e8bc5194e17c470a87ed136538562b689b89597446c67c80bd07021dcc303854b1baa2b2a5e2cdd50be218243e387730c0e446c2a580bd070233e4565ce151b662f12539c56d0ade29ca4c7cacb02ba263a70bc63313dd2f163b985dd0f362d042dd82a7086e107c5e24e15887629b2707ccf91c1b36cc2a542a184e60d241504e078c8a09aa653cca700a60752507c0bd223637a467c8db30702375430787c70ee6352c2948a0e9c0b26e42ba899a9beb28548408a189bd3446c303854a9bc714442558c2e96cb1ec45b24de18fa21d0c3e3872513be27bc8e48a00980f19cc6034dd58a66446a5a5c47d08e915261c885491696265a648cc9116e212f26ddc58b1e3136e60d790d8930b26145108095135914c626985309b6b14cc34c91649b6713342bb86030b1614c26cfccd91b3e158a5ecc4b902a90ece255809307651d363a689e693d7164c2c880dc8e9b29d43a649e793ce27ac5ec89e49b4f0a2c6fe425780a2095a5ebc56d17ad2c3624f85cf0cb62c340048de9004639b2536c56f0ada29b22cbc66d0666165a6d1c56d0ad62dd2389c56d0e25367610d83cf00e5357630185790b1635743d24d9b8cda180c2bc858b0f4a325c3308407066a12a26aecd5d1fb930262f78c089b3315b45894c1b8716306a6c7c6090c161f1c31985bb0ee610dc4f34d8d826e05526aec4652335356e299868294f315bc2b68a789a9715bc2b689a08a37146c74144e58a7a1392686c66b0b164a2464b8c3b04523432191c3230d31351e2b7925297f32fe421b47a38f461eea060c0c120c534ce2b2855f0b263a0a693cc6906e201ca689cda3000d3436250833a8ccf08cc39780d701b6164c5a886669a0f15842b184d907bd05ee0bd81b70372198a57ec4a515f9)) (q (ReplayFast.packedGroup 6 0x156c75f826f18f2441474781a3216a051c6fc4c79a1723802635c3e31d9a0e561b8855b072a3afc2798e011d1d30ee026809b07c632f4766409b81363a3c6e0814d216904160bf81811c62041483c4c3589ba265a60dc0c51811304609c839d222a3702606ccad18171a3c604c139073a300e8008dc0975b2eb48bc4b738cd217fc4358ded0cc117ee2fd831f0afe2dca17bc173045a0bda600c6231e4d134691c84d08c7f15e418a826b21a2028c31f4bf78c02114a312c6010c492d4650286f916a119de862870f0f06428c28f8d9d0ced21b65c988e885ef0bdc4364baf8bc22eba264c3110af208b45d082e909924364204854f1f6a23a2403c5e7100d2fce31791f697df290c2108a1c903320643d84bed89e60e42370c6e10782340a370ce1b078e384200ac015206e0ed401a910d1935123e3708c94868b123c1a24beba27e0d8236cc6d903092f9e2408bde97c306fc502462b8c0218aa0cdd10903352f1631b91e50c1523fe30088fe978300ac65380bc8527132c2a08601241e40f406d82931fb245f25dec331061600ac3394bb983e23752438c52d10e114c62bc9289051614c25ccd27f1af921ce43989fa818300740604b918e3243125bfc5db1f9a044455741f58272311c6e741d383a607d49464b6f8ce201b2504c63d0c720aa48758a0904d12d5633392689617332c6678459193d2a365858a8d18051e8e2b587a28acf0c3433683310ace19ca59ccc310bae02e259bc429037926664cc8fd884470fa47db8222964f144474a4b2587e20f847d54b1785f63872586d2431f992c2e5468c0a8d2b321c258415f82be1a5257ec22904d12be64d2829d13ed2b7665f8f09077e3c12566c58b0a612b0e06d914c951f31ac1ef47db8bbe1f6a30cc9d7024e28c2106ccdb02d218641064a7d850e3082520cc850786369200ac3b7076a032400a4a3d8d6a3d224f3c3a51d2a197a4d5c63b1dc5269e6e883bb1ba51e063c090f704cd23fe2a0862690e70a744d547338e663a342d28e649073344c1dd8da489a315ec26881f909f51676317927b0b3a36ba415c5770abd201e2bb8c2a8ffb11ac25447f9899a00923f3d00d0ff10a46148903709e906a60ef81a88fb717842f18ac28f5f2e4c67743af8af20f741d7808e8b7f18bc8ec85bf173d1eae2f987938bea28d23a6c62f1c2d1b8600388070482371235cd00115651ade31c864306c919f62ef8c1a89cb15ac27241b18c7606c231fc22b011d0df694485650b1a0df2046c08d0f250c1e0b78306875f0ebc2af408f88fe1d9404745a7a0ae0d7a2c4d13f06b916066ed8dc88acf1ebc5554549896a2ea2296c03722d114ae00981f11ee514a60ff80128987350c2848d78896f3dac2848eda893749a4145869888f320cc82e439b8c5e18c452043998732006c1ea883915750e661cd801b07aa0e643f38bec8737006c1ea8acd23162f821ccc4b70ada0f54009801b098614ac1cc87e707361a3423c849b0c6228f224dc5dd0f7640242ee853717de0f6443c86e10a5111e633586070936325c8d4439b896e14ac00d83d509860e642b687e70a5a0e6c3188be700360f542b68c4508f114b61ea801b164d0e6600d83d500261774601866b073214dc60083d9192e21e453e849b062e30d45fb43998ada0e62295c4c30036004c1ea84b70ada17745448add0cd614ac56d83d9192e21e452d849b062e30d4569452b80360f541cd8631188a2b4a261c56d212512de009801b07aa12dc29f8b6e896f006c00983d5154222745bf447996820e6456e43ef862e497a1ecc7b91a190f5629d83d513a217c430487c70e2234744dc43d58a7616042b883988797121418b8b98876722ec52c43a18c5e1eea13fc56b04fd0e663ed85b10b7a413a13fc56d157507ae3358cc883d311fc23c41c389b233f20cbc5f50b4d05263198af8828b18c49284115862a2ee2061c63317f9023e0478872812f06840f440139056030c0cb8331022a025c1528335002627aa08ac1971056025c00d863f0a5a0c4c0618d8b06620e840a2833513d5025e41580c3032e04543368097066a23fc2bc852b24122aa204bc82b0cda006c31f852d0186065c19883d5022a0d5419a817f0c0e151410b80131d523b4c7398aa907de3d8413f82350c9215e40a484070816158c7a0824f01e216246b087ab0086025a0a4c3ef1ec209fc02f86491ebe07ac0d384ab1e8221442c480f10ff9045600d882b0c7e14b4061819707aa0c4c3038d8b06620514534801b022a12dc6cd8544828b0c4c35c80a10c82476c0ce8105169d045618986071b1619b400d85790d7209ac53480a30766101c205855f0baa175c2e484d903863f741cc818d03220d9408a82e1029205141e543b3814615e456c83130c0e362c336919b03d617442e985c707b23f7401c8399031a06441b283b3022a051417044b797c6127c2e3919a87ab20ac0cb801b0c7e14b406183a1866611fc2bc86b91fba0e842e383d487ef302417541978186181c415801b0c7e14b4336806d05460a9419681970b16004c4f58bdd07ee2d5438982ea87ef2bf42e883d4832f15e4336806d06262a3c33086650b8e173c30184ad0abe15842a284ab035e093c0c9835f0cfa33fa061c1970186006c53a882b0c7e162c1fb833109850fde061882b0b16006c2be8a750c7e14b4336806d052e) (ReplayFast.packedGroup 6 0x176406f80c7189601746568c1b00b64a2c67590ab1a7603dc01480a11d862fd44a28ebf1d9a0fc4485405d82fe018c76480031cb601e42eb85d301be031462580f901ea3b0c69d804507d22ddc07586a30dba169476a83451d8e0d2413981cd039204e420d8ad700ba1b92031c063195a3b3c6e08105829a311a04dcec31cb63b1c1ae899480f306940d18ec700cb1bac6fc40639cb604146fc81a300d6306c02d800301be1fd476583f302ce03dc761809b2156242c75f81ed00ca021c0418ecd1c6204440314065800601ac72d87f51d96059c07b8ec300b604146fc81a307e6037c60d809b2156242c75f81ed0bb2031408d8ec700f23b5417c813f0222048c032411b80d6396c3fa8ecb02ce03dc76183f31836016c654869101a5041600180c5021a04da07ec45501f903ae00185d70ba617640638c4b046a08e407540fda0323b32075cbf51d7d034e656809b987644a204bc1051b81000e0018ece8023088471840038006004476580eb1a76089c11f8ec901f23b0c069806107e60fa404d8ec7012e084204dce5b01f23b0c0408ca90d3a026a04bc04507d20da41f980611876115404b8e3108de3b3480c875b0e9230d41c74097808a0fa472d80f91d863eec04b827301fa3b1c6e083450092046a11fc22701f23b0c0088ecb0b4a3b542d58c6b1da5089e07580111d96000c72d81679a7632b401e83f31876037c626820101f6304435086c30db61d6c3b582970d1e1a440808ec902ce109407183e3044738c46718ecc82cf02041f9806101be31242598fe108aa088c1f183eb1d9a11bc7188181034207240b387570636497a111c0df018a02643598c7882031a3c34987470d221d2c01e83e902021ab41c6856f114d03ae0018c3b01ea03dc6568ec3182203ac348874b0006004407a8c1100523b2472d80f71d8632b476583f300c230ec2d28ed500de3b1c16f84ff228e3354766406f862e0d24654835d11a900a672d80f71d8603d46568ecb07e6018461d80df00820d6403784ff0d2242ac3a285a51daa0b7c76381a519820dac1138ebe8023000c0648c4b00523b4c0088d3b01ee16ac76140119896032400180291da61fd40088ec301f232b411185a11daa08fc7be86571f6908fe76483e9000630ec06f8c4b047e2dc476683f1084a12cc2c58bba844708043b540118006312c0648011005314541d240039da2000c25a8e5a802316ac76940039da2000c76580111a76396c014808100c20fd461d80df034e088c033874f220a1d9c1009095084a32b41f183e901f23b347648ec3009a16ac1ca8ed2844700a41fa8c3b044632b407c8ec304e609bc7638ebf04ea1dac3b490910eb2156c766836d07c63cbc13d83d1088638c422a8df905fa05f213acc3b01be10941f182278ab63b32111c1a7005215f41fa8c3b01be03246248c4d04021dac3c7842507c60fac1f48ecd1d92358c2ad845504f2125c93b8494840301ac61d80c5044500a61fa8c3b01be00a4766836d07c610943b4875907a500a676a85a51d8603e403082010051088e8558c0a840316947618e5b034e03e465683f51876037c06485830b0e088c76482010f1e125c22a8d62840330ec06290912156089c3478df90272300a014ce5b010230ec06280670d223032008c0031d963b4407b8ec3002200a4069c5a51da900a676680f5195a3b4461d80d300523b22069c3f500820f844894029987600a403989968053014c7668e5b01ee3b0c07a8cad0052034c12a820109e62b02069ccad01a63a3a014c36d010e069c03083f51876037c0628c4b0d221a5c3a5802919521b748a383a91d8e13fc221829b0a9e37e40e786590ab204e456b40119cb6069c07b8ec300c20fd406f85ab0b4a3b4c76a855b1d7e09bc4858011212209d2008c0f71d86018406f801106d24414764909500a60e5213acc3b01ee3b0c2d28ed507ea396c0d380f5195a032406283a90fb2110c27f8df90ab6153c75f86490d821e4424b845523720f7a001ced100061d7476682751a7603dc33f8ec284eb3b44001875d1d9a2c9465680f91d8609d41378ed50ab63afa592cdc107ea30ec06f80c9164a1a6c3b78c84964b01ac61d80c519021a3a3aec3f518760314592876b0ed242ac3ac869f0eba3b0c07b80f9181a34ea640c13920020e723aec27304de3b1c75f8c871a7632043ae8ec8990340645bb845508b205fc6408e30990f30ec07a8cad01d604e41ce910f1b812c9661d80df084a0f8c1f08d3b1d9203dc7618275190d000e768800b1a7603d407b8cad1d86000c2d285ab0cfe3b547698ecd00e22c947644003995a016c72d83f51876037c3b38003153604e41ce8b6b1c61000e02d876b0ece42ac033800300dd19fe2d285ab1daa19fc769400b8016396a643c5ab1daa01c4769400b81023b441fa8c870e8a019c00586ab1d9a0f8c1e94c879876037c0648767190b10941f48c84987730ec767405d80ba37e263ccdc1020a3b3261dc0c9187631e476983c7190931e661d8b271876032476a8c79190b1ad47644c79879232b407c85a51d8530ee06f8cf11d9603e407a806107e60eec1e08ec31a76396c7648ed3010230ec34f8c6b1daa09d488281a1034638c47758df898d703e4761806107e603d469d8c3b0d3a1d1485c869f009a31ac63c90851d9931e607c8ec31cb603d469d808101be))) (q (q (ReplayFast.packedGroup 6 0x1f3437d86890257091409586e2827f15ac5eb41318ce20d7a091c6310c6e1cb42db8b9d18aa124c0ed83aa8243179c77a411f80ba2f0208dc29d1401039e2618d8880cb039c032411993d6278a082c3111925040692a924a81ff102c4b740fd8a82189207ac6310f3503ce854836081e340bc21d80ef870a281a076cb8d09ed03ae26784fa81c715d43dd40e184a6441a069c15d0ced027667b893c813726c44ce81f313b1026649f8a4e812f191c2e6830080f3434c559406f8f623c32033c5e10bc62a12031c30b207d01862f388ea80bb133405c81f903f605d41ee803880b7132c27a86b507f9013e2bd868120720ff402c912e808715e44b8404188fe0bda01fc29d136900a60208043007e3b7c01440419092010414e8043005226947cd87c70ee60a744d080f31345010e4398041807e00a415482dd18b229d482e403f80520b7433a82a90a7621cc62c853b13b200f62b78e7e80530aa44ff81ff232a0b7474b40198b7a3482008ca0f0589002e321863905961ada002c0490296047a001c0ef22d500066e08ecf0006000401e8ec88003000c00086a5195a00441f88028800700043528cad1d9633c41f980111d9203b400580050966000c00084bb1b5a34ec1b8868f1d9a1a6c1f184128023002c00284b30006004494591391f55002e00284b3000605fc00c8d3b009e061c72d8e31034200fc76480f103961b6c855928b195a3b3c0a6800a807f006469d8e5b030e38c40d0817f000a12cc00180f103961b6c855803d00f232b46789128803300140bf84b3007e3b2403c8cad1cb6006401e8cf080330384001868f00321a5c76886dd183100fe0008ecf0d4a05fc0018ceb1959006607880030d1e1a4c34b869f0dba397c0718222802300041f484171a75001672d8ecf003200043528cad000a3b24008841700063b2494586930d3e1a443a28c4d1a76040476586ab06d63b3200cc0011d9e1a9465680051d92000c0bf801919d634ea00cc01102fe000402781871c62020c0d08d0101e2000c0008cad00b601049458ef90d221a5c1a386dd0396106c3ab826d05360abc76140059d9e041465684511cb603a40a18df9089e00f4765806100ae0e040018c4b189a36b41b383711d9a021c1fc8cf1000a110c22284411da225b421d87710f06010c5f686171d1e02fc01f914505661a4434985c50e8a075c00c80ff08ba0f5a021ced30e0e16ac2d08ec31daa0a242078ddd0c0236c201ec057225d00a63558ecc802300041e486a51959002e00090628007000c6568139000201f2001c06b1b821ac41ce4001818a000469d80f51812000469d80f5195a016c07b8ec300523b4472d81a7096a002c1fa80031876037c062803d1d7e004411a912905421a4434b8ec70dba2c5c0e78e3105362a6a01ec05b034e0fd448590ab225100460008d3b01ea32b402d80f71d8600a47688e5b034e12d41fa80030bae174c2ec80df018e312c0f6823317ea0be47188ec701060d2482c400180523b4472d81a7096a0fd461d80df0102017421287690ece1db434f86dd002232940e5809902720004021803d00ce3a3c6568fef1d860a6404e40119b82396c00580c502fe0604008405d87d23b2400580c907c6358c766400b88aa01740058e3100c634ec0c08e5a80c7000c22a805d02fe37040838aee801701740bf80291da20fd400180c502222a4c0bb8ec705fe06cc75f800b1a7603d407b8cad1d86396c36084b506921b7460486c88017000c02e817f15263b1c08880c502ee0bfc75f80291da206cc1fa80df00163b0c07c8cad00b60804660400b800601740bf8111018a05dc17f8ebf010a2a4c763827900523b440d980df00c632b472d84b500160d240e78dc10272012408c406380523b441fa8c3b007a404202ece5b00ba34ec0148ed107ea000c61d80df096a069c0318ec70dd637e40328ec900de125439b86df039637041ce8079820a3b3a037c0291da2032422186b51d9501961f486a716ed018e0148ed1034e12d402e8d3b0006037c062800b0396329409c83491d8603e41ce810d0261002e0148ed1034e12d404083f51876037c36b86df0f1a1dbc24b84250c960f8c76a8ecd0ab609e4005875700c23b2a02ec0291da20fd40018c3b01ea03dc6568ec31cb6016c02e86eb1d8e0d24652806f0dad01760148ed11cb612d407a80df1bf20e741b186db2156034a014c0031876037c72d807900c63b2402e8cad18364a2c02086910d261a5c35f869f0dba026c718802916ee3be40e58d3b096603dc7f08ec308aa0d240b28ec701fe0192014c0971a763704001810700522bba04dc0631d92017460d8cad25161a443a280290006031408881791fe203f204bc0631d92017460d8cad25161a443a280291cb6000c0628181012e38c4766811102f2115480c405d8052396c00180f51a7601740c08e311b820444024812080bb018c76480f51a7603e476180290006396c03c8b770d3a1afc2d28ed500ba1bac54982111bf23194718405d81f200a461d809a8053018c7648e5b187600a407c80f51d8634ec1f485a51daa0d14763835d06922db2014c0291c6205fc0318ec90006396c03c8c3b01be32b460d928b008233ac34886971df234ec35f86dd01ee072c76184b306923f8476384550dd6059407f8df8805305fc0318ec90006396c03c85d70ba6) (ReplayFast.packedGroup 6 0x3d42113c22d0af20ba459c86550ac50796303802883bb3e4c3e982d283630c5423f863f18ba023a0abc56f14b504f620f8aba82070d644e040f3867a0a0479b40a7803a029a074d11104d5038e01b8044814f00bc94a8016808b15e426d804480c715e410181e5008b08ac00a40178c82080c65b40158ac2143c2b240118c7618f4132400980c60b6413c8009023a097c00889b112ea049c00b401180c60b6412f8009008a09e408e902f1cc61dc438d801112ee25e409382b50ffe0c2c6cb831701c5004612f806305b200240228279205e1de438c811d1a3a004416389d1061607c40538015000e02540ea899c814f018c16c8671221a06c455e404584f204744bf8cd3002f365c8868135157a007c06280a6802b31b459a40098ce2002407e806305b209e412f8017008a26c44e289bb024e07341c2801507463de470c8ff72219038e6ff8227060501160318671001203f40228a2b04be0b6413c8cd302060732022c25f002e40bc004873123ae0ad43ba8a0f0b7a00ac071899c807717e42fe89da802f19c400480fd00c60b6413c825f13a2287c0ab81cc80130c4c03182d904be00244dc8017215237fc113830313ca398c50a40178642018c004825f04da0b641a38df30e2600ec11a89b9056a287441f88410bfa09e450a84291eaa365c35e871d0efa1ecc8d1813d0ffe0b5c224844b124603a40d2827d07fe384c822874f078a0e2400b85ac807728744dc81ff134207cc6fb40098626018c16c8671007642a46ff81dd221a04d403c90ad01e6064c01a876501ae036432091ab00120f7c1de403b84da05fc03182d9068e0da41aa836d007637dc1b88c6d06b900ee1a3806305b209b41aa803b21ce0d7201dc2351c0605fc06380a11a2e0dc46fb903d1bfa09c47e5803b008a080c22b8e1286e3345c70181f12076369c130436d84da0db21b4c26d06d20db60ff8df707f610845d4436996de09b403182a506ba31446cb435d80c60b6413c8b3504da468c49182e31c250c86136806305b20c844e886710bca0414240842113ad0c860ff809b1bee443400f8c5e84db0fec031825f05b209e409389d10842186212fc9bd144a275450b8d1d0e2e1ddc07841cf9d6e0eec75841b1a21a03cc00f929080ef134c28884ab0abd018e03b8063137901de03b81cd04da018c21189c1059e12147b387eb0efe3e044dd41578272049c081c3a3002a38648698de480c7305c190903700c636ac67981cc80c70c843388fbf1f7a018c081832102ae01dc1c0826d0c5e2ff44ec4157864219c47de815700c70b241b4825f00c60d720abc6711f7e055c190810389e619c431485cf0206459c0e7858882af0c841c6838104da2fbc607914f0f5101de1b8832104da305c7de9037071e01dc0ab81b115f62ffa0d8c37100ee108c0abca0704f2049c70490d31bad01de1c78671182e0c8481b86290ba23ef41b68abf0206055c0d88dff08ea01da1b6c67106420b2460b8fbd06da4a021c7c32107f60e3408e8dd6871b19c41678705157e19141b443719f7a277a190c6711f7e305c190854686db0d741b28ce7061642ca190c36b0642086405e43218ce23ef41b586290b9e0c84844835d00c60d921b5ce9b03990c8635b84fa84db305c1368967148909b61908c170bca0dac2b4856d17862c7453b8311180e09b45e8436b8642305c7de836d0c5e0dac1b6862f06e248ec59943718c5e229a1b6cc05167e0f945f8436ba4762ca2190c321182e2b12190cc17159e305c7de867115162b7c1b589c11b960c5c1908f6f152d0dae3388c170c5217447de8adf15160dac1b682cf0e0a3ef460b88a10ce218a42e785d308fa06c44d58431050e0ac43cb82aa86db2a2c4a9811d024e3cb46cb8485091a12446ff89c116962b521b5c42906260fec4e0848d205e372c3b883170ef604c4803895286d30b241b2436799460f0c72743638bba1e6c3e38609036648a21acd0c513d10d3629d8b5a868b144418dc4f110d50a261448a7c85ff2d1413c42f78f2a073216fc9a1053a27ca168c3cd078e3232165c73913d10ace2598b9a832f18bc0cb859c854f133463b87f90a9e21b2150c3150c8247aa14fd0090f9247445dc8608853717745d58177803640248e1404f899615042cb804f09f205dc91c906c83a3178c0e888090c6e0a5c0f8872d074e098a0a8c15104f10606317879b0fd21cec3dd871f063e2fcc1a6829f03010a6618a8c9284f714f40e6427992b625ac13d8963188a2584318827884f709ec4ad42918c02186c1488ac884f718bc13cc95f12ba2cdc0e64275885a12447b387e90f421e1422d8c0e84df276c5e58a2a84db221468e42538cda2ef208fd295023d000e0d28002848f0d0c5d64147828e304a122c1111f1d08fe2bc8afc847331145ab4227821a4432111c3151e2908860db8b1684230b4440942098b9e2e5a100c2090d31076e2b78246819b134c06641d78ade3422098c2d90261073e188812d0af62e0c5a141cd939e26dc15a82a7203e15b450141cb8ada06ca0e4c7b9220e36ea0d9c5dd1789069e2f891f3063e07c40d3404f8526013c81a41a79baa1a1a0d1cce911c1068615e8b0283030ad48ce8ef312863fec20181a720f505d626680b902ea2aba0aec15d08f6315202dc6010aee215c02d41778c02150462984f882cf14dc0b2c6090f8e)) (q (ReplayFast.packedGroup 6 0x3a41158ad91f6a02bc13440cd862a01140b685790f0211fc03f8087010202142e885d908e235346b38d7f045610cc091813f019a1ae209fc5e5010e020468a8443064a35d2091c8d9125a0c74465403780fe011423f8037062a048c066c117033900de2bc817102da0c540668037007203a41158ad91726206401240378af205c4066816d006e2d941d7412382e211fc0228315033a43a42bc826b047e0aba057c601095d011618a85e5015e19a412f8123008a020c0428151027e24044668aff113104fe04180870c6204fc28f41518106021447c88c715fe224209fc5df0f1204fc902888c827f1e2c39687890bbe1c0490288c4808b048c0418087008a233c498889f0e021cac3c4851f123501160578045062a08d404180870af613441ab84cd104a04fc12a80bd170633545a48ca306ce38cc0ca8e2c827f020c04280731a4e12ac71c8e3b07760da44774123815e011405080a3062a01fc061cc31045a0afc1828339023102d638088a2816722fc3808888815f08d405780b3016a02dc0418087010a030c0a8813f01e62374482892f13d215b462a81230e5616bc35d40f38106021c042842101e6235a0a8c151127504fe18a80450186456405080a3027e24142b688b72476270209fc07f010602146188579045a0afc672830513e2389425a8e3e8187030c02080d101060214210890f118a315439687ef06a223f2068c083010a235c45f856d0d522222061c045014624142b68041127618bc46e8083010a27a462a872d0fde030c0f484850dce22da061c083010a08ac61b8636808b0dc431c8669008a030c0b681710142028c066855f0aca08ac37c808e818701141b88669030e08d40418087010a030c068842111ae243c079c8c512021fc462a40d1815e02cc05a80b70106021c46e8905127624bc4f4856d185a048a061c04506e219a431c80a302de01be06680b8808b011412a83710cd2402c31c80a10146179409f806f0eca05cc0b68471011e33947e688190c22185430988511d1214e4079406f827e0dc4334804504aa03440f881870142028c03780c302a3108448740c38106030c46f88cf126224a418e926e818705f425582550cd2402c31c85e5010a030c428860109a60df49448b7f0b1a163c0a88bd50709054633486210c3a36c45a381530709030e0f885f3010602140618151091a235c54c88c480df028403f816b00de214413a88df11ae054447142758fb6456413a87a3128109d63ed87a3010622e448d87f3126105460438081098e13a41c5891104ea245209fc3710cd2011412a80d1201618e405080a3046a179405780b3016a02dc03f808311ba241449d813f126e177c0a8892f024627a40b5806f10a209d4492415191ba020c042876502e611c40478ce513d23f342be85e9147501161b886690c7201fc04180850712044402288dd127604fc49b89e90c5e177c6df41118142028c020816b02de08b4705806f01c603343d7404586e20e240c380a101461264022803509b20f741bb872102fa04442ad81511232151c04981cc82a3404c30f861d12322f540a84111a1d63262022c07f06e219a480586390146044464c8045011e2b0c1ef40458142011456c816d07b620647da41118cd2063405183150bca08ac114855d007246947d281110bb6184c57b8e768713028c65e80bc870b31b42288add09ce3c4a1b8c18d0bca0a621b6c0ab0c8d06f683e81bc818724a446588fd12220e2c06143599a82361c2848d76837b03bc0de42e990c217dc54c41bd86b20c3c42281bd1112217444386330bc2020404281db0ade3ea20dec7e105d2233446588c3188a10a4469862f037a23121aec701069f1ca4140c3b103b509f60ed90cb069d03be07788550106020413e889106ba205c22f88ac84fb20a4140827d0ef21c6468e880d06bb0c4c1acc0ab11810c8604182d98102061216bc7bd0a3d099628e91f50df904065f185cd0d0903be13282d710aa03bc16c87e10ff61f840438911020222b216cc2d912410ba6619870085b3226448a902f0ef21c64098cd1d116903be07788ed083a2402077c0ab05b219c40418087064204c448880ef202904c616c867105d21e2c396870106b2307c18580830262247c6e1926e8263121c21682d90ce20ba43c5872d0e020d6460f830b0f0e1dfc3ba8083010e40541c0835d10a240b447b927102610d76340835d06d31084472435d9f5e48f4483432185d21e1c3bf8775112a222c448842d090e3ebc7c08321113d0d6617487870efe1dd446388cb118610ac2438faf1f02233c190c8ff10a10ba604180870a3e3e4448842d784ca020c0438939125e249421682d7138202ac2308dc70f1627a4396870085af24942168083010e11844e0878b0e5a1c044f482d7116e17fc60f921305b212148f0880285af24ec45b89250bee19040418087085a124423187870eea1dfc22388ef144e0e8c7fc916110a20e04340893684cb020c04088550bca19c4132892511de289c05584ad103e24140c2901b2479099633885e504ca02ac256826c84cb0994140c08301020614367877504fb10ec81780ef81de23f2136c4211029099621088f881cf2144040808501ce09b469c8d3d0ab614046a240e790a2099404080851aa2156c073426d8102140c2828d7b0ab622ca132c0870102254469f425f8156) (ReplayFast.packedGroup 6 0x114186811f00d2241449b85710bbe021c04087c10ec20fb41c58a2680d311f48d04045801e0114407862f01060204462856d213a231a022c00f100a020c0428c550e561b4c16c40379116107c446402d88fa02ac8d0400f90aa03bc0de802d1096003c01b86310106021c42e888d112215d416b4037801e21142f186310106021c28f87890fba00dc2b68868806f15d4420402d805a0c3c2f280af001e20d401b8a27127621dc45b85e114e60a745f94037806e10844344037806e15bc210890f111a178c8b1403781020214140402d806e00b400780870102021419e804500d2219446988a5063e3bfc6b3829d1e360a0c8814069801e00b402280830102021405b8881117a0c641a782ee808b020c45f88e311ba22a43e5872d0fde194446c4037810600dc242804500d222fc45487cb21e21b9a034c00f006e12140228069019a20c2034c083010a0ba44324045801e00b40224037805a003c0228085006e01a401680b7117e0cf4452831f1e0102de007802d00d20214073808301e617d454c80b681e72364016800f00d2039c066c31d0199039e041808510ce2194174888081a3108446b40cd810602141788729076202040ed404581020214471888111a60d744514037805a0114007855b0dde00dc06680d123f6214466c8ee681a3062c2aa85e5031a191c2ae82e5234e187458f80d0819b003c2ad80370102361c2d282a91ab100de07380cd001e0aa4007802d006e020425a85a51a59039e066855d0aaa003c2ad8045005a17940c5818d0c8e00dc17284b501ce187439940e78b4a2e02066c045001e00b401b80cd0ab6020425a8d30819b003c01680370aba15542ad85e50316063432382e5096a1ccc30e8e8a808b01142ad8045001e020c04085550aba01a46948e5705ca16947224069801e00b401b84b5084221a446b8081010a09f2022c083010a38fc016800f006e020c04284b51c4900de0418081010a237449d89e910ee0d3c62a402d801e020c042802d006e011443585570ab638fc71281b5010602142a882e51c6a12d446e829d10ed011601b802d001e01140348c21010a020c71b81b50aa2155c1728e251c6a0d2443388bf016f22242b786a880d300b40078037008a197404280831c8201a4055856080d3020c04284d309b6214466c8e3b0a122cac7174045a45617fc2f2855b184206fc3fe9130806f00b40d791ab17ca06dc19d402d8cd2003c2f2802d006e01140078083010e021471e828d00d202ac0f74069810e020c0428e3d001e011439781ed0dde38cc2c58e4b1ca2214433485ff0bca020c043815f0c46393c2828e52808b003c0168083010e021461080451c7a39342a9855905ca389c721834910690116007802d0cd2179401bc18b031a0db2016c5ff0bca021c04080851a9a2df401691ab1842313c2a98559176d00b633485ff0102021c0428d4d16fa1794397913103da079c6bf921102be37ec6ba8d150886211a007c5e5010e02040428045005a01a406680371a9a2df400791ab10d62d3c11081130439003e0798045006e2df40408087010a3534034800f1ace2b44244400f810e00dc0408045001e360c0168069019a039c6bf400f808a0204043803700d22df414a8d6701e600b40be8d15019a35fc11a8123088635d435a8d6d016e003c54681338af61a0205bc081010e02141d68d4c801f020404380851a9a003c05b84ff0a46144469f8d81059a13841078d35215e3a143848d570d8a34ba079c02d00d2011401b80cd0a16020404380db16fa05f468a8d7f234a359c079840d02e235d2079c087010235fc0738d82806f0334034802d008a1794040803701b603649158409080a0d0409f80f302fa387485e855d0bb618040a88851026605b41ac4037819a01a401680450bca00dc0da813f02e617fc8d58221151d05ce0da8081010a0a546a48085010206d40be8d0f1a9e12ac45981718886048a09fc0cd00d221ac19e8081008a02146a980cd10d6353c034802d01ce3522079c0cd10d601a40168045010602046948d2b01ce349201bc55b019a21ac034802d008a02042558d6307be00d409f817d169e0544091816d184a34646bb8d71088203cc01b88dc81e7021c079890f126a0f9c644416d824602040738d7b0886346a0a8c0811ad235946888443124a24b42458920827f03344358069005a011404180811a5234ac073833d1a49039e32581231276121c49a40cd805a01140418081010a03340dc81bf16fa347c2ad8c21094d03360168069008a498c7e485e516fa1c8470e8c4f0066176c2548081010e036c207840b09a6039c4284069805a01142f2813f00d217fc9158a8f045a054417d81b480d30334022816d00d249f4555416d808a00b409f815183aa00ac5d0855710e104fe0228081010e02141168d4c81cf0cac1098d3e819b00b402280cc80ab015403140cd83aa038c015842e805b011418a847f239e0c542f2802d015f19a412f402d88fe011418a802d033100de43a893a805b15e40b8847f008a01fc01b80c9177600b42ea864d015e157409f402d806e2eec06480c70bca11fc2bc8171008a0c5403f80cd0c9a0f74057813f0456156c01c802d00aa015c0d880bd02a215e466c892b0a8e039a0a8c6011a46149a09fc31504d243a40ce40af8c9a0f742bc847f062a17940ce8117011e)))) (q (q (q (ReplayFast.packedGroup 6 0x427c085418193b627f451a89ed03e208d48e8870f21461c6c2fe81dc82fb15ec266822d108601ca0b9c84d096d0546266815082e3150430088e08237407c2e187d48007069413980030dba046a0b6cb45079a0f04647416181da441a0afc56f14b9055e2b5815682a30c342f3822d164602e45a68a8e829f15b4175414d913a2d4a0a1d0b51b5613ea09fc1fb003504ee0d985b10b7a4282098c5e703ed048e7fb92390581003e00781808237003c3574113801e4112082c11b135d040624f8b5081e70bf448640ef861621f418040e98ae60e1a073c1b7037246aa06ac6230f2903362ff84a1059e0b6c31181a2816b300479440b38012398200cc635003102be8e88cb8805b0cc443f8331005a1ee426440ad8e723b645764091911e024411e8e9681570eec0e640a781d22cf2024cc6d0622063c85a86b704d5003618886710fee20042e7800d06ca0a940249089243a0812024c801001a1fdc00481cd040a15ec148400d862219c40068365054a029c83180491bb1029e3388311001a31fc09d8278801b002400681431bb100363fb85cf0ba6002440086710e0e0c441b2835f054a0a8c053800d0f5a1e5a053c14d1bb1003638382b119be0032042c353066a19b40828579054a029c53489eb18ee158c2e78d04810705e40b086030bfe020c03f80850992271c51b8a2d1cc640bc57a914f0ef1021633685c708fe324a03fcc450106004c0f885e90c1a1f1c3888085010e1dcc210807f236e26e2043c2cb13810216009866d0ba6255c12683608107020c301801303e207fc5d185c70cda02142f48087015502160428664815719b42be8400812f4174043c7ed1db23812041c5ff213219b430185c701062942042c577185e1194323408394f20b844ee89c7135a0ad406a8a4d0aee3d444c280ad203e001c0a78c22810327042108a8280ff040c2108b15205e2c4a034c1f11bd101764ee80378a6e276a016c331062619b42b3822d22a22e840508305037227aa007c0370f8e003c034882d0be21824299853b0a6e2144269805d0ec601fc6ea80ed03922164016882d006e01fc02e80690fd246742be886f104d01fe02e800f005a20b401b87c70be2182429b88510a7601a43f4887b0f723c348e9894080bb003c41680370f8e17c4304853b00ba003c016882d010202140ed86fd02ee20a2034c069106200dc3e3871d001e00b403f85f105a61824103853310b21a6429b885080ff00dc3e3800f00fe025c304407f91060214041902103e2003c6ea853b117101a601b87c7001e01a48668083010a00b400785eb147600dc39d85a321e501a601b87c7001e00b445290cd0fd2467439d85a324f101767cd8928808b047c1124037806e23e401b8045010e020c3c2851f0e4a1b340168347010224044468701030a23140208814808b02cc43440378df6003c0168081010a01a401b80450036076c43d40458e221bec0f880ab019900de05781f10e4a1c44366803723a21c0402288b90056229201bc7850e4a00b403f8085113e220c01b8f9300ba221a055c081010a20f2034c75f00d22112016c00f005a17c404bc5ef116100b6007802d0c1901a604380810ae2320a022c0830102061440640378106021c022402d8f8e1e14392802d001e020c043852b016a08d43b180370cda025c12980ab00d2087c380804481571c9404180850156220c15d8886812f19b411a8763062201fc44f8701119e0cc42b3822d0ce6213c0c68096806f1f1c05a800f0a561f147ce8725006e22e44a085f101e6233c11680ef01ce0c5c08089370842241a073c64f1d4a039a079c083010a0bd2077c8210f8e1b3419040e78afa4a244284037806e003c29580b5046a1f1c3b187250e02039c015806881cf1f1c055871100fe2f0402e81f11eae0892055c7250e021b3404180810155034611682a6819b033443040b5801e14ac05a887b10c2006c3e3871103e203368e8885c816b1f1c059c6fb0ade0214040824903e202be1cc800e8157061440740698bce30ac462842113d100b644488a9001e0204042806910ce00b42b788df02ee1bf412481f1003501a6454800f00d2237c0bb87270166235c08f829b11b501a61ea800e805b02040428264801f003c0778834801f00b44138081010a003c14086d0808b226428f8890805b020c043800f0d9e1b2c8048783008a00b40988898801f003c1908804808b147c230842d122100b6022802d114600b442a800f01de311440588891382060c0e386d30e821ba4057402d805a02ac041808108bd00b602280b501de238c055802d1276060c367891f0eea40bc496402d80d20114469830d005a215205acc45116e02ac07788a9115a060c3678775205e22c2055c00f100901a6007863300d2202c2f187010e5a205c31b87010e4e1dd40078083010a408440d81f11ff20e0427180bd104101a60558083010202d46228069138102d604180810db2011405a40ab808a02ac42a8083010a060c36590a30e020bc418b88a3015f060c36a879d0f4e46aa055c00f01de020c04080ab1021011605780ef01a20112057c083010a011405781830d96428c62a86d50c5e108405b88c5023e241a05bc5df20d502be022800f04d901162bc88550bca003c07780830102011440888dd0cde11f437988bf01572224034c6d90e0101162bc862f10aa) (ReplayFast.packedGroup 6 0xa741f7407f8c6201fc2c285ef0be248a49398a6280ff024403f8ab914ea0baa03fc5e70aee01fa09dc3b3153d03560348cb513e902461cc81f1002a024462280d50276381409e83630c6216c454f816514b104f629f81cc82770f541cc81f1002a17745698a5b1542264455d86311711035604880d5073103d642f8b8f0162252a072c9f516ba10da048c091002a181c1ec80e523520f545bc8c450bba18243e487df15a62eac55d40e581220f545984091802a0f64072813b012231bc30480f50f8d04ee072801507b237a40f885f10c121f1c76c80f59c2a31142ee80f5137d039600a83d91745024600a83d91bd207c416387190fa2276c30385ed00ba1822041cc151db22732034c5c70bfe2b1c0418c450cd601a409d8015027a02440728e1510661f5c3cd90a30f8e3e6c5438a9d1522263c39a413d827600540418c4500d2180c2f4813d019e006a09ec13b0106311403486030bd22b6c53a860b0c6226fa09dc5ff00d2271a067c0cf15462a7c52a85370c6248da067c1f1019e18c470282ea819f2b540b38a5880eb46dc1798bbf1192057a034c0cf00ea17a4034809107aa0e640f8889b15e101a6067807500d2020c62285ff158e17a453a85c10c1a1f1c3b987c914ea04ec3dd8631179e2dec0e6413b8a7607cc236841514de29c452f84df085218c437b40d583e202b2067c07500d2006c0f891c4815b46dc3f685c080eb17fc0418c4500ea180c034854b0d06446c1c081f1058e1c5c3bb8bf880d317fc0348a2c80ff0c3c067406980fe005406a89f50c0617a408986090f8e1f3437d868900d202b2092c6090f8e1f3437d8689015b02b40958a56815b3b6409d856f14c101fe04180d5188a180c2f4807f002a02446f481f1027a18243e38711024a18c40568832827b37a4613853703010496304860b0f8e1c442b68183156d03562ff80d514590396240829881ab0f5451440838106035407283d51961039604180d501ca17a430687c70e22006c0f891d11b321702089c5370a7e2e9a072c9bb01ab020c1ea80d501ca04f40e640e5a316020a06ac121010617a430687c70ee6039421b838101a9039600d81f1233e1f1a06ac5ff0c0620da048c5cf0ba61a1432c86c6810717fc0418a46811718cc404918723b1020e2ff82b280ff17fc516407580ea17fc52640758bfe180c5288a37145a0704510406d8722015606a8092808733b40e6402d911e024411b8d54802f04742c04015802e00541cc81f90cda0c4403f802d0f860802016c017002a181c2a5807f005a010c2bd83730bce133434188431a4e048c0894043802e19b400a86070a960e64188807f06c20a940928d270d0500e68db89ca805f246410c8da0805b00b400ac015002e179c03f866d003600bc2bb84cd1a66165423b8fcd0cce31a2017c66d002a005c00d802f00720cdc198921300fe01b47f082aa8073005c00d802f0cda179c03f85770906240a017c0150cda0cc43309213183e005c2f3830b00fe181c40384a10422315c7f985d9057e15dc3df914b026e0ab45ec82e0802b005c33685d3003600bc00a830b0662315c0218beb003e020a00ac01700fe0054011803918d1005600b801b0b9e01fc2bb9035220e0052017c017100e00ba01cc017003601fc3368e8303c20a3c19985770071010e8838958805f00bc00b860300fe37a481a851b18d100be00b85770ba6181c62b8db901ca2b0200bc66d02ae005c19a806d018a069403f8529002604942968259163214b46cd80631b3e151c0258ce0802f14a4017815700fe19b42bc801700da2aa42c881c30cc200e61048664805f055c336801700ea00bc064829913d6171c2e48042805f055c02a80a3002e01d403f8641005e00e2021c65f080e010a01cc0e3007101560ab807f0116064c009852d00a900e60e18038811701fc1988b4f005f44b400940178626022c017801d0112005c0cc407582ae2aa453480a101f6055c189866d06ca181c0c5814b00ea004c262819c834b055c189807f0cda22bc29481a51cea127c55488f103560d820d2c48103d5055e336815706222ba403f852b034a181c8d4839903e22d840c3905c82af01fc0d2852b16f2177430687c903522b4c0ab922e835314ac4aa408595520a9404241a580fe2c2419890fb077102162508aac80ff021403f852b032b2ae41cc81f10bba18340c387c70b823b1454a418b862619b45874103a36a040c2108aba830f09fc8db814d8ada2c6a03fc0850a520c2c198830900fe484c25284a30cda2aa47a94085988a181c22780850035039667c854b0c062b32042c0850a6631140f8860f0f8e1c440728121a45a2702072c89d0e7204ec536856d023e0532042c0850aee37540f88d5b00b20e042f3849b01ca0c2c198841104a601fc90540e5984e2f74715913d0ea1021663d911b03e2025c88d84cd0aee179c3368235062204845b18d5d023e06a4042824d04aa0d8426680ed252a10cc33685e7095a0cd40728e5508d2216c089c21d185d03967988d8501ca3bc4138805f099a03b494a84330d06179c1a381231562087432d8f8d1f16100c0d68112810b179c2bb84cd0cda047c07684ad030e02141888267064e33ec0e64187862219b403f8f5b0cc6071425184a514190616175852f1c09060e8e8873915cd05b613c816d039905ce0b98c3e8217)) (q (ReplayFast.packedGroup 6 0x12e428586410c8a32dc14485ff155a43ac06e401d803a19bc24f84be803b07342268039003a00c40608fd90726015201cc2890bfe037404290ea802f17fc337801704c2060401c84bf188a12840804039807200241ec80391872002406380170302098462285ff0cde151c2bd812516e6156405e81231fee055a01cc039002e03ea03bcbd304f100e622680c9002e060462285ff1b563fb401183df0af2044c3d280bd0a8e2382013cf2307823c7a00bc0391f7a002400b86410c8a098c04680cd004e024c24f82ce804f00e40048fbd002e0334320864504c6120419380770bfe027c05f81071842009c09b810d021e15640724027802e19042408327007201dc0048fbd1872027c05f8026820f30e47de8009029a009a05fcfbd064e17fc5778107017d05367de85ff0dd602fe0e680bf02dd024e06e8a0524c901de33780fd0722014e0e68c39188a01dc0b44039802e120432084b910d6024c22681cd023a0c9c2ff866f13ce01540298391007213f2049c0170972484200bd04320fa11346368c450cde07ac25f849f002e014c1c88ff70af613f409b8623016209e200bc1cd0bfe015460e8017030a059a00bc1cd00aa335c2ff814d012605443118016812704740e685ff012614440c3c2d105fd024e05e81cd0a8e279c0494185861a19e20c0c6411c0d05fe66b8fc3068905d662280c280eb01d414c416f80ea08320b5c0751619059e03a899882cb01d4649416180ea12b20afc075180d055e03a837482a301d4429414d80ea0c9209fc075124d04f603a914a817f01d405f410980ea042209dc0751ef9049603a86f2823301d412e411380ea3f72081c0750c8d039603a85da81c721bc4d940db8ade0e8206ac0750d5613c41bc8fd505f212f2068c3d5126500a60148b30819f01d45f140898aee091c04440c381462862057c00905b502b629c81cc81530c740e840a3883e0732050c5df1a15025e645908d1b56269a048c4e5039900a61ea802920962a82014c09100221a343ef80288123024404b831f02b1025e93c83d50e8618bc2ee87b5143902461ea85f10bba18243e4862f18822872047c2c50e1e1c447ce873b1416193a045cbb50b462f6a044c28b250d021e1e181cc81070f340e6407580ea179c2f2854d01060b8c63940838bce0e4203fc52d1fb101d62f385e5142101ce197859f23e500ae186802b01a101a618680d080c7453c31b405d8196495c6a3404191562e443f7400f8bc60e5c00740398c462c9c829401180220f54514918b002200a61ea89c28023005401480411bd207c401c8011010626d201cc039136500460148de903e2181c00891b7056e01748c240118c6601d40088029138231bc0a78a83235a071c4ba40418082005403482bd02a2181c014839903e20b740318073015a309a039cc67012d010600a84cd00d215dc94a85e700520104039833f223603b427a837f03e20e040ba8a1317ba176c55884270c1a1f1c3b980e5086e044c0924041805208b4020406383e200540148533015a31bc4da8165133501062bb84cd0c0e37a42a58160805301a45d983d5005232ec8258029802a00441ea807513821c345448aa10be21bb41e58ffe802300440208069002a181c0148063002a181c707802880c715dc26685e7061e1a0c88d80ed03c62b04260910719ca2d342c88d6280830c3c0bf80150c0e08d42bc802b008208b43dc8037155609a475e854522ca0b742968efd1ac2000413b81d9048633440258062806f0c3c04480a10146030c0b7816b0231004603a83d500222ae430687c70e22040a008c037099a15dc034807500fe006c69981f1002a179c23f801100423f340f081df08d611c46dd8bdd010e066431e8015015a18340c28c270d160352043cbdd0c0e0b74154804701520314621891d150202b40c289c1096a30f2008c4c10f7e07f416080510bb611ac2388011050901fe94a84cd0bce11fc18a821f027e006c0fc808f1562194c1608f19185e06bc084819a806f024401b80870036038c83681f10402022c03f80af0c1e18346ad8c270b6a0e043e740af9c2a1f1c38887c90bba060c5d580ae80ff224c91a913d00fd022e043803701c6024483682010af2006c0f8808b0b8226ea045c01b03e2022c8db8c2708f1022e26682f305d616d42f68c6f01162bca043c3d516c2033c299808705d60ee45bc4087802a368c0678533010e1f1c06d4087819e14cc01b8579010e1cf43e480db9f2e0ee41a6408787aa021a067c03707aa2d8400a857907ee183c3e387d10e86368c043c14d0e4a0c540c381f123921c2a01bc607002a00a404385331baa0ee40f88537138a46dc01b40878c1e259c3e387730e2215dc2668075144e27a4043863303e213ec1c09081039a075c53f409180d2164c04880cf1e3208bc33340cf802a164c0f2809181b615e41148d0680ff15b455b4075802a024403a807f0cd6120414c83d918e2181c2a1890880ff19ac240801507b231c48b24075988a00540348075165a04f4304807f0fbe19ac622813a80ff19ac6228b011176299203ac1570c6201d453682ea80eb055c31882eb00fe00542b780750a6614fc29b832314d501d653a85e70ad2055c00a807f188a01a430487c70ee642041c080bd03e22c345aa8075019d055e03f80150bba17bc2f8921f17ba298c57588790ade) (ReplayFast.packedGroup 6 0x45bc47440978ada00f2046cc8b011a374a04ac44d0011002e1b2810301ee096c005409393b614d44ec408f88a62fdc313408d877e0732045c3c9039902261d181cc810b1154258407f88ea030a038c3dd018501b624e80c280d711fc061406588fa030a015c57700550136187804c80bf15ac2df4055823a30a2029c9f71472013e18f89d4809b0afc183404b861a0682003c007148d011e0038a52807b001c5104039800e28da014c007138d007600389dc8037001c51640158516085410b912a8027246410c80a68023474439c8a5c800f004402380d10026005408f80d1002a004c00380c309162ad44374015800e424c2b781971349004e00983d50329004e00d81f1002600542b691b713a100562e0801380221d344e485eb029e26e2003c013003a0054003874d005226c401e899a8053005450781cd073214fc0f882c31db21c645d289de8027001c00e83d5007200a400981a91385004e18880150bba15ec0af8013018607c402589b1139225d44dc89b30ada0522025c5dd141e0b0c8048bab12fa27940698a148053001c014801c8073001c00e80cf005327044f48013143607c45c24007800e007400a8013004e07c40d4802913a215b401c89de80533b64299817c800f00741ea8029126600542ee80131a9607c402580071392266c4ba862f025e092c5a0821b02b214cc2bb831701dd001e0f8804b23aa00e44d78987012a1f8c003404b9372288c01cc62f154900a600e801507aa177401489c1148626a44eb8a490be218bc14f838280530f544038932804f028c4dc401d80720074014860705ba00440258027008d012e1cd811f0e99011e4e4918b145d009e2f580271362011c4e590311772022a023c4cd17821b1c05c811f03e2208c4e88d5b0395009e11a831f231e011c4e2808900021f4c4a3857d004e038a023c177034e1fac8ce859f001d007600e8039936a412c4e6401d8052181c16e82a9003a26742b7829d18b2135a00ec01d133600fc2b785dd00222fcc4e4401d855217740bb8011003a26bc082856f18b21eea00ec2b5063e0072014c3d5005100de0b080c2806311cc061402f91f62d62013c5f11f261c8c39385a3228100762f5808f209d005e01b81d4800b3d0c79f84591c8d000e00281cd0062000c02a800300620014017849f094211342788c1d2346005c0c381cc802f0014226802f09e2468c250849f183a00e4001c02f093e1284002844d0182000c1448dde8007009c00280030c4600142268031039a311c4d34003800a11346368031005e127c0e68003188a1c1c85a8027003a3fb4623801f0046005c1ef819310722d7c4c54027800a1134846401d803a0f1c1dd8d791d72090405a401d804e00741e08d7304823aca01cc62300ed00c6002844d005e3fdc8898def0fea36ac029402f80620e44002844d006236ac5d88039206e00bc73a811d00a500be00285ff006211346d58bb110d6238416d84ed005e01da018c005089a07342ff866f0062011c02a803913cd011e85a80bc80630014226886b039a00c43118b270f2a01ac6238096806300142268bb110d617fc87f81cd00063114337870711c2484c73a835502f6011c02a8fed006200843334047881a059a018c11d03fe0734636908d1072123c3708949131a049c4c4402f839a468c084920d11ea407402a4005805e00d47de8009000a02cc0668c45195605e400180c30c622b9440e8da9187214cc004873112e601744bd402f805e00140598fbd0012000c65580cd072620740268030805f001461c807106de0c6a002cfbd000a02ba00ecead048235aa002c00518723ef400480cd059e32ac01784f1006a05fc6c64005987217fc3378005164e279c610886b05ce03540b34017988a17fc073900f047232740bc4005802e013c7de8c390006002402f884920861f6c24082cf090a001462280351e8a00740238533018618c453a804b1b52056c02e87db14f6051202fc017017900760018047003a0732027c1cf03990016004800311ce410c24080471f7a033400b84b3201e00140278da901d642c40e790b11d6234dc75b83f300c9013e6229043059e3d147de8009019a403c2408003008e07340258da90039012e0a58c46803b25fc6b7897c802f30e400185ff098240d40ff84f3009600bc09e84352085000e001801d002e30e4025852d09e242fc435404b8cde03f466b4003803a000c017801700b2007461c84f3040631142ff816a805f05a40e64003802e007461c8c450bfe19bc5a3804b20860b3c4738481064e05ac10180fd09de13cc4f381cd216a0864844802f026204e455580df018e00242338b731886156c41c8f6519ea017c6db8dcd1bce0fc4001401d802e113485a801d19ae0b9c35a8133002e007466b82e700fd007622680170cde0074240831502322f7a01cc04f02e100760e6806d089a047400b81cd00aa13cc0b6844d1761005e01c844d002e007407b80f9054a032406280850d6a1aac7ec8c1d006a468c046848116d102362268c4502f249d431180f4810b00e40e68017003a113407c80c500aa3fdc47a813700a705b40e6862320a500e600b801d01ee03e406480c50462239c0188cd70d6a014a018c1cd20863114061863102d23fdc3aa900f026e29040aa8b351296253459b894e803b005c144801d00120aba00ec017003a))) (q (q (ReplayFast.packedGroup 6 0x49201cc0fb017a045479b40318c8a153c0358053045a00e2012c48501f618e432085770af2154404a8025028217442488030828b03ec00641139eba03ec2bf800c816b006c6ca409f86d6021c81b8f48810f021c666404980921d4c05a402f805e044c590401d891628c2002c0050039014e002809e800f001402940038006001a017c005005d042e002810a80bb017400340198032001a0a0c00515f104fe0028226827b00149204139800a0b7a09bc1a3000d04ce3828006807f001401f4131800a49f2097c0051411048e002887282430a4c003411f800a2b0a08dc00515ed04663158006822f23fc0034115800a082a089c00511f504465d88006821f0014570410987fa001a083c0050de104160028b04820700148b74101800a212207fc0051fa103f683e800681f73ef400340f7800a143207ac00524fd03ce00288f281e3230400340ef8d02001a075c62d000d039e37f800681c7113400340df9f7e001a06ec66f000d036e30b800681ab184c00340d38c02001a068c0051399033e00289fa819b00144fa40c3800a27ca060c00516e902fe002897a817b001419e40bb800a0aba05cc005154502d60028aa6816700145c340af8a82001a055c0050551029e00289f88133188c00340978c4e001a04ac629000d02360028a5480ff00144cf407b8c42001a03cc00515c501ce00289e080e3001416d406d800a2e62031c0731285018600289f680bf00146de405b93620c7c02ac0051369012600287150c0900ee00384810cde12fc002833d061e25a493f8481037e2f8401d804d057a091411d403b800a0cf44b4830f0d29004e00981fe805323d419480070c2e13b40844025800a07fc04c810505523a72006c0a31445002e2b6856b163500260038005061a19a42ff822d0af20cdc5834005808e00142de85bb1e5600a2002c00b000e00140048623005215b42b5800d056a3c941c083e50d062f22006c007000a002431180291636446c8ee86828017046c014400580160094002811d001a00a40118c8b006e374c046808904dd00de81b808b1ba1002e0058a24804736ac03e8fed1ba2032401180ab2322374a005c00d146a00140128055005242dc00589a50ade046a005c7e9000e0c4400586711472370c7524025800e02540128967146100964b38007006e02540128028806f001c04a89d713aa003400589d313be276c01d848d01122e2c817402587ca289a006c967000e009400688010a66002c01b80478146285201bc02921ba050402f89ee804b00340058029004a28bc4ef90dd17950096003800d0ad618bc01280951462229c5134025800e00346638005023a009486e83911ba100960038279000a0474185867118fe334c6c8400d800e331c0058a4f145218bc5198713114d002e4b380070006307c4f48029144e431438b8777087210a45184005800e0014189867106ca095c0218007062602545f34005800e002401280cf08a2001c0238025062619c41b282a504460d7c1438005049e002c0c6819102a606ec6f586eb1fc600342d385ff01fe0bda006cff720d100160038047004a0c4c3388365054a088c1af806d0092016c12891af006e06240028391225e32f461789f100fd001600383130ce20d940128251006e011c17b800d000a2c9c355839e80b70094189807a809306740c9815301e60a82023c007062619c41b28025054a0d7c00480490d4a24647dc8047033a045417e82a0804b001c338831306be0d941438fa1000e19c4189836522ae00941c880610c02018c02d8c1f02ce0bda031c007004a0e44189867106ca455c1af904900120bdc2288fd923460dea02dc007004a0e44189867106ca455c1af809501760b8c02d40618722018a012c0070ce20c4c1af836520920a1c663806124723fdc0388def06f606740c98917249e19046f88c1f09da0092038c007062619c41b2835f050e0aac6638ff71dda01b437a8393197a01c460f854f105501c600383130ce2058c2ff813e80c3001c6638007062619c41b2915700c5001617b806119b20012036c007003e19c4189835f022e41a40a94061874a0bda01bc0070ce200da02dc1ff1d4639ac2a48f42808f246451f4029800e00a404a81208053001c0238391001211440018953137226f44dd89c9136203c4014877500ca01840534047800e011c08e800908a2000c4a989bd137627245e689b10052049c6c98b6b026a496c0364047800e254c00484510ce20c4c2408caf00b631f40cf91a1112e06fc03882f71bde011a038c40b09e230748d18bd280b7001c0048623012e01e402d807080f3001c004845109020c4c03c8623195e254c5a291a31b5a02ba04bc00700121144240831300f2188c65789530722025c057cbcd19b9029e2f089c901b6266a050cc8b010e374a04bc27b138501c605689c480c70edc17b4047972a067200bc30f244615e400b822d03aa0cb40888304807b001c300854111fe314c7ca4039800e002419e89f7146a082c73b8bfb165e02845ff401d930227ec52189d9149e471c4e1401b81ae40aa003c01b0072001c2148097003a1f52014c7e70a4900763178046800f00f404b8029003a018c31881750842001a022c4cd008a01c405c4005800a022c585407f9616021c7a58e4908b23d1a036c06500da01fa038c0711425018e5638062813f) (ReplayFast.packedGroup 6 0xdc0ff84c1206a3c4400a80230ade0044387801d1f3a034c26580ed03fa077c26a857d24d6193a011c5e30c6e202438c91d10022032c03c40158bc618bc2b4879b0fd2048400a401f821e00ea00ec70f1f3a00ec7528037017a00743c9864e803b1c3c7ce803b1d4a18bc00985e30e3218dc388873b016e00142be859b0b3e3c741a5805f1e3202ca00acea50f5628d400e9024800f004c01d800503e2001c01b813701a617a40128065002a008c163870f1f3a40947528034802b009400f8007026e174c0698005006e00ac00a4025803e001c06e8013007600140f88037004a0c340b24025826e17a4071802301ba0b1c3878f9d17d24092011c1370b9e18bc0798115058e1c5c38c8aa50eee02dc7fc85692326041a00fc00503e2004c16387190bc600ec3178d4b0c6d004e0098007245a270409b80d3000a07c401d801f13861e7c4e2401f800e48b44e0803b026e034c4dd9267006e001400f857d0c9e3e742f0862f004320ec4dc401f8d0601642bb912301ba3c64617821b01c2441c11683cf19b20ae407880bd02e6019405c8993152e10ac0ae401b800a005e0fd857b01de44bc0844005800a09ec88d801f003600ec00b80050c5e1f6c0498a4b1d4a17ec01087e8803f001c06981370085006e88d80ce802f00ec00b827b0009005e88d80168027016c01d40058026001c00281370b9e034c01d89bb136201544e285fb20b6007c3f4921d0f42270c86e8c0e802700ec317911b0026006c00b856b114e033418f89d2802f033c18f89d88027446c0038005026e1c4c2f185e9007618bc3dd87e5201234740174005a236004c01182b50bc600cc01d85f7000a00dc3178713001e0e843cd87d70e3e1fa48518579002e3f043f282d50afa00a4012867b06b6086c1768072802f0c5c00b811a8047446c13f803922361f6c4e080330076004c2fb8005006e1f94588857d00d601d40128023007900e60198005006e0c5c00b8048806700ec00980ab0066446c317803f063e00e201fc101011a00fc74f40338066446c53a40338bc6004c01d83a1001e40248e8911b0201004e01d862f2236004c055809b1d3e048c2b583871361004e01d911b005e019c002862f062a15e400587b7052e382c040803301a1001600980370076275c4e0862f247615ac88d80048027011c026803b0026013c88d8977001e15ac5f7404f8076013405f8013802601841f280d08027004c8e389d4809b011c01d862f223602444e1403d817a3dd201dc037001900e63988c7500a900de0018042806b124451a402f805e15fc2be89db01a2192401a809b015607fc05e811b133a0a7474c403581a614c2019c0a9139500be2bf862f0afa00bc59d8a891e1a026c533856f154900be2be827b005d00c62bf89da805f26c42b5862f005e026c1c3402f8c9200b656c8579061a08b45d0806d160500a621f8060804b382c5d086c7045a04c42eb88d080030264000402380f60002010c5a90f35007e14e899a802b30c4342822d225a06dc28b400780e200060008015000e443400f810d0002496c06d80e509a6001c8868035026a036400f8fd90002043492d80db01ca00842a384ed05ed007e003910d021a000492d802301aa03942698007221a00d400f8033026a035c0008111004618f408580d52152036408690d30426166409d80248047001c886810d006a007c019813501b2031406b90a921a604446ff809701a6084c2cc9191004a3bbc181830f014a008a012c09d020a373a011c007026a03648868035012e034c8c8811101ae1664019821321a637fc42f809d130500860038147000100560718042800f001c0214013838e1e62003c00101c609e400080e3000e04740098d9101ba045c00180150042011c1c88dd121ba2762010c12700c20c7c00640158002038c003811d0006373c00a80f500f9005600380b08027000400380e3023a008c64580370002038c003811d00460282003c4810002038c00180dd000e24640c7807d1b5642d47f68caf188e225c0c980c701ea2da4010830f196608cc5c7802d005e07d44b240078002038c00180130052001c145800101c6037400a8025009a023c28c88f505ed001e009800101c6000c0038029823633146e7808301163cec0148f32800f004c001800d0002038c07b80250832468c2e5801f00ae001c17b83b50816103401e82e3178d009600080e300ed006e02780608027000c00080e30075001e00080e3234623d47ec82f68003000405580a302723c5a000c00701f6006c48c80130002037407580950a8e173c2bd8143026601940c09089018a032404282ce8027004c10c82c9012a037c2e7812d0a8d006e003809e8027047c00d400781a6025406e800180024a0400380d3012a047c009801b81f2086448c812e8027021c51e836a8003001c07385111e92000408180f9010d000600380e70a223d24289800101a6025431e86390a66046427f8f17010e318c63089190026357c0e98ea6800f03ec0038f591776006c05a80bb2501001e07d8007146a0076006848d1489001e08980071d2a3d22003c0ad1eb6044c07d80ff1e2e0d0c000801d028a141c01280310072001c09f928f1e6d00c621e848d1382275c05385210fd6416a012c141091a04f200ec0fb001a044c07d80ff1e2e009424280890282007401c802b0062)) (q (ReplayFast.packedGroup 4 0x3431785330cfa2742004c005000e274c05789d90ad643745d74007801a003c18f80070b3e0d2c7f2873a800f0c7c2fb864f1fca1fa2000c001006e00340018063006e003431780050a6626ec0048007138500263988001006e0034001831f0c5e001405789c51d4a3e7401040038146030a000c005000214cc00180ab00121cc4068899d18b60172004c00d0c5e000c0028533001203344d1856f0e6226ec3cd863701d21ecc381812b145100260068003000a1784317853301a226c44ce800b1a8e02bc018400380060014000862f0c6216e4319800d105e26c44e58019001227640fd80448007000c4d84007a1ba13aa001c007001a000c4b389d6800f0014299800700172b2c4ec40078c920014057857b008603f406889db008201a44e54005807618bc00281f10026001c552856b0ade002c4ec801b1339002e01d862f000a07c40098aa50ad6001c031800b0036033a005c5e300fe04a48e84007800e004c01d800503e218bc01b800b0056352c552400b800e001401b81ff225a15e4116802d01fe2aac025805116ce4a3c03740078026178c01d800503e218bc003863710121c648e889ca800f004c01d800503e215ac2b680070016018c0604007800e15b400f8013000a07c400b801d0305001e00f8007002600ec00281f10c5e) (q (ReplayFast.packedGroup 2 0x2c00789d9015e276c7528f9d10762742007c9d3001a18bc398853309ba15ac01787e50b6643745cf400b801a18bc39881f10a66043c1a4800b005e27642b587b6801700343178533015e276c2bf8bc11a8e2672004c0050002001c00681f10a6600244ed857f10c61cfc087899d00162f044ec400b93a6) (ReplayFast.packedGroup 0 0x27006e000c006862f0e62000400280070012)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30128 : (runProg 6 (evenMask 217) (s30128,get4 s30128 0) p30128).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1.H1 := by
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
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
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
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z307 := (m.upC 6 0 [4, 2] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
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
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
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
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z611 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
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
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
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
  have Z864 := (m.sepC 17 (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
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
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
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
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1766 := (m.upC 34 0 [35, 32, 38] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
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
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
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
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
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
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2746 := (m.upC 52 1 [53, 54, 48] (by decide))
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
  have Z2772 := (m.sepC 53 (by decide))
  have Z2783 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2786 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2879 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2881 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2882 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2890 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2891 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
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
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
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
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3102 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3103 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3104 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3378 := (m.bitC 5 4 (by decide))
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
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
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
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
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
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4016 := (m.poolC true [11, 42] [4] 0 1 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4051 := (m.poolC true [13, 19] [4] 0 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4135 := (m.poolC true [19, 28] [4] 0 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4143 := (m.poolC true [19, 35] [4] 0 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4145 := (m.poolC true [19, 37] [2] 0 0 (by decide))
  have Z4147 := (m.poolC true [19, 37] [4] 0 0 (by decide))
  have Z4148 := (m.poolC true [19, 37] [4] 0 1 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4155 := (m.poolC true [19, 42] [4] 0 0 (by decide))
  have Z4156 := (m.poolC true [19, 42] [4] 0 1 (by decide))
  have Z4159 := (m.poolC true [19, 44] [4] 0 0 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4188 := (m.poolC true [19, 62] [4] 0 1 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4335 := (m.poolC true [26, 42] [4] 0 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4471 := (m.poolC true [35, 37] [4] 0 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4483 := (m.poolC true [35, 44] [4] 0 0 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4511 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4519 := (m.poolC true [37, 42] [4] 0 0 (by decide))
  have Z4520 := (m.poolC true [37, 42] [4] 0 1 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4536 := (m.poolC true [37, 50] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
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
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6005 := (m.poolC false [3, 36] [57] 0 0 (by decide))
  have Z6007 := (m.poolC false [3, 36] [60] 0 0 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6077 := (m.poolC false [5, 36] [57] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 36] [60] 0 0 (by decide))
  have Z6087 := (m.poolC false [5, 43] [60] 0 0 (by decide))
  have Z6089 := (m.poolC false [5, 46] [57] 0 0 (by decide))
  have Z6103 := (m.poolC false [9, 10] [60] 0 0 (by decide))
  have Z6131 := (m.poolC false [9, 27] [60] 0 0 (by decide))
  have Z6139 := (m.poolC false [9, 33] [60] 0 0 (by decide))
  have Z6145 := (m.poolC false [9, 36] [57] 0 0 (by decide))
  have Z6209 := (m.poolC false [10, 36] [57] 0 0 (by decide))
  have Z6210 := (m.poolC false [10, 36] [57] 1 0 (by decide))
  have Z6211 := (m.poolC false [10, 36] [60] 0 0 (by decide))
  have Z6219 := (m.poolC false [10, 43] [60] 0 0 (by decide))
  have Z6245 := (m.poolC false [12, 20] [57] 0 0 (by decide))
  have Z6247 := (m.poolC false [12, 20] [60] 0 0 (by decide))
  have Z6271 := (m.poolC false [12, 36] [60] 0 0 (by decide))
  have Z6311 := (m.poolC false [15, 27] [60] 0 0 (by decide))
  have Z6325 := (m.poolC false [15, 36] [57] 0 0 (by decide))
  have Z6326 := (m.poolC false [15, 36] [57] 1 0 (by decide))
  have Z6327 := (m.poolC false [15, 36] [60] 0 0 (by decide))
  have Z6377 := (m.poolC false [17, 36] [57] 0 0 (by decide))
  have Z6379 := (m.poolC false [17, 36] [60] 0 0 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6425 := (m.poolC false [18, 36] [57] 0 0 (by decide))
  have Z6427 := (m.poolC false [18, 36] [60] 0 0 (by decide))
  have Z6435 := (m.poolC false [18, 43] [60] 0 0 (by decide))
  have Z6469 := (m.poolC false [20, 36] [57] 0 0 (by decide))
  have Z6471 := (m.poolC false [20, 36] [60] 0 0 (by decide))
  have Z6495 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6519 := (m.poolC false [23, 43] [60] 0 0 (by decide))
  have Z6545 := (m.poolC false [27, 36] [57] 0 0 (by decide))
  have Z6547 := (m.poolC false [27, 36] [60] 0 0 (by decide))
  have Z6553 := (m.poolC false [27, 43] [57] 0 0 (by decide))
  have Z6555 := (m.poolC false [27, 43] [60] 0 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6563 := (m.poolC false [27, 51] [60] 0 0 (by decide))
  have Z6567 := (m.poolC false [27, 54] [60] 0 0 (by decide))
  have Z6577 := (m.poolC false [30, 36] [57] 0 0 (by decide))
  have Z6579 := (m.poolC false [30, 36] [60] 0 0 (by decide))
  have Z6587 := (m.poolC false [30, 43] [60] 0 0 (by decide))
  have Z6615 := (m.poolC false [33, 43] [60] 0 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6639 := (m.poolC false [34, 43] [60] 0 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6691 := (m.poolC false [43, 46] [60] 0 0 (by decide))
  have Z6695 := (m.poolC false [43, 51] [60] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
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
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 36] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 36, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 30, 46] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h10 h20 h28 h30 h40 h44 h46 h56 h64 h80 h84 h90 h91 h100 h102 h106 h107 h117 h120
  have u10 := negOk (f:=f) (i:=10) (fun eq => h10 ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u104 := (R u40 Z2030 40)
  have u53 := (R u117 Z2719 117)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s30128 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4020,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z913 u84 84),(R (R Z5126 u20 20) u84 84),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R u7 Z1996 7),(R Z5802 u107 107),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u121 Z3046 121),Z7242,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z4251,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u7 Z1149 7),(R (R Z5314 u90 90) u91 91),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u126 Z2390 126),Z6724,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3325,(R Z7476 u80 80),Z3325,Z3325⟩⟩,⟨⟨(R u1 Z405 1),(R Z4523 u102 102),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨(R Z1495 u125 125),(R Z5435 u91 91),(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨Z2619,(R Z6893 u10 10),Z2619,Z2619⟩,⟨Z3533,Z7657,Z3533,Z3533⟩⟩,⟨⟨Z654,(R (R Z4915 u20 20) u84 84),Z654,Z654⟩,⟨Z1712,(R Z5615 u106 106),Z1712,Z1712⟩,⟨(R u56 Z2831 56),Z7025,(R u56 Z2831 56),(R u56 Z2831 56)⟩,⟨Z3724,Z7821,Z3724,Z3724⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z4099,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1044,(R (R (R Z5146 u20 20) u84 84) u102 102),Z1044,Z1044⟩,⟨(R u56 (R u40 Z2044 40) 56),Z6079,(R u56 (R u40 Z2044 40) 56),(R u56 (R u40 Z2044 40) 56)⟩,⟨Z3116,Z7281,Z3116,Z3116⟩⟩,⟨⟨Z287,(R Z4296 u90 90),Z287,Z287⟩,⟨(R Z1203 u20 20),(R Z5346 u90 90),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨Z2437,Z6772,Z2437,Z2437⟩,⟨Z3375,(R Z7522 u28 28),Z3375,Z3375⟩⟩,⟨⟨(R (R Z491 u90 90) u106 106),(R Z4591 u107 107),(R (R Z491 u90 90) u106 106),(R (R Z491 u90 90) u106 106)⟩,⟨Z1566,(R (R Z5463 u91 91) u102 102),Z1566,Z1566⟩,⟨Z2657,Z6921,Z2657,Z2657⟩,⟨Z3579,Z7706,Z3579,Z3579⟩⟩,⟨⟨(R u7 Z707 7),(R (R (R Z5062 u20 20) u84 84) u102 102),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1771,(R (R Z5664 u100 100) u106 106),Z1771,Z1771⟩,⟨(R u56 (R u40 Z2884 40) 56),(R Z7059 u10 10),(R u56 (R u40 Z2884 40) 56),(R u56 (R u40 Z2884 40) 56)⟩,Z3776⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R (R Z4147 u20 20) u84 84) u102 102),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1088,(R (R Z5171 u20 20) u84 84),Z1088,Z1088⟩,⟨Z2204,(R Z6326 u80 80),Z2204,Z2204⟩,⟨(R u126 Z3207 126),Z7342,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R u71 Z318 71),(R Z4374 u100 100),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R (R Z1282 u90 90) u91 91),(R (R (R Z5373 u90 90) u106 106) u107 107),(R (R Z1282 u90 90) u91 91),(R (R Z1282 u90 90) u91 91)⟩,⟨(R (R Z2505 u80 80) u104 104),Z6832,(R (R Z2505 u80 80) u104 104),(R (R Z2505 u80 80) u104 104)⟩,⟨Z3443,Z7572,Z3443,Z3443⟩⟩,⟨⟨Z575,Z4691,Z575,Z575⟩,⟨Z1603,(R Z5508 u91 91),Z1603,Z1603⟩,⟨Z2694,Z6968,Z2694,Z2694⟩,⟨Z3618,(R (R Z7744 u28 28) u44 44),Z3618,Z3618⟩⟩,⟨⟨(R Z754 u80 80),(R (R (R Z5081 u20 20) u84 84) u90 90),(R Z754 u80 80),(R Z754 u80 80)⟩,⟨(R u40 Z1824 40),(R (R Z5711 u102 102) u106 106),(R u40 Z1824 40),(R u40 Z1824 40)⟩,⟨(R u57 Z2946 57),(R (R Z7097 u10 10) u28 28),(R u57 Z2946 57),(R u57 Z2946 57)⟩,Z3840⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4195 u91 91),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1123,(R (R Z5212 u91 91) u106 106),Z1123,Z1123⟩,⟨(R Z2320 u46 46),(R (R Z6553 u28 28) u44 44),(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨(R Z3259 u125 125),(R Z7438 u80 80),(R Z3259 u125 125),(R Z3259 u125 125)⟩⟩,⟨⟨(R u7 Z335 7),Z4464,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R (R (R Z1444 u84 84) u90 90) u91 91),(R Z5417 u90 90),(R (R (R Z1444 u84 84) u90 90) u91 91),(R (R (R Z1444 u84 84) u90 90) u91 91)⟩,⟨Z2576,(R Z6865 u44 44),Z2576,Z2576⟩,⟨Z3489,(R Z7608 u44 44),Z3489,Z3489⟩⟩,⟨⟨Z615,(R (R Z4760 u20 20) u84 84),Z615,Z615⟩,⟨(R Z1656 u80 80),Z5560,(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨(R (R u117 Z2767 117) u125 125),(R Z6999 u28 28),(R (R u117 Z2767 117) u125 125),(R (R u117 Z2767 117) u125 125)⟩,⟨Z3675,(R Z7768 u28 28),Z3675,Z3675⟩⟩,⟨⟨(R u65 Z843 65),(R (R Z5102 u20 20) u84 84),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u40 Z1925 40),(R (R Z5755 u106 106) u107 107),(R u40 Z1925 40),(R u40 Z1925 40)⟩,⟨(R u62 (R u57 Z2971 57) 62),(R Z7146 u10 10),(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩,Z3878⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z4056,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R Z938 u20 20),(R (R (R Z5130 u20 20) u84 84) u100 100),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R u71 Z2019 71),Z5821,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R (R Z3092 u44 44) u64 64),(R (R Z7253 u28 28) u44 44),(R (R Z3092 u44 44) u64 64),(R (R Z3092 u44 44) u64 64)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4263 u90 90),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u71 Z1165 71),(R (R Z5321 u90 90) u91 91),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2403,(R Z6735 u10 10),Z2403,Z2403⟩,⟨Z3335,(R (R Z7484 u44 44) u80 80),Z3335,Z3335⟩⟩,⟨⟨(R u65 Z422 65),(R Z4532 u102 102),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R Z1499 u125 125),(R (R (R Z5445 u91 91) u100 100) u107 107),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨Z2632,(R Z6898 u10 10),Z2632,Z2632⟩,⟨Z3547,(R Z7669 u44 44),Z3547,Z3547⟩⟩,⟨⟨Z685,(R Z4922 u91 91),Z685,Z685⟩,⟨Z1726,Z5642,Z1726,Z1726⟩,⟨(R Z2851 u53 53),Z7036,(R Z2851 u53 53),(R Z2851 u53 53)⟩,⟨Z3739,(R Z7838 u44 44),Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R (R Z4127 u20 20) u84 84) u90 90),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u117 Z1053 117),(R (R (R Z5151 u20 20) u84 84) u106 106),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u57 Z2086 57),(R (R Z6131 u10 10) u28 28),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z3120,Z7308,Z3120,Z3120⟩⟩,⟨⟨(R Z296 u102 102),(R Z4319 u91 91),(R Z296 u102 102),(R Z296 u102 102)⟩,⟨(R (R Z1230 u84 84) u120 120),(R (R (R Z5352 u90 90) u100 100) u102 102),(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,⟨(R Z2449 u107 107),Z6799,(R Z2449 u107 107),(R Z2449 u107 107)⟩,⟨Z3382,(R Z7529 u28 28),Z3382,Z3382⟩⟩,⟨⟨Z514,(R Z4599 u107 107),Z514,Z514⟩,⟨Z1578,(R (R Z5468 u91 91) u106 106),Z1578,Z1578⟩,⟨Z2661,Z6929,Z2661,Z2661⟩,⟨Z3594,Z7716,Z3594,Z3594⟩⟩,⟨⟨(R u7 Z716 7),(R (R Z5066 u20 20) u84 84),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1787,(R (R Z5672 u100 100) u107 107),Z1787,Z1787⟩,⟨(R u56 Z2891 56),(R (R Z7064 u10 10) u44 44),(R u56 Z2891 56),(R u56 Z2891 56)⟩,Z3783⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R (R Z4156 u20 20) u84 84) u107 107),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z1101 u30 30),(R (R Z5177 u20 20) u84 84),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R Z2212 u44 44),(R Z6409 u28 28),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3211,(R Z7355 u28 28),Z3211,Z3211⟩⟩,⟨⟨(R u71 Z322 71),(R Z4384 u106 106),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1353,(R (R Z5381 u90 90) u106 106),Z1353,Z1353⟩,⟨(R u57 Z2515 57),(R Z6841 u28 28),(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3449,(R Z7589 u28 28),Z3449,Z3449⟩⟩,⟨⟨Z582,Z4734,Z582,Z582⟩,⟨Z1614,(R Z5512 u107 107),Z1614,Z1614⟩,⟨(R (R Z2716 u84 84) u100 100),Z6973,(R (R Z2716 u84 84) u100 100),(R (R Z2716 u84 84) u100 100)⟩,⟨Z3635,(R (R Z7750 u28 28) u44 44),Z3635,Z3635⟩⟩,⟨⟨Z779,(R (R (R Z5087 u20 20) u84 84) u90 90),Z779,Z779⟩,⟨(R u40 Z1831 40),(R (R Z5719 u102 102) u107 107),(R u40 Z1831 40),(R u40 Z1831 40)⟩,⟨(R u121 Z2951 121),(R (R Z7118 u10 10) u28 28),(R u121 Z2951 121),(R u121 Z2951 121)⟩,Z3860⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4211 u102 102),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1127,(R Z5251 u100 100),Z1127,Z1127⟩,⟨Z2330,(R Z6567 u28 28),Z2330,Z2330⟩,⟨(R u126 Z3291 126),(R (R Z7444 u28 28) u80 80),(R u126 Z3291 126),(R u126 Z3291 126)⟩⟩,⟨⟨(R u7 Z339 7),(R (R Z4476 u100 100) u106 106),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1461,(R (R Z5421 u91 91) u106 106),Z1461,Z1461⟩,⟨Z2585,Z6871,Z2585,Z2585⟩,⟨Z3501,(R Z7619 u44 44),Z3501,Z3501⟩⟩,⟨⟨Z625,(R Z4812 u91 91),Z625,Z625⟩,⟨(R u1 Z1663 1),Z5580,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2772,Z7006,Z2772,Z2772⟩,⟨Z3690,(R Z7778 u44 44),Z3690,Z3690⟩⟩,⟨⟨(R u65 Z851 65),(R (R Z5108 u20 20) u84 84),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u40 Z1937 40),(R Z5766 u106 106),(R u40 Z1937 40),(R u40 Z1937 40)⟩,⟨Z3018,(R Z7160 u10 10),Z3018,Z3018⟩,Z3882⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4071,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R (R Z964 u84 84) u91 91),(R (R (R Z5136 u20 20) u84 84) u100 100),(R (R Z964 u84 84) u91 91),(R (R Z964 u84 84) u91 91)⟩,⟨(R Z2024 u104 104),Z6002,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨Z3102,Z7265,Z3102,Z3102⟩⟩,⟨⟨Z247,(R (R Z4275 u90 90) u106 106),Z247,Z247⟩,⟨(R u71 Z1172 71),(R (R Z5331 u90 90) u107 107),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2413,(R Z6742 u10 10),Z2413,Z2413⟩,⟨Z3351,Z7495,Z3351,Z3351⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4555 u106 106) u107 107),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u126 Z1541 126),(R (R Z5453 u91 91) u100 100),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2645,Z6908,Z2645,Z2645⟩,⟨Z3564,Z7677,Z3564,Z3564⟩⟩,⟨⟨Z696,(R Z4946 u90 90),Z696,Z696⟩,⟨(R (R (R Z1759 u100 100) u102 102) u106 106),(R (R (R Z5654 u100 100) u102 102) u107 107),(R (R (R Z1759 u100 100) u102 102) u106 106),(R (R (R Z1759 u100 100) u102 102) u106 106)⟩,⟨(R u117 Z2865 117),(R (R Z7043 u10 10) u28 28),(R u117 Z2865 117),(R u117 Z2865 117)⟩,Z3754⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z4135 u20 20) u84 84),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u117 Z1067 117),(R (R (R Z5158 u20 20) u84 84) u107 107),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u121 Z2126 121),Z6210,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u62 (R u57 Z3130 57) 62),(R Z7322 u28 28),(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨(R u7 Z305 7),(R (R Z4335 u91 91) u107 107),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R (R Z1234 u84 84) u120 120),(R (R Z5357 u90 90) u100 100),(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,⟨(R Z2453 u107 107),Z6810,(R Z2453 u107 107),(R Z2453 u107 107)⟩,⟨Z3388,(R Z7542 u44 44),Z3388,Z3388⟩⟩,⟨⟨(R Z541 u107 107),Z4627,(R Z541 u107 107),(R Z541 u107 107)⟩,⟨Z1583,(R (R Z5475 u91 91) u107 107),Z1583,Z1583⟩,⟨Z2665,(R Z6945 u80 80),Z2665,Z2665⟩,⟨Z3609,(R Z7728 u44 44),Z3609,Z3609⟩⟩,⟨⟨(R u7 Z723 7),(R (R (R (R Z5073 u20 20) u84 84) u90 90) u91 91),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R (R Z1813 u100 100) u107 107),(R Z5680 u100 100),(R (R Z1813 u100 100) u107 107),(R (R Z1813 u100 100) u107 107)⟩,⟨(R u57 Z2938 57),(R (R Z7074 u10 10) u80 80),(R u57 Z2938 57),(R u57 Z2938 57)⟩,Z3824⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4171 u20 20) u84 84),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1106,(R (R Z5185 u20 20) u84 84),Z1106,Z1106⟩,⟨(R (R (R Z2290 u100 100) u106 106) u107 107),Z6427,(R (R (R Z2290 u100 100) u106 106) u107 107),(R (R (R Z2290 u100 100) u106 106) u107 107)⟩,⟨(R Z3234 u64 64),(R Z7384 u44 44),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u71 Z327 71),Z4416,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1361,(R (R Z5389 u90 90) u107 107),Z1361,Z1361⟩,⟨(R u121 Z2542 121),(R Z6846 u28 28),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3455,(R Z7594 u28 28),Z3455,Z3455⟩⟩,⟨⟨Z592,(R (R Z4751 u20 20) u84 84),Z592,Z592⟩,⟨Z1633,(R Z5531 u100 100),Z1633,Z1633⟩,⟨(R u117 Z2748 117),Z6980,(R u117 Z2748 117),(R u117 Z2748 117)⟩,⟨Z3647,(R (R Z7755 u28 28) u44 44),Z3647,Z3647⟩⟩,⟨⟨Z811,(R (R (R (R Z5091 u20 20) u84 84) u91 91) u102 102),Z811,Z811⟩,⟨Z1893,(R Z5727 u102 102),Z1893,Z1893⟩,⟨(R u121 Z2956 121),(R (R Z7129 u10 10) u28 28),(R u121 Z2956 121),(R u121 Z2956 121)⟩,Z3864⟩⟩,⟨⟨⟨(R Z164 u20 20),(R Z4220 u107 107),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R u7 Z1135 7),(R Z5260 u102 102),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2339,(R Z6615 u44 44),Z2339,Z2339⟩,⟨(R u126 Z3303 126),(R (R Z7450 u28 28) u80 80),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R u40 (R u7 Z343 7) 40),(R Z4491 u100 100),(R u40 (R u7 Z343 7) 40),(R u40 (R u7 Z343 7) 40)⟩,⟨(R Z1471 u30 30),(R Z5425 u91 91),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨Z2599,(R Z6885 u10 10),Z2599,Z2599⟩,⟨Z3519,(R Z7628 u44 44),Z3519,Z3519⟩⟩,⟨⟨Z632,(R Z4852 u102 102),Z632,Z632⟩,⟨(R u65 Z1692 65),(R Z5597 u100 100),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u62 Z2789 62),Z7013,(R u62 Z2789 62),(R u62 Z2789 62)⟩,⟨Z3707,Z7785,Z3707,Z3707⟩⟩,⟨⟨Z864,(R (R (R Z5115 u20 20) u84 84) u100 100),Z864,Z864⟩,⟨(R u40 (R u7 Z1981 7) 40),(R Z5782 u106 106),(R u40 (R u7 Z1981 7) 40),(R u40 (R u7 Z1981 7) 40)⟩,⟨(R u57 Z3022 57),(R Z7196 u80 80),(R u57 Z3022 57),(R u57 Z3022 57)⟩,(R (R Z3903 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4084 u106 106),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z969 u91 91),(R (R (R Z5140 u20 20) u84 84) u102 102),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨(R u56 (R u40 Z2036 40) 56),(R Z6030 u10 10),(R u56 (R u40 Z2036 40) 56),(R u56 (R u40 Z2036 40) 56)⟩,⟨Z3106,(R Z7274 u44 44),Z3106,Z3106⟩⟩,⟨⟨Z269,(R Z4283 u90 90),Z269,Z269⟩,⟨Z1184,(R Z5338 u90 90),Z1184,Z1184⟩,⟨Z2427,Z6758,Z2427,Z2427⟩,⟨Z3357,Z7513,Z3357,Z3357⟩⟩,⟨⟨(R Z487 u90 90),(R Z4564 u106 106),(R Z487 u90 90),(R Z487 u90 90)⟩,⟨Z1554,(R (R Z5457 u91 91) u102 102),Z1554,Z1554⟩,⟨Z2649,Z6914,Z2649,Z2649⟩,⟨Z3570,(R Z7694 u28 28),Z3570,Z3570⟩⟩,⟨⟨(R Z702 u80 80),(R Z4997 u100 100),(R Z702 u80 80),(R Z702 u80 80)⟩,⟨(R (R Z1763 u102 102) u106 106),(R (R Z5658 u100 100) u102 102),(R (R Z1763 u102 102) u106 106),(R (R Z1763 u102 102) u106 106)⟩,⟨(R Z2876 u120 120),(R Z7051 u10 10),(R Z2876 u120 120),(R Z2876 u120 120)⟩,Z3760⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R (R Z4142 u20 20) u84 84) u100 100),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1079,(R (R (R Z5164 u20 20) u84 84) u107 107),Z1079,Z1079⟩,⟨(R (R (R Z2159 u10 10) u44 44) u46 46),Z6247,(R (R (R Z2159 u10 10) u44 44) u46 46),(R (R (R Z2159 u10 10) u44 44) u46 46)⟩,⟨(R u126 Z3201 126),Z7335,(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R u7 Z314 7),(R Z4347 u91 91),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u57 Z1245 57),(R (R Z5365 u90 90) u102 102),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2481,Z6817,Z2481,Z2481⟩,⟨Z3427,Z7550,Z3427,Z3427⟩⟩,⟨⟨Z546,Z4667,Z546,Z546⟩,⟨Z1595,(R Z5493 u91 91),Z1595,Z1595⟩,⟨(R u56 Z2672 56),Z6959,(R u56 Z2672 56),(R u56 Z2672 56)⟩,⟨Z3614,(R Z7738 u28 28),Z3614,Z3614⟩⟩,⟨⟨(R u71 Z746 71),(R (R (R (R Z5077 u20 20) u84 84) u90 90) u102 102),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R Z1817 u107 107),(R Z5687 u100 100),(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R u57 Z2942 57),(R (R Z7080 u10 10) u80 80),(R u57 Z2942 57),(R u57 Z2942 57)⟩,Z3830⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4187 u20 20) u84 84),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1115,(R Z5200 u90 90),Z1115,Z1115⟩,⟨Z2310,(R Z6495 u28 28),Z2310,Z2310⟩,⟨Z3255,(R Z7405 u80 80),Z3255,Z3255⟩⟩,⟨⟨(R u71 Z331 71),(R Z4435 u107 107),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1439,(R Z5397 u90 90),Z1439,Z1439⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6857,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3470,Z7599,Z3470,Z3470⟩⟩,⟨⟨(R Z598 u80 80),(R (R (R Z4756 u20 20) u84 84) u100 100),(R Z598 u80 80),(R Z598 u80 80)⟩,⟨Z1643,(R Z5541 u102 102),Z1643,Z1643⟩,⟨(R u117 Z2758 117),Z6989,(R u117 Z2758 117),(R u117 Z2758 117)⟩,⟨Z3663,(R (R Z7763 u28 28) u44 44),Z3663,Z3663⟩⟩,⟨⟨(R u1 Z823 1),(R (R (R Z5096 u20 20) u84 84) u91 91),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u117 Z1909 117),(R Z5736 u102 102),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u121 Z2963 121),(R (R Z7135 u10 10) u28 28),(R u121 Z2963 121),(R u121 Z2963 121)⟩,Z3874⟩⟩,⟨⟨⟨(R (R Z190 u84 84) u100 100),Z4228,(R (R Z190 u84 84) u100 100),(R (R Z190 u84 84) u100 100)⟩,⟨(R u7 Z1143 7),(R Z5266 u102 102),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R Z2346 u125 125),(R Z6691 u44 44),(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨Z3318,(R Z7462 u80 80),Z3318,Z3318⟩⟩,⟨⟨(R u71 Z366 71),(R (R Z4515 u102 102) u106 106),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1484,(R (R Z5431 u91 91) u100 100),Z1484,Z1484⟩,⟨Z2610,(R Z6889 u10 10),Z2610,Z2610⟩,⟨Z3527,Z7637,Z3527,Z3527⟩⟩,⟨⟨Z647,(R (R Z4907 u20 20) u84 84),Z647,Z647⟩,⟨(R u65 Z1700 65),(R Z5607 u102 102),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u126 (R u117 Z2807 117) 126),Z7020,(R u126 (R u117 Z2807 117) 126),(R u126 (R u117 Z2807 117) 126)⟩,⟨Z3715,(R Z7799 u44 44),Z3715,Z3715⟩⟩,⟨⟨Z897,(R (R Z5120 u20 20) u84 84),Z897,Z897⟩,⟨(R u7 Z1990 7),(R Z5794 u107 107),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u57 Z3032 57),(R Z7217 u28 28),(R u57 Z3032 57),(R u57 Z3032 57)⟩,(R Z3988 u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z4023,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R (R Z914 u84 84) u90 90),(R (R (R (R Z5127 u20 20) u84 84) u100 100) u102 102),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R u7 Z1997 7),(R Z5806 u107 107),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u121 Z3055 121),(R Z7244 u44 44),(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z4255 u90 90) u91 91),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u71 Z1158 71),(R (R (R Z5316 u90 90) u91 91) u102 102),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R (R Z2396 u102 102) u106 106),Z6725,(R (R Z2396 u102 102) u106 106),(R (R Z2396 u102 102) u106 106)⟩,⟨Z3326,(R Z7477 u80 80),Z3326,Z3326⟩⟩,⟨⟨(R u65 Z415 65),(R Z4524 u102 102),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R Z1496 u125 125),(R Z5437 u91 91),(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨Z2620,(R Z6894 u10 10),Z2620,Z2620⟩,⟨Z3534,Z7661,Z3534,Z3534⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R (R Z4916 u20 20) u84 84),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨Z1718,(R Z5617 u107 107),Z1718,Z1718⟩,⟨(R u56 Z2832 56),Z7026,(R u56 Z2832 56),(R u56 Z2832 56)⟩,⟨Z3733,(R Z7828 u44 44),Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z4100,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z1046 u53 53),(R (R (R Z5147 u20 20) u84 84) u102 102),(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨(R u56 (R u40 Z2047 40) 56),(R Z6087 u44 44),(R u56 (R u40 Z2047 40) 56),(R u56 (R u40 Z2047 40) 56)⟩,⟨Z3117,Z7282,Z3117,Z3117⟩⟩,⟨⟨Z290,(R Z4311 u90 90),Z290,Z290⟩,⟨Z1210,(R Z5347 u90 90),Z1210,Z1210⟩,⟨Z2441,Z6773,Z2441,Z2441⟩,⟨Z3376,(R Z7523 u28 28),Z3376,Z3376⟩⟩,⟨⟨(R (R Z492 u90 90) u106 106),(R Z4592 u107 107),(R (R Z492 u90 90) u106 106),(R (R Z492 u90 90) u106 106)⟩,⟨Z1569,(R (R (R Z5464 u91 91) u106 106) u107 107),Z1569,Z1569⟩,⟨Z2658,(R Z6922 u28 28),Z2658,Z2658⟩,⟨Z3589,Z7710,Z3589,Z3589⟩⟩,⟨⟨(R u7 Z710 7),(R (R (R Z5063 u20 20) u84 84) u106 106),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1773,(R (R Z5665 u100 100) u106 106),Z1773,Z1773⟩,⟨(R u56 Z2885 56),(R Z7060 u10 10),(R u56 Z2885 56),(R u56 Z2885 56)⟩,Z3778⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R (R Z4148 u20 20) u84 84) u102 102),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1092,(R (R Z5172 u20 20) u84 84),Z1092,Z1092⟩,⟨Z2207,(R Z6327 u80 80),Z2207,Z2207⟩,⟨(R u126 Z3208 126),Z7347,(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R u71 Z319 71),(R Z4375 u100 100),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R (R Z1310 u28 28) u30 30),(R (R Z5376 u90 90) u106 106),(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨(R (R Z2506 u80 80) u104 104),Z6833,(R (R Z2506 u80 80) u104 104),(R (R Z2506 u80 80) u104 104)⟩,⟨Z3445,(R Z7578 u28 28),Z3445,Z3445⟩⟩,⟨⟨Z576,Z4704,Z576,Z576⟩,⟨(R Z1604 u91 91),(R Z5509 u100 100),(R Z1604 u91 91),(R Z1604 u91 91)⟩,⟨(R (R Z2713 u100 100) u120 120),Z6969,(R (R Z2713 u100 100) u120 120),(R (R Z2713 u100 100) u120 120)⟩,⟨Z3619,(R Z7745 u28 28),Z3619,Z3619⟩⟩,⟨⟨Z770,(R (R (R Z5082 u20 20) u84 84) u90 90),Z770,Z770⟩,⟨(R u40 Z1825 40),(R (R Z5712 u102 102) u106 106),(R u40 Z1825 40),(R u40 Z1825 40)⟩,⟨(R u57 Z2947 57),(R Z7101 u10 10),(R u57 Z2947 57),(R u57 Z2947 57)⟩,Z3854⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4196 u91 91),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1124,(R (R Z5213 u91 91) u107 107),Z1124,Z1124⟩,⟨Z2321,(R (R Z6555 u28 28) u44 44),Z2321,Z2321⟩,⟨(R Z3260 u125 125),(R (R Z7440 u44 44) u80 80),(R Z3260 u125 125),(R Z3260 u125 125)⟩⟩,⟨⟨(R u7 Z336 7),Z4467,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R (R Z1445 u84 84) u91 91),(R Z5418 u91 91),(R (R Z1445 u84 84) u91 91),(R (R Z1445 u84 84) u91 91)⟩,⟨Z2579,Z6866,Z2579,Z2579⟩,⟨Z3495,Z7612,Z3495,Z3495⟩⟩,⟨⟨Z620,(R (R Z4767 u20 20) u84 84),Z620,Z620⟩,⟨(R Z1657 u80 80),Z5565,(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨(R (R u117 Z2769 117) u125 125),Z7001,(R (R u117 Z2769 117) u125 125),(R (R u117 Z2769 117) u125 125)⟩,⟨Z3677,Z7770,Z3677,Z3677⟩⟩,⟨⟨(R u65 Z845 65),(R (R (R Z5103 u20 20) u84 84) u100 100),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u40 Z1928 40),(R (R Z5759 u106 106) u107 107),(R u40 Z1928 40),(R u40 Z1928 40)⟩,⟨(R u62 (R u57 Z2972 57) 62),(R Z7152 u10 10),(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩,Z3879⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R Z4059 u90 90),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R Z940 u20 20),(R (R (R Z5131 u20 20) u84 84) u100 100),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R u71 Z2021 71),Z5827,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R (R Z3093 u28 28) u64 64),(R Z7254 u28 28),(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z4267 u90 90) u100 100),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u71 Z1167 71),(R (R Z5322 u90 90) u91 91),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2404,(R (R Z6738 u10 10) u28 28),Z2404,Z2404⟩,⟨Z3337,(R (R Z7485 u44 44) u80 80),Z3337,Z3337⟩⟩,⟨⟨(R u65 Z424 65),(R Z4536 u102 102),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u126 Z1530 126),(R (R Z5447 u91 91) u100 100),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨Z2642,(R Z6899 u10 10),Z2642,Z2642⟩,⟨Z3548,(R Z7674 u44 44),Z3548,Z3548⟩⟩,⟨⟨Z686,(R Z4926 u102 102),Z686,Z686⟩,⟨Z1729,Z5646,Z1729,Z1729⟩,⟨(R u117 Z2862 117),(R Z7037 u10 10),(R u117 Z2862 117),(R u117 Z2862 117)⟩,⟨Z3741,(R Z7849 u44 44),Z3741,Z3741⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R (R Z4128 u20 20) u84 84) u90 90),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u117 Z1056 117),(R (R (R Z5152 u20 20) u84 84) u106 106),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u57 Z2089 57),(R Z6139 u10 10),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3121,Z7309,Z3121,Z3121⟩⟩,⟨⟨(R Z297 u102 102),(R (R Z4322 u91 91) u100 100),(R Z297 u102 102),(R Z297 u102 102)⟩,⟨(R (R Z1231 u84 84) u120 120),(R (R (R Z5353 u90 90) u100 100) u106 106),(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨(R Z2450 u107 107),Z6806,(R Z2450 u107 107),(R Z2450 u107 107)⟩,⟨Z3384,Z7533,Z3384,Z3384⟩⟩,⟨⟨Z515,(R Z4616 u107 107),Z515,Z515⟩,⟨Z1579,(R (R Z5471 u91 91) u106 106),Z1579,Z1579⟩,⟨Z2662,Z6931,Z2662,Z2662⟩,⟨Z3595,(R Z7719 u44 44),Z3595,Z3595⟩⟩,⟨⟨(R u7 Z719 7),(R (R Z5067 u20 20) u84 84),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1788,(R (R Z5673 u100 100) u107 107),Z1788,Z1788⟩,⟨(R u56 (R u40 Z2897 40) 56),(R (R Z7070 u10 10) u80 80),(R u56 (R u40 Z2897 40) 56),(R u56 (R u40 Z2897 40) 56)⟩,Z3820⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4159 u20 20) u84 84),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z1102 u30 30),(R (R Z5178 u20 20) u84 84),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨(R Z2213 u44 44),(R Z6410 u28 28),(R Z2213 u44 44),(R Z2213 u44 44)⟩,⟨Z3231,(R Z7356 u28 28),Z3231,Z3231⟩⟩,⟨⟨(R u71 Z324 71),(R Z4387 u107 107),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1355,(R (R Z5382 u90 90) u107 107),Z1355,Z1355⟩,⟨(R u121 Z2535 121),(R Z6842 u28 28),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3451,(R Z7590 u28 28),Z3451,Z3451⟩⟩,⟨⟨Z586,(R Z4740 u102 102),Z586,Z586⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z5515,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R (R (R Z2717 u84 84) u100 100) u120 120),Z6975,(R (R (R Z2717 u84 84) u100 100) u120 120),(R (R (R Z2717 u84 84) u100 100) u120 120)⟩,⟨Z3642,(R Z7751 u28 28),Z3642,Z3642⟩⟩,⟨⟨Z780,(R (R (R Z5088 u20 20) u84 84) u91 91),Z780,Z780⟩,⟨Z1834,(R (R Z5723 u102 102) u107 107),Z1834,Z1834⟩,⟨(R u121 Z2952 121),(R Z7122 u10 10),(R u121 Z2952 121),(R u121 Z2952 121)⟩,Z3861⟩⟩,⟨⟨⟨Z141,(R Z4212 u102 102),Z141,Z141⟩,⟨Z1128,(R Z5253 u100 100),Z1128,Z1128⟩,⟨Z2332,Z6577,Z2332,Z2332⟩,⟨(R u126 Z3293 126),(R (R Z7445 u28 28) u80 80),(R u126 Z3293 126),(R u126 Z3293 126)⟩⟩,⟨⟨(R u7 Z340 7),(R (R Z4480 u100 100) u107 107),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1464,(R (R Z5422 u91 91) u107 107),Z1464,Z1464⟩,⟨Z2586,Z6873,Z2586,Z2586⟩,⟨Z3503,Z7620,Z3503,Z3503⟩⟩,⟨⟨Z628,(R (R Z4838 u100 100) u102 102),Z628,Z628⟩,⟨(R u1 Z1666 1),Z5586,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u62 (R u56 Z2783 56) 62),Z7009,(R u62 (R u56 Z2783 56) 62),(R u62 (R u56 Z2783 56) 62)⟩,⟨Z3691,Z7780,Z3691,Z3691⟩⟩,⟨⟨(R u65 Z853 65),(R (R Z5109 u20 20) u84 84),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u40 Z1940 40),(R Z5767 u106 106),(R u40 Z1940 40),(R u40 Z1940 40)⟩,⟨(R u57 Z3019 57),(R Z7161 u10 10),(R u57 Z3019 57),(R u57 Z3019 57)⟩,Z3883⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4076 u100 100),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z966 u84 84),(R (R (R Z5137 u20 20) u84 84) u100 100),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u40 Z2032 40),Z6005,(R u40 Z2032 40),(R u40 Z2032 40)⟩,⟨Z3103,(R Z7268 u44 44),Z3103,Z3103⟩⟩,⟨⟨Z263,(R (R Z4276 u90 90) u106 106),Z263,Z263⟩,⟨(R u71 Z1174 71),(R Z5332 u90 90),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2415,(R (R Z6744 u10 10) u44 44),Z2415,Z2415⟩,⟨Z3352,(R Z7502 u28 28),Z3352,Z3352⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4556 u106 106) u107 107),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u126 Z1542 126),(R (R (R Z5454 u91 91) u102 102) u106 106),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨Z2646,Z6909,Z2646,Z2646⟩,⟨Z3566,(R Z7682 u44 44),Z3566,Z3566⟩⟩,⟨⟨(R Z699 u80 80),(R Z4947 u90 90),(R Z699 u80 80),(R Z699 u80 80)⟩,⟨(R (R (R Z1760 u100 100) u102 102) u106 106),(R (R Z5655 u100 100) u102 102),(R (R (R Z1760 u100 100) u102 102) u106 106),(R (R (R Z1760 u100 100) u102 102) u106 106)⟩,⟨(R u117 Z2866 117),(R Z7045 u10 10),(R u117 Z2866 117),(R u117 Z2866 117)⟩,Z3756⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4136 u20 20) u84 84),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1070,(R (R (R Z5159 u20 20) u84 84) u107 107),Z1070,Z1070⟩,⟨(R u121 Z2128 121),Z6211,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u62 (R u57 Z3131 57) 62),Z7326,(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨(R u7 Z307 7),(R (R Z4336 u91 91) u107 107),(R u7 Z307 7),(R u7 Z307 7)⟩,⟨Z1235,(R (R Z5358 u90 90) u100 100),Z1235,Z1235⟩,⟨Z2454,Z6811,Z2454,Z2454⟩,⟨Z3390,Z7544,Z3390,Z3390⟩⟩,⟨⟨(R (R Z543 u91 91) u107 107),Z4644,(R (R Z543 u91 91) u107 107),(R (R Z543 u91 91) u107 107)⟩,⟨Z1588,(R (R Z5476 u91 91) u107 107),Z1588,Z1588⟩,⟨Z2666,(R Z6949 u28 28),Z2666,Z2666⟩,⟨Z3610,(R Z7733 u28 28),Z3610,Z3610⟩⟩,⟨⟨(R u7 Z725 7),(R (R (R Z5074 u20 20) u84 84) u90 90),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R Z1814 u100 100),(R Z5682 u100 100),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u57 Z2939 57),(R (R Z7075 u10 10) u80 80),(R u57 Z2939 57),(R u57 Z2939 57)⟩,Z3827⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4172 u20 20) u84 84),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1107,(R (R Z5192 u20 20) u84 84),Z1107,Z1107⟩,⟨(R (R (R Z2292 u100 100) u106 106) u107 107),(R Z6435 u44 44),(R (R (R Z2292 u100 100) u106 106) u107 107),(R (R (R Z2292 u100 100) u106 106) u107 107)⟩,⟨Z3245,Z7386,Z3245,Z3245⟩⟩,⟨⟨(R u71 Z328 71),Z4419,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R Z1363 u28 28),(R Z5391 u90 90),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6849,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3456,(R Z7595 u28 28),Z3456,Z3456⟩⟩,⟨⟨(R Z593 u80 80),(R (R (R Z4752 u20 20) u84 84) u90 90),(R Z593 u80 80),(R Z593 u80 80)⟩,⟨Z1634,(R (R Z5532 u102 102) u106 106),Z1634,Z1634⟩,⟨(R u117 Z2749 117),Z6981,(R u117 Z2749 117),(R u117 Z2749 117)⟩,⟨Z3649,(R Z7756 u28 28),Z3649,Z3649⟩⟩,⟨⟨(R u1 Z814 1),(R (R (R (R Z5092 u20 20) u84 84) u91 91) u106 106),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R Z1894 u53 53),(R Z5730 u102 102),(R Z1894 u53 53),(R Z1894 u53 53)⟩,⟨(R u121 Z2957 121),(R (R Z7130 u10 10) u28 28),(R u121 Z2957 121),(R u121 Z2957 121)⟩,Z3866⟩⟩,⟨⟨⟨(R Z166 u20 20),Z4223,(R Z166 u20 20),(R Z166 u20 20)⟩,⟨(R u7 Z1137 7),(R Z5261 u102 102),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R Z2342 u125 125),Z6622,(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨(R u126 Z3306 126),(R (R Z7451 u28 28) u80 80),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R u40 (R u7 Z344 7) 40),(R Z4506 u100 100),(R u40 (R u7 Z344 7) 40),(R u40 (R u7 Z344 7) 40)⟩,⟨(R Z1472 u30 30),(R Z5426 u91 91),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨Z2602,(R (R Z6886 u10 10) u80 80),Z2602,Z2602⟩,⟨Z3521,Z7630,Z3521,Z3521⟩⟩,⟨⟨Z635,(R (R Z4904 u20 20) u84 84),Z635,Z635⟩,⟨(R u65 Z1694 65),(R Z5601 u102 102),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u62 Z2790 62),Z7014,(R u62 Z2790 62),(R u62 Z2790 62)⟩,⟨Z3708,(R Z7791 u44 44),Z3708,Z3708⟩⟩,⟨⟨Z882,(R (R (R Z5116 u20 20) u84 84) u102 102),Z882,Z882⟩,⟨(R u40 (R u7 Z1984 7) 40),(R Z5788 u106 106),(R u40 (R u7 Z1984 7) 40),(R u40 (R u7 Z1984 7) 40)⟩,⟨(R u57 Z3029 57),(R (R Z7198 u44 44) u80 80),(R u57 Z3029 57),(R u57 Z3029 57)⟩,Z3976⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4087 u107 107),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1023,(R (R (R Z5141 u20 20) u84 84) u102 102),Z1023,Z1023⟩,⟨(R u56 (R u40 Z2038 40) 56),(R Z6031 u10 10),(R u56 (R u40 Z2038 40) 56),(R u56 (R u40 Z2038 40) 56)⟩,⟨Z3107,Z7276,Z3107,Z3107⟩⟩,⟨⟨Z270,(R Z4284 u90 90),Z270,Z270⟩,⟨(R u56 Z1191 56),(R Z5339 u90 90),(R u56 Z1191 56),(R u56 Z1191 56)⟩,⟨Z2430,(R Z6760 u44 44),Z2430,Z2430⟩,⟨Z3359,Z7516,Z3359,Z3359⟩⟩,⟨⟨(R Z488 u106 106),(R Z4567 u106 106),(R Z488 u106 106),(R Z488 u106 106)⟩,⟨Z1555,(R (R Z5458 u91 91) u102 102),Z1555,Z1555⟩,⟨Z2651,Z6916,Z2651,Z2651⟩,⟨Z3572,Z7699,Z3572,Z3572⟩⟩,⟨⟨Z703,(R (R (R Z5057 u20 20) u84 84) u90 90),Z703,Z703⟩,⟨(R (R (R Z1764 u100 100) u102 102) u106 106),(R (R Z5661 u100 100) u102 102),(R (R (R Z1764 u100 100) u102 102) u106 106),(R (R (R Z1764 u100 100) u102 102) u106 106)⟩,⟨(R u56 Z2879 56),(R Z7055 u10 10),(R u56 Z2879 56),(R u56 Z2879 56)⟩,Z3763⟩⟩,⟨⟨⟨Z35,(R (R (R Z4143 u20 20) u84 84) u100 100),Z35,Z35⟩,⟨Z1080,(R (R Z5165 u20 20) u84 84),Z1080,Z1080⟩,⟨(R (R (R Z2162 u10 10) u44 44) u46 46),Z6271,(R (R (R Z2162 u10 10) u44 44) u46 46),(R (R (R Z2162 u10 10) u44 44) u46 46)⟩,⟨(R u126 Z3202 126),Z7336,(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨(R u7 Z315 7),(R Z4348 u91 91),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u57 Z1248 57),(R (R Z5367 u90 90) u102 102),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R (R Z2502 u80 80) u104 104),Z6822,(R (R Z2502 u80 80) u104 104),(R (R Z2502 u80 80) u104 104)⟩,⟨Z3428,(R Z7553 u44 44),Z3428,Z3428⟩⟩,⟨⟨Z551,Z4671,Z551,Z551⟩,⟨(R Z1600 u91 91),(R Z5494 u91 91),(R Z1600 u91 91),(R Z1600 u91 91)⟩,⟨(R u56 Z2677 56),(R Z6961 u28 28),(R u56 Z2677 56),(R u56 Z2677 56)⟩,⟨Z3615,(R Z7739 u28 28),Z3615,Z3615⟩⟩,⟨⟨(R u71 Z748 71),(R (R (R (R Z5078 u20 20) u84 84) u90 90) u106 106),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u40 Z1819 40),(R Z5688 u100 100),(R u40 Z1819 40),(R u40 Z1819 40)⟩,⟨(R u57 Z2943 57),(R Z7083 u10 10),(R u57 Z2943 57),(R u57 Z2943 57)⟩,Z3833⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z4188 u20 20) u84 84),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1118,(R Z5202 u90 90),Z1118,Z1118⟩,⟨(R Z2316 u46 46),(R Z6519 u44 44),(R Z2316 u46 46),(R Z2316 u46 46)⟩,⟨Z3256,(R (R Z7413 u28 28) u80 80),Z3256,Z3256⟩⟩,⟨⟨(R u71 Z332 71),Z4439,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R (R (R Z1441 u84 84) u90 90) u91 91),(R Z5403 u90 90),(R (R (R Z1441 u84 84) u90 90) u91 91),(R (R (R Z1441 u84 84) u90 90) u91 91)⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z6859 u44 44),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3471,Z7603,Z3471,Z3471⟩⟩,⟨⟨Z599,(R (R (R Z4757 u20 20) u84 84) u102 102),Z599,Z599⟩,⟨Z1650,(R Z5543 u106 106),Z1650,Z1650⟩,⟨(R u117 Z2761 117),(R Z6993 u28 28),(R u117 Z2761 117),(R u117 Z2761 117)⟩,⟨Z3665,(R (R Z7764 u28 28) u44 44),Z3665,Z3665⟩⟩,⟨⟨(R u1 Z828 1),(R (R (R Z5097 u20 20) u84 84) u91 91),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨(R u117 Z1911 117),(R Z5737 u102 102),(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R (R u121 Z2964 121) u125 125),(R (R Z7136 u10 10) u28 28),(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩,Z3875⟩⟩,⟨⟨⟨(R (R Z191 u84 84) u100 100),Z4231,(R (R Z191 u84 84) u100 100),(R (R Z191 u84 84) u100 100)⟩,⟨(R u7 Z1145 7),(R (R Z5268 u106 106) u107 107),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R Z2347 u125 125),(R Z6695 u44 44),(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3319,(R Z7466 u80 80),Z3319,Z3319⟩⟩,⟨⟨(R (R Z386 u80 80) u104 104),(R (R Z4516 u102 102) u106 106),(R (R Z386 u80 80) u104 104),(R (R Z386 u80 80) u104 104)⟩,⟨Z1485,(R (R Z5432 u91 91) u102 102),Z1485,Z1485⟩,⟨Z2611,(R Z6890 u10 10),Z2611,Z2611⟩,⟨Z3528,(R Z7646 u28 28),Z3528,Z3528⟩⟩,⟨⟨Z649,(R (R Z4908 u20 20) u84 84),Z649,Z649⟩,⟨(R u65 Z1701 65),(R (R Z5608 u106 106) u107 107),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u126 Z2816 126),Z7021,(R u126 Z2816 126),(R u126 Z2816 126)⟩,⟨Z3716,Z7801,Z3716,Z3716⟩⟩,⟨⟨Z909,(R (R Z5121 u20 20) u84 84),Z909,Z909⟩,⟨(R u7 Z1992 7),(R Z5796 u107 107),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u57 Z3033 57),Z7221,(R u57 Z3033 57),(R u57 Z3033 57)⟩,(R Z4011 u106 106)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z4051 u20 20) u84 84),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R (R Z916 u84 84) u90 90),(R (R (R (R Z5128 u20 20) u84 84) u100 100) u106 106),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R u71 Z2016 71),(R Z5810 u107 107),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R (R Z3069 u91 91) u107 107),(R Z7249 u28 28),(R (R Z3069 u91 91) u107 107),(R (R Z3069 u91 91) u107 107)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z4256 u90 90) u91 91),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u71 Z1161 71),(R (R (R Z5317 u90 90) u91 91) u106 106),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2401,(R Z6732 u10 10),Z2401,Z2401⟩,⟨Z3328,(R Z7478 u80 80),Z3328,Z3328⟩⟩,⟨⟨(R u65 Z418 65),(R Z4527 u102 102),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R Z1497 u125 125),(R Z5438 u91 91),(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨Z2623,(R Z6895 u10 10),Z2623,Z2623⟩,⟨Z3545,(R Z7663 u44 44),Z3545,Z3545⟩⟩,⟨⟨(R (R (R Z677 u10 10) u30 30) u46 46),(R (R Z4919 u20 20) u84 84),(R (R (R Z677 u10 10) u30 30) u46 46),(R (R (R Z677 u10 10) u30 30) u46 46)⟩,⟨Z1723,(R Z5624 u107 107),Z1723,Z1723⟩,⟨(R u56 Z2833 56),(R Z7032 u44 44),(R u56 Z2833 56),(R u56 Z2833 56)⟩,⟨Z3735,Z7830,Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z4116,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z1047 u53 53),(R (R (R (R Z5148 u20 20) u84 84) u106 106) u107 107),(R Z1047 u53 53),(R Z1047 u53 53)⟩,⟨(R u40 Z2052 40),Z6089,(R u40 Z2052 40),(R u40 Z2052 40)⟩,⟨Z3118,(R Z7295 u80 80),Z3118,Z3118⟩⟩,⟨⟨Z294,(R Z4315 u91 91),Z294,Z294⟩,⟨Z1222,(R Z5350 u90 90),Z1222,Z1222⟩,⟨Z2443,(R Z6780 u80 80),Z2443,Z2443⟩,⟨Z3378,(R Z7525 u28 28),Z3378,Z3378⟩⟩,⟨⟨Z493,(R Z4595 u107 107),Z493,Z493⟩,⟨Z1574,(R (R Z5466 u91 91) u106 106),Z1574,Z1574⟩,⟨Z2659,Z6923,Z2659,Z2659⟩,⟨Z3591,Z7712,Z3591,Z3591⟩⟩,⟨⟨(R u7 Z713 7),(R (R (R Z5064 u20 20) u84 84) u107 107),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1777,(R (R Z5666 u100 100) u106 106),Z1777,Z1777⟩,⟨(R u56 (R u40 Z2888 40) 56),(R Z7061 u10 10),(R u56 (R u40 Z2888 40) 56),(R u56 (R u40 Z2888 40) 56)⟩,Z3780⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R (R Z4151 u20 20) u84 84) u106 106),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z1098 u30 30),(R (R Z5173 u20 20) u84 84),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨Z2209,Z6377,Z2209,Z2209⟩,⟨(R u126 Z3209 126),Z7350,(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R u71 Z320 71),(R Z4379 u102 102),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R (R (R Z1311 u10 10) u28 28) u30 30),(R (R Z5377 u90 90) u106 106),(R (R (R Z1311 u10 10) u28 28) u30 30),(R (R (R Z1311 u10 10) u28 28) u30 30)⟩,⟨Z2507,(R Z6839 u28 28),Z2507,Z2507⟩,⟨Z3446,Z7582,Z3446,Z3446⟩⟩,⟨⟨Z580,Z4732,Z580,Z580⟩,⟨(R Z1605 u91 91),(R Z5510 u102 102),(R Z1605 u91 91),(R Z1605 u91 91)⟩,⟨(R (R Z2714 u84 84) u120 120),Z6970,(R (R Z2714 u84 84) u120 120),(R (R Z2714 u84 84) u120 120)⟩,⟨Z3620,(R Z7747 u28 28),Z3620,Z3620⟩⟩,⟨⟨Z771,(R (R (R Z5083 u20 20) u84 84) u90 90),Z771,Z771⟩,⟨Z1828,(R (R Z5716 u102 102) u106 106),Z1828,Z1828⟩,⟨(R u57 Z2948 57),(R Z7107 u10 10),(R u57 Z2948 57),(R u57 Z2948 57)⟩,Z3858⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4199,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1125,(R Z5214 u91 91),Z1125,Z1125⟩,⟨Z2323,(R Z6562 u28 28),Z2323,Z2323⟩,⟨(R Z3261 u125 125),(R Z7442 u80 80),(R Z3261 u125 125),(R Z3261 u125 125)⟩⟩,⟨⟨(R u7 Z337 7),(R (R Z4471 u100 100) u102 102),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R (R Z1446 u84 84) u90 90),(R (R Z5419 u91 91) u100 100),(R (R Z1446 u84 84) u90 90),(R (R Z1446 u84 84) u90 90)⟩,⟨Z2581,Z6867,Z2581,Z2581⟩,⟨Z3498,(R Z7614 u44 44),Z3498,Z3498⟩⟩,⟨⟨Z621,(R Z4773 u102 102),Z621,Z621⟩,⟨(R Z1658 u80 80),Z5572,(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨(R (R u117 Z2770 117) u125 125),Z7002,(R (R u117 Z2770 117) u125 125),(R (R u117 Z2770 117) u125 125)⟩,⟨Z3679,(R Z7772 u44 44),Z3679,Z3679⟩⟩,⟨⟨(R u65 Z847 65),(R (R (R Z5104 u20 20) u84 84) u102 102),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1931,(R (R Z5760 u106 106) u107 107),Z1931,Z1931⟩,⟨(R u126 (R u121 Z2992 121) 126),(R (R Z7154 u10 10) u44 44),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩,Z3880⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4063 u91 91),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R Z942 u20 20),(R (R (R Z5132 u20 20) u84 84) u100 100),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨(R u71 Z2022 71),Z5842,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R (R (R Z3094 u28 28) u44 44) u64 64),(R Z7255 u28 28),(R (R (R Z3094 u28 28) u44 44) u64 64),(R (R (R Z3094 u28 28) u44 44) u64 64)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z4271 u90 90) u102 102),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u71 Z1169 71),(R (R Z5326 u90 90) u91 91),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2407,(R Z6740 u10 10),Z2407,Z2407⟩,⟨Z3339,(R Z7488 u80 80),Z3339,Z3339⟩⟩,⟨⟨(R u65 Z427 65),(R Z4548 u102 102),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u126 Z1535 126),(R (R Z5448 u91 91) u100 100),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨Z2643,(R Z6900 u10 10),Z2643,Z2643⟩,⟨Z3550,Z7675,Z3550,Z3550⟩⟩,⟨⟨Z687,(R Z4928 u107 107),Z687,Z687⟩,⟨Z1734,Z5652,Z1734,Z1734⟩,⟨(R u117 Z2863 117),(R (R Z7038 u10 10) u80 80),(R u117 Z2863 117),(R u117 Z2863 117)⟩,⟨Z3750,(R Z7851 u44 44),Z3750,Z3750⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R (R Z4131 u20 20) u84 84) u91 91),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u117 Z1058 117),(R (R (R Z5155 u20 20) u84 84) u106 106),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u57 Z2095 57),(R Z6145 u10 10),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3123,Z7314,Z3123,Z3123⟩⟩,⟨⟨(R Z298 u102 102),(R (R Z4331 u91 91) u106 106),(R Z298 u102 102),(R Z298 u102 102)⟩,⟨(R Z1232 u120 120),(R (R (R Z5354 u90 90) u100 100) u107 107),(R Z1232 u120 120),(R Z1232 u120 120)⟩,⟨Z2451,(R Z6808 u28 28),Z2451,Z2451⟩,⟨Z3385,Z7539,Z3385,Z3385⟩⟩,⟨⟨Z519,(R Z4619 u107 107),Z519,Z519⟩,⟨Z1581,(R (R Z5473 u91 91) u107 107),Z1581,Z1581⟩,⟨Z2663,(R Z6935 u80 80),Z2663,Z2663⟩,⟨Z3596,Z7721,Z3596,Z3596⟩⟩,⟨⟨(R u7 Z720 7),(R (R Z5071 u20 20) u84 84),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1790,(R (R Z5678 u100 100) u107 107),Z1790,Z1790⟩,⟨(R (R u56 Z2900 56) u64 64),(R (R (R Z7072 u10 10) u28 28) u80 80),(R (R u56 Z2900 56) u64 64),(R (R u56 Z2900 56) u64 64)⟩,Z3821⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4160 u20 20) u84 84),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1103,(R (R Z5181 u20 20) u84 84),Z1103,Z1103⟩,⟨Z2287,(R Z6411 u28 28),Z2287,Z2287⟩,⟨(R Z3232 u64 64),Z7364,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u71 Z325 71),Z4391,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1358,(R (R Z5384 u90 90) u107 107),Z1358,Z1358⟩,⟨(R u121 (R u117 Z2538 117) 121),(R (R Z6844 u28 28) u44 44),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3452,(R Z7591 u28 28),Z3452,Z3452⟩⟩,⟨⟨Z587,(R Z4741 u106 106),Z587,Z587⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z5516,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R (R (R Z2718 u84 84) u100 100) u120 120),Z6976,(R (R (R Z2718 u84 84) u100 100) u120 120),(R (R (R Z2718 u84 84) u100 100) u120 120)⟩,⟨Z3644,(R Z7752 u28 28),Z3644,Z3644⟩⟩,⟨⟨Z782,(R (R (R Z5089 u20 20) u84 84) u91 91),Z782,Z782⟩,⟨(R u40 Z1837 40),(R Z5725 u102 102),(R u40 Z1837 40),(R u40 Z1837 40)⟩,⟨(R u121 Z2953 121),(R (R Z7124 u10 10) u44 44),(R u121 Z2953 121),(R u121 Z2953 121)⟩,Z3862⟩⟩,⟨⟨⟨(R Z162 u20 20),(R Z4215 u106 106),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨Z1129,(R (R Z5258 u102 102) u106 106),Z1129,Z1129⟩,⟨Z2334,Z6579,Z2334,Z2334⟩,⟨(R u126 Z3294 126),(R (R Z7447 u28 28) u80 80),(R u126 Z3294 126),(R u126 Z3294 126)⟩⟩,⟨⟨(R u40 (R u7 Z341 7) 40),(R Z4483 u100 100),(R u40 (R u7 Z341 7) 40),(R u40 (R u7 Z341 7) 40)⟩,⟨(R Z1469 u30 30),(R Z5423 u91 91),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨Z2589,(R Z6879 u44 44),Z2589,Z2589⟩,⟨Z3505,Z7621,Z3505,Z3505⟩⟩,⟨⟨Z629,(R (R Z4839 u100 100) u106 106),Z629,Z629⟩,⟨(R u1 Z1672 1),(R (R Z5587 u100 100) u102 102),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u62 (R u56 Z2786 56) 62),Z7010,(R u62 (R u56 Z2786 56) 62),(R u62 (R u56 Z2786 56) 62)⟩,⟨Z3692,Z7781,Z3692,Z3692⟩⟩,⟨⟨(R u65 Z854 65),(R (R Z5110 u20 20) u84 84),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R Z1949 u46 46),(R Z5768 u106 106),(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R u57 Z3020 57),(R Z7162 u10 10),(R u57 Z3020 57),(R u57 Z3020 57)⟩,Z3885⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4079 u102 102),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R (R Z967 u84 84) u91 91),(R (R (R (R Z5138 u20 20) u84 84) u102 102) u106 106),(R (R Z967 u84 84) u91 91),(R (R Z967 u84 84) u91 91)⟩,⟨(R u56 (R u40 Z2033 40) 56),Z6007,(R u56 (R u40 Z2033 40) 56),(R u56 (R u40 Z2033 40) 56)⟩,⟨Z3104,Z7270,Z3104,Z3104⟩⟩,⟨⟨Z267,(R (R Z4279 u90 90) u107 107),Z267,Z267⟩,⟨(R u71 Z1175 71),(R Z5334 u90 90),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2423,(R Z6746 u10 10),Z2423,Z2423⟩,⟨Z3353,Z7506,Z3353,Z3353⟩⟩,⟨⟨Z436,(R Z4559 u106 106),Z436,Z436⟩,⟨(R u126 Z1546 126),(R (R (R Z5455 u91 91) u102 102) u107 107),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨Z2647,Z6911,Z2647,Z2647⟩,⟨Z3568,(R Z7691 u28 28),Z3568,Z3568⟩⟩,⟨⟨(R Z700 u80 80),(R Z4979 u100 100),(R Z700 u80 80),(R Z700 u80 80)⟩,⟨(R (R Z1761 u100 100) u102 102),(R (R Z5656 u100 100) u102 102),(R (R Z1761 u100 100) u102 102),(R (R Z1761 u100 100) u102 102)⟩,⟨Z2868,(R Z7047 u10 10),Z2868,Z2868⟩,Z3757⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4139 u20 20) u84 84),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1076,(R (R (R Z5160 u20 20) u84 84) u107 107),Z1076,Z1076⟩,⟨(R (R Z2131 u106 106) u107 107),(R Z6219 u44 44),(R (R Z2131 u106 106) u107 107),(R (R Z2131 u106 106) u107 107)⟩,⟨(R u62 Z3181 62),Z7332,(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨(R u7 Z308 7),(R Z4339 u91 91),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R u57 Z1239 57),(R (R Z5362 u90 90) u100 100),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u40 Z2463 40),Z6812,(R u40 Z2463 40),(R u40 Z2463 40)⟩,⟨Z3422,Z7546,Z3422,Z3422⟩⟩,⟨⟨(R (R Z544 u91 91) u107 107),Z4647,(R (R Z544 u91 91) u107 107),(R (R Z544 u91 91) u107 107)⟩,⟨Z1589,(R (R Z5479 u91 91) u107 107),Z1589,Z1589⟩,⟨(R u56 Z2667 56),Z6953,(R u56 Z2667 56),(R u56 Z2667 56)⟩,⟨Z3611,(R Z7735 u28 28),Z3611,Z3611⟩⟩,⟨⟨(R u71 Z742 71),(R (R (R Z5075 u20 20) u84 84) u90 90),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R (R Z1815 u100 100) u107 107),(R Z5685 u100 100),(R (R Z1815 u100 100) u107 107),(R (R Z1815 u100 100) u107 107)⟩,⟨(R u57 Z2940 57),(R (R Z7076 u10 10) u80 80),(R u57 Z2940 57),(R u57 Z2940 57)⟩,Z3828⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4183 u20 20) u84 84),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1108,(R Z5195 u90 90),Z1108,Z1108⟩,⟨Z2295,Z6469,Z2295,Z2295⟩,⟨Z3246,(R Z7393 u44 44),Z3246,Z3246⟩⟩,⟨⟨(R u71 Z329 71),(R Z4423 u100 100),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R Z1364 u28 28),(R Z5392 u90 90),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u121 Z2547 121),Z6850,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3458,(R Z7596 u28 28),Z3458,Z3458⟩⟩,⟨⟨(R Z594 u80 80),(R (R Z4754 u20 20) u84 84),(R Z594 u80 80),(R Z594 u80 80)⟩,⟨Z1637,(R Z5534 u102 102),Z1637,Z1637⟩,⟨(R u117 Z2755 117),(R Z6982 u28 28),(R u117 Z2755 117),(R u117 Z2755 117)⟩,⟨Z3651,(R Z7757 u28 28),Z3651,Z3651⟩⟩,⟨⟨(R u1 Z817 1),(R (R (R (R Z5093 u20 20) u84 84) u91 91) u107 107),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R Z1895 u53 53),(R Z5731 u102 102),(R Z1895 u53 53),(R Z1895 u53 53)⟩,⟨(R u121 Z2961 121),(R (R Z7131 u10 10) u28 28),(R u121 Z2961 121),(R u121 Z2961 121)⟩,Z3868⟩⟩,⟨⟨⟨Z178,Z4224,Z178,Z178⟩,⟨(R u7 Z1139 7),(R Z5262 u102 102),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R Z2344 u125 125),(R Z6639 u44 44),(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨(R Z3315 u120 120),(R Z7455 u80 80),(R Z3315 u120 120),(R Z3315 u120 120)⟩⟩,⟨⟨(R u71 Z361 71),(R Z4510 u100 100),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1473,(R Z5429 u91 91),Z1473,Z1473⟩,⟨Z2607,(R Z6887 u10 10),Z2607,Z2607⟩,⟨Z3522,Z7631,Z3522,Z3522⟩⟩,⟨⟨Z644,(R (R (R Z4905 u20 20) u84 84) u90 90),Z644,Z644⟩,⟨(R u65 Z1695 65),(R Z5602 u102 102),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u62 Z2792 62),Z7016,(R u62 Z2792 62),(R u62 Z2792 62)⟩,⟨Z3710,(R Z7792 u44 44),Z3710,Z3710⟩⟩,⟨⟨(R Z885 u20 20),(R (R (R Z5117 u20 20) u84 84) u106 106),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨(R u40 (R u7 Z1986 7) 40),(R Z5789 u107 107),(R u40 (R u7 Z1986 7) 40),(R u40 (R u7 Z1986 7) 40)⟩,⟨(R u57 Z3030 57),Z7209,(R u57 Z3030 57),(R u57 Z3030 57)⟩,(R (R Z3978 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4088 u107 107),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1025,(R (R (R Z5142 u20 20) u84 84) u102 102),Z1025,Z1025⟩,⟨(R u40 Z2041 40),Z6077,(R u40 Z2041 40),(R u40 Z2041 40)⟩,⟨Z3114,(R Z7279 u44 44),Z3114,Z3114⟩⟩,⟨⟨Z271,(R Z4288 u90 90),Z271,Z271⟩,⟨(R u56 Z1197 56),(R (R Z5343 u90 90) u107 107),(R u56 Z1197 56),(R u56 Z1197 56)⟩,⟨Z2431,Z6766,Z2431,Z2431⟩,⟨Z3372,(R Z7518 u44 44),Z3372,Z3372⟩⟩,⟨⟨(R (R Z489 u90 90) u106 106),(R Z4584 u106 106),(R (R Z489 u90 90) u106 106),(R (R Z489 u90 90) u106 106)⟩,⟨Z1557,(R (R Z5459 u91 91) u102 102),Z1557,Z1557⟩,⟨Z2652,Z6918,Z2652,Z2652⟩,⟨Z3574,Z7703,Z3574,Z3574⟩⟩,⟨⟨(R Z704 u80 80),(R (R (R Z5058 u20 20) u84 84) u91 91),(R Z704 u80 80),(R Z704 u80 80)⟩,⟨Z1765,(R (R Z5662 u100 100) u102 102),Z1765,Z1765⟩,⟨(R u56 (R u40 Z2881 40) 56),(R Z7056 u10 10),(R u56 (R u40 Z2881 40) 56),(R u56 (R u40 Z2881 40) 56)⟩,Z3764⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R (R Z4144 u20 20) u84 84) u100 100),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1082,(R (R Z5166 u20 20) u84 84),Z1082,Z1082⟩,⟨Z2200,(R (R Z6311 u28 28) u80 80),Z2200,Z2200⟩,⟨(R u126 Z3203 126),Z7337,(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R u7 Z316 7),(R Z4367 u91 91),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u121 Z1279 121),(R (R Z5371 u90 90) u102 102),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R Z2503 u80 80),Z6823,(R Z2503 u80 80),(R Z2503 u80 80)⟩,⟨Z3433,Z7555,Z3433,Z3433⟩⟩,⟨⟨(R (R (R Z570 u10 10) u28 28) u44 44),Z4676,(R (R (R Z570 u10 10) u28 28) u44 44),(R (R (R Z570 u10 10) u28 28) u44 44)⟩,⟨(R Z1601 u91 91),(R Z5498 u91 91),(R Z1601 u91 91),(R Z1601 u91 91)⟩,⟨(R u56 Z2678 56),Z6964,(R u56 Z2678 56),(R u56 Z2678 56)⟩,⟨Z3616,(R Z7741 u28 28),Z3616,Z3616⟩⟩,⟨⟨(R u71 Z749 71),(R (R (R (R Z5079 u20 20) u84 84) u90 90) u107 107),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1821,(R Z5691 u100 100),Z1821,Z1821⟩,⟨(R u57 Z2944 57),(R Z7084 u10 10),(R u57 Z2944 57),(R u57 Z2944 57)⟩,Z3835⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4191 u90 90),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1119,(R Z5208 u91 91),Z1119,Z1119⟩,⟨(R Z2318 u46 46),(R Z6545 u28 28),(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨Z3257,(R Z7417 u80 80),Z3257,Z3257⟩⟩,⟨⟨(R u71 Z333 71),Z4443,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R (R (R Z1442 u84 84) u90 90) u91 91),(R Z5407 u90 90),(R (R (R Z1442 u84 84) u90 90) u91 91),(R (R (R Z1442 u84 84) u90 90) u91 91)⟩,⟨Z2560,Z6861,Z2560,Z2560⟩,⟨Z3472,Z7604,Z3472,Z3472⟩⟩,⟨⟨Z609,(R (R (R Z4758 u20 20) u84 84) u106 106),Z609,Z609⟩,⟨(R Z1653 u80 80),(R Z5546 u106 106),(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨(R u117 Z2764 117),(R Z6995 u28 28),(R u117 Z2764 117),(R u117 Z2764 117)⟩,⟨Z3670,(R (R Z7765 u28 28) u44 44),Z3670,Z3670⟩⟩,⟨⟨(R u1 Z830 1),(R (R (R Z5100 u20 20) u84 84) u91 91),(R u1 Z830 1),(R u1 Z830 1)⟩,⟨(R u117 Z1914 117),(R Z5752 u102 102),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u62 (R u57 Z2966 57) 62),(R Z7139 u10 10),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩,Z3876⟩⟩,⟨⟨⟨(R (R Z192 u84 84) u100 100),Z4236,(R (R Z192 u84 84) u100 100),(R (R Z192 u84 84) u100 100)⟩,⟨(R u7 Z1146 7),(R Z5279 u107 107),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u126 Z2377 126),(R Z6713 u10 10),(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3321,(R Z7468 u80 80),Z3321,Z3321⟩⟩,⟨⟨Z387,(R (R Z4519 u102 102) u107 107),Z387,Z387⟩,⟨Z1487,(R (R Z5433 u91 91) u106 106),Z1487,Z1487⟩,⟨Z2612,(R (R Z6891 u10 10) u28 28),Z2612,Z2612⟩,⟨Z3530,(R Z7650 u28 28),Z3530,Z3530⟩⟩,⟨⟨Z651,(R (R (R Z4910 u20 20) u84 84) u102 102),Z651,Z651⟩,⟨(R u65 Z1703 65),(R Z5609 u106 106),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2825,(R Z7023 u44 44),Z2825,Z2825⟩,⟨Z3718,(R Z7804 u44 44),Z3718,Z3718⟩⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R (R Z5122 u20 20) u84 84),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R u7 Z1993 7),(R Z5800 u107 107),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u57 Z3034 57),(R Z7223 u44 44),(R u57 Z3034 57),(R u57 Z3034 57)⟩,(R Z4012 u106 106)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z4052 u20 20) u84 84),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z917,(R (R (R (R Z5129 u20 20) u84 84) u100 100) u107 107),Z917,Z917⟩,⟨(R u71 Z2018 71),Z5817,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z3071,(R Z7251 u28 28),Z3071,Z3071⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4259 u90 90),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u71 Z1163 71),(R (R (R Z5318 u90 90) u91 91) u107 107),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2402,(R (R Z6733 u10 10) u80 80),Z2402,Z2402⟩,⟨Z3333,(R (R Z7483 u44 44) u80 80),Z3333,Z3333⟩⟩,⟨⟨(R u65 Z421 65),(R Z4531 u102 102),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R Z1498 u125 125),(R (R (R Z5444 u91 91) u100 100) u106 106),(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨Z2629,(R (R Z6897 u10 10) u44 44),Z2629,Z2629⟩,⟨Z3546,Z7667,Z3546,Z3546⟩⟩,⟨⟨Z683,(R (R Z4920 u20 20) u84 84),Z683,Z683⟩,⟨Z1724,Z5638,Z1724,Z1724⟩,⟨(R u56 Z2834 56),Z7035,(R u56 Z2834 56),(R u56 Z2834 56)⟩,⟨Z3737,Z7831,Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R (R Z4123 u20 20) u84 84),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z1049 u53 53),(R (R (R Z5150 u20 20) u84 84) u106 106),(R Z1049 u53 53),(R Z1049 u53 53)⟩,⟨Z2083,(R Z6103 u10 10),Z2083,Z2083⟩,⟨Z3119,(R Z7301 u80 80),Z3119,Z3119⟩⟩,⟨⟨(R Z295 u102 102),(R Z4316 u91 91),(R Z295 u102 102),(R Z295 u102 102)⟩,⟨(R Z1229 u84 84),(R Z5351 u90 90),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R Z2448 u107 107),(R Z6787 u80 80),(R Z2448 u107 107),(R Z2448 u107 107)⟩,⟨Z3380,(R (R Z7527 u28 28) u44 44),Z3380,Z3380⟩⟩,⟨⟨Z503,(R Z4596 u107 107),Z503,Z503⟩,⟨Z1577,(R (R Z5467 u91 91) u106 106),Z1577,Z1577⟩,⟨Z2660,Z6926,Z2660,Z2660⟩,⟨Z3593,(R Z7714 u44 44),Z3593,Z3593⟩⟩,⟨⟨(R u7 Z714 7),(R (R Z5065 u20 20) u84 84),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1782,(R (R Z5667 u100 100) u106 106),Z1782,Z1782⟩,⟨(R u56 (R u40 Z2890 40) 56),(R Z7062 u10 10),(R u56 (R u40 Z2890 40) 56),(R u56 (R u40 Z2890 40) 56)⟩,Z3782⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R (R Z4155 u20 20) u84 84) u107 107),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z1100 u30 30),(R (R Z5176 u20 20) u84 84),(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨(R Z2210 u44 44),Z6379,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨(R u126 (R Z3210 u125 125) 126),(R Z7354 u28 28),(R u126 (R Z3210 u125 125) 126),(R u126 (R Z3210 u125 125) 126)⟩⟩,⟨⟨(R u71 Z321 71),(R Z4383 u106 106),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R (R (R Z1314 u10 10) u28 28) u30 30),(R (R Z5380 u90 90) u106 106),(R (R (R Z1314 u10 10) u28 28) u30 30),(R (R (R Z1314 u10 10) u28 28) u30 30)⟩,⟨(R u57 Z2509 57),(R Z6840 u28 28),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3447,(R Z7588 u28 28),Z3447,Z3447⟩⟩,⟨⟨Z581,(R (R Z4733 u20 20) u84 84),Z581,Z581⟩,⟨Z1606,(R Z5511 u106 106),Z1606,Z1606⟩,⟨(R (R (R Z2715 u84 84) u100 100) u120 120),(R Z6972 u28 28),(R (R (R Z2715 u84 84) u100 100) u120 120),(R (R (R Z2715 u84 84) u100 100) u120 120)⟩,⟨Z3633,(R Z7748 u28 28),Z3633,Z3633⟩⟩,⟨⟨Z774,(R (R (R Z5086 u20 20) u84 84) u90 90),Z774,Z774⟩,⟨(R u40 Z1830 40),(R (R Z5717 u102 102) u107 107),(R u40 Z1830 40),(R u40 Z1830 40)⟩,⟨(R u121 Z2949 121),(R Z7112 u10 10),(R u121 Z2949 121),(R u121 Z2949 121)⟩,Z3859⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4203,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1126,(R Z5216 u91 91),Z1126,Z1126⟩,⟨Z2325,(R Z6563 u28 28),Z2325,Z2325⟩,⟨(R Z3263 u125 125),(R Z7443 u80 80),(R Z3263 u125 125),(R Z3263 u125 125)⟩⟩,⟨⟨(R u40 (R u7 Z338 7) 40),(R (R Z4475 u100 100) u106 106),(R u40 (R u7 Z338 7) 40),(R u40 (R u7 Z338 7) 40)⟩,⟨Z1447,(R (R Z5420 u91 91) u102 102),Z1447,Z1447⟩,⟨Z2582,(R Z6870 u44 44),Z2582,Z2582⟩,⟨Z3500,Z7615,Z3500,Z3500⟩⟩,⟨⟨Z623,(R Z4798 u90 90),Z623,Z623⟩,⟨Z1659,Z5576,Z1659,Z1659⟩,⟨(R (R u117 Z2771 117) u125 125),Z7003,(R (R u117 Z2771 117) u125 125),(R (R u117 Z2771 117) u125 125)⟩,⟨Z3689,Z7776,Z3689,Z3689⟩⟩,⟨⟨(R u65 Z849 65),(R (R (R Z5105 u20 20) u84 84) u106 106),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u40 Z1936 40),(R Z5762 u106 106),(R u40 Z1936 40),(R u40 Z1936 40)⟩,⟨(R u126 (R u121 Z2996 121) 126),(R (R Z7159 u10 10) u44 44),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩,Z3881⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z4067,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z943,(R (R (R Z5133 u20 20) u84 84) u100 100),Z943,Z943⟩,⟨(R u71 Z2023 71),Z5852,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R (R (R Z3097 u28 28) u44 44) u64 64),Z7259,(R (R (R Z3097 u28 28) u44 44) u64 64),(R (R (R Z3097 u28 28) u44 44) u64 64)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z4272 u90 90) u102 102),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u71 Z1171 71),(R Z5327 u90 90),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2412,(R Z6741 u10 10),Z2412,Z2412⟩,⟨Z3341,(R Z7491 u28 28),Z3341,Z3341⟩⟩,⟨⟨(R u65 Z428 65),(R Z4551 u102 102),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u126 Z1536 126),(R (R Z5449 u91 91) u100 100),(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨Z2644,Z6905,Z2644,Z2644⟩,⟨Z3563,Z7676,Z3563,Z3563⟩⟩,⟨⟨Z695,(R (R Z4943 u90 90) u107 107),Z695,Z695⟩,⟨Z1735,(R (R (R Z5653 u100 100) u102 102) u106 106),Z1735,Z1735⟩,⟨(R u117 Z2864 117),(R Z7041 u10 10),(R u117 Z2864 117),(R u117 Z2864 117)⟩,⟨Z3753,Z7852,Z3753,Z3753⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R (R Z4132 u20 20) u84 84) u91 91),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u117 Z1062 117),(R (R (R Z5156 u20 20) u84 84) u106 106),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u57 Z2097 57),Z6209,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u62 (R u57 Z3125 57) 62),Z7320,(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩⟩,⟨⟨(R u7 Z302 7),(R (R Z4332 u91 91) u106 106),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R (R Z1233 u84 84) u120 120),(R (R Z5356 u90 90) u100 100),(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨(R Z2452 u107 107),Z6809,(R Z2452 u107 107),(R Z2452 u107 107)⟩,⟨Z3386,Z7540,Z3386,Z3386⟩⟩,⟨⟨(R Z540 u91 91),Z4623,(R Z540 u91 91),(R Z540 u91 91)⟩,⟨Z1582,(R (R Z5474 u91 91) u107 107),Z1582,Z1582⟩,⟨Z2664,(R Z6940 u80 80),Z2664,Z2664⟩,⟨Z3608,(R Z7727 u44 44),Z3608,Z3608⟩⟩,⟨⟨(R u7 Z722 7),(R (R Z5072 u20 20) u84 84),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1791,(R (R Z5679 u100 100) u107 107),Z1791,Z1791⟩,⟨(R u57 Z2936 57),(R (R Z7073 u10 10) u80 80),(R u57 Z2936 57),(R u57 Z2936 57)⟩,Z3823⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4168 u20 20) u84 84),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1105,(R (R Z5182 u20 20) u84 84),Z1105,Z1105⟩,⟨(R (R (R Z2289 u100 100) u106 106) u107 107),Z6425,(R (R (R Z2289 u100 100) u106 106) u107 107),(R (R (R Z2289 u100 100) u106 106) u107 107)⟩,⟨(R Z3233 u64 64),Z7377,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u71 Z326 71),Z4399,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1360,(R (R Z5385 u90 90) u107 107),Z1360,Z1360⟩,⟨(R u121 Z2541 121),(R Z6845 u28 28),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3454,(R (R Z7593 u28 28) u44 44),Z3454,Z3454⟩⟩,⟨⟨Z588,(R Z4742 u107 107),Z588,Z588⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z5519,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R u117 Z2746 117),Z6979,(R u117 Z2746 117),(R u117 Z2746 117)⟩,⟨Z3645,(R Z7753 u28 28),Z3645,Z3645⟩⟩,⟨⟨Z783,(R (R (R (R Z5090 u20 20) u84 84) u91 91) u100 100),Z783,Z783⟩,⟨Z1871,(R Z5726 u102 102),Z1871,Z1871⟩,⟨(R u121 Z2955 121),(R (R Z7128 u10 10) u28 28),(R u121 Z2955 121),(R u121 Z2955 121)⟩,Z3863⟩⟩,⟨⟨⟨Z163,(R Z4216 u106 106),Z163,Z163⟩,⟨(R u7 Z1132 7),(R (R Z5259 u102 102) u107 107),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2336,(R Z6587 u44 44),Z2336,Z2336⟩,⟨(R u126 Z3302 126),(R (R (R Z7449 u28 28) u44 44) u80 80),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R u7 Z342 7),(R Z4487 u100 100),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R Z1470 u30 30),(R Z5424 u91 91),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2590,(R Z6884 u10 10),Z2590,Z2590⟩,⟨Z3517,Z7622,Z3517,Z3517⟩⟩,⟨⟨Z631,(R Z4842 u100 100),Z631,Z631⟩,⟨(R u65 Z1689 65),(R Z5592 u100 100),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u62 (R u56 Z2787 56) 62),(R Z7012 u44 44),(R u62 (R u56 Z2787 56) 62),(R u62 (R u56 Z2787 56) 62)⟩,⟨Z3696,(R Z7783 u44 44),Z3696,Z3696⟩⟩,⟨⟨(R u65 Z856 65),(R (R Z5114 u20 20) u84 84),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1977,(R Z5774 u106 106),Z1977,Z1977⟩,⟨(R u57 Z3021 57),Z7182,(R u57 Z3021 57),(R u57 Z3021 57)⟩,Z3886⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4083 u106 106),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R (R Z968 u84 84) u91 91),(R (R (R (R Z5139 u20 20) u84 84) u102 102) u107 107),(R (R Z968 u84 84) u91 91),(R (R Z968 u84 84) u91 91)⟩,⟨(R u40 Z2035 40),(R Z6029 u10 10),(R u40 Z2035 40),(R u40 Z2035 40)⟩,⟨Z3105,Z7272,Z3105,Z3105⟩⟩,⟨⟨Z268,(R (R Z4280 u90 90) u107 107),Z268,Z268⟩,⟨Z1182,(R Z5335 u90 90),Z1182,Z1182⟩,⟨Z2425,Z6751,Z2425,Z2425⟩,⟨Z3355,(R Z7512 u28 28),Z3355,Z3355⟩⟩,⟨⟨Z477,(R Z4563 u106 106),Z477,Z477⟩,⟨Z1553,(R (R Z5456 u91 91) u102 102),Z1553,Z1553⟩,⟨Z2648,(R Z6913 u44 44),Z2648,Z2648⟩,⟨Z3569,(R (R Z7693 u28 28) u44 44),Z3569,Z3569⟩⟩,⟨⟨(R Z701 u80 80),(R (R Z4991 u100 100) u102 102),(R Z701 u80 80),(R Z701 u80 80)⟩,⟨(R (R Z1762 u100 100) u106 106),(R (R Z5657 u100 100) u102 102),(R (R Z1762 u100 100) u106 106),(R (R Z1762 u100 100) u106 106)⟩,⟨Z2869,(R (R Z7049 u10 10) u44 44),Z2869,Z2869⟩,Z3759⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z4140 u20 20) u84 84),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1077,(R (R (R Z5163 u20 20) u84 84) u107 107),Z1077,Z1077⟩,⟨(R (R Z2157 u44 44) u46 46),Z6245,(R (R Z2157 u44 44) u46 46),(R (R Z2157 u44 44) u46 46)⟩,⟨(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64),Z7334,(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64),(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64)⟩⟩,⟨⟨(R u7 Z309 7),(R Z4343 u91 91),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u57 Z1242 57),(R (R (R Z5363 u90 90) u102 102) u106 106),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R (R (R Z2477 u44 44) u46 46) u64 64),Z6815,(R (R (R Z2477 u44 44) u46 46) u64 64),(R (R (R Z2477 u44 44) u46 46) u64 64)⟩,⟨Z3425,(R Z7548 u44 44),Z3425,Z3425⟩⟩,⟨⟨(R (R Z545 u91 91) u107 107),Z4651,(R (R Z545 u91 91) u107 107),(R (R Z545 u91 91) u107 107)⟩,⟨Z1594,(R (R Z5480 u91 91) u107 107),Z1594,Z1594⟩,⟨(R u56 Z2671 56),(R Z6955 u44 44),(R u56 Z2671 56),(R u56 Z2671 56)⟩,⟨Z3613,(R (R Z7737 u28 28) u44 44),Z3613,Z3613⟩⟩,⟨⟨(R u71 Z745 71),(R (R (R (R Z5076 u20 20) u84 84) u90 90) u100 100),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R (R Z1816 u100 100) u107 107),(R Z5686 u100 100),(R (R Z1816 u100 100) u107 107),(R (R Z1816 u100 100) u107 107)⟩,⟨(R u57 Z2941 57),(R (R (R Z7078 u10 10) u44 44) u80 80),(R u57 Z2941 57),(R u57 Z2941 57)⟩,Z3829⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4184 u20 20) u84 84),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1114,(R (R Z5198 u90 90) u106 106),Z1114,Z1114⟩,⟨Z2308,Z6471,Z2308,Z2308⟩,⟨Z3254,Z7396,Z3254,Z3254⟩⟩,⟨⟨(R u71 Z330 71),(R Z4427 u102 102),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R Z1365 u28 28),(R Z5396 u90 90),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u121 Z2548 121),Z6856,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3469,Z7598,Z3469,Z3469⟩⟩,⟨⟨(R Z597 u80 80),(R (R Z4755 u20 20) u84 84),(R Z597 u80 80),(R Z597 u80 80)⟩,⟨Z1639,(R Z5536 u102 102),Z1639,Z1639⟩,⟨(R u117 Z2757 117),Z6986,(R u117 Z2757 117),(R u117 Z2757 117)⟩,⟨Z3661,(R Z7758 u28 28),Z3661,Z3661⟩⟩,⟨⟨(R u1 Z821 1),(R (R (R Z5095 u20 20) u84 84) u91 91),(R u1 Z821 1),(R u1 Z821 1)⟩,⟨(R Z1897 u53 53),(R Z5732 u102 102),(R Z1897 u53 53),(R Z1897 u53 53)⟩,⟨(R u121 Z2962 121),(R (R (R Z7133 u10 10) u28 28) u44 44),(R u121 Z2962 121),(R u121 Z2962 121)⟩,Z3873⟩⟩,⟨⟨⟨(R Z188 u84 84),Z4227,(R Z188 u84 84),(R Z188 u84 84)⟩,⟨(R u7 Z1141 7),(R Z5263 u102 102),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R Z2345 u125 125),Z6666,(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨Z3317,(R (R Z7457 u44 44) u80 80),Z3317,Z3317⟩⟩,⟨⟨(R u71 Z363 71),(R Z4511 u100 100),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1476,(R Z5430 u91 91),Z1476,Z1476⟩,⟨Z2608,(R Z6888 u10 10),Z2608,Z2608⟩,⟨Z3524,(R Z7633 u28 28),Z3524,Z3524⟩⟩,⟨⟨Z646,(R (R (R Z4906 u20 20) u84 84) u91 91),Z646,Z646⟩,⟨(R u65 Z1698 65),(R Z5606 u102 102),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u126 (R u117 Z2803 117) 126),Z7019,(R u126 (R u117 Z2803 117) 126),(R u126 (R u117 Z2803 117) 126)⟩,⟨Z3713,Z7796,Z3713,Z3713⟩⟩,⟨⟨(R Z887 u20 20),(R (R (R Z5118 u20 20) u84 84) u107 107),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R u40 (R u7 Z1987 7) 40),(R Z5790 u107 107),(R u40 (R u7 Z1987 7) 40),(R u40 (R u7 Z1987 7) 40)⟩,⟨(R u57 Z3031 57),(R Z7211 u44 44),(R u57 Z3031 57),(R u57 Z3031 57)⟩,Z3984⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4095,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1028,(R (R (R Z5143 u20 20) u84 84) u102 102),Z1028,Z1028⟩,⟨(R u56 (R u40 Z2042 40) 56),Z6078,(R u56 (R u40 Z2042 40) 56),(R u56 (R u40 Z2042 40) 56)⟩,⟨Z3115,Z7280,Z3115,Z3115⟩⟩,⟨⟨Z285,(R Z4291 u90 90),Z285,Z285⟩,⟨(R u56 Z1202 56),(R Z5344 u90 90),(R u56 Z1202 56),(R u56 Z1202 56)⟩,⟨Z2435,(R Z6769 u28 28),Z2435,Z2435⟩,⟨Z3373,Z7520,Z3373,Z3373⟩⟩,⟨⟨(R (R Z490 u90 90) u106 106),(R Z4587 u106 106),(R (R Z490 u90 90) u106 106),(R (R Z490 u90 90) u106 106)⟩,⟨Z1560,(R (R Z5462 u91 91) u102 102),Z1560,Z1560⟩,⟨Z2656,Z6920,Z2656,Z2656⟩,⟨Z3575,Z7705,Z3575,Z3575⟩⟩,⟨⟨Z705,(R (R Z5060 u20 20) u84 84),Z705,Z705⟩,⟨Z1766,(R (R (R Z5663 u100 100) u106 106) u107 107),Z1766,Z1766⟩,⟨(R u56 Z2882 56),(R (R Z7058 u10 10) u28 28),(R u56 Z2882 56),(R u56 Z2882 56)⟩,Z3775⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R (R Z4145 u20 20) u84 84) u102 102),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1086,(R (R Z5170 u20 20) u84 84),Z1086,Z1086⟩,⟨Z2202,(R Z6325 u80 80),Z2202,Z2202⟩,⟨(R u126 Z3204 126),Z7340,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u7 Z317 7),Z4371,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u121 Z1280 121),(R (R Z5372 u90 90) u102 102),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R (R Z2504 u80 80) u104 104),(R Z6825 u44 44),(R (R Z2504 u80 80) u104 104),(R (R Z2504 u80 80) u104 104)⟩,⟨Z3441,(R Z7568 u28 28),Z3441,Z3441⟩⟩,⟨⟨Z574,Z4688,Z574,Z574⟩,⟨(R Z1602 u91 91),(R Z5502 u91 91),(R Z1602 u91 91),(R Z1602 u91 91)⟩,⟨(R u56 Z2683 56),Z6965,(R u56 Z2683 56),(R u56 Z2683 56)⟩,⟨Z3617,(R Z7742 u28 28),Z3617,Z3617⟩⟩,⟨⟨(R u71 Z751 71),(R (R (R Z5080 u20 20) u84 84) u90 90),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1822,(R Z5692 u100 100),Z1822,Z1822⟩,⟨(R u57 Z2945 57),(R Z7089 u10 10),(R u57 Z2945 57),(R u57 Z2945 57)⟩,Z3837⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4192 u90 90),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1121,(R (R Z5211 u91 91) u102 102),Z1121,Z1121⟩,⟨(R Z2319 u46 46),(R Z6547 u28 28),(R Z2319 u46 46),(R Z2319 u46 46)⟩,⟨(R Z3258 u125 125),(R Z7428 u80 80),(R Z3258 u125 125),(R Z3258 u125 125)⟩⟩,⟨⟨Z334,Z4447,Z334,Z334⟩,⟨(R (R Z1443 u90 90) u91 91),(R Z5411 u90 90),(R (R Z1443 u90 90) u91 91),(R (R Z1443 u90 90) u91 91)⟩,⟨Z2570,Z6863,Z2570,Z2570⟩,⟨Z3475,Z7606,Z3475,Z3475⟩⟩,⟨⟨Z611,(R (R (R Z4759 u20 20) u84 84) u107 107),Z611,Z611⟩,⟨(R Z1655 u80 80),(R Z5558 u107 107),(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R (R u117 Z2766 117) u125 125),(R (R Z6997 u28 28) u44 44),(R (R u117 Z2766 117) u125 125),(R (R u117 Z2766 117) u125 125)⟩,⟨Z3672,(R Z7766 u28 28),Z3672,Z3672⟩⟩,⟨⟨(R u65 Z840 65),(R (R (R Z5101 u20 20) u84 84) u91 91),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R Z1919 u102 102),(R (R Z5754 u106 106) u107 107),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u62 (R u57 Z2970 57) 62),(R Z7145 u10 10),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩,Z3877⟩⟩,⟨⟨⟨Z194,Z4248,Z194,Z194⟩,⟨(R u7 Z1148 7),Z5285,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u126 Z2384 126),Z6718,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3322,(R (R Z7475 u44 44) u80 80),Z3322,Z3322⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4520 u102 102) u107 107),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1490,(R (R Z5434 u91 91) u107 107),Z1490,Z1490⟩,⟨Z2613,(R Z6892 u10 10),Z2613,Z2613⟩,⟨Z3531,Z7654,Z3531,Z3531⟩⟩,⟨⟨Z652,(R (R (R Z4911 u20 20) u84 84) u106 106),Z652,Z652⟩,⟨(R u65 Z1704 65),(R Z5611 u106 106),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u56 Z2830 56),Z7024,(R u56 Z2830 56),(R u56 Z2830 56)⟩,⟨Z3719,(R Z7813 u44 44),Z3719,Z3719⟩⟩,⟨⟨(R (R Z912 u84 84) u90 90),(R (R Z5125 u20 20) u84 84),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R u7 Z1995 7),(R Z5801 u107 107),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u121 Z3045 121),Z7232,(R u121 Z3045 121),(R u121 Z3045 121)⟩,(R Z4016 u107 107)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30128 ok30128)
