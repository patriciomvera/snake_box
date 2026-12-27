import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H4_R1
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
private def s19198 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 8412553061706957799468) (lf 57349) (lf 57349)) (node (lf 1351106279510458404) (lf 8560262109091584475156) (lf 1351106279510458404) (lf 1351106279510458404)) (lf 48934106505241) (lf 3260741)) (node (node (lf 7527046280383705464964) (lf 1026943867054456884) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 1414162721943142426) (lf 7969903254934091546656) (lf 1414162721943142426) (lf 1414162721943142426)) (lf 13134604255219359170628) (lf 3539313)) (node (node (lf 5838675991) (lf 123151745466452) (lf 5838675991) (lf 5838675991)) (node (lf 98531217785703672605851654) (lf 1071957878195994672) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 131407076245678) (lf 900805692213133336)) (node (node (lf 87046200935750735069642768) (lf 8560054939110678544396) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 5436465223) (lf 3326223) (lf 136347495776280))) (node (node (node (lf 1335443) (lf 1026915279752052780) (lf 1335443) (lf 1335443)) (node (lf 7449468967) (lf 7969741119849947774998) (lf 7449468967) (lf 7449468967)) (lf 16644776136) (lf 3260753)) (node (node (lf 1433759) (lf 9150449853951027707962) (lf 1433759) (lf 1433759)) (node (lf 864796144299262110) (lf 882806693040783396) (lf 864796144299262110) (lf 864796144299262110)) (lf 135805726957799) (lf 3473789)) (node (node (lf 85232590831888008332066826) (lf 1117018059967332438) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 48933703852101) (lf 936856486981271620) (lf 48933703852101) (lf 48933703852101)) (lf 2023635) (lf 105557411659800)) (node (node (lf 15235063971) (lf 828744804740546580) (lf 15235063971) (lf 15235063971)) (lf 16040714439) (lf 3244315) (lf 1026906483658752028))) (node (node (node (lf 11074117765) (lf 981890277923356724) (lf 11074117765) (lf 11074117765)) (node (lf 4362477613) (lf 7969849206241004863510) (lf 4362477613) (lf 4362477613)) (lf 105784551419033653416149022) (lf 3440987)) (node (node (lf 1450129) (lf 1035933474257272896) (lf 1450129) (lf 1450129)) (node (lf 1597507) (lf 828755801064947750) (lf 1597507) (lf 1597507)) (lf 8121032807) (lf 774704900767711243)) (node (node (lf 88521223397517) (lf 6051198665889813790732) (lf 88521223397517) (lf 88521223397517)) (node (lf 14027399365) (lf 1071975470918910040) (lf 14027399365) (lf 14027399365)) (lf 136905708339416) (lf 981890277923356696)) (node (node (lf 125355399856260) (lf 6493992585651732906004) (lf 125355399856260) (lf 125355399856260)) (lf 1008921229322190992) (lf 3326251) (lf 9150503880653881835548))) (node (node (node (lf 614411) (lf 119852807913524) (lf 614411) (lf 614411)) (node (lf 1387172460461703204) (lf 7969741125347505913888) (lf 1387172460461703204) (lf 1387172460461703204)) (lf 123710025113761) (lf 3359079)) (node (node (lf 12013756563) (lf 1035937872303784008) (lf 12013756563) (lf 12013756563)) (node (lf 97926681079912863791333380) (lf 8781695105466144456742) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 136355080077512) (lf 136347495333899)) (node (node (lf 12819112095) (lf 828744804203675660) (lf 12819112095) (lf 12819112095)) (node (lf 981897982089117834) (lf 8781695123058330501190) (lf 981897982089117834) (lf 981897982089117834)) (lf 3449251) (lf 5772050456)) (node (node (lf 162734700625956) (lf 1044936278552674324) (lf 162734700625956) (lf 162734700625956)) (lf 52232775721031) (lf 3391803) (lf 9150566931048665137180)))) (node (node (node (node (lf 155655) (lf 8043645201829859950636) (lf 155655) (lf 155655)) (node (lf 97318390292621) (lf 828747003898052630) (lf 97318390292621) (lf 97318390292621)) (lf 53332287332377) (lf 3227975)) (node (node (lf 385041) (lf 125351439925300) (lf 385041) (lf 385041)) (node (lf 1581243) (lf 8560289137286418513952) (lf 1581243) (lf 1581243)) (lf 127558718603460) (lf 3375481)) (node (node (lf 10604437650) (lf 1026943867054456916) (lf 10604437650) (lf 10604437650)) (node (lf 113263121064130) (lf 8191327243009885143088) (lf 113263121064130) (lf 113263121064130)) (lf 7449747505) (lf 1026906483658555416)) (node (node (lf 123708011454609) (lf 855785093665898508) (lf 123708011454609) (lf 123708011454609)) (lf 6375989323) (lf 3277077) (lf 774704903586414620))) (node (node (node (lf 1089541) (lf 8412724198492798189612) (lf 1089541) (lf 1089541)) (node (lf 12819243183) (lf 7231916392896497319958) (lf 12819243183) (lf 12819243183)) (lf 1558295504352788506) (lf 3424597)) (node (node (lf 1187857) (lf 1116994970223034426) (lf 1187857) (lf 1187857)) (node (lf 105565935485086) (lf 999900283352629284) (lf 105565935485086) (lf 105565935485086)) (lf 128108608413863) (lf 3383707)) (node (node (lf 6862900449933387776138) (lf 1008926170412744794) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 12101532535098593321030) (lf 999907981276201030) (lf 12101532535098593321030) (lf 12101532535098593321030)) (lf 1728691) (lf 5771788312)) (node (node (lf 12013887651) (lf 8559964871516177481748) (lf 12013887651) (lf 12013887651)) (lf 5436448841) (lf 3440925) (lf 7084387479601361141788))) (node (node (node (lf 319495) (lf 1116998268757737524) (lf 319495) (lf 319495)) (node (lf 532529) (lf 7969930271034297679894) (lf 532529) (lf 532529)) (lf 1008928926708908190) (lf 3342687)) (node (node (lf 14027202705) (lf 8265123235300205346880) (lf 14027202705) (lf 14027202705)) (node (lf 13356277955) (lf 891813892429758502) (lf 13356277955) (lf 13356277955)) (lf 860261) (lf 85767678558219)) (node (node (lf 2214846491) (lf 828743704692031500) (lf 2214846491) (lf 2214846491)) (node (lf 128107668971721) (lf 8560181067388035842110) (lf 128107668971721) (lf 128107668971721)) (lf 136904768684216) (lf 918844280247222296)) (node (node (lf 843815) (lf 7969732111551181389844) (lf 843815) (lf 843815)) (lf 6107603027) (lf 3522861) (lf 1026906483659014172))) (node (node (node (lf 1663115) (lf 7114227764) (lf 1663115) (lf 1663115)) (node (lf 4228177943) (lf 7305703374689027883040) (lf 4228177943) (lf 4228177943)) (lf 123709957996704) (lf 3359083)) (node (node (lf 46731190542357) (lf 1035937872303800392) (lf 46731190542357) (lf 46731190542357)) (node (lf 112713432342723) (lf 1071957877793341482) (lf 112713432342723) (lf 112713432342723)) (lf 1630363545429098538) (lf 918839882200645639)) (node (node (lf 14966579355) (lf 7010456379322219577356) (lf 14966579355) (lf 14966579355)) (node (lf 42336231399437) (lf 8560289168072744091736) (lf 42336231399437) (lf 42336231399437)) (lf 3383707) (lf 126450682986520)) (node (node (lf 90068884478223274941366282) (lf 7453367392674450538516) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (lf 52232641372183) (lf 3522875) (lf 9150620974244193681436)))) (node (node (node (node (lf 548883) (lf 900814489111822380) (lf 548883) (lf 548883)) (node (lf 3288719403) (lf 7010501420816051503126) (lf 3288719403) (lf 3288719403)) (lf 53332287234073) (lf 3424585)) (node (node (lf 647215) (lf 136347495776308) (lf 647215) (lf 647215)) (node (lf 1581213) (lf 828755800930730020) (lf 1581213) (lf 1581213)) (lf 127558718357668) (lf 3473785)) (node (node (lf 18143619768341) (lf 1117018059967332436) (lf 18143619768341) (lf 18143619768341)) (node (lf 126457663250626) (lf 891817192172601406) (lf 126457663250626) (lf 126457663250626)) (lf 202317522141232) (lf 94561490010136)) (node (node (lf 1008911880453079184) (lf 1044936278015803404) (lf 1008911880453079184) (lf 1008911880453079184)) (lf 14027448523) (lf 3227927) (lf 9150359765465805717532))) (node (node (node (lf 2483200005) (lf 900822184887795764) (lf 2483200005) (lf 2483200005)) (node (lf 16040452267) (lf 855785094336987158) (lf 16040452267) (lf 16040452267)) (lf 122060489179290) (lf 3408215)) (node (node (lf 3288604689) (lf 7527172407557188288576) (lf 3288604689) (lf 3288604689)) (node (lf 175926223028272) (lf 7305766427282834440228) (lf 175926223028272) (lf 175926223028272)) (lf 9076843046387410583718) (lf 3506559)) (node (node (lf 1286173) (lf 9150621011627589025888) (lf 1286173) (lf 1286173)) (node (lf 128106595147973) (lf 999910180299456586) (lf 128106595147973) (lf 128106595147973)) (lf 958549) (lf 126450682724376)) (node (node (lf 55528894275619) (lf 6051252713483388846100) (lf 55528894275619) (lf 55528894275619)) (lf 123709085573321) (lf 3211553) (lf 864776896133988380))) (node (node (node (lf 13422952580) (lf 1026930672914726964) (lf 13422952580) (lf 13422952580)) (node (lf 105564995960976) (lf 8560289131788860375062) (lf 105564995960976) (lf 105564995960976)) (lf 53332690018385) (lf 3490145)) (node (node (lf 1812127763) (lf 9150566950839874437184) (lf 1812127763) (lf 1812127763)) (node (lf 15235342531) (lf 999900283486847014) (lf 15235342531) (lf 15235342531)) (lf 860233) (lf 837764092583575563)) (node (node (lf 2080595991) (lf 7453151215494289850380) (lf 2080595991) (lf 2080595991)) (node (lf 8560262142083443769540) (lf 7969930296323065118788) (lf 8560262142083443769540) (lf 8560262142083443769540)) (lf 25636487230) (lf 1026930672914726936)) (node (node (lf 15436464295) (lf 7674593213570546450452) (lf 15436464295) (lf 15436464295)) (lf 14698569923) (lf 3473717) (lf 981870486714236956))) (node (node (node (lf 81000833945388945089052676) (lf 125351037157428) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 1573049) (lf 882806692772347936) (lf 1573049) (lf 1573049)) (lf 7181475939) (lf 3539307)) (node (node (lf 83418980732527781374738436) (lf 1035937872572366920) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 1026932878649893058) (lf 855785096081817648) (lf 1026932878649893058) (lf 1026932878649893058)) (lf 909419) (lf 126450682986507)) (node (node (lf 1318945) (lf 7010483400919983849484) (lf 1318945) (lf 1318945)) (lf 112713566560397) (lf 3260685) (lf 123151745466392)) (node (node (lf 837765199746654346) (lf 7674737328758622568468) (lf 837765199746654346) (lf 837765199746654346)) (lf 1777753) (lf 3440961) (lf 900814488306352172)))) (node (node (node (node (lf 1335429) (lf 1026915279752036396) (lf 1335429) (lf 1335429)) (node (lf 3154468903) (lf 7010510428015306260502) (lf 3154468903) (lf 3154468903)) (lf 103972048137830297584074776) (lf 3342667)) (node (node (lf 1433745) (lf 8043645209526441345082) (lf 1433745) (lf 1433745)) (node (lf 532543) (lf 7010555471708161441828) (lf 532543) (lf 532543)) (lf 57731273252903) (lf 3375485)) (node (node (lf 10330573015638421454868) (lf 1035947767908483158) (lf 10330573015638421454868) (lf 10330573015638421454868)) (node (lf 57729259987013) (lf 1044939579503476798) (lf 57729259987013) (lf 57729259987013)) (lf 811059) (lf 94563771711512)) (node (node (lf 2886000675) (lf 7969930265536739541004) (lf 2886000675) (lf 2886000675)) (lf 13893198023) (lf 3490073) (lf 85767544537116))) (node (node (node (lf 1220741) (lf 1116994970222805044) (lf 1220741) (lf 1220741)) (node (lf 1450033) (lf 936849887629803542) (lf 1450033) (lf 1450033)) (lf 6510338139) (lf 3227993)) (node (node (lf 10805715085) (lf 105558888316992) (lf 10805715085) (lf 10805715085)) (node (lf 106115691389105) (lf 7969885242734605287460) (lf 106115691389105) (lf 106115691389105)) (lf 7047274597) (lf 94560952975371)) (node (node (lf 18143888187405) (lf 101166210785318) (lf 18143888187405) (lf 18143888187405)) (node (lf 128107668906183) (lf 1044949475108126800) (lf 128107668906183) (lf 128107668906183)) (lf 1693419988130267224) (lf 1008908577555300376)) (node (node (lf 55528894341157) (lf 7305631310497920057364) (lf 55528894341157) (lf 55528894341157)) (lf 123709085524113) (lf 3457321) (lf 9150449837458353291292))) (node (node (node (lf 13422952580) (lf 112155823800372) (lf 13422952580) (lf 13422952580)) (node (lf 3557187619) (lf 7969714100451206758426) (lf 3557187619) (lf 3557187619)) (lf 1585320401457315920) (lf 3424613)) (node (node (lf 14161191059) (lf 918844280784126024) (lf 14161191059) (lf 14161191059)) (node (lf 55530505183301) (lf 7969885243834116915238) (lf 55530505183301) (lf 55530505183301)) (lf 136904835899593) (lf 5637570571)) (node (node (lf 6375596055) (lf 8559955859918876213260) (lf 6375596055) (lf 6375596055)) (node (lf 120410416455883) (lf 7969930297422576746566) (lf 120410416455883) (lf 120410416455883)) (lf 3195139) (lf 112155823800344)) (node (node (lf 7046832167) (lf 855785094202769428) (lf 7046832167) (lf 7046832167)) (lf 12544308436063486623812) (lf 3408183) (lf 1116978477548617756))) (node (node (node (lf 112711552835717) (lf 1008926169741606964) (lf 112711552835717) (lf 112711552835717)) (node (lf 34638576050203) (lf 972878685319921696) (lf 34638576050203) (lf 34638576050203)) (lf 15369789603) (lf 3441009)) (node (node (lf 10470203538) (lf 112157300277324) (lf 10470203538) (lf 10470203538)) (node (lf 1026932878649892996) (lf 936849889374634032) (lf 1026932878649892996) (lf 1026932878649892996)) (lf 16040902862) (lf 126450951569419)) (node (node (lf 35736342732817) (lf 8560027917512914272268) (lf 35736342732817) (lf 35736342732817)) (lf 112713499443340) (lf 3211535) (lf 1117012562409111576)) (node (node (lf 26941055131661) (lf 7969903248337021779988) (lf 26941055131661) (lf 26941055131661)) (lf 48934106603545) (lf 3547567) (lf 1035922479140732972))))) (node (node (node (node (node (lf 155653) (lf 7379562415175108132908) (lf 155653) (lf 155653)) (node (lf 1351106279510458380) (lf 8781623037976501747732) (lf 1351106279510458380) (lf 1351106279510458380)) (lf 66526426882073) (lf 3342661)) (node (node (lf 7527046286980976582794) (lf 1035951066443415604) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 105015911276699) (lf 8560226086891635212320) (lf 105015911276699) (lf 105015911276699)) (lf 13134604255219359170596) (lf 3359091)) (node (node (lf 5838725143) (lf 126450683002964) (lf 5838725143) (lf 5838725143)) (node (lf 98531217821735768226848774) (lf 7231979457584931782704) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (lf 131407076245678) (lf 85767678558232)) (node (node (lf 87046201075363972919820304) (lf 828759097855049740) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (lf 6376005711) (lf 3178773) (lf 774704901304713244))) (node (node (node (lf 1597587) (lf 1035922479141011500) (lf 1597587) (lf 1597587)) (node (lf 7449600047) (lf 8560036930209727168534) (lf 7449600047) (lf 7449600047)) (lf 1794139) (lf 3342673)) (node (node (lf 1695903) (lf 900822185827434554) (lf 1695903) (lf 1695903)) (node (lf 105565935583406) (lf 891813892295540772) (lf 105565935583406) (lf 105565935583406)) (lf 131407277777095) (lf 3506557)) (node (node (lf 85232590957989897410068490) (lf 136347495776342) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 57729796874309) (lf 1044942878038360132) (lf 57729796874309) (lf 57729796874309)) (lf 2023603) (lf 109955995041816)) (node (node (lf 11476983971) (lf 7010438369321756573716) (lf 11476983971) (lf 11476983971)) (lf 16040845519) (lf 3277083) (lf 1035913683047710748))) (node (node (node (lf 13221601413) (lf 1008911876090232884) (lf 13221601413) (lf 13221601413)) (node (lf 401453) (lf 8560145016600784257046) (lf 401453) (lf 401453)) (lf 123160269373646) (lf 3211615)) (node (node (lf 1712273) (lf 1116998268757901376) (lf 1712273) (lf 1712273)) (node (lf 4765294659) (lf 828759099599880230) (lf 4765294659) (lf 4765294659)) (lf 7047274569) (lf 85765396856843)) (node (node (lf 10805813389) (lf 6124985642184786214924) (lf 10805813389) (lf 10805813389)) (node (lf 128107668906181) (lf 1071978769453793374) (lf 128107668906181) (lf 128107668906181)) (lf 136905708339384) (lf 1026926274868150296)) (node (node (lf 125355869642884) (lf 828752501322055700) (lf 125355869642884) (lf 125355869642884)) (lf 1008921229322158224) (lf 3375405) (lf 85767679016988))) (node (node (node (lf 1155211) (lf 123151745450036) (lf 1155211) (lf 1155211)) (node (lf 1387172460461703188) (lf 8560036935707285307424) (lf 1387172460461703188) (lf 1387172460461703188)) (lf 123709622460577) (lf 3408231)) (node (node (lf 7748434236364146507923) (lf 1117002666804412488) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 97926681115941660810297348) (lf 828759099868315690) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 61030076801067) (lf 864793387331960843)) (node (node (lf 14966595743) (lf 8559964867118130970636) (lf 14966595743) (lf 14966595743)) (node (lf 1679437) (lf 8560262142076933308496) (lf 1679437) (lf 1679437)) (lf 3482023) (lf 119852807913496)) (node (node (lf 25841543503907) (lf 7969849205141493235732) (lf 25841543503907) (lf 25841543503907)) (lf 52232775720983) (lf 3440955) (lf 8412724189696705167388)))) (node (node (node (node (lf 155659) (lf 8412580083304722071596) (lf 155659) (lf 155659)) (node (lf 97318390243469) (lf 8559982887014198624278) (lf 97318390243469) (lf 97318390243469)) (lf 66526426865737) (lf 3260743)) (node (node (lf 647185) (lf 1117018059967332404) (lf 647185) (lf 647185)) (node (lf 1532077) (lf 828753601907441700) (lf 1532077) (lf 1532077)) (lf 127558718603428) (lf 3408249)) (node (node (lf 1237138) (lf 1035951066443415636) (lf 1237138) (lf 1237138)) (node (lf 1035941177416278210) (lf 8560262124484747264048) (lf 1035941177416278210) (lf 1035941177416278210)) (lf 7047094321) (lf 1035913683047514136)) (node (node (lf 864779649745649808) (lf 882806691430170636) (lf 864779649745649808) (lf 864779649745649808)) (lf 7449731147) (lf 3326229) (lf 8043555121041219354652))) (node (node (node (lf 1409392645) (lf 9150593961442522431532) (lf 1409392645) (lf 1409392645)) (node (lf 16040468655) (lf 7305703369191469744150) (lf 16040468655) (lf 16040468655)) (lf 122610245001371) (lf 3490133)) (node (node (lf 2214731789) (lf 9150566947541339553850) (lf 2214731789) (lf 2214731789)) (node (lf 105015844126878) (lf 1044936279626416164) (lf 105015844126878) (lf 105015844126878)) (lf 9076870068535266394310) (lf 3408255)) (node (node (lf 8043492070650799079562) (lf 9150593986731289870426) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 12101532535098593321028) (lf 1044943977549987910) (lf 12101532535098593321028) (lf 12101532535098593321028)) (lf 135255098540210) (lf 119852807651352)) (node (node (lf 15235113123) (lf 828747003763834900) (lf 15235113123) (lf 15235113123)) (lf 6510223437) (lf 3490077) (lf 8043618171436002656284))) (node (node (node (lf 581639) (lf 918844280247222324) (lf 581639) (lf 581639)) (node (lf 864788446912544912) (lf 8560226081394077073430) (lf 864788446912544912) (lf 864788446912544912)) (lf 123160269275294) (lf 3408225)) (node (node (lf 1204243) (lf 8412697187890150195264) (lf 1204243) (lf 1204243)) (node (lf 13624713411) (lf 909828290939273254) (lf 13624713411) (lf 13624713411)) (lf 7047258185) (lf 85769020735499)) (node (node (lf 2214846487) (lf 7010429357724455305228) (lf 2214846487) (lf 2214846487)) (node (lf 14564335817) (lf 8560226103384309628990) (lf 14564335817) (lf 14564335817)) (lf 3113076) (lf 109956800512024)) (node (node (lf 11678310562) (lf 828753600833699860) (lf 11678310562) (lf 11678310562)) (lf 6107619411) (lf 3375413) (lf 1035913683047972892))) (node (node (node (lf 1155085) (lf 136347495596084) (lf 1155085) (lf 1155085)) (node (lf 170428463464486) (lf 7674638256163890004000) (lf 170428463464486) (lf 170428463464486)) (lf 1013431976446263456) (lf 3391851)) (node (node (lf 46732801155093) (lf 109958277021768) (lf 46732801155093) (lf 46732801155093)) (node (lf 125907840311491) (lf 7231979454286396899370) (lf 125907840311491) (lf 125907840311491)) (lf 1630363545428901930) (lf 105560230330379)) (node (node (lf 12819095703) (lf 7969687071156861091852) (lf 12819095703) (lf 12819095703)) (node (lf 44535388872717) (lf 8781695132953935151192) (lf 44535388872717) (lf 44535388872717)) (lf 3178765) (lf 7114227736)) (node (node (lf 102816082665643) (lf 7674728321559367811092) (lf 102816082665643) (lf 102816082665643)) (lf 12617996333166656897094) (lf 3350935) (lf 1116978477548781596)))) (node (node (node (node (lf 77978150488493595035746308) (lf 900814489246040108) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 3288719399) (lf 7969732112650693017622) (lf 3288719399) (lf 3288719399)) (lf 66526963769369) (lf 3162443)) (node (node (lf 81605370723245044590002182) (lf 7527136375461634375738) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 1417373) (lf 7010528450110397169700) (lf 1417373) (lf 1417373)) (lf 1892455) (lf 3539321)) (node (node (lf 48929945346069) (lf 126450951569492) (lf 48929945346069) (lf 48929945346069)) (node (lf 1646665) (lf 936853188446388286) (lf 1646665) (lf 1646665)) (lf 202317119488048) (lf 864785690750451736)) (node (node (lf 1008911880453062800) (lf 1071957875780075532) (lf 1008911880453062800) (lf 1008911880453062800)) (lf 14027448519) (lf 3277079) (lf 864776894657495068))) (node (node (node (lf 4630683653) (lf 102260353220660) (lf 4630683653) (lf 4630683653)) (node (lf 12819226791) (lf 882806692101259286) (lf 12819226791) (lf 12819226791)) (lf 120410617757850) (lf 3424599)) (node (node (lf 5436088337) (lf 900825484362317888) (lf 5436088337) (lf 5436088337)) (node (lf 175926223028256) (lf 7674701308757696561188) (lf 175926223028256) (lf 175926223028256)) (lf 9076870068535266164902) (lf 3539327)) (node (node (lf 18143888236565) (lf 1035953265735155812) (lf 18143888236565) (lf 18143888236565)) (node (lf 13490512069) (lf 1071967774337515594) (lf 13490512069) (lf 13490512069)) (lf 958517) (lf 7113965592)) (node (node (lf 3557138469) (lf 6125039689778361270292) (lf 3557138469) (lf 3557138469)) (lf 123709085556937) (lf 3244321) (lf 8043645193033766928412))) (node (node (node (lf 13422952580) (lf 1035937872303685684) (lf 13422952580) (lf 13422952580)) (node (lf 105564995944592) (lf 6125039693076896153626) (lf 105564995944592) (lf 105564995944592)) (lf 53332690018337) (lf 3514795)) (node (node (lf 10134659219) (lf 8412724209487914467392) (lf 10134659219) (lf 10134659219)) (node (lf 15235375299) (lf 1044936279760633894) (lf 15235375299) (lf 15235375299)) (lf 136904835916005) (lf 864785690750451723)) (node (node (lf 4228112411) (lf 7674512144379207122956) (lf 4228112411) (lf 4228112411)) (node (lf 1663051) (lf 8560226106682844512324) (lf 1663051) (lf 1663051)) (lf 25636356158) (lf 1035937872303685656)) (node (node (lf 126455515504802) (lf 7969741118750436147220) (lf 126455515504802) (lf 126455515504802)) (lf 14698569875) (lf 3506485) (lf 1008892084881113116))) (node (node (node (lf 81000834017446539126980612) (lf 126450683002932) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 16644571321) (lf 891813892027105312) (lf 16644571321) (lf 16644571321)) (lf 7181492323) (lf 3285391)) (node (node (lf 83418980840614172431630340) (lf 1117004865827668044) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 918844288368394372) (lf 882806693846089776) (lf 918844288368394372) (lf 918844288368394372)) (lf 909415) (lf 7114227723)) (node (node (lf 53328528793625) (lf 7969714092754625363980) (lf 53328528793625) (lf 53328528793625)) (lf 114912724033677) (lf 3293453) (lf 125351037157400)) (node (node (lf 837765199679471754) (lf 7969885233938512265236) (lf 837765199679471754) (lf 837765199679471754)) (lf 53332287348821) (lf 3473729) (lf 94563637559340)))) (node (node (node (node (lf 1597573) (lf 94565114216492) (lf 1597573) (lf 1597573)) (node (lf 4228243499) (lf 7231871356900223533078) (lf 4228243499) (lf 4228243499)) (lf 103972048137830297449857048) (lf 3178833)) (node (node (lf 1695889) (lf 8265006138411358617658) (lf 1695889) (lf 1695889)) (node (lf 4362592303) (lf 7969786163542802956324) (lf 4362592303) (lf 4362592303)) (lf 61029808365639) (lf 3391869)) (node (node (lf 1261056276323049492) (lf 1035951066443415638) (lf 1261056276323049492) (lf 1261056276323049492)) (node (lf 48933703852103) (lf 1071961177267748926) (lf 48933703852103) (lf 48933703852103)) (lf 679987) (lf 981879282806915096)) (node (node (lf 11208532131) (lf 6051207677487115059220) (lf 11208532131) (lf 11208532131)) (lf 14966972619) (lf 3522841) (lf 85767678754844))) (node (node (node (lf 1351813) (lf 900825483422728244) (lf 1351813) (lf 1351813)) (node (lf 35737416622125) (lf 972878684648833046) (lf 35737416622125) (lf 35737416622125)) (lf 6510338135) (lf 3277145)) (node (node (lf 11879456909) (lf 981890277923520576) (lf 11879456909) (lf 11879456909)) (node (lf 12953526433) (lf 7969930278730879074340) (lf 12953526433) (lf 12953526433)) (lf 8121032807) (lf 102258473893899)) (node (node (lf 10477894764999764770828) (lf 5534689831825006821388) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 14564270279) (lf 1071971072872398928) (lf 14564270279) (lf 14564270279)) (lf 206716307144808) (lf 1116994970222805016)) (node (node (lf 125905692565667) (lf 7674566191972782178324) (lf 125905692565667) (lf 125905692565667)) (lf 1008921229322191048) (lf 3522857) (lf 900805693018800156))) (node (node (node (lf 106507) (lf 112155958018100) (lf 106507) (lf 106507)) (node (lf 483379) (lf 828753601236353050) (lf 483379) (lf 483379)) (lf 1585320401457315872) (lf 3457381)) (node (node (lf 10403111059) (lf 109956934828104) (lf 10403111059) (lf 10403111059)) (node (lf 55531042054213) (lf 7969930279830390702118) (lf 55531042054213) (lf 55531042054213)) (lf 136355080093924) (lf 5771788299)) (node (node (lf 6375858207) (lf 8781316788803793485836) (lf 6375858207) (lf 6375858207)) (node (lf 8043708269824413548682) (lf 8560226107782356140102) (lf 8043708269824413548682) (lf 8043708269824413548682)) (lf 3227907) (lf 1008918473160097816)) (node (node (lf 7046832165) (lf 882806691967041556) (lf 7046832165) (lf 7046832165)) (lf 12544308436063486623764) (lf 3424567) (lf 8412697168098940895260))) (node (node (node (lf 112711552966797) (lf 1026940568519524404) (lf 112711552966797) (lf 112711552966797)) (node (lf 1414164371814629418) (lf 999900283084193824) (lf 1414164371814629418) (lf 1414164371814629418)) (lf 15504007331) (lf 3457393)) (node (node (lf 10000416900) (lf 1117004865827684428) (lf 10000416900) (lf 10000416900)) (node (lf 1630279) (lf 972878686393663536) (lf 1630279) (lf 1630279)) (lf 16040902830) (lf 136347495776267)) (node (node (lf 53330676293661) (lf 828753600296828940) (lf 53330676293661) (lf 53330676293661)) (lf 114362968211596) (lf 3244303) (lf 1026943867054456856)) (node (node (lf 24741897609229) (lf 7969930269934786052116) (lf 24741897609229) (lf 24741897609229)) (lf 53332287348809) (lf 3178821) (lf 94565113954348))))) (node (node (node (node (node (lf 286725) (lf 864785692092792876) (lf 286725) (lf 286725)) (node (lf 1351106279510409228) (lf 8560289130689348747284) (lf 1351106279510409228) (lf 1351106279510409228)) (lf 53332287332425) (lf 3162439)) (node (node (lf 139275) (lf 123152416636980) (lf 139275) (lf 139275)) (node (lf 105015911211163) (lf 8191327234213792120864) (lf 105015911211163) (lf 105015911211163)) (lf 13134604253569890156580) (lf 3391859)) (node (node (lf 84023517438318590189256710) (lf 7114244180) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 98531217821735768159698950) (lf 8560145030894435418160) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 7449944145) (lf 981870486713761816)) (node (node (lf 87046201075363972919787536) (lf 7010555458514021908492) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (lf 7449747535) (lf 3195157) (lf 7379472334386467536924))) (node (node (node (lf 1597603) (lf 1116987273641639980) (lf 1597603) (lf 1597603)) (node (lf 11879702699) (lf 8781397859094644441110) (lf 11879702699) (lf 11879702699)) (lf 52232909840411) (lf 3375445)) (node (node (lf 1695919) (lf 1116994970223018042) (lf 1695919) (lf 1695919)) (node (lf 105565935583390) (lf 936849888569327652) (lf 105565935583390) (lf 105565935583390)) (lf 131407277777063) (lf 3539325)) (node (node (lf 120407060603027) (lf 8412724223781565628506) (lf 120407060603027) (lf 120407060603027)) (node (lf 57730333745221) (lf 1071964475802632260) (lf 57730333745221) (lf 57730333745221)) (lf 1859795) (lf 112155286732824)) (node (node (lf 12013854883) (lf 7305586274501646270484) (lf 12013854883) (lf 12013854883)) (lf 1712209) (lf 3326235) (lf 85769020932124))) (node (node (node (lf 13221798021) (lf 1026926274868150324) (lf 13221798021) (lf 13221798021)) (node (lf 35737416605713) (lf 8560172038198548529174) (lf 35737416605713) (lf 35737416605713)) (lf 1008928926708908190) (lf 3244383)) (node (node (lf 11879587985) (lf 981890277923536960) (lf 11879587985) (lf 11879587985)) (node (lf 5033730115) (lf 855785095410728998) (lf 5033730115) (lf 5033730115)) (lf 8121032805) (lf 864776894657298443)) (node (node (lf 720662262378037388) (lf 6272559594774731063308) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 14564270277) (lf 1071984267011932264) (lf 14564270277) (lf 14564270277)) (lf 136905708208312) (lf 1035933474257109016)) (node (node (lf 1368103) (lf 7010501419716539875348) (lf 1368103) (lf 1368103)) (lf 1008921229187940496) (lf 3440941) (lf 981870486714220572))) (node (node (node (lf 1269899) (lf 125351037141044) (lf 1269899) (lf 1269899)) (node (lf 11363716796102272647188) (lf 828759099197227040) (lf 11363716796102272647188) (lf 11363716796102272647188)) (lf 123709958062288) (lf 3424615)) (node (node (lf 46730922074131) (lf 1008916274136924232) (lf 46730922074131) (lf 46730922074131)) (node (lf 97926681115943859833552900) (lf 8560081977201117233194) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (lf 61030076604459) (lf 102260219002891)) (node (node (lf 10671579287) (lf 6125012663782550487052) (lf 10671579287) (lf 10671579287)) (node (lf 44535388921925) (lf 8781623070961850581072) (lf 44535388921925) (lf 44535388921925)) (lf 3514795) (lf 123151745450008)) (node (node (lf 58827831877675) (lf 8560145015501272629268) (lf 58827831877675) (lf 58827831877675)) (lf 48934106488855) (lf 3473723) (lf 8486511165991677591580)))) (node (node (node (node (lf 548875) (lf 8486367059599694495788) (lf 548875) (lf 548875)) (node (lf 792728653582860428) (lf 6125039690877872898070) (lf 792728653582860428) (lf 792728653582860428)) (lf 48933972287513) (lf 3342663)) (node (node (lf 385031) (lf 126450951569460) (lf 385031) (lf 385031)) (node (lf 1532061) (lf 7969741127546529169444) (lf 1532061) (lf 1532061)) (lf 1044961022799544484) (lf 3424633)) (node (node (lf 1294487) (lf 123152416637012) (lf 1294487) (lf 1294487)) (node (lf 126457260597442) (lf 8781623053369664536624) (lf 126457260597442) (lf 126457260597442)) (lf 202317522337872) (lf 85769020735512)) (node (node (lf 1008894837821505680) (lf 909828289194442764) (lf 1008894837821505680) (lf 1008894837821505680)) (lf 6375989319) (lf 3162391) (lf 8412490002516081475612))) (node (node (node (lf 2483134469) (lf 9150611975841031946284) (lf 2483134469) (lf 2483134469)) (node (lf 11745452199) (lf 7674638250666331865110) (lf 11745452199) (lf 11745452199)) (lf 122060489244874) (lf 3539285)) (node (node (lf 3288473613) (lf 9150593969139103825978) (lf 3288473613) (lf 3288473613)) (node (lf 1581121) (lf 1071957877390688292) (lf 1581121) (lf 1581121)) (lf 9076870068535266394278) (lf 3441023)) (node (node (lf 8043618172539944263818) (lf 1117012562409242714) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 114912455614661) (lf 1071965575314260038) (lf 114912455614661) (lf 114912455614661)) (lf 991349) (lf 123151745187864)) (node (node (lf 1351717) (lf 7010456383720266088468) (lf 1351717) (lf 1351717)) (lf 6510223433) (lf 3522845) (lf 9150422815860589019164))) (node (node (node (lf 13490069637) (lf 109956800512052) (lf 13490069637) (lf 13490069637)) (node (lf 105564995961004) (lf 8191327228716233981974) (lf 105564995961004) (lf 105564995961004)) (lf 122610177917086) (lf 3440993)) (node (node (lf 1543675923) (lf 8486484164185122619456) (lf 1543675923) (lf 1543675923)) (node (lf 13624729795) (lf 936849888703545382) (lf 13624729795) (lf 13624729795)) (lf 8121032777) (lf 1116978477548142603)) (node (node (lf 4228128799) (lf 7231790286609372577804) (lf 4228128799) (lf 4228128799)) (node (lf 15638077641) (lf 8560262132181328658494) (lf 15638077641) (lf 15638077641)) (lf 7449862207) (lf 109956934729752)) (node (node (lf 126455515504802) (lf 7010510426915794632724) (lf 126455515504802) (lf 126455515504802)) (lf 6107586627) (lf 3391797) (lf 85769021194268))) (node (node (node (lf 42334217805837) (lf 119852807929908) (lf 42334217805837) (lf 42334217805837)) (node (lf 170428463464470) (lf 7969786161343779700768) (lf 170428463464470) (lf 170428463464470)) (lf 123709555343520) (lf 3441003)) (node (node (lf 46732801187861) (lf 1117002666804428872) (lf 46732801187861) (lf 46732801187861)) (node (lf 125907840344261) (lf 7305766430581369323562) (lf 125907840344261) (lf 125907840344261)) (lf 1957999) (lf 109956800512007)) (node (node (lf 14966579351) (lf 6493974566855176880140) (lf 14966579351) (lf 14966579351)) (lf 114912724082885) (lf 3195149) (lf 136347495596056)) (node (node (lf 6862972516324592599178) (lf 7969876226739257507860) (lf 6862972516324592599178) (lf 6862972516324592599178)) (lf 12617996333166656897046) (lf 3375425) (lf 837764092583641132)))) (node (node (node (node (lf 1138821) (lf 981879282807242796) (lf 1138821) (lf 1138821)) (node (lf 4228259887) (lf 8781388851895389683734) (lf 4228259887) (lf 4228259887)) (lf 66526426767385) (lf 3195211)) (node (node (lf 1187979) (lf 864793388674187322) (lf 1187979) (lf 1187979)) (node (lf 4362592315) (lf 8560054952304818077732) (lf 4362592315) (lf 4362592315)) (lf 61029942616135) (lf 3187075)) (node (node (lf 48930482233367) (lf 1117019159478976596) (lf 48930482233367) (lf 48930482233367)) (node (lf 44535120453701) (lf 972881985465417790) (lf 44535120453701) (lf 44535120453701)) (lf 958563) (lf 918828887084204056)) (node (node (lf 1335331) (lf 7231979437793722482700) (lf 1335331) (lf 1335331)) (lf 14966989007) (lf 3326231) (lf 900805692213329948))) (node (node (node (lf 4630814725) (lf 1008908577555300404) (lf 4630814725) (lf 4630814725)) (node (lf 16040452263) (lf 891813891356016662) (lf 16040452263) (lf 16040452263)) (lf 1826911) (lf 3490135)) (node (node (lf 5436219409) (lf 900825485704495168) (lf 5436219409) (lf 5436219409)) (node (lf 1441187619047604256) (lf 7969849213937586257956) (lf 1441187619047604256) (lf 1441187619047604256)) (lf 1908841) (lf 85771235328007)) (node (node (lf 18143888236557) (lf 1117018059967381604) (lf 18143888236557) (lf 18143888236557)) (node (lf 119311039013063) (lf 972891881070067792) (lf 119311039013063) (lf 119311039013063)) (lf 16712130791) (lf 136347495333912)) (node (node (lf 6778363941) (lf 828750302298767380) (lf 6778363941) (lf 6778363941)) (lf 114912724066449) (lf 3277089) (lf 8412580074508629049372))) (node (node (node (lf 1638532) (lf 109958276907060) (lf 1638532) (lf 1638532)) (node (lf 434227) (lf 828750302701420570) (lf 434227) (lf 434227)) (lf 53332689952801) (lf 3375461)) (node (node (lf 10403094675) (lf 8486511185782886891584) (lf 10403094675) (lf 10403094675)) (node (lf 1613893) (lf 1071957877524906022) (lf 1613893) (lf 1613893)) (lf 128108608659657) (lf 94563637493771)) (node (node (lf 6375596059) (lf 7969660049559096819724) (lf 6375596059) (lf 6375596059)) (node (lf 99739700883462732043010058) (lf 8560262135479863541828) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 210014103650366) (lf 109958276907032)) (node (node (lf 3288653861) (lf 8560036929110215540756) (lf 3288653861) (lf 3288653861)) (lf 46734814781461) (lf 3522869) (lf 1026906483659030556))) (node (node (node (lf 81000834017453136398098442) (lf 7114244148) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 2031801) (lf 909828290536620064) (lf 2031801) (lf 2031801)) (lf 15504023779) (lf 3375473)) (node (node (lf 85771907383428) (lf 1026932871938097228) (lf 85771907383428) (lf 85771907383428)) (node (lf 1026930679425286276) (lf 891813893100847152) (lf 1026930679425286276) (lf 1026930679425286276)) (lf 909359) (lf 136347495596043)) (node (node (lf 35736342732825) (lf 828752500785184780) (lf 35736342732825) (lf 35736342732825)) (lf 114362968260804) (lf 3326221) (lf 126450683002904)) (node (node (lf 1417261) (lf 8560181044298291658772) (lf 1417261) (lf 1417261)) (lf 48934106603593) (lf 3506497) (lf 94563771777068)))) (node (node (node (node (lf 1204363) (lf 1116987273641623596) (lf 1204363) (lf 1204363)) (node (lf 7449468971) (lf 7305658333195195957270) (lf 7449468971) (lf 7449468971)) (lf 136904298930377) (lf 3211601)) (node (node (lf 1302667) (lf 8412580091001303466042) (lf 1302667) (lf 1302667)) (node (lf 516155) (lf 8560081973902582349860) (lf 516155) (lf 516155)) (lf 61029808136231) (lf 3416479)) (node (node (lf 1269787) (lf 1035953265466703958) (lf 1269787) (lf 1269787)) (node (lf 57729796874311) (lf 891820490707484740) (lf 57729796874311) (lf 57729796874311)) (lf 1666395640378834994) (lf 1008900880973791256)) (node (node (lf 11476967587) (lf 6124994653782087483412) (lf 11476967587) (lf 11476967587)) (lf 16040714443) (lf 3162395) (lf 981870486713958428))) (node (node (node (lf 1613957) (lf 105558753935412) (lf 1613957) (lf 1613957)) (node (lf 401455) (lf 999900282413105174) (lf 401455) (lf 401455)) (lf 6376087639) (lf 3342681)) (node (node (lf 14026940557) (lf 1008911876090396736) (lf 14026940557) (lf 14026940557)) (node (lf 106115288670369) (lf 8191327236412815376420) (lf 106115288670369) (lf 106115288670369)) (lf 7047274569) (lf 105557411430411)) (node (node (lf 1279039888305635340) (lf 5682263784414951669772) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 15638012103) (lf 999917876880851032) (lf 15638012103) (lf 15638012103)) (lf 206716307144792) (lf 105558753935384)) (node (node (lf 94569074278532) (lf 7969714097152671875092) (lf 94569074278532) (lf 94569074278532)) (lf 8265082710607389065360) (lf 3195179) (lf 900805693153017884))) (node (node (node (lf 221195) (lf 112157300195380) (lf 221195) (lf 221195)) (node (lf 12550824099) (lf 936849887898239002) (lf 12550824099) (lf 12550824099)) (lf 123710025179345) (lf 3506533)) (node (node (lf 12013723795) (lf 1008916274136907848) (lf 12013723795) (lf 12013723795)) (node (lf 55531042086981) (lf 8191327237512327004198) (lf 55531042086981) (lf 55531042086981)) (lf 128108541542600) (lf 125351036878859)) (node (node (lf 10805829787) (lf 6124994649384040972300) (lf 10805829787) (lf 10805829787)) (node (lf 927853687049044106) (lf 8560262136579375169606) (lf 927853687049044106) (lf 927853687049044106)) (lf 3260675) (lf 1026932871938015256)) (node (node (lf 1333122667527847972) (lf 891813891221798932) (lf 1333122667527847972) (lf 1333122667527847972)) (lf 12544308434414017740820) (lf 3522871) (lf 8486484144393913319452))) (node (node (node (lf 6346382602072256233604) (lf 1035947767908483124) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 1414164371814629402) (lf 1044936279357980704) (lf 1414164371814629402) (lf 1414164371814629402)) (lf 1876069) (lf 3482023)) (node (node (lf 10470203524) (lf 8486511192379956658252) (lf 10470203524) (lf 10470203524)) (node (lf 56630687899719) (lf 999900284157935664) (lf 56630687899719) (lf 56630687899719)) (lf 131407076245678) (lf 774704900767711256)) (node (node (lf 53330676293657) (lf 828755799320117260) (lf 53330676293657) (lf 53330676293657)) (lf 1695823) (lf 3260687) (lf 1035951066443415576)) (node (node (lf 26941055082509) (lf 8560226080294565445652) (lf 26941055082509) (lf 26941055082509)) (lf 66526963769431) (lf 3195205) (lf 1116987273641361452))))) (node (node (node (node (node (lf 548869) (lf 864785692227010604) (lf 548869) (lf 548869)) (node (lf 97318390292645) (lf 6125012669280108625942) (lf 97318390292645) (lf 97318390292645)) (lf 66526963769429) (lf 3211591)) (node (node (lf 139271) (lf 1117015860944044084) (lf 139271) (lf 139271)) (node (lf 102816351084699) (lf 8560262115688654241824) (lf 102816351084699) (lf 102816351084699)) (lf 13134604255219358924836) (lf 3252619)) (node (node (lf 10604437650) (lf 1117012562409111636) (lf 10604437650) (lf 10604437650)) (node (lf 127007486189767) (lf 7969930285327948841008) (lf 127007486189767) (lf 127007486189767)) (lf 7449944113) (lf 1008892084880637976)) (node (node (lf 123708011454621) (lf 8560081960708442816524) (lf 123708011454621) (lf 123708011454621)) (lf 5302214727) (lf 3227925) (lf 774704903452196892))) (node (node (node (lf 873787397950750852) (lf 9150566939844758159404) (lf 873787397950750852) (lf 873787397950750852)) (node (lf 11879702695) (lf 828759098526138390) (lf 11879702695) (lf 11879702695)) (lf 1558297154224275530) (lf 3391829)) (node (node (lf 927837191354318986) (lf 1008908577555529786) (lf 927837191354318986) (lf 927837191354318986)) (node (lf 864796144299262110) (lf 972878685588357156) (lf 864796144299262110) (lf 864796144299262110)) (lf 135805324288199) (lf 3359103)) (node (node (lf 120409073868947) (lf 8486511200076538052698) (lf 120409073868947) (lf 120409073868947)) (node (lf 57730333810761) (lf 972886383511928902) (lf 57730333810761) (lf 57730333810761)) (lf 1859763) (lf 5637570584)) (node (node (lf 15235080355) (lf 7969669061156398088212) (lf 15235080355) (lf 15235080355)) (lf 6510223439) (lf 3375389) (lf 1116978477548339228))) (node (node (node (lf 188423) (lf 105560230330420) (lf 188423) (lf 188423)) (node (lf 4362477613) (lf 7969903249436533407766) (lf 4362477613) (lf 4362477613)) (lf 123160269373598) (lf 3318163)) (node (node (lf 14027071633) (lf 1116998268757917760) (lf 14027071633) (lf 14027071633)) (node (lf 5033746499) (lf 882806693175001126) (lf 5033746499) (lf 5033746499)) (lf 7047258185) (lf 85767544340491)) (node (node (lf 1302559) (lf 6493920523659648335884) (lf 1302559) (lf 1302559)) (node (lf 15638012101) (lf 8560172060188781084734) (lf 15638012101) (lf 15638012101)) (lf 1121531562716496056) (lf 1116998268757737496)) (node (node (lf 319523) (lf 7305649324896429572116) (lf 319523) (lf 319523)) (lf 5839167571) (lf 3457325) (lf 1008892084881096732))) (node (node (node (lf 1400971) (lf 126450682986548) (lf 1400971) (lf 1400971)) (node (lf 1387172460461588500) (lf 7231916398394055458848) (lf 1387172460461588500) (lf 1387172460461588500)) (lf 123709958062240) (lf 3457383)) (node (node (lf 29139004497941) (lf 1026930672914841672) (lf 29139004497941) (lf 29139004497941)) (node (lf 97926681115943860034904068) (lf 855785095679164458) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (lf 1630363545429098570) (lf 102261695397899)) (node (node (lf 12819095707) (lf 828747003226963980) (lf 12819095707) (lf 12819095707)) (node (lf 44535388921869) (lf 8560289163674697580624) (lf 44535388921869) (lf 44535388921869)) (lf 3547567) (lf 125351037141016)) (node (node (lf 90067113590792198824411146) (lf 7305793440084505690132) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (lf 47834326425623) (lf 3506491) (lf 9150611967044938924060)))) (node (node (node (node (lf 286739) (lf 9150449846254446313516) (lf 286739) (lf 286739)) (node (lf 1433647) (lf 828750302432985110) (lf 1433647) (lf 1433647)) (lf 66526426865689) (lf 3408201)) (node (node (lf 647199) (lf 1117019159478976564) (lf 647199) (lf 647199)) (node (lf 1581229) (lf 6494019616045590200356) (lf 1581229) (lf 1581229)) (lf 125909249589412) (lf 3449251)) (node (node (lf 10604437650) (lf 1117015860944044116) (lf 10604437650) (lf 10604437650)) (node (lf 126457663258823) (lf 882809992917844030) (lf 126457663258823) (lf 126457663258823)) (lf 202317522337840) (lf 1116978477548142616)) (node (node (lf 1008911880453079196) (lf 936849886958714892) (lf 1008911880453079196) (lf 1008911880453079196)) (lf 7449731143) (lf 3211543) (lf 774704904928591900))) (node (node (node (lf 4630618117) (lf 864793387331960884) (lf 4630618117) (lf 4630618117)) (node (lf 12819226795) (lf 7969786155846221561878) (lf 12819226795) (lf 12819226795)) (lf 122060489244826) (lf 3359063)) (node (node (lf 5435957261) (lf 9150620990736868098106) (lf 5435957261) (lf 5435957261)) (node (lf 35738356162593) (lf 7231979450987862016036) (lf 35738356162593) (lf 35738356162593)) (lf 8781695141208057757862) (lf 3473791)) (node (node (lf 8043618172539877081226) (lf 8486529217773582450784) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 119310502125765) (lf 936859785516154954) (lf 119310502125765) (lf 119310502125765)) (lf 958565) (lf 125351036878872)) (node (node (lf 29140078338083) (lf 7969687075554907602964) (lf 29140078338083) (lf 29140078338083)) (lf 101553310987325458780586000) (lf 3178785) (lf 864776895999770652))) (node (node (node (lf 1179780) (lf 109956934729780) (lf 1179780) (lf 1179780)) (node (lf 97318457409680) (lf 8560262110191096102934) (lf 97318457409680) (lf 97318457409680)) (lf 1843297) (lf 3473761)) (node (node (lf 1812111379) (lf 981890278997311552) (lf 1812111379) (lf 1812111379)) (node (lf 14161600707) (lf 972878685722574886) (lf 14161600707) (lf 14161600707)) (lf 991337) (lf 94561490010123)) (node (node (lf 6375612447) (lf 7305577262904345001996) (lf 6375612447) (lf 6375612447)) (node (lf 15638143177) (lf 8560289153779092930622) (lf 15638143177) (lf 15638143177)) (lf 25636487262) (lf 1008916274136809496)) (node (node (lf 15436406946) (lf 7231871355800711905300) (lf 15436406946) (lf 15436406946)) (lf 6107586579) (lf 3424565) (lf 1116978477548601372))) (node (node (node (lf 80999653353768227677749252) (lf 123151745466420) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 170427658059798) (lf 855785095008075808) (lf 170427658059798) (lf 170427658059798)) (lf 6913040483) (lf 3457387)) (node (node (lf 83417800140907063963435012) (lf 9150566955237920948296) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 125907840311429) (lf 7674701312056231444522) (lf 125907840311429) (lf 125907840311429)) (lf 7449960551) (lf 1117004865827602439)) (node (node (lf 14966841503) (lf 828750301761896460) (lf 14966841503) (lf 14966841503)) (lf 114912724082829) (lf 3244301) (lf 119852807929880)) (node (node (lf 783720904639398026) (lf 8560172037099036901396) (lf 783720904639398026) (lf 783720904639398026)) (lf 12617969311018801217558) (lf 3408193) (lf 864785690750517292)))) (node (node (node (node (lf 1204357) (lf 1008900880974118956) (lf 1204357) (lf 1204357)) (node (lf 7449485359) (lf 828753600967917590) (lf 7449485359) (lf 7449485359)) (lf 103971162662587912732344344) (lf 3244363)) (node (node (lf 1302673) (lf 864793388808405050) (lf 1302673) (lf 1302673)) (node (lf 4362592315) (lf 828759099465662500) (lf 4362592315) (lf 4362592315)) (lf 61029942616103) (lf 3219847)) (node (node (lf 48930482233365) (lf 136347495776340) (lf 48930482233365) (lf 48930482233365)) (node (lf 48933166964805) (lf 999903583229689918) (lf 48933166964805) (lf 48933166964805)) (lf 811091) (lf 94563637493784)) (node (node (lf 2885984291) (lf 8560145011103226118156) (lf 2885984291) (lf 2885984291)) (lf 16040730831) (lf 3408153) (lf 918820090991247388))) (node (node (node (lf 1155205) (lf 102261695397940) (lf 1155205) (lf 1155205)) (node (lf 16040583343) (lf 909828289865531414) (lf 16040583343) (lf 16040583343)) (lf 53332690034775) (lf 3178841)) (node (node (lf 1187981) (lf 8265060184905422045248) (lf 1187981) (lf 1187981)) (node (lf 175926222913568) (lf 8560145024297365651492) (lf 175926222913568) (lf 175926222913568)) (lf 7047274597) (lf 85763786211339)) (node (node (lf 15944730714125) (lf 1117019159479009382) (lf 15944730714125) (lf 15944730714125)) (node (lf 14027399367) (lf 999913478834339920) (lf 14027399367) (lf 14027399367)) (lf 2039929) (lf 864793387331960856)) (node (node (lf 6778429477) (lf 7010483405318030360596) (lf 6778429477) (lf 6778429477)) (lf 123709085556881) (lf 3326241) (lf 8486367050803601473564))) (node (node (node (lf 1638544) (lf 1117002666804314164) (lf 1638544) (lf 1638544)) (node (lf 3959857203) (lf 7010483408616565243930) (lf 3959857203) (lf 3959857203)) (lf 53332287299617) (lf 3391845)) (node (node (lf 12013707411) (lf 9150611986836148224064) (lf 12013707411) (lf 12013707411)) (node (lf 46734412161093) (lf 7969876236634862157862) (lf 46734412161093) (lf 46734412161093)) (lf 136904835915977) (lf 105557411659787)) (node (node (lf 4228112407) (lf 8191020978444014092300) (lf 4228112407) (lf 4228112407)) (node (lf 99740291179273090748661770) (lf 8781560015069509140550) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 3162371) (lf 1117002666804314136)) (node (node (lf 7046750245) (lf 7969786154746709934100) (lf 7046750245) (lf 7046750245)) (lf 48933972254741) (lf 3359031) (lf 1035913683047989276))) (node (node (node (lf 112710479126669) (lf 136347495612468) (lf 112710479126669) (lf 112710479126669)) (node (lf 1531963) (lf 936849888300892192) (lf 1531963) (lf 1531963)) (lf 15369789635) (lf 3408241)) (node (node (lf 85771907383428) (lf 1035940071327055948) (lf 85771907383428) (lf 85771907383428)) (node (lf 1026932878448541828) (lf 909828291610361904) (lf 1026932878448541828) (lf 1026932878448541828)) (lf 7449960551) (lf 123151745466379)) (node (node (lf 53328528777241) (lf 7010501415318493364236) (lf 53328528777241) (lf 53328528777241)) (lf 936861435992506508) (lf 3162383) (lf 7114244120)) (node (node (lf 26941055131685) (lf 7674755343157132083220) (lf 26941055131685) (lf 26941055131685)) (lf 66526426882133) (lf 3522881) (lf 1008900880973856812)))) (node (node (node (node (lf 1335435) (lf 981879282807259180) (lf 1335435) (lf 1335435)) (node (lf 4228243495) (lf 7674593214670058078230) (lf 4228243495) (lf 4228243495)) (lf 15034163400) (lf 3244369)) (node (node (lf 1695883) (lf 8486367067296275890234) (lf 1695883) (lf 1695883)) (node (lf 516127) (lf 855785095276511268) (lf 516127) (lf 516127)) (lf 13208364209916567371814) (lf 3441021)) (node (node (lf 85231410240267290920763402) (lf 125351439925334) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 57730333745223) (lf 909834889216999492) (lf 57730333745223) (lf 57730333745223)) (lf 2023651) (lf 1026915279751708696)) (node (node (lf 12013838499) (lf 6493929535256949604372) (lf 12013838499) (lf 12013838499)) (lf 14966972615) (lf 3195163) (lf 1008892084880834588))) (node (node (node (lf 10000375941) (lf 105558888153140) (lf 10000375941) (lf 10000375941)) (node (lf 4362477615) (lf 1071957876451164182) (lf 4362477615) (lf 4362477615)) (lf 6376054863) (lf 3359067)) (node (node (lf 1319057) (lf 1026926274868314176) (lf 1319057) (lf 1319057)) (node (lf 869299194036617376) (lf 8560262117887677497380) (lf 869299194036617376) (lf 869299194036617376)) (lf 860263) (lf 5637341195)) (node (node (lf 1279038238836817932) (lf 5903624713299868942348) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 119311039013061) (lf 1044953873154637912) (lf 119311039013061) (lf 119311039013061)) (lf 136904835801273) (lf 105558888153112)) (node (node (lf 125355869642914) (lf 8560009907512451268628) (lf 125355869642914) (lf 125355869642914)) (lf 941365585509941392) (lf 3309867) (lf 8043699236229295472668))) (node (node (node (lf 352267) (lf 5772050484) (lf 352267) (lf 352267)) (node (lf 12550824083) (lf 828753601639006240) (lf 12550824083) (lf 12550824083)) (lf 123710025179297) (lf 3539301)) (node (node (lf 14161207443) (lf 1026930672914825288) (lf 14161207443) (lf 14161207443)) (node (lf 97926090784102505085681668) (lf 8560262118987189125158) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (lf 136355080093896) (lf 9329000500)) (node (node (lf 10805829783) (lf 6493929530858903093260) (lf 10805829783) (lf 10805829783)) (node (lf 981897982156300426) (lf 8781623065464292442182) (lf 981897982156300426) (lf 981897982156300426)) (lf 3350935) (lf 1035940071326973976)) (node (node (lf 162734700544036) (lf 936849887495585812) (lf 162734700544036) (lf 162734700544036)) (lf 12544308436063486509076) (lf 3359035) (lf 981870487788011548))) (node (node (node (lf 7526974222789667537028) (lf 1117012562409111604) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 1414164371814563866) (lf 8560145022098342395936) (lf 1414164371814563866) (lf 1414164371814563866)) (lf 57731139018789) (lf 3506545)) (node (node (lf 47830836387863) (lf 119852807929940) (lf 47830836387863) (lf 47830836387863)) (node (lf 98530627489893313900199942) (lf 1044936280431722544) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 16040706222) (lf 864776894657298456)) (node (node (lf 87045020344130017658339344) (lf 7010528436916257636364) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (lf 5436465227) (lf 3293455) (lf 1035953265466703896)) (node (node (lf 11068262641749675245580) (lf 8191327227616722354196) (lf 11068262641749675245580) (lf 11068262641749675245580)) (lf 53332287348761) (lf 3227973) (lf 837764094328520748))))))
set_option maxRecDepth 524288 in
private def p19198 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x14cc13343df8a620f7a1eec53107b90f6e29883da84c314cc13043d98a620f62243c52f090d12062978480890714bc24146598d1e1992319c68f0c65184634786108bb71a3c2ed46538d1e196231cc69d0d35156e343855a8c271a1c31c45878d0e161a2bbc6950aed155e34a85568bf31a5430945f78bf217da2f4c5f90bd117562fc85d48b9317e42e445bb8bf216ea2d6c5f90b59166e2fc859a8ca3194c328462b8ca618aa2d5c6530b5519a633e866e8ccf19f4333465b8cfa196a330c6a90cd1192635486608bd717ac324463d8bd618f2311c5eb0c45180e2f586028c7719cc31d45b58ce616d22acc6970ab117f634b85fc8a971a942a546a18d46152a34dc69b0a951a7e350854a8abb1a7c2a540138aba004a2adc55b002515662ac80128aaf155c009411f8292047a604c53318112de60618b78971f031c5c7435b80d20d6a040c06301010d76034835c83e7019c0f941ed80ce07b20f7c06703dd01fe031807e80fb018c03e408380c6020a095c065025504a60328128974b0b345d24b8980762e225fac0c317e92e5601e8b9498bb08dc603411f80ba033c099811e98b717442e3c67d0b8d307e60f88369883057c620446388c6063a01fc03f01e931660b1845f03192ec65d8844a8c3317ac30c4c5780762eda2cec6950b39315601081ca98a7025c0274c51812e026c2264c4f807a013a0f8c06703e1140e11885028afb00ec02940938afa024a626c037172d312e01d8b9698930cf40294c4781920e4c0534c458192310e1ca80a697fb2ff403947a985321ea2620c109002e2e5a02cc03d00b12f7601b8bdc8b1319cc2c44c3f855e05fa340c02118350ade34085f90bee0ada61ec363077d30ee0648c388c2b1a5c30a4c3980ce0894053435f80d20d7a5f6c09317da04121b0c06906c130de11380a6986b026c052824e9867026c1284c31846213fa2c0c58101251a1604b80a1049d15de2bb80928a3b1a74342851c97c30cd41e146478026024c5f085588b7f191c2df40d381a6043a2ffc6870bfd30be0af81088c1b17ac3064c2d857209425fecbfd012515e62bc809297c709e40498be3023d30a60508c2883cf017c0f3453b8a5a14ea615c241056d178634e85e09853025c1284c27818a0942612c6230bd615d2611c2c9061115ce2df86470ae5300603180bb04163002610cc1f0e6621a407487a4983f307c07380eb0f99307e3b580ed0e193076105824e9837089c0e54c198a76305e2a5868b0d3a1a6a2dcc5d10cfa16e260ac0d30215304e1138bd49823005c0274c0f84920ac2346c68f0d1915fe2bf80928c6b18d432986b08c4f1a743134c0d8a66095c1314c0b8876154a604c25704c1301e1cb80a6980b059c1554bfb816e2fea083c16b020d2ed601d8bb48bbf1aa42ef456d8d2e15b2601cb710ca91a0e241851d0d061952600c04100f916f634b85bc97ff052409a809300e22ff62bb86950ad52fee031803700f9157e30680930abe16022bdc57b01252fe61618bf781260c042bd86098d0e18225fac03b17252fce01c804e97e301a45f7c391014d2f9e5f381ca8b231a1c2c84bed8b221a1c2bd458d8d2a16325f5c23303952fa604b8be78032013a2d1c6730b45167e34b859e97cb0e6c22646058d2a18125f1c59f17c31a5c2bc4bdf8b5e0602096c06502592f7605b804e97b7034c0834ba38b62161634b85848d071aa4341466b80d22e8a0e1c69d0cd506fe0df8019038504be03280db025d2f6604b809905552f5e1198bd58336072a33dc50f0ac7158c33d4bd385920c325e4c01b004a06f25bfc03d16fd1a9e2a885698d4e15a434cc6990a9517761d28374854b019409742a3854a028415145678ace17720d3cbc90bbd06960d281a70a552f4608081c914412f3e0bb845a80ef01dc1bd45cd8d3a17321f5c2fd07d52f36052844a8343068401345d78d52175a5e5c24916ed173e313869d0c9515862e782b30ac217c25e4c6a90b952e9e131863f8a962e9c2e74629820209b22d3c68f0c51166631f86a90b4d15962b285988c5f1894354862e978f16a45e2c68f0b9d2f0e1ff8bc182020fb21e7c3c9079e0b7c00985fb0d2a155a5dfc54f0a1a0f1635386a90ce90eee1dd809b07892ef614c826a977714c41fa83c707b12ee61cf8b9a976f03040274bb5869e01525bec2cd16f92ece0348399059a0d825d8c09b01460632028c0bf00a12ebe003800300020e0418d83e505fe041430585938ce6164a087c16d021d2eb604f8026975714bc2438ba98a9619645d3c68f0d3d06860cf81a10a552e961cc830897470e6c1b04ba18a8214d41884b9f818e0d2c0284b9d8746029a5cdc1630889151e29a8546973302fc0af818c972f02fc0274b95817e0d14028419381a603da0c7c193012e063a5c9c34d00a52e4620e8548971f11845c6c39507852e2e29a8544971303040294b87868e014a5c2c0c5057a09425c1c22b0a012df6034839906b5111e03482cb16f9110e22380a308852de61c98b7897030e4c19b830a96ff030c1a0805096fb0db41c8835a96f70e4c19b830896f30cdc1e14b778a960ac434d869d0bdd07c611881f08caf1a7432b4b7584022dce2a585c70cfa1a825b8c6a90d4d2dbe11a81ca8a7b14b429e4b6d848e144a13dc25b052a09ea0e9c1a3045a074a213c4370796109a29cc52d0a71) (ReplayFast.packedGroup 6 0x25ae4b5897314b123c627984f111e135c60608250973b02dc5ce49c7806e0d344e34d6f869634a2650c0b71941064e01c81929adb0b141b283549ad70aac14482a89a4b128c692478d806a0c8c23f82e088930e6c215844889f713ec3c181b70f1913ee0d981b50f4113e627c80a509f535a627985510d5a176c32c826b0a32127a37cc46f19a213cc37c4cb986420dac01780af07020b0c65c8d2b0c0e18242fe861f05be10241d74cb986420dac01780af07f20ffc16f8cb9075d157e02e804b07c205542af8d2a81ff0b0c1c0836b005e326c332856f01fe182417f4d67818234ba6b2c05700aa026c6b1c01b061135860a0807e98f700ac63d45bf885604aa2bfc1e70b7e15fa4b5c139026625aa6afc1591abb0fa40824d5b86da0bca6acc139015601c26abc5870b4131ee09c8c7a98e700ac0558c729aab07f40394d5388ea12226a8c4410bd616526a7c4f31a9b0a642a84d4b8baa099a6a4c60b0c12164c2bd800b0209351e23a848a89bf138426f8475091d0f3e02e83ce896711bc24044af8966147c2574a538296294a639c13918e5351603d837a854f0a341534d43858e0d52639c07118e603c26a0c3c707d534fe651807087b30f1c1ec4c6584aa319233fccd11a1e098233ec67d0cfd34f60c8829103192ca6594849d168513fe27f84b29a7713cc2a74d398cfa1ac269bc2990aa634d615885f70d6534ce2e682629a6311d42584d2f869e015a696c019039534ae161831705fd34a601b89c698d300f46344d2786fe0d941aa82df0bfe185a692c3a10615348e04d80990a0134861b88d1f85960d6a0d2c1a5039534762128122938f02dc02943b783120edc23442d3873a0b4c1ae47c9938e347438480eb0f91347607380ed0ecd271e39787a101d221922ccc9c713920f944cd413d8b3204f268dc03900a9135623a84d49a3313bc23984e685670a641594d1795822b2c2728ad49a2b14d42a14d1381d233fa26ac4d5091125f60fe897c99c3338422d4d11876611b24d5c9b5135604d44a4469384c61754349853c9a1f196c2e84d0d84aa039c1314d0b84aa098a682c2551a0a098217cc2f90a9526160fd81f7130934264bb81f9153134162ea86931a09341e2388482982f14b460b8d05899e14ea681c095002a013a680c4c9090533fe1e383f907b518be08083f901d20fb431783da99f3098c52bc5d50c59007e00a801f037926de34f85630a1919ee33d869e92e332cc274496992d233e44db813712e125a64b48a5699fb095c5d34cfb8ac61a7a65eccbd0ab926b666183d892d326b409c896899f304cc09a894a92e704dc4b941ab808602020d4c1a9035614aa2bfc05f042215fa67bc44b19eb025c1e04cf3893a0c0a678c0bb04120202062c0c5195b058c05345f1856632b42f84cef86ce0d944a64ced848e2dda675c50f0ac61a42674c2710a89339e212835499cb13941ab4ce38b4615c40384ce18ca21a825fec03317f908be033822f014d337e06680d112792fb60238bec99bb026c04c84fe99b708440cb81f703d133661c784950601335e0b280db021132ee0b3828519753356278854e84a702ec040424d84a602641264cd387462e0a668c46f0905333e1e383f307b51be624f86558c921952341c46f0d0503f632886b081f303f400b80f88de313c42a845ad80c2017c37c84eb0cd21bc4298869e85f316b409f42f185e2006c17c4ccd8ac6144a665c04306e2332616582f2998f150428f848a998b09542ea8260998718ac3504cc18c4e195c240851707b109fe14b827e997f016c02f82028bc7178c5e28c0c89d713c42754cbd8b4e0f6a65dc22f054d32e62fe861c996f11e423b80268407091c1014cb581da04fa659c6690d3d32c660b85388503095c140468d833a07ba27ec3a309f919b6346866c995f305c29e4cad8d1a14f2602c22f050a3012655c061071615da654c0630172029a653c01703790cbe164832f06113296021807e994715b4303406f827201ba650c03700fd327e1cb84fc993b036c6174c7980de31e40c04b87818215ce01e8b86833308640cc8572993702bc017836b00e532661a58056888b108c2224c97872a112a64ac2b90551324e11482a899230b44167852a97c7017c10d8be2991f3004105829104a53236064825099170e0c2bb4c8981822fca643cc11020d2f7e2c68bde849708ac1254c858452309a622c22902de3112641c16f1739320622b83ae98ff0b0c17f4c5d82d6317263ec10900460c2263dc18100e231e62b685b098ef0e7c1884b9d846e2e7263ac39f061d31ce2c3856e98e30b24637c39f061131b601080fa98d70dac0384c69868a01525c9c0c31725319e1c9830898cb09842e685ef0561318e22b818098c304142c9801298bf17f41b182e097ff15dc5ef4bfd87ae03c2354c03b009d1a9624c86a385860c0234ec5f70a95050e0a1807c8d3702f41b980808ae701bc2b981e88d2f17dc15946958bae172a347c0bf17e51a1e350867d8ca21162339c33d0af919be29f84de8ccb016c5fe43cf81562ffa1e6c3cd079d1216297848480e7016c03941e980be07a2090c05d0241048e02e81228603012c180406f80b601ba1abc06106ad0bfe02582fe860b012c182430380960c0a082c04702090d56030835480e3016c038407580b601d2132c53304c9098e299826284cf)) (q (ReplayFast.packedGroup 6 0x1fc00d835c9c2f0b0c18b8c0d87ae0b7a52bcc0d14ae333a6cecb1b093a2c4232bc46f0d561ab435786570cb2158c6ce48e5822223925cec16f173935560568d5480df02ac03740ff808e03fa6a4c0471a910c7e018831f058611fc1eb82e291cb052c71541a18076068212bcd7b04ae2392571c0ed18191a4e0738692818b08ac0624687807a01522fbc5210a46038a040c0b7010111e62fb82b2837711e40dd848a85030264140420188761a1a0f2c1e5040109f612b827c9523153454f497d95c625f4548427d852e09f2092c1251c2d38b6578898903fa2a7a635c02f18d5329e0108ca69c5703340824e259c4a1ff20f4c4e503d1363e2998d8e9c532c5459e854d16812eb61e98125175a379c2194bad885a10bc1ae81251759388e14c8e22834f06cc0d341dd83660772604c1b31811389e46182971149037e06f852a9c4b20e40f288909c27384c59b469b80861a6a5b4cb6b169a15345b443bd872a0ef2711c29d1141384e59d854d1625231e70988c687d70f2c21e83ea88231cac21e8728880b10142084e21853a225270fc5db0d59387613885429c3707245de4d37849234da70cc53f1641385e1e9842e905f0a744174e15849219ea463c8c71185384e70983f71c26103c39f476b8ed60fdc20787769c2722e4201873c918f231c1fc8746920b1c9c20a884c8ed72414201876a9c230fd420687289c1f36bc0274e0d95f62cd42848b408553026404b82a89c170f241e388c4978310d45e04ce988be33a2704c1b50fe5381e1f6854e9c0b14d420e8e0389ae1502688c41d1a2133b614c8cec948b1aac2a84a33946614fc52243ed8c6a0fb2238c4f1099211c25d4cc25075d11c629786390d322ea433b86610a1e07dc238457f842215fa700c29909e236ea6fdc65319a1369612a8da49a1f1aac6a644e984921324287447188e213a25b6c1b71b6a343c68342b7856e144a158c24716da37ec1584d75839235d26ffc0eb0e7d37f62e685969b4711cc277849f8392127a67cc0eb1b252a060be871e948f02fc02b467f836e095433f49f9948e27e2243cda3090d291e5238111150123960758cf88e9b03ac3a644118822236c1ff874a8ee31dc447283f90e9d37ee2b185f28c83037c08544278c82109a2eec3530bb937e6088845a985730ac2a54df78486143a675c4cf19d537d62c286069be7091c33d477187ea10343b8441187f610443b04c6d803231b26f8c3ad11b110de1e58437178537be16b89ac9bdb13c46a64deb89e62c026dcc0eb1b71378e2998de28ceb192433a4245848a08ec0494de98136112a6f3c39b06b92eee16b8bba9bcb11d42464de38aba2f146e84de184860802584c24105612b7658481d515b92a1e5b18a8708aa2da26efca3b159e09a458a484b87560eb44254413887610e443643fd87fa1cb4201886e87fb104c1fe872884bb097412f8026974f14cc5d34ddd81e22e8c0c04ddb85960d7266ac43b19a933ae675853a9bb306cc1304dd7896212b41d083089bab091c6e9cd4d053234d20dcc1b9178a36d26e8c1b31b69373e299855d178a37360768d0a979f10ec5e746418c6619022b0c0e702ea1582658c52d19612f1e12a80e7178e04fa657c52d195d372e0bd82b2998b14cc6624dc985322dda6e3c5330c71319614c8c649af3196c6bc4dc5836e31926e1c5310c71370607583da9b7f006c0274be781822f9a6d8c1d5128519766d8865c9837006460d4dbd8876153a6ddcd351a9930ae2fb8c2a935b14c44d646a18a6236ec350470181d61c026ddc62b1af536e667c8d7a9b6f18b42cd811a9b6b09541304d4b9a96152a662ccc50a9536ce32e865f0baa18ac6d982648ac30a642b04db38a360f726d8c62b07bd338621d8ce09b5f00f41a846978d2e1aca5d4c4711752120a6d6c391078536ae0bd81750ef536166c287b49b53028c15445f1853217c226fc4df0921369e011801b01f53696075826299fb14cc67e4da38c561972336c66d1a31368617684d49b3f059406d812a8a7b14f434585cd0c4e31e22b0c5611a15366e26984751b35354e2698d529b3b334428781d5093d366e29a84aa922713cc4894409978a099a202c4090809366621e891a8dff03b407586fe8d3b006c0e042b58d3a0ad2140c0a10321069e14081a71811365e16d8bba9b2b0ecc20e84649b2714cc6c44d918d5e15426c7c52d0a6221aa6c6c4f30aa1362e0ae80a69b1315745e28d0a8e0f03ac07687069b0f10ec43a4d8582ee1d0a3a6c3df14ae099a202c40507e61d32693c9bd13f611544ff4c7987b6146c13142f98a6203b417c4407880e102439a467f896e19fa5f1c0ab18f1054e0a98be2991f02ec64746f9896e1be22afc38d0abd31ee0558c7a9a130b146934985930a342267bc39519ed2e760318b9c9aab00b46aa4be7844e2f9a68ec1551a3933ce1c78cf298d702bc635462f878e18ba037c02b00dd35b61bf8d6c889305a42244d8382d216fa6acc02b1ab12e161158b8499a312dc6684d818532154a643c0c1190d31260608c489aff017402f82809afb0e8c11880a6978f2f1c13146f3827e03b43794cbf96e632fa659ccb309d535ee0758cfe9a0306dc6804d79897206d46684d77844e07426bac4b9036a1be26b9c021002e07020a1c0b9028529660cd81ce8cdb19b429e4973817a020a281c39d0a05) (q (ReplayFast.packedGroup 6 0x2fa44a18ed112b23b546434d5d822a2fa44a18d5d1d7d3b56768895917d23b4e0ec8942991b025c050824f051e3232768c34d1d9f025c02b4ecd97d23b2e13489429d9302c4763cb85127d35760a3816b02ce05bc49d8cdf1aba255a762c0a3012e3b0e19d8ea99ac6014a642c5950c1a0c0a5f4c0a117d2072a2afc0970142013c00c855f0396250a2afc955170a24fc08a893b02ca24f404b804f0076250410f855f03ae25622afc573129a015c19e834d129e254c059855e866b0cd45d24207840e093a613cc8512b52e166138b8512b2312c4a081db17ce251a5c0c337137a2e02752c50512a532162838946984f250c5c28959184e256c6428c87990e251a74cc1d7128132165c28e98984f250c6138ea9128d309e1158c26970b32144ad8ea5170938fe1628e3e970b25245c28946845b3a8c4a9822d128a017c1138947046a256c023820f0aee16bc05280a10a9a255c225844f08c2117449f8955055e04540c24ea3844e251c11a8ea29d83089c11489431d7f09a44a54e9f9d3e254a06fc0dd01bd3af628289589d77030c4a980c1128e0cf47484eb980a600ec4a081d51d0a251a75bc0c1014d3ad602f821b0af530ee1098219128e30ec4a24eb1859a2dea748c50b12b1111675980b300960dfc0308e91128e068c222857b029a053c0a4894b12ae24f4032850912b633746414e919d22255c5c38cef129a0304059837f1ace013c4aa80171902187c3048e39021e24ea748cb8719de02cc1bf8455075e187c3048e3507c2359c4aa444586fe0b1c3048301092602cc0258061034611144ab814f08aa15dc30d8eb10a12026404d8db18a02256a222ce910346012c030837f016615e430a85770c361114059837f12aa320467784a9868e1a1a222c34f176a2504254894f1d6a113c6348057129a025c04d84451ad912a663a84a91b613ad61bf861b18d225346778315075d068e10782110426085c4a289430346256a759c315129a00f418980549d630e041d7857319dd3abe180849912b13ab64a081db128d3aae184809b00a53a9675289431d53312c753c1d512813a96642895b046a12940e68019172d32162768ea5127632147538946990b32141138c26990b250c4a48269057a32144a54ea7817e015c1a68ea09d4b02fc7528953069a015a752c95b017e057c7518947172e005475280a5184f309c15e89489d4b30dc61c8943013e2512751c50912b53a8628489529d3f142c4a34c1b9836014a74ec33300b13a460a581491d2224ea74dcbf51d33141c4ac4e9783b207544ac89410a122fd44a94e9588562eca749c50b12a53a4666b893c813f027c4ac8c8783ae315c4a0409f9d0a0cf44a78b87129a030402f8221009212741c782c3188224fc643894b00ae0c4c1a68301013e254a4d5c3311a49259e4b389aa913b0a6414e889c913f0a6444f489b853a226a3c1c8c30f7203b442446fd8dfa3a443c380eb0f053a4607380e90fe51bf638b86fd01da1c4254cccef13d527de54c89f706d2254a54cc36b06ca2542547ca99151e08545494a998422086c54c4cd98586336217bc04505ed3a3e1d083109d1b2fb46a487cb80220bfa385c70b0f9603ac3d14e8b81c204a2744c47f11bd3a1e14880f89d0b030402b42f58032009417a4b77852e2dda4d7c0ed174d25ae4b589ae938307ec0fc89c09d07148c29384aa9d031824180409f8c1a145204ec09f013a112a33dc52d097619ea73fc20917f52e6e2158b9a9c133824432488b911606d43fe4881910206d43fb4519836e06cc41442618a32098273ec6050c6d39ee0c384669cf315b46ac4e778c0a17ea1b9c373194934fe0578e3506ce34fa73ac1571c5539ce3e780eb0f4d1d86394870301da1d8270bc0331c2d07762dc81dc9c3319242e54b519c322d426eec0bf031903161d180c49b2311540c143ed87da154a605c3c7181610ec1f983ec900303340a58ddc810300dc04047ed900206dc3f64a558a6214cc39349679b2229544b34d918272259a4b2c1390266259244fc29d113d15a61f288e48a2b05340598580846308c40f944e79b2219a427386f10a2a15a2738ce7115562bfc0ea8ad29ce339c40ed81d7158539c654b81d9151539be63389bd8036014a4d7c955135e04d44de496792de04cc4b34e6d8046042252ac13714a939ae0d981b5111539a60688104835306a40f64e678736347a0d1c1a3094a0732502ca0507d227d2732c21f0aed398e0b6810c9cc304444a44e5f96fe11b272ec36b1ab21e3472dc6030ae932660618c989cb300ec24481c08fcb1f94385817d0f6d064605f815f0321318e0598c629caf11d472ac4d30915394e0d1822d039539465ea803b1c9f02640274e4d8a6a392e0e880a1021903ee01c80fa9c9304340858097002e014a723c399059a0c4269acd8d049234d239fc43b0e7e05f40bd87028e7f1cfc0bb87b0970708ac6198b8299030c6c6404e458596379a6dbc23503a134ce0758d3287bf36dc1ef459b8b3618b2668c39b06b5190e22081210b3e190a601cd8d18063342721c52d18312fbe24e84971655031e0ae8065018e2fba720c2c5006a004a71fc3650f1938f61888025039d38ee0ac83e31c5534ae1c68d2a9c730e041f28d2a988705bc6214e37817e11b271ac387058e0bfa196c32d18e138ce0678149024138c606d8d829c5f) (ReplayFast.packedGroup 6 0x7544a184a503a500360f38953170a24fc2228951044224ec00e8147001a0fa44ab82a100ba24f46c1842b051a0a92150cb85127e088449d81e712a633cc0f989470346055c4aa834f0702052c023857b0c12048c5da8ea7128500365c2893f044224ec0f3895319e607cc4a381a302ae25541a78381029600341508e8c801b07cc4a381a3044224ec0f3895307022e1449f814b19e6055c4aa834f001a18f4150c3150d0e25320abc3810296045418d83e502ae0034746422d83e6251c0f38ea082af045418d815683e7340c11681f312b508b60f38953170a24fc0a38c2d038e253c222895083e73a145c381e712a62e1449f833d129e13d4222895719be25420f3c34d0abd071e1ce8c8682af052c1f2863c824f0e0418a86a282470e0402b8c6900aa02644a68019062a0b0c0e684930601038e16489aa812303245fc401d80460aac4a780e3127a00741be838d070e0d844ab401d9d8e079c116895b0246049c4ab801d038e055c4a182ab129e088449d80470122032c00b814b03e508b600b822d176e251a116c1571d2e250a0f3c1571286088449d81e712b609a44a5822917d1079e0ab8306838f049c4ab81c719e63b2400e8953128e029437b41c7844224ec0e3814b1d8d071e0ab89430bee252c0e38229046e251c74b895a838f08b4110893b02ae250c4a485f712960aac4a783e512aa038c49e80470122051c2bc85bd038e12ac4a382b919760a844a2827703ce07d412644ab83aa076425589408bef088449d81571d9508b6093895701c624f4011806112a20e6c116436192a208b6215836082af315411389471d92088449d82331296055c116452587362e6a00ec01d028e02a467980a7072a254a093c021024e250c5f5894b024e250c34089471d92088449d8159004208b40e54127844224ec134894b024e251c2928147192a2522292c221127608a475f412381c624f4011802100be01844a2812312a1049e110893b02b20aac4a783e9008e024406580171d922e1449f8e9712b6049c0f9cbed0b02045430689550d4a0152093c02100be251411880e3127a088449d82851d7d048e1ce81f3024e0d82071c0e31296048c0a38d6a89572ed44ac40e381c6250c110867a8247048c4ad80e3060f250c110893b046e3afa091c0e312862fa409182211d8224ea091c0e312862fa4110893b01c6250c4a48269180e252a071c0e30042073a071c02117d6252c0718959094a0aac4a7895b071e088449d815100ba011c04880cb004600840a38681128e3b240e58e530af202944a2859f04f2048c211836112a23474226895681c70884155811d096a038c11a8c5481c717dc74184ab0a4a038a155c22112760084155894b04d2250c61d81cb066e3a8c4a942ab98760aac00e8147060e0cf475d8959014e08dc1148c269877008c00b8eaa948b026c18446f7844224ec00e81470ded0aae01182ab06211bde62280c9129630dc76542ab844224ec04880cb00460df41cf83990726255c4a8895302b2018467986f717da0c34155893a8def088449d839f12ae008c1f1830d06762552155cb8506763b3c49f4221828e043210cc1f3051607ba048c20f0042072c107801d028e250c10989471d6e250c10f894b041e051c155822112b60e744a883a1129e0b1c1d189570dee254c10c89450426251c10f894b0122032c13b8285127a109468e85a10b4a182430c8d6d129a2e1c7598eae8def08844ad8147072e30ea27ac4f308aa05c421a894f07020e942828959069e255423583e109ea1bdc5224cdf929a253c1618381009601a41898cf3028e0e6c66f895b170a24fc0608eb7186e30e41148943128a252c24e814d1d023ad266fc1470736321e1158eb68947128c7234c2d8742051c1158d031d6d19be249849912b20d3c3374c07818230b25fcc22b180d2fa674b8946948b33cc0258b85170e24fc4a6814f062a2fe20f4c21d03d119ee134893a8c7b352417f455f8186015a0a3c147062619ec4a780a3012e3aa20a3cc8712a62fa44a181470706255c0b6816f1ab9058619d8ba4828f321c4a98cf317d2250c0a38161127e36c42af894b02d6059c0b7893b19be255c22a8eb91d8625541f18bed020a08842ca863d082e370c5224ec38cf63b144a74eb98cf6253c5f48943012e04544aa833b1d71157e643895319e636c40b0893f0cf6253c5f489430092051c0518097043e024c2da8ecd127605b44ab84551daa0614761855e9dab025c05082ad055e09444a3455f82da157c4ab4ecf822a25526d8cbe91286017449e816502ce35720b0cbe91286057c0b08d5d9d7e24ea679c0b31d8d19ee33d8ece98630c5463f467b990e254c1c0867b1276059449e805d028e2fa44a1804902be24fc059816b1296087c2bd860902da255c05180a106261a944aa83e1060633cc2498db08cf72fa44a1867b07d2255c0b78ebe8d4b0c4c1a7834512b21a944a6467b990e254c6ae893f01660e045f489430092051c04b8ecd1296059c49e805d0cf630c42bd860906063b46189805698632fa44a180a3044208644ad8c31128919ee33d895517d2250c04b84991a5e25626aecbe91aba250a33dcbe9128619ec49f8d5d82c23afa33dc3e5190e254c18d838117d2250c02481470166115c08a8d5d0b2a1644306863d05fe0c0c6798419001a15ec109867a990f)))) (q (q (ReplayFast.packedGroup 6 0xe1c6a140c981920e5a356c381186119be0608c1a849703241254657822638ea308c3e11a550dce0998e32825f059409740bd817a0dca07fc31501fd183e00b8bac8aa33544715452d81723292276c52d0a6621fa255c0b91ac10fb60a88e68878b0c6466c43b78a3e149c33742ef8466074214ac29504b5066e0cd82ef108d066e0cd888510ea0edc3998875078a21d4080819b110a10ec1f6829d051220da1e2c3c710d10ede1ff8732865313cc4db42ef9a6e066c6c38884856f135c68a42b582c62ec20b9c1730cc9066e43a82b50f4a066c21a87330c5e21a215acc1711220adc4468e0510aa066c21a84d1056a0e941778291108d0bbe6c08249199a1aba15ac2b508da0bbc3188dc310d10bbe43a8869078e1ccc1f88bc103350ade15a8c171122066c21a8d3b0d5a18cc15b83a508da0fc420e886910ea350442a42b7833610d427984bf177d0ad660b8891030e211c15a8535053234d444642b5830e305c4488ce903350ac627986571a75096e12d862883370ac40cd8e4311210ac64a6819b856e0fc439982b5083a21a443a8855078e0ca40cd8def10b9066e43a8847078e0cac0cd87a5052e251a0cdc875078e0cac3d288550526066c3fd8889098e0ac20cdc875078e0cac3d2828d052620dc3fd8297048e0bbc279819b111a008400b81bd1cad0bbe2a883c50a21066e36f84ed09e6223429a8d5308ea134c72b82eb05de12b40cd8026865714c42554329856e107442a887510d20fc415a83b709a219e4308832b06520b5416d82fd1112354c44643b7856e107442a84d110ea21a41f882b5126e183c3138bbb10ba0edc02b49378a1a13b4279888d06560ca416d82fb1b36222215bc733056a0adc4238e7b0f4a24dc448886901f203a44a589fb018625124a5c3f910e925164a28e0500ad24de399894b126e32c24a5c94b129b133c448494b896a150429a84bf11190ade15682b7096a133c448894984e2152215bc949056a0ada4a4c17108cd0ade12482b6856b21a41d282b508c9251644684f909e6280a24fc46f093d0ad6399894510ba21d41f88531078e0ad425587a4856b0e9423489490ff60e942348187108e091c0b88531051a20dc14b82b492932e546a24947851a20da4a2c3f10752215420e8caf112124de20188749203214c49f883a91bb2ba44c981f916011dc627884f3126d0e5e1cb83c28ecb01b45b98204880b10143b888dd0eca10044804119820204624a1c4bf1b4509e65608279158925062988cbc927f0a6469a4261836e098249ec25b0a3924ee33c8659093d246601782df1cb601c2130c5330d3e152c32d85d504c2120a3d7c0eb10310a9e11b816f054d1cde0a58180854f0a44153470b822e2ff237bc0e701d61eba252c4a51b6d0e2e1768490840f0e2c103406b80d607e44be46a599220c2220bce051a35023e385808f01d203b4398408f8ed2039c43340838172020a045c4170c6e184c30285b305fe023c04581808d470e3422983e105fe39f420b4693822e318c5d18bfc8d030e24673467b814633d2095c0d50255046607381191bfa342a337cc91061918f601780ab026a338c09045f7807601522d2ccb70919154e1d5850c89eb0b7424044ab81d232f222fc0e901d61e7a222c4450f8a039c430444581d203ac3ce437d87220dbc1af436180d20e6c6564225844a261c4bc81f713010c1e48c843b124d05760ae8ddc86030a44144812885a30954349426d84da0f8c2a942ab85322c22152c16f0895056e1c1815b0aed08b6058822c8543282409a8960849f0a6414e8736844f0e0c0578367084a04842d285a30c3215c41aa800700e108961128ae503f62a72112c1fd03f22a52110c0b31915081e1628ce483e702640e541c788be14920a3c3131749027e22e8b8c803b08ac053400d83e6124c112800d038e251a006c225003a256c00689591a06051c1038953072e027a103c00d1d2107ce00689590442081c4a7800d12b207cc4a18499038e07644a341c7840e253c00e895b001a25646818b85127e051c048822b038e254c053895119e60e0418e83a3058e255c18084550c12187c1d78c4f19dd08960068959044303040618e9e840f00344ac801d12b630b44a3820701863a4a103c01d12b630b44a383a1001a25646818147013f029c11a8ed2803b00344ac801d092612544a78ea501862e0200ec00d12b200744a18e990442254c00e894301863a6c4a38207128a027c4a4893b04d2252c1148c06840f0894103401d803a07ce00689591aee2964756401d83e6253c1c7800d12b208844a98b7f129a0c6416183010c12012c2768b85127e00740a384af044e042449d8c131ca62f5c0a58947128a252c7648eb4844f13b400681f3095e394c113422d842e15ea113c00d12b208844a98b7f128207cc4a7838f129a0c6416183010c0e16f40618d03028e25147568197186e089c1c88951049e07d40f441f383e60e4c4a98221801a3af20f9c00d12b2340c00e81f3128e07640ed8943128200ec0cd802705920b4472c41f39a06051c0608c391d6e30dc4a282291286027c6ae400d845a256c006894f03470cf4091cd2500360152006c22d12b607cc4a381a303ce254c6798b85127e088449d814b008e0e040ab8955069e00347308687176a25344a082a10af6182409181270cde250a150c05f128a) (ReplayFast.packedGroup 6 0x28a60ea8b8715e91f2e4a18e191a150e362c6860507d20e343e58d5e92db042c086801718a51c4e12182490e25257e4b68a2b145a257c65c8a2894cf2b7455e496d822a29ac4b68a67197229a237fc2490dfd2cee0528c329643394c6bb820c9503015c0618e36937b0c3c186809b137920a64058a8110512c7e2858b3a961b2b241c68ad09617277c4ed831513b92c26279808e95d734a41bb42cf98ea391c18682cf08592ba631a8d3a8d230ecc1768bfb06f5177629c86910ac617724b8c47312e12b9625f8ad789e62a7667d8df681fb10ec07e4a998a6214cc42643b7876e2f4c24440fd88b203f469d48a98a6214cc4324791903a03b43c845cf999e173c45447f9836e1fe254ac1b5036e1c42203c887080e21aa341c52f0d052a26278819a94ff34a42be89ad81860dea4c3cb7906ed0ed61da80768d3b030c03b45d7804a1a72136cb710bae09b21eec2dd07b924160ea8bbc8807100c482449f8972127a400c2ad1001215621a8854888b04c4222463d829218f24b9c2430ec9081612182049263142457f4073815e01ca456ca9f158a075457847858f0a37343f848a987fe2f3a2a8c1590aa1131e2638d1a8107020c4b9846c8f8700f45cb8e5e879709241e54625915a22941f988a884a712fc49840418082094a1e5c243101d0f261e487c307961f120e1cd190386250a1e4c3c9078e1f42137c6250bae09ba263c68f135a013a1e0c35107220f02240c4c7090119b66fd855c892f006403e42d785ae1d721d6c3ad092d192632486988bbb261c2ee866c91370a6444d4a05853223224fbc3f91489073605281cc93d32794521811114fd26b61dc846c91270a7414c889286f336b41bc499595d62abc0fd8994922702946d4489789e2244a1e0c0c307810a8600d802500d20a841af4879853a0a6444b475b853238823a7c11514611d2623f89548e8b20043a2406d80da081224cc9f7153227a224bc74907561d3a1d6c3ad07521d6a24ac495092e126459644959592125456a481b96722c8c1b589908d4b2b6456b831515b5129e25386a4831b0264050818c8f531ea45b58b0b0a122d8a34fc3e9165919f62698d148a2719f4289465b88760ac228bc2db090e365a241c531036a1574241832a890314c434f865b05b6120428b89ac89eb03a425b846f09e91e3e3c780ed1035201e28b83dc8d13382c43c453b885605a45f24537899e32bc29d868916e214da39ec77d07561d7a37fc243100d1bde37f86f70e79234e0e788c7803201523f7c1b7036a1fba380ca050e021e5245dc4f316811c263848dab1b0a234a307c0b3118d059e05988ba825b059c09644778046183a175c47705d5190e0aa864281ff02bc07f42b189920ac2035c23900d508860a78220918f0e0464048bb829e36423dac0611c8113062608e428e131ed4384817d0fc51dae5918b2b062a2ce229bc5370ed637b446348b985b60b643ac4879917622e23d4c8790f5128f670f86f084a7082c129496f94f629dc4b78a7114e628f45074307860e10e46cc42eb85d61222541c4751a620b246eb4a53813202941e0498d996e1222400c7e502ea05ec3be44298bee1a1c248440f81da2502205c0971bd1100e207840b0e450fde1fb87270806217a1fbc3f7081e1ca200ec3a30039062e0888800827b04f4214411982ee0ffc08c40a38136028c0c5498b94a626341b383651315263658f836b1319294e4c78b2f06d22c82380ca050e01293e03e8376948b0f1c19541c38386198a502c0ed01d21c8a4adca05135124ee2628e428ca713245b6425f84be341a241c6530a2e120a12fc95b0cbd03d612f80f48aa724ec2a9412d850a04b251ec3e91109037e06f8108946f0f1c4a0449d964e2b3c24e8b40946b072425f8d68938303444e04a0987020bfa503c42306b527062118120936f0fa451049ab95461274556498789de14324c0c3f707b114ae52783e916b906a62958287035125e617684888ceb250c33a850e891b13642a0851f09191a5634a826e9103146444048798a0a142c586485d80ca362a209c41310ba21e24bac975131e02d44c14975815a02bc57c4961932204e453e495b8b9207924acca8908ae2d9a0fbc1f712e9255e1648333148925561b5802f062a0b0c0938e7705c121d643a812692a7321408244e789e2139a4a8c38f060501ce1bf8367075e3094039494d858625324a7c3e511092536025838f17ed252e1eb86a291770f2c45d43d194720f4451342e387ae00cc17143d387c228d2150c52b07a60a821e8c509147d0a861e88026838300ec0e084751cb1089e5078a09146e258451e82a10292089a4a3c381070a0dfc5ab49458a0e2be249bc46d02c61192448c89102920544506489194a6281a446c53301da352a444c39d06b9221635688759946326a434c0671af90a0e0b382831d15217621e886e90ab21545418451150d07ce0f9805290ab114c543484782021e6a41bcb4517de2b4a3fdc9c100191ea65b28507160d19761518b128b73093457c41e18b72078227ac2dd0cba13d234bc6971b191e961ce8d1e84c31324130473384923712387caa715f6075456746df853a1ea2222c4450ec603b4395421f843e39cc07480e710d5087e3b6870f01da1cd210dc9d914de04445184107843e086c56040dd81ba041a0abc0b302ad183e010860e872f)) (q (ReplayFast.packedGroup 6 0x2b04150861f0c3a182430a856d01c62b2c16383671c6a1a041aa83e914b6108c50b8285025d038e0618acd015202642818d5515160674346823103ea0a1407180748a070d8c1b5850285431d240618acd0152026c1d7850b06c60d9c56982a11595140e56382cb111112862848ad485a7222456a42a185a6222428184a10541128e6ed8ac681772b442c080bb1596128c09640e3826a296a05dc0c3159a0e0c05d861d0c2a15b4071812d81822b0a071c0c3159a08541088ac5158202dc4bd80e312ae2b1a071cd6d18d6108c2128131025a296a05dc74901862b3405483af06ce0d944bd8ac701762b0c10b80e28b0316043f4c0b712f5128e0618acd0a12142c56a84a315a516060618acd15a20e0c3a480a90136016c4b68a17008e05642bb85810c3617ac1d7836306d60d9c5638acb16fa108c22083e3065f0cbc56747e5817e297a3deccd714b5038e2858ad501c62b4a3a4c0c3159a026c1898749159e0c8418d8ac718462b223ddc047142d1e464e585bf15951d260618acd01361d243dd8ad306461e423ddc7490626048c3b8c77115a91e461978ac68f1b04e45ef88e48ee3030c56680c10e9f142456147498626030c5668ac9062a1a1c563474581862b3404d836306ce376c56545bf826204d452d80d50b7d1c0652d869f99ae285a12fc243036a132412f4219836e086234ac24718c9177e29a84208b8b1c043a587bb01ce21322d2c7e50e8912c614b85de890b1214258888e890b121414688ae89ff14c46c444b18fd209542584485911e14cc27f426584ca36cc2e984850c56201a102cdd1036617442e3820489ff0a743b886a6896326bc48a44ad96861a7c51f4245887634e46de41e3885633420d7c57107120184055806f012605fc0d781e3048a2dd2244c52f1151110e211844288f7109432144758f221ff222fcaad160207f44c94417882e39ac4164417836e222a184c16f045d0c0612081b318c909d612a81c90d2a3742135c47509a614d46eb8bd5014a08d41848d9a84371734313826a837706ec42741dd897e090c0e481dd1ba106ee0dd821b052222ca0ddc8db0f7a06ec47480ed0f9623aa135c2630a36370210dc8eb037623a42778533097e38520f2c1c90df106ee0dd88e704c2213a0e2c24303c906ee0dd88131bc6213a0ddc1bb09a6086a0ddc475038a122c24481bb035a213c68288ed0a6a2dbc54141b9836e37840dc85c48433092463241c591d6213c0e2821916da239a10cc2190437305c476421988ea14d46cd84d31caa354c2a084ad17aa029419741c5843222cc475884f096a133c26488ed11ce14d423a84ad04aa071410d829d0512228a10dca3d04d50866124884f0a6637220f2c1b303ca316c60441c18492090c40541bd817e15ca0d2cad907c6287206cc04b00c20e1c2bd402181b2008413a40d997ba05c44c481a5193231a45898b0f005e0dac06c821b13b235642b786090bfe3924189834f06762c6458882c30b49036664c8b131a3600e41a7804f163203040de4021804203640d2c1a5162a045c60a89d881b300840e080c316262f7406c80c11c5a262454f8c69161e326c1b5856f0bfe086468d834f06762c6458882c30f190866010817112da086a0e0c02117ba262406c8a9f00ae013c01e8039161e276408b8b15193234bc19d8b1316322c441618e5c81b3008462b803b009e030c06c8b13037b142c57841a58e9e2c5206cc03b009e030c2fb802117ba0364515833d09522c544c48b13161e32e458840d9976a2c62010c02101b200ec72885f7009e026404d81a509ae14d419984fe834b17dc26b85350a8217dc26b8e510a6a0cec258847b03810366010845f12da03640de81a51c0a015c02a80990032072c18041a584e220044b680d9037a117c6348021096a3794148828f12ed0366400896d0042117c25a8c691bca326429a849317ba105c68d8bf319120cec04c80d9096211ec10c820d11aa1d24743882881b314d40d280d901f520a6414847f03b62c0a3a4c985132a2bbc576874912fd200622f84b500421fbe29a854088bf008422f84d70a7e28b222fc02109262f744cb8ab708be2c140fe8a2b0fde2d2419d8d648fdf2f744cb8c9918d22d2c43a8b4688bf2f744cb802102e2322406089e913ca015c02781170272381400b8b4d1932043c5a58b4f19ae11540a2845f0f8d169609384b705c10c060eb89cd02222862026c7ef108a06cc405402180420a441384021804205c4180853f1932107402b809700aa005c0848d1b04e20a3c026430192da03e44d1402181f22004138828f01f209c401085a5007625b40de853f007a12444bb404d807600f400d801917ba026404b809b018201341858289060210a40f6896909f623522d2c17117ba013c04a80970212268c14783010a7e31a44b485a5131a06fa2d2c5a509f606f64e28111142100865ee8021002e013c02a80990182030c1478289037a07b4400853f18d225b419d849111aa25de27d8177110123565598a93156225dc5088aaf151e261407f480192da268a3f2c7e5100205dc46a4a2d80ae015468d8097002e04244d1c9a3022204544f149a39346045c5204a2b969a045c08a89e5182a290a358c819036621922efc53309e2139c31c86990d56177c2aa842504f919461f9843b078e36f470386ab0d62189c3288df919fd) (q (ReplayFast.packedGroup 6 0x164c227856d0b0a16cc6ac80ef06c60da4563803d06820bcc1de82c115a206bc0094193872200041a583be8307000c4e58133019e00545678bfd02ce2b1a08fc00117e20e4400189cb0b42047c0c18ac3187208a413c41838006272c06781490b420484211800117e2060c56a819317662b220c9c14900ba012c1c7822c830700541158237158604b45624167859600f41a08d5a82bb000c50b89cb019e00545bf8ac717fa160c2c68569026b3ac4564412d816230fa095c6111bea2ff2094c3e90d3d03d60008e9d01ea0416000833b00ad03de694897a81eb2b1c5668acf0642000c4e583d7002a1d2c19e8ad301c71524267876c81c304b456940df80023a72049c36306e2024c1d740dd82961cdc1f280750b5d035e1998c7081a72dfc56340c596fe2b3205dc3fd080d025610780a680eb18142c682ff00220412016c45708a2297c5dc8ad0802b00545668c99002a2b340168a5f00ea11845688acf16fe2b1c002834d066e2b4c56486110c0e17f43478c4b13960c7c5454075805a297c03a868f139501d60168a5f159e044c50b800102be34f200acbdd002900be2828ad4802b00545638001189d00560008ed112f601d400a8017007600e454589cb01762b4c23f80051ce20dac017802d14be025406280d3159217fc19d82e707ae2b3a069c36b015e00b452f856f0c3e31ac1d78131026e113c0ae8a5a818b0dac017802d14be0bec161895505c212542fd80c50c0a2b4435683e901a330bc50b40bb8002015c1a7833d159e32e456440b98b2e046a04ac38507062b540628ad0805b00040168a1702222fcc4e540758002013a022c36b123100b666b80010006272c08b802d159d00fe000802d982231a45638a5b139604cc0878ad1000a0c4c1a5833b159a2c34059845500ee001e5ee897a800b000402b400397e600063f4800515a202fc52f80c3159a11541c187490152016c01f83af0c3a186c310856d0b6a000c0b38071000200b41108a8b18ae2b0c11d80748007001c4e580bf14be000c04b8131026a03da01fc0c3159a0dac3a28ac6800f030c566800515a202fc52f845507061d24054802b027201dc5638745175201c2001c423000e011452d800312f604d43f240038006108c0228a5b000e04c405c8a5f0266272c06b803e808b1fa400180070262038404b8129017e297c09c89cb007203d2003c7e5016e25ec0618acd000a2b441c180030e9202a422a814f008a2b1406e8a1700ee2b1c04a84410c8a17ac2c885b711ca06044e58115000e2b3a04ac00515a2026c1f483e3065e2b2203bc36b175231aa022c00515a2153466e8ad4800b011405f8a5f000602dc4bd8005026a04e452d89cb01c2034a002c005158e030c56680b712f6011400180bf14be038c635856b0b3a01dc06e828318a2285c4e08a5a80ef030c56680b712f600145638c6b0ae216d40608ac3008a000c05f8a5f01c6149c29180a9012e2b1415f82af0f6205fc06f8101142d01160028ac7000602fc52f80e30e92030c56680a90262011452d80c1016e2b0c4bd802f06d631ac03b85710b6a142456a82a7158a0afc15782150dd2060c45883cf08ae0e04567833b159101160988005158e000c05f8a5f01c6149c29180c3159a02a404b80c1016e2b0c4bd802f06d631ac05d85710b6a142456a82a7158a0abc10a8183074e037c3dd8664800f0d1468d4005800a31a45674005816e25ec0608ac3000602fc52f80e30e92030c56680a9012e115c0228131026a001c52d8acb01763a2c1bf807304ee0a1c00080050afe2b02022c0d1016e25ec00180bf14be038c0618acd18c616dc3118045012a0b241658ac915960d9c307404581862b3406880bf14be000c0718c630b6215b422b80b712f6030456180a917c601c4022836705962b2a071c14d02962b1406e8a16812b02dc4bd80030a4614a404a802d00562a2c4e580d70341034605f8a5f0006149c2918097022a037c50b40078272001a022c003013202540fa81fd03f22a2c560819f008a09740f640bb8006149c2918529013207d40fc81a91581024e1bf8aca800f16fc4e5400381862b340018ac901822b0c284850b15aa068c5694003816e25ec02d80bf14be03045618003159e02ec0618acd0152038c563800706c60d9c56582cb1cce078c2118a5b026a05240498121019603440878a1681270e0402584570b46167404985af047e060a003c0c3159a0e0405f8a5f016e25ec0018acf01761d2404b860f0c3e187430486150ada35644e5812b000e0bfc1f28bdb142d04ae05b897b017e297c6ac89cb0152025c038819d026204d421180f78256296a071c0bf14be02dc4bd80c3159a02a41b5802f0c1e187c30e86090bfe15b471c8e1700e2285c4e581310325000e05d80e3159202dc4bd8c69158e030c566836b0005034e01c80f6800702fc52f80c3159a0e043a480a9012e102c628844f08460ebc30e859f0c2a15b40ce83971ab2000c56589cb085616fc0698a5b112204820cec0a9012e356403883970f2104b62858ac281c704b405d80c3159a026c0ce8339094e31d205dc0e3017506762858ad281c72b440618acd08aa1f9205dcad101762b2405b897b0fca016c02580c3159a0e0c3a480a90136038c110861b075e0d8c1b3836b09462b2a071c77101862b341c1874901822b0c10a8211158a) (ReplayFast.packedGroup 6 0x1c40a7845503020ebc099861f14b6182409486ac80fb01e41b78acd00162b1c18a8381000e297c05983630006272c00a839b06b22b44038814f08aa06041d781310266186c52d838d1b3e285a03cc08105263282038c00500f216bc038801500162b1c2d9860915a2001c52f800500061ab4094838d007f00fc50b407180162b1c1898315174a2b22003c007000a000c4e5807114b604dc03dcc99002101c602d800b158e001400189cb002a327450b80cd038e2b440ac8071018e083c03d8ac9161a357c1f4859517da18340568c7f15860c646b38ad280f70cd40024071800a327450b81c715a2000c4e580cd00162b1c00a8acd00e201e60b08ac880e30c541c0802f9abe0fa42ca860d18fd002e00280031396002c4bd802f002204e45ca8a5e805f064c002400b801600146658343067e2b34569839d005d002e1b88dda800b01c44bd803700f60014563837106663322002c07d026201ec16683990016296c0028ad102aa000c4e580cf00e225ec567801517fa160c2ce812108460d6c1b78acd0d2601e203ec07b00e225ec01b800100fe0dbc07a407b80e225ec01b800515a22b3c00189cb00022b241f0807b00fe0d8c1b78371159a2b1c3568e771c2d01ee0028ad1159e2b241f08b0d0006272c0058a5b019e01c44bd8015026204ac563837102ce2b340a384510376190c1a3842315a61e9424a84af0ee90016042807112f60dc4563836f159a0d8c5678003139600145648e170bfe187c3078079989a297a002c08500e225ec002807906e20dbc166807b159a01f419e8c491a4a1284561407d8006272c5458acf158e0f5c56984910a9211fc267891080f70214038897b000a01ec1b78acd0002300433980e0800b000c4e58acf00e225ec0428371158e0f5c019836f159a0c841b1800b14b6033c00a8001006e01f40988bfd0b16180c173847d037e000c038897b010a0dc456380011396002c52d80cf06c60dbc566803700fa04c400a8acf17fa00cc19083d70b16180c70b8ac905ce2a2c23f8ad3067a0012042c0850036379a042ce45158e0e6c00189cb0016296c067807112f62b3c00a800100fe04c45fe85830b3a021452f835f08ee108c090815101a1021600189cb159e002c52d80cf002a2ff42c381490d262b3408f816d02b9002e0058ad1010a04c40cf408581c62b34567807112f6002c568839b085634845638003139600540428a17019a2ff42c186051c723a54564408580162b4406d810e808b17fc30f860e8017038c566807112f62b3c1a98003139600542288085010e050452f814f011602cc0c085b30b5e164432b8a1702ca002c5638371028e01141ae400b8166114400a814f030216cc2c385af00d20d4c00189cb00020c8438580090016011404a8220810f0214038897b01c62b345678451086a000c4e58ca106e22b1c1eb84650f8d0216038897b01c62b3456784510706000c4e58015026232841b18371158e00cc1eb8321010a0ebc30f85ff0c260b9c49d841a810b038c5668acf00e225ec098835319420dc456383210006272c019836317f611441c1811d002a021c04280b3016a297c56181350412300450b8ac115160f8c0cb8551079a04f2071c07112f600041c8836f01c604c471740e3800201c44bd836f072238bc038897b01c62b441b78391159e050452f835d0117114c00189cb002a0b0416582cd158e2b241eb831707c2022a071c42b06f901c65678003139600ac0718a5f015604e4038801115a2052c52d842b088e2b1c1eb812f142e062c2278448825f10ac0978e308297038c52f807115a2000c4e5813900222b3c0ae816d023e161c0c1411f8b66047a071c0e3059a2dec07180df158e0e64567800313962b34008836b026204dc52d8135142e052c74a8ad0829702bc1c183e30295038e0718004833b2e3c56840e3959e000c4e58015062606740b3834d158e2b4c1eb80e2833b2b245678003139600545668011026204dc52d8135142e06842928ad108a206720d0c00313960054227819d15a2067e2158d83004619aa0cec3e5019a0e040ac838d12a618dc2608418826b38c42328b9880e3000c4e58acf002a02ac0a7813908a600440c081670b662b1c3048611026901163028acb07320e745648ad507c213cc4a840118006272c022801080b3033c3de40118022000474e8acd00b20044165807106c600f4179834715a614141694071959a2b241c08011033a2b3c02c8147015e000c4e5802b002a0004038856f0aea18242c3862301e20ebc307845107e6297c568830306c206ec1a38ad30a1612541158ac2828f0c6c0a38ac880b306740088acd015e000c4e5802b002a0004565836700e215bc2c380f1033e0c4c02c419f8022000c4e5802b159a2b3c5658367015e01c42ba862306fe00041d783f31a7e3a74564419d98d200465668ac700220c540d04011959a2b1c635856f0b0e005400189cb005600441ea819d01de067c0d0c0f51591067e635856f0bfe18242b5836b00b6012c161812705c2155c0d884b704b21a0a0cec0031396011606680cf0e010046635856f0b0e02bc0158045002203c20c9c36d0325052e02d80031396005400080cd02b22fb4715820f0b1e21742b68d5914bd04be146812e8027052c00189cb019a011c09c80ab0056018400a8001127223943c6858f0b22))))) (q (q (q (ReplayFast.packedGroup 6 0xb1c0038009159a1154059838906ca0ebc30f801d0c122822004c00f0696005400189cb000a2b2c003814f16fe2b1c004844f001625ec6b7800e80170da463d4009801e00240028acb0006272c0038389029e018400083bb07860d8c1c98ac90096002c2bc856d1ab235bc4bd400f959e2dfc56380051596000c4e580070026296c007800515962dfc56380070006272c1eb82c5002a0c4c19b86a31591003e66b800e8027033c09984250e16355c1b94009800e00040048013003a39bc564401d800e000c1f0812907d200fc5674013866e0d2c56483e1159d00260028acb16fe2b1c16280070006272c00a800906260cdc1a58ac912962b3a004c009142e000c4e580590012285c0098ac317122a2c046808916fe2b1c003814f000a2b2c00189cb002a000400e8ac1020e08740cb8ac515aa1ed462e80c90b6a0194031844f12ca060200ec009142e004c561820f16fe2b1c00380051596000c4e5801500ce007456a8223158a05ac6238ac9005e04ac5678d6f12f6359c1b48ad31ab2328c1e2402f8006272c09881391cfe25ea00ec0051596001c1c48003139602440648165089e296c099847a8027000410a8211042e2b145608ad500ce3172004c00515962dfc5638007002625ec6948003139603340028acb071200541898337005e2b22003cad1000e00145658009070e2b241bf8acd066e31c4563800f02da39b4633400f8006272c56783d7000a2b2c00a8a17019a34a403c897a8013001c5688009001e0074566400f81a6003c56a8007159e00241898317064a2b240918ad28013003c56a8045158a2b4400080530012010410a8107158621a4646800313962b440078ad500020114562805300120104083886902d2296c09980cf02da285c0a68007159e005456684570d26037456380d7159100260038acf15a2001456580031396011c004804b142e2b240378acd01ae2b1c1eb836500f901be0258ac9159e000c4e5832d066e2b1c1eb86ec80a7001c56780031396005405980ab01622b344bd8ac3138e2b4c6478b7f15161244563847f07ae1d9a020cad1001e2b541d18045158a05340038acf000a2b2c030800313960054000857b0af215dc2ff856d0b5e01bc4bd8063006e0104098813300fe296c1b18169014e08ac56182af030a113c22b8053159a2de41a08ac91c2e2b1a020c14d000a2b2c03085790ada15dc2d7806f12f615ec2ff801517fe04b4631844f15862b3406489c706822b4c0208ac680df053400189cb002a04e4008806f025a05fc0fa8ac3055a092a007c00f158e02144bd8b7f002102160078ac7000e2b44042801d010d02160078ac7008a2b141118007159e2b4406b8ac900960214043cacd0d360a4c05e4085829a00145658061002a000405984570a2a2ffc31180718262024c652400f800e2b3c0028acb0006272c00a83d7001e011c004804b142e2b2403c897b00e201f41b28acd066e1bb203ec00515960b1400189cb0066005416f85fb0c0217e42c4835501e2108c09881331b3e296a03cc36918e5003e0028acb00c20114562814d0446000c4e5800f00e225ec05583691cf215e2038c3131a51003e0038acf008a2b1400189cb07ae0b5400780b3015602c4566897b1586271c56980410bf618141e28ac9066e2e2454584911d1101060028acb058a000c4e583d700660b8c16f847f06c60104545400f800a2b2c030814d04460b1400189cb07ae00cc00a857b0af232ac2c385ff0b7a16bc16f836306d225ec01b8ca1010204c40fa812d17fa2b0c0078cf103d22b02022c0031396001c5678071158e0f5c568800515960054000804515aa2e74641897b00ca0da463980cf14b5011600189cb00e22b1c0198ad102de00040228395045e2b040b880051596087403c8c4500ca018c52d814512ce25ec35a8369079d01e60028acb158213945638001158601e41a68bf51516336c2e08619187a081a03ccac30a0e2b4a038cb7f008b00444bd8007159e2b3456880051596000c4e58071159201f45638365008a01e203ecacd00022b44008897b00c6320c56a850515a60d1c034407986ca385a038c00100c6320c56a816f073e029c114874e803b2b3c189832106362b1c6388ac8800f2b44003801d00d3004407b401d95a2001c000809e8023000c4e581390021002e05580f6800f0d141a58007069e2b1c5668ac915a6002c52d81691a06000428585051586007456a400b9a0600145658acd0166000c4e58033058e0e1c02580610002033c099801112f6142c282800b15862b54545822b190638fc56285fb02a6155c5608195041207ba005c0010a1614145618ad504563072003c00101ea0e7c22e8be0800b002c4bd800714be000c4e5813900223264002400b80162b240b080048017001c52f807906de2b341b180031396002c56380151272021452d805d019e05240998087011601c403e80690002083c053816f158a041c10a8ac30412125c0f7408b8006272c0038a5f010a296c0998149019e0174038807d00f20dbc566836300162b1c0348015000224e46a2828d010e083c053816f158a088c08381f115a9021e18a83810586012c05980330aee15ec32385830bf6182407782e1024e06c4336408580fa01c40b4842b089901c603c836f159a002c56383150702001c52f80b306c6000c4e5801515a2) (ReplayFast.packedGroup 6 0xbc25281d305de073c6bb8019057e0a3c0a187870f9a13dc46e40338a8a031c019804107f204040178e4d147500ce1488549171603b407581c9000212941778a59039e35dc00c82bf051e050c38680330df9031e14880c701da03ac38140c785221e6c062c0e9008102f608089a6816b06cc41040b383da0892058c95f14da28bc08889d6815f189c66083d90fa9029e16d874c813f14d47014095883a13644a44093982e1cea00ac4bf002902363aa8041012614cc046802d0ea619244a140938082194c03e408d982e1d5a03cc55d0bb601e46e4406789b2019c688408b8a3e25e2044ca591641021e01c84c6810b12fc2a9408188f218b203fc5330aba06cc204407d90a2237c67c875080f309544828cc480d301e4147806880f301f44214069982e221c544807f0a6a01e425a854107e20104437801d0a620f1c353832b053a01a43cf407995121fdc121807880ff220c25f8a8903361fdc4a186590cf237da03eca8900f901a6146806880fb007403dcdc31a1d01e628786771b86007203bcd2900ae1a1c4d64075848606cc0f08dd880d320d412a806880e30b6426581b7175501be075801c80d3229c00e8db90e71019618e89b880c702bc03b40598dee1e4a022c4f10489010e213843680830164021872f12761cd439380410e4a0b7426480631c0a1cc4279804480b31c8c021806e80a709245bb40438086014c20180650e69014e02987210492016439a8a8919d5016626c805900c5014e031806900a62954147871100ca381456b873080cb014c0324069982e1cd2021c07100d2010c032c06500821c9439183a914aa0ca2038c069008613640318e05083a1cc42798b6b039236dc56f40698086014e2688723097e018c702873080871cd42678cb10e69010639480530e6a0fdc02085390d16189c393893b0e5e0d8c021898105aa29fc26f405380c601a4391805300df1cbc3938e110901014e393806300d21c8c708872900a61cc427982fd00de01d416780710a7e13e45af40758e521cac2088ae907d501c63918729059e1cc417e84f309f22cb2037c72900d21c8c029873105fa12f427983b709f22d82034ce051a223654398843505621cbc26c806798960e2a032c0530e61018e3948a550e5a18e43558cd5033501661388b9080a71c8c39480530e4a29543938cc31775014e26982eb04d6395a023c4d30fdd011624f86550965010e39280411b420bb439880430bba066a021c2ed07fa0ecc5ee837a8083133425d84c50e461cc46d0872e807f1de4483840d11dd00d65488aa8806713dc22f4031892a20da007ca95001d00be0e48000805b134c214401d805a00741478816805b00bc484802d121a218c29986390aba198c5e289431b6a242c0d68e56805f22f414c88bd0e66218a016cc17121d00766f18862802b13bc12486748027040413a401199ae398c320842e80170cc45e94009801224ec005400f8e3e06cc397400b8016138418984db092607040df824d068e0d3419e8273152e2bcc57c8af5006a255409382c31306181c62f808080170704005824d04e62bfa005c4cf001309341e581bf082e09cc54b40078a6e0f2a002c85512b22a1a001c943119d000600480df000e2b3c0008acd001200145658003139600545638033058a0c841b283d705be342430084230c76002c19e8ad3099e106c227802c8017000c4e58ac7000a2b2c0008acd06ca001c56783d706422bac46c4007820a0022000cc9916fe002419b8393000e297c0008a1702be31f2000cacf158e002419b80010afa2a2c07b800313960334023800515960b14019800714be018400785590b1e002a007c00515960b141b4800313960f5c019801105ca03340038a5f002a06c4079800f0b05004600189cb000e297c2fd800f8b1a002e32b819c8013001c52f8c411592001c52f8001142e00241f483e515a22b3c62c813117ba01ec4bd40099592001456582c7070e285c004800f060a002c24984f880172b240028acb058e0e1c50b8009001e0c14005858f0c2a0d5c27b8ad4801700145658ac9142e00240078e3506260b1c1c38003139603340258061002a00046af83ed1cea2b4452d8ac50afa2a2c018800b06ae185c2ad8197180a2b02005c00100ca320c002800a801f000c4e580cd000a2b2c1638387002a0004303860b0c2a164c1ab8d5f07da39d45688a5b158a0194641800b980a345a004ca17000a2b2c564836300122b340058ac706d225ec00189cb019a00145658387000e297c00a8037194212ac5cf813114b62b3c0a8831707ca2ff403a85828017285c062800986c6000c4e580cd000a2b2c56482c70096001c52f8061002a00041b3836512f62b1c021852d035612ac0988a5b02a2002405a8ac3172a08241058acf15822a2c1f28baf032e3182004c1510006272c0668ac9000e297c0028acb0012163c2c8859f01b20484107842515a2058c65483a315aa085c10e8ac304122b02004c1510006272c564800714be005471583e5172a2b3a003c007001201a2003c00700122b3422a80b3000a2b2c1c4800313960c4c0058ac9001e2b1c01982c506ca0ebc30f833b0bfe3034567400f80160ccc564400b86260024008897b000e2b3422a80b3029e0014565801500020b1c0058ac7068a2b3c1f08a090c1618242da861f00e2318a005c0051596)) (q (ReplayFast.packedGroup 6 0x1d9c33f8768815b12d4524899916a22d64081805b07ce0fa422c85130c96193c11e80ad0a3a158c286849b129903c639e867f07561d72071c01300221a1c02a85f70abe3594202808d0032073c35283ad0abe3a1455d81d5160d03361f980fc819301a400e83c7019a24bc47e877d036e03ac06440cd819a1dec6bd82550202072413740dd897e0c1a069c33d1ac903465338a1307d22ae2067c0d118dd01c617880f900820234067807107ea27b445c82d680e31d640388766819f01043e481b70a2e01c43ac40b590a61a84470401380262a02052c08f039204045108a1d1436257465c8a1e8117122407c85990f9219b4047408792b6075c4e983e10349004e06780a50026119c21a846d077201d405a8e05010e1aa4148828f001f022c00780dd01e9033e009846d07721f0c05ec6a909190296009833708d9004e00987c318961232009c0751c0a02d405e80a5010e004c0208189030e312c0678e0f08c2022c0db87c90efe12fc4ad40cf8f862f740208075016a381400881e708ca022c0db80e30f92379c24c40bd814a381405e40139c0a004c05280bd81a20c441d88464814b006c5cb408383a2029471e401397ba381401980130112061c15e8075016a312c04584f90202020c0478b0903922892041c99f03aa2672009c18700660af403a80b51c0a004404181bf019e02f42cc86fd0026023a05ec0d301ba040405e83e11349033e0df80250117166404781e50f91009608080cf001a02f44cf83f903fa1fca008c07500660094020828f0022022c05a80f105221f0c0338a811c0a365468883b3086a0af41ba84f91c8e03cc07ac4fb0c5e3822079c0db0b32044c5848a1481e3021c008ce8717ba01d40088e63004a010403483ff05220ad4078809702d2013c02b896b0032027c0e78bd10f4503c60088c970816112c627839b06e9033e37e81b50f9100460678011004a01a414880f900ea00cc02083ff057610ec06b40cf852203e403a8025008201a41ff896d019e104c06bc9ff149a044454240cf80ea00cc020806907fe0af40c68c4b172e104c6968a66804b0a3c03a8025016a022c067829101e238146ca8d11076610d40c480dd01ae391c63b801b05d2293a06bc0f91c1e166425a80d681e3157c0128a4708d903760db84fb001e18bc35840cf804a019e0338076816b31047318466811706fc03385f6804b0a3c01280b5011606fa05ac025013e0a3c14880f1019e00cc6bb82b900ea0374342810d016a2ad454682691425033e01280f1013e0a3c1488e8700ea037406780b581b202d46da83f30ba21d9c38b8d790ed103c626c8cc6819f01d406d81b30dfa275c0ed8a0109b20a240674025851e0a447438075080a17dc74280ef01e2272404785c505fa072455c8025151903c60d986fd13ae075446989d281df011c06d80dd89f6003c08c851881b7272454d82430df903661fc83ff0039035e3e48b6d1841034e0d981b70f5e003a068c39f18ee135c5d040cf836606dc28c87ed14ae206205ac77d03ba1c7203ac0b50a6a150426b8077016a14d42a084b5019e01d426b81bb16da01c447c4075819e02d429a854109a612d412a8075051e2082067c29101f2033c05a85350a82135c0dd84d310e2217c70882db0d0e27b2067c2910f36034402040b581a60a4406780b5035a03bc0e486f910e21f5448f80e70f95034e067829101a61f5c439877511ee2474073825501b2240a05ac29101f202d2068c0e910bd02d601982bb0522033c077896d016a1f5c439891d01ce06dc06e40b585222f7406980cf01de25b405a879b10b621c407881c90112217c07484f501a226ca05ac29117ba033c077896d016a039c33f87d4816b037405a8089039226cc4e980d1822a2672067c0db09b2150428f848b0522036c07c84d901a606b41478ca70216034462580cf0f36217c3fa885b0a6225ca067c533019e1f5c47b89731045033e06781dd0f11033e07380ce81a30104068877481a7036c069808b89b2022c2a040d381a60a3c0df40d397ba0a44019828f01e203e407982bd01a6035c48e808f0ff606e2079c29101f20a3c07880b512da0a4406b8775011e0372078c8730fea35d443840d39046034c3fa40ef8eea1dcc25c80410eea03343b940e3808206dc3ae404980923992070c29d1469037e05881d501bb26c44e481151335036e06e804101be342c2e8866701b606ec2618da30eed037e06e82910ec103760dd80db01ba07243438057137a25b42af8099017e074435281170226283206ec0db03761a1c02b8d1b0abe02640e881c913a2274c19089ce81b70a4443987750fae34342e9856501ce06ec481840d0236157c0b8817708da246a06cc1b705ba099205ac1b70169035e0ee80d38cfe2082068c1dd0e31033e25f8a01135204544df40cd839211bc0db8d010cbe16ec0ef40c7946a0a741448832806700cc5c5802f039e074400c8e4e804b0c341878025039900ce06380331b2501b6121806c818f031c5c58866818f2e2c063887281930b7424383dc818f2e2c2a2852100660a443d1804101f2040431783f9134e10d421e8cd7085e21f2019c03317160a440474033818e00cc2a48b8b026200bc25282ef14b2073c6bb828900320afc1478143019213dc58d845f053a1ffa064c19b183e1e3c14e8e2c818f00cc5c585490522) (q (ReplayFast.packedGroup 6 0x14dc46880ad125502d605287b3049238043ef40b1814a373c03840a981ce03ac3e240a5814a02a443f87e1016202940548d9310fd02c607689068153133c05284ed1831029605480a511fe33e43b740a9814a14cc05487c50ec618fc68640a9878e00141f880a50d42103c38240a58f3a010443089f710d9017602e80b8813f0074383806881230c84016408d8a6e388a040c4f1126501f607485ce80930a6412a83c704c6172c2e9826d0c560f6a016c09f014a0244016807d04c206ec4268049078e14c441d8081051a20c404682950bb2159c2f0893d0d6609ec6a684e30335020641d8795011a05d40408d1280930a240248831011a096c2ec8627052202a2056c6390bde372a054cd130f29027e05680a9013d02b6249890104aa371c2ec86631c36250c45a40a9852624fc54c80a915ca1fc2054c0a9092612fc056853311e22a72056c08d102206ec6bd862d0baa0a443c240a99076077440140a7839200bc29f89d4814b06ec05a808c813f024400283f10376171451b8d93109900d601a8aac8127212c0344091982e024442b40798a6601e2048c8e303761a84009404b92fa012c0fb898281171abc2b184e8810f021c4398775120603ac5d3408784aa21ca039c1b7014d01c603888c100e620140ee883c80e70a2c03888c101c22252038c07100e601d626985351c3901ce45f8261107901c660b88c280db2e9c28d894080d717dc343848e80930a74418400f801e0122031c00f02b501860d9806c80bf05d43e8405d81d6086a02dc17b1855012e4be806b03f62a5a014cd6500ae02fc53e80c115fe030c59c80a91a522644595804b070201542fb8d1b0d0e00a455589e11646206c3b581fd12c20234031823d02e5011e60b8012808b011458f8b00808b14144a2403389e21faa012c3ab0089004e00987470522004c3a380250512024a012c21f19fa0102009c2491c021e02008c5310a95003e60b8011001e1b5c00986d300b60812008c013004a1b3c01280110026017402d86b902ea039c09d85ab0bea0aca012c047004a06b40d981b500c21b7472b85ad0386066a012c24100b6017c0ff85c70be60aaa008c0130022003c36086c5004a1b1a009c28b00e2018402f84eb0ce217a4009800f006501c6007828b0022017402d805f0d961b9c375827f0bce16ac379819a8027018402f8012808f1bec030805f196614cc37040338dc635fc36b401389d619a43578dec80230a4c00780110dae1b3c01286d880230a34009828d0021004e00986d70d9e00962988cbe8027018402d805f002603ac01286d10dc6080c2e1866109d61b9a009c05b00be1af435c86bb1afe17942e382028023017402f86d5034e1b92007c00f00ba016c00886d90d7e0a445e386c6802300141f8803300220a443614011800a0fc40198011000a0fc4019801301d633fc14886c8806700cc2d48bc50b4e011c0768c78808f010468986da8067017402d8cb5018a04fa012c5e31afd004e31685d51b49004614886b6801f003c14886cc801f1b8437a805d00b60be2002c005013e17dc1488005013e3a1403a896d17ba003c29a8541096a004c2028047002201c414780ef004a036a007c005013e346a002c291006602c4060804f003601d4009800501b202b405e8c4f0572340c6448be718ae0af44b68bdd0022003c06b8073066e079c33d8091011603240434073806601d4008801317ba25b400280d901620ae462b8be71912030462780ad017a013c00d800f00520af418980a5067a391c1888e8f13f230d40fa807301931f2404784b716d101ce00689fb1a4e01ca052c03300ea00440098bdd12da001406c80b10572315c5f38c890182313c05680bd009e006c00782bd01c636ba007c435019e33dc669800f014a280c0fa800d134e27ec4f689f313c6088c07f40b180ea004c00280d912da2f7400880b117e6013c62786a90032006c0e780c9019e33dc14882b5014a037c4e940c98162013c00c81cf003601d4009800501b202b43548c4f12da004453380d1019a01d4008801312da001406c80ad0162313c0278019039e1aa453380bd01a236bc25a843b0191034619b81e70a820f04290842d01ba14aa066ce8f019902c603a8013000a036405680990136030c05f840b1a46074405880d30522034403a8013000a03644b68bdd0022175c17b831106a2038e05284b51a4e0322069c0fb1ae6034626c87a881633a1c03a8013000a036469180c3016212a43d440b18132074403a8013000a03642058d23017e030c05680b1019b0cf43d440b1891a01d4009800501b2299c4b68bdd00220d4406880b1096a07540648a6108aa2b6a056c96d17ba1a1c02a8d1b00ae17dc742855f148e359400c840b0162035c0e780d103aa26dc0d24005802600440668005097e1cf2002c0ad0022004c06683a501c6010403a8005017a03c40644005813202fc2058d2303a200143be81c909e62b8205ecc4f0179033605680e314aa01d44b68013019a034c0798b6314960f8c1f28b6716b6033c2058dbe81e72dfc06180bc81a712fc3be876907e60802066c0cd097e13243bf40cd815a0104009801100ea0324066877f0ed21d7c0db82dd07e62afc5aa85d705ed033633f80cd0ecd02b6071831314aa010403a896d17ba004c00884b50952079c06984d90192095407880ad07e6) (ReplayFast.packedGroup 6 0xc15b807300d21e6c32d87a2801b000c002853f00e601a407c804108fa0d8c1f884c9001a1e6c1e3810100da10d47318bc3135218c431980e5015e193422d8bdd020e258c1a98449008618f4505406d92da000c020879b0202001429f807300d210ec528400d80061324002853f01f201cc1f8817701d226fc5ee896d06760d2c15a810307be00344fa89fd12b62212032c0770006010442f8799000a01cc03481770a5e0fc46704063940e04b2030c06f00d1016e21e84390fa5014e68a8002808f000424e8b2907c60f4a019c3e5010d004e0018005031e25bc38485a51c2638a460182b108a2226a008c06904c21f8a004c361000f02845e640038006001c00480ff0169002600180ef01ae0a3402380b0800f0364001c0090026000c00880cd000d00461458de3000614cc0688cc30021000e09880028027002407a8cfc802300240698105199e02e2004c2910005001e67e806d0115000e0298003011a032406d80f30a62152c2ea807f15c6033c03c80e6800702340298007000614c409440038a62152c2f486390d56373c00980bd00660a5c13e84b109ce155408e83530005001e00984f100f2001c0298531011a18e435586770022143c04a800900b602b406e8dbd1b421a4407e405b80a614c403c86390cee1aac00480070a22143c04a84b50bde004402d80df01c236f460782b3053605e4031400980f2002202dc079011a1a441c581ad111a02ea029c0110026023403880a901c613c4029807901a611c40328d8f1be6016c04a869100390046009801100e213c4029807901a6091c04680a91b1e04bc3b2405380e203c41248dba808f27dc02340118022004c278807a8023014c04680e7019201e406780110b92018406d4053811a14c42ae8bc500a6032457180da80c7153c21f80630c36049a046c28d011a03b429986a709e2004a076c0ed01b502ee0348d8f016205ec05d406d81ee01b203cc0d9026a01e40384135851a03646e780790191000e21a80028267263c52e813713bd03b66c7869916e237b400940cd817a03b406640bb80d203bc05d8ce0825b04b459741319b2602ce14880b300e603d2059ca4705123a1404a829101ea001469480550bee015c00c809917b20afc147853f01661bf2097c0d70366034a088ca39022229da096cb37084a2972095c4210bbe150a07fca8901fd04a606c8ced0169049e18983ae805b0c540164125863a00b2090c31b0059047e193802c82370c8c0164119863200b2087c2fd005904361fd802c800710c4001410b8866000a081c4c90905036614580d91b1e0a3c02980da81ff03fc00980d91b1e090c12f806516ea2a744b881ad096a351c081410797ba31a464c83768117305c0454065982e0192019cc170065041660b84748207305c24240ff982e389207ecc1704a503de60b862481eb305c10f40f3982e1e0a078cc171c4d03be60b887681cf305c45040e3982e23ca070cc1711f5037e60b86ee81bb305c3e040db982e212206ccc171071035e60b886a81a7305c40e40d1982e20aa067cc17101d033660b88a48193305c3dc40bd982e1eb205ccc17104902d660b87fc8163305c3d340ad982e1f62054cc170f9d004e60b819b04aa248c48b8db9002502960928002810313cc04040a384860924406409589a200b2045c8a519fa21aa039c41d0009019e1fa802c80cb004c03287e7122227dc49040658522235c14c8c0f126a17b45b886f080bf14cc70a405d907e01c46ff84fe80a323dc080875e80430084537400380060a440288003052620240288de31081014602e805100be21ec156807500ba21b443083c700ca00b40208401020221f417e83ef0c6a353a032c05d00be21ec028886105320ab443680410202302c04a806880bf0174544808b1a99017602e81b30d2a017602e881f00ba0a6412a805f0c521764699881480bf0174180871a80a3305c028405d8526000a028c003051a22ac0018293104e24b40e2887e807f0ea4016400380061c142228763014a1d0402080490edd005616d802c8007305c052805d000602c4420400380ba05d401f802d0006014470285610532005202ec05d00a21e2c01f802d000638143ee80a50f6613cc6ea405d807e00b400180511c0a029404a805d0fb61ecc3ee852f09e60a2c3d582970d4d01760528003007e00b4702805d108221f40ba82990d2d01762b080b080a302943f088d10ac221fa01fc05f00a2029401f884110fe05d420a85f0807f017c22280510626029403288d1007e241c0ba805c80cb1054168805f80a21e743f08415015214f43e2405180a2000c1898a8080a302b405283f10152014402f806502ea01c43448dc104ae18b444c85d504ce06cc145880880cb0fc405683c90f8a01cc3ed80651bde1efa032c0670005017e052805f1189014605280f9015a02a4028853f0626291c2af8d65137e01944dd4051862626d40518463172a01446b18b0a815b21b405288410f3a05d443080ad0b36344a056c861088a103408d40158d2e21f2001c0ad000601a405288c9002a24945028732802b02944648069016a36d40d68e571252005449340b5814a23242e685ef140a303a001c0ad014a02d4299807904c2232c05c88cd0c92000a05cc0a51cae06b44628db5119e172c5b88cd4816b029442084131a6d02b605284ed016a)))) (q (q (ReplayFast.packedGroup 6 0x164000801106c2251c4c581270012186a008c059000201f40f580b900a202ec0db89aa801f034c1844009853e003a003cbdd00be01ac0398009067a001c1a9806d006e0d3400b83470052305466b80af028a042c4b384430022016c0734029800e0d4c4c5802900fa13e401b83d107ca23d4130885a8013017c0358347069a0dec02f806b067a004c01f803700fa0a2c27c807f00fa0024032403f806e017c035834d002e0d1c0098059182a3134145807f115a034401f80a880db1484036406b802601647384013812a00ec009804e80d32c545888989161e253c518401380be0d1c0398d73069a0cf40d6807d03ea025c04d80b7017e348c056828b02120a4c236844b0025017e03e809500da137428f806a80b301f402c82ef14b2020c6db8e4b05160254032800916822a9c02f8b1480cb2cb45518b1100bf2a240db80bb00e634a2004c0091512017c54f81b7010234a202fc4f30171002658d8009147d016603e8088807f115c53883d7136900261f280ce800f00fc0038cf714a619ec0328b30800f00dc00e8059005200fc02f8017014e001c0008213016a102c0728b3300120e6c034844b02ae05b451f40b589f22d0a003c0b5000e08d45a140b580b20742053c017006e007402c8029007e142402f4085800e08cc58b406994f629d4003839b054a112c537816d141e0744134800080bf2bdc57e839b081633dc00480e5054a112c00b8a6516022bc40b6822302ae289a01fc029003a016401b83e1010e00fc02f801714a6327c6f5405f80ba114403484bf09e6017a01fc029006e0f8405a4029803a2bd4014803f002d01960618bf0807f00fc02cc077014d00fe5298c9f165a0d342838b2a80532bd400e850b0a122cac596807709f1007601b801d0776005c08f8121005203a40de806500b22bd422b803f04920212074c037003a0eec00b811f005204840488b1d15e6048c28480e8803b34a401b868701e203bc00e40f1974a261a077cd290242005c0618378803b00dc57a801d016b092402e409d87c2037a01bc03700fb02340364037806e2cf4205800701ca01f404e8e0c810301cc040409d8816001c04e8c97188605b40e88dde806f00dc27c8435016a08a4714403781de13e407981d315f6028c728820d006e03c404a40f395f6000438781d900762cfc078cb931c1903be27c88ba81db043c59340e99682024459240e788ae29ea072c00709f9019e523846a80b329e40908a72803b019c086801c800b001402c40a3800a028a071c0051125038600285a481bf001437f40dd800a324a06dc005038103660028b3a81af001461440038cfa000a069c00512250346002889a819f001443c40cd800a1bda064c0050e11031e5198002817b001436f40bb800a227205cc005113d02d60028d70809b001402640b3800a2e0a058c0050e7d02be0028190815b001415440a9800a1d6a053c5470005028620e8002812b1524001408d8a6a000a045c0050f6d01c60028070810b001445b407f800a0a8a03ec00504a101ee002818e80f300143a1407789ae000a03ac005049901ce26c800280df150c001406d8a8a000a01ec0030ae6026401e81f303a2134c17a40658ae6026c6114063800a09c202ec00500b901460028299105d010e02080e9108d00b60168798802f005c1458042802f001400b824f0cb9010e021801780ca29dc00b8b35022a045c51c8c1513bd005e00b805100ca31a4036811113be00e407d8da701f2013c06a809b076a102c03180a480db00140288bdd00ca29dc60a8cd713be0514099806102fa016200bc065002d0146001806500a2107400bcd1b00aa015c4ef8017012e042408840658006001405f868f1882291c625804f13be28e4552801902262cd420e834f05022ce40e581d70001014659a805113be305451c81150d1e29da028c117022629dc6208a388087001438985b8805b00b4002852f00e20a645e5402d800600140388299005a219403a8a3510cd00b60168043000a01c42b08766808700140018075000a01c412488971ba500b6002821900e100161488005051e364c0028de30df900963438c9900ae01544ed89df0136006c016830b13b900362808a070062262c0288226800b000c002800d00860104039806910b2019403e82910f2d0016001819b00ca010c0398069000a0fc401240658006003442d804300e601a40cd8065010e11cc277808480cb019416a804310be003442d82dd00dd01960018043000a0d2c001800500860d140018005008601cc034800d10b60eac036806516a61324037c4d510e101b600183f106860d245a84065818e021a021c68700060014021853f052203e420f80b300ca27bc6b28c9913ce04944f5406580060014021829101f2107c05980030a7e359464c806513ea046c4f84065823200b44fe404380060a4407c8005083e02cc34389db1aca32644ee802d13bd00361488003000a003403b804101f2019402184d9071629640cd806d10be1e6c04380e9097e029a036c003008201cc034806d0f32219c0bb84bf020207245318c41144501b6001804100e601a403687a309de1942036c003008200141f88a448087000c0208073008601a2032c00300ee01040398069001a3684021c87110ca01f43d0400d800601dc020800507e2019400680430206291414787f48087) (ReplayFast.packedGroup 4 0x2e003800901f2028401240058532033400280c500e1002600380a11932291c6948e8500ae31a42fb80551a3611a40a2837b013202b41498019051a14ec0f6898b0096038c0108714800f017c003834d0129001e03e8009000e002c03a801c80170024003800b003e2f24653803b118e009a005c009000e01d40058afb0e1e037c051808301d9002e00b8009001e0484048800b163a31d4033400b812a00240058a29007a0002007caa7024202445518bd315410026004809500e6004c21a84648013005c008800f0012004e00381bf00ea004c06d8a971a6e0132009c00700ea0ac40518a97036a1fe2007c00700ea020c007831117920cf4738400f87420e7c069800f002301cc04a400f806e001c0df8035009a220414c8451162d002600381bf006e01d422888811546027454b400780be01f402c800701ae02cc06e800900220a2c007401180be0cf404a400f8002003c06780b90062011c0398435056202ea007ca311b3a2c440198b1480132f7400380c101b2035c61c80dd00fa02cc11c8059000207d460a8cd7188204240a2896700460a2c05e831115ce29bc6ce89d91312022c055802b1c020662003c007089e017c035834d002e0d1c19e8073002607d45ee8975041a11b449b8465017e21a40078009188201a2004c01700be)) (q (ReplayFast.packedGroup 3 0x31b46d380990136102c06580d5014a073c34e800c8003000c002800900e601ec07c8053000227844da84bf01c10016005800f0006001c03d80f9000226d407080c909720d3c4f0400180f6023c04f81c900020bbc0e8800514de02c4042400f811a01bc03b800b8006002620f80068007001c050800901f2002c001800f002201042fb89c3036e01e43b980490ecd004600480f9001e2684008810105320172008c00f000e002c050812b001203e44ec80ad1a5d003e003800b014204ac25a800300121f24007802d0086005463480c6801f0864066400b800e0024005808f014200bc69481d31ca219bc025820d0df9) (q (ReplayFast.packedGroup 2 0x1600280071932005c5ee8c690006002400d800b069e34bc012837b0136024c1d6835d01d6262c6f880608017002400c81cf007639c2004c0071932005c0018055009e0d3c19d8099012e026c0e8844b0a0200c404384ad008a24c2002c0071932005c5ee8c690002000c68d80390d1e0d3c19d804f01f6) (ReplayFast.packedGroup 0 0x6312da001c001841f0002023403b806e80030004002829300e9))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok19198 : (runProg 6 (evenMask 217) (s19198,get4 s19198 0) p19198).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H4_R1.H2 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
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
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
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
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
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
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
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
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1024 := (m.upC 20 0 [21, 22, 16] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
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
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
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
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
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
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2685 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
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
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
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
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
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
  have Z3898 := (m.poolC true [13] [2, 4] 0 1 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4425 := (m.poolC true [31, 37] [2] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4473 := (m.poolC true [35, 41] [2] 0 0 (by decide))
  have Z4545 := (m.poolC true [37, 59] [2] 0 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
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
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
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
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 30, 34] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 30, 39] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h20 h27 h28 h30 h46 h54 h56 h63 h64 h68 h76 h84 h90 h91 h94 h106 h107 h117 h120 h127
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := (R u68 Z141 68)
  have u7 := Z300
  have u71 := Z301
  have u57 := Z2931
  have u121 := Z2932
  have u59 := (R u63 (R u57 (R u27 Z3031 27) 57) 63)
  have u62 := Z3177
  have u126 := Z3178
  have u125 := (R u126 (R u94 Z3199 94) 126)
  have u128 := (R u126 (R u94 Z3203 94) 126)
  have u122 := (R u126 (R u94 Z3206 94) 126)
  have u118 := (R u126 (R u94 Z3208 94) 126)
  have u110 := (R u126 (R u94 Z3209 94) 126)
  have u67 := (R u71 (R u68 (R u65 Z115 65) 68) 71)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have good : Claims4 f s19198 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z5229,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R (R Z1098 u30 30) u54 54),Z7168,(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,Z2251,Z3637⟩,⟨⟨Z296,(R Z5397 u90 90),Z296,Z296⟩,⟨(R (R Z1472 u30 30) u61 61),Z7475,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,(R Z2581 u54 54),Z3832⟩,⟨⟨(R u27 Z503 27),(R (R Z5754 u106 106) u107 107),(R u27 Z503 27),(R u27 Z503 27)⟩,⟨Z1788,(R Z7696 u28 28),Z1788,Z1788⟩,(R (R Z2876 u120 120) u127 127),(R Z4739 u76 76)⟩,⟨⟨Z780,Z6980,Z780,Z780⟩,(R u7 Z1984 7),Z3390,(R (R Z4899 u76 76) u117 117)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z5279 u107 107),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u7 Z1148 7),Z7223,(R u7 Z1148 7),(R u7 Z1148 7)⟩,(R (R (R Z2292 u76 76) u106 106) u107 107),Z3692⟩,⟨⟨(R u71 Z330 71),Z5519,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R Z1600 u91 91),(R Z7523 u28 28),(R Z1600 u91 91),(R Z1600 u91 91)⟩,Z2644,Z3877⟩,⟨⟨Z621,(R Z5805 u107 107),Z621,Z621⟩,⟨Z1829,(R Z7743 u28 28),Z1829,Z1829⟩,(R u121 Z2956 121),(R (R Z4786 u76 76) u90 90)⟩,⟨⟨(R u65 Z847 65),(R Z7043 u28 28),(R u65 Z847 65),(R u65 Z847 65)⟩,(R u71 Z2022 71),Z3445,(R Z4946 u90 90)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z5344 u90 90),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u20 Z1193 20),Z7261,(R u20 Z1193 20),(R u20 Z1193 20)⟩,Z2423,Z3737⟩,⟨⟨(R u71 (R u68 Z366 68) 71),(R Z5612 u106 106),(R u71 (R u68 Z366 68) 71),(R u71 (R u68 Z366 68) 71)⟩,⟨Z1659,(R Z7568 u28 28),Z1659,Z1659⟩,(R u20 Z2675 20),Z4055⟩,⟨⟨Z680,Z6887,Z680,Z680⟩,⟨(R u68 Z1857 68),(R Z7765 u28 28),(R u68 Z1857 68),(R u68 Z1857 68)⟩,(R (R Z3118 u122 122) u128 128),(R Z4830 u76 76)⟩,⟨⟨(R (R Z914 u84 84) u90 90),Z7084,(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,(R Z2080 u120 120),Z3525,Z5010⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z5374 u90 90) u106 106),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R (R Z1310 u28 28) u30 30),Z7419,(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,Z2489,Z3784⟩,⟨⟨(R u65 Z430 65),(R Z5667 u106 106),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1735,Z7632,Z1735,Z1735⟩,(R (R Z2718 u84 84) u120 120),(R Z4307 u90 90)⟩,⟨⟨(R u71 Z739 71),(R Z6907 u28 28),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R Z1923 u117 117),Z7832,(R Z1923 u117 117),(R Z1923 u117 117)⟩,Z3333,(R (R (R Z4859 u76 76) u106 106) u107 107)⟩,⟨⟨(R (R u20 (R Z996 u4 4) 20) u28 28),(R Z7135 u28 28),(R (R u20 (R Z996 u4 4) 20) u28 28),(R (R u20 (R Z996 u4 4) 20) u28 28)⟩,Z2194,Z3591,Z5034⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z5239,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1105,(R Z7178 u28 28),Z1105,Z1105⟩,Z2255,Z3645⟩,⟨⟨(R u7 Z305 7),(R (R Z5404 u90 90) u117 117),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u126 (R u94 Z1530 94) 126),Z7486,(R u126 (R u94 Z1530 94) 126),(R u126 (R u94 Z1530 94) 126)⟩,(R (R Z2607 u118 118) u122 122),Z3858⟩,⟨⟨(R (R (R Z541 u67 67) u76 76) u107 107),(R Z5768 u106 106),(R (R (R Z541 u67 67) u76 76) u107 107),(R (R (R Z541 u67 67) u76 76) u107 107)⟩,⟨(R (R Z1813 u67 67) u107 107),Z7727,(R (R Z1813 u67 67) u107 107),(R (R Z1813 u67 67) u107 107)⟩,(R u56 Z2888 56),(R Z4745 u76 76)⟩,⟨⟨Z804,(R Z6992 u28 28),Z804,Z804⟩,(R u7 Z1992 7),Z3417,(R Z4928 u107 107)⟩⟩,⟨⟨⟨Z35,Z5292,Z35,Z35⟩,⟨(R u71 Z1163 71),Z7240,(R u71 Z1163 71),(R u71 Z1163 71)⟩,(R (R Z2320 u46 46) u61 61),Z3710⟩,⟨⟨Z334,(R Z5557 u107 107),Z334,Z334⟩,⟨(R (R Z1604 u91 91) u127 127),(R Z7528 u28 28),(R (R Z1604 u91 91) u127 127),(R (R Z1604 u91 91) u127 127)⟩,Z2649,Z3881⟩,⟨⟨Z646,(R Z5819 u117 117),Z646,Z646⟩,⟨(R Z1843 u4 4),(R Z7751 u28 28),(R Z1843 u4 4),(R Z1843 u4 4)⟩,(R u121 Z2963 121),(R (R (R Z4790 u76 76) u90 90) u107 107)⟩,⟨⟨(R u65 Z854 65),Z7051,(R u65 Z854 65),(R u65 Z854 65)⟩,(R u56 Z2042 56),Z3454,Z4966⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z5350 u90 90),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u56 (R u20 Z1200 20) 56),Z7283,(R u56 (R u20 Z1200 20) 56),(R u56 (R u20 Z1200 20) 56)⟩,(R Z2451 u127 127),Z3757⟩,⟨⟨(R u71 Z370 71),Z5625,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u65 Z1689 65),(R Z7590 u28 28),(R u65 Z1689 65),(R u65 Z1689 65)⟩,(R u56 (R u20 Z2679 20) 56),(R Z4087 u107 107)⟩,⟨⟨(R u7 Z707 7),(R Z6891 u28 28),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1861,Z7780,Z1861,Z1861⟩,(R (R Z3123 u122 122) u128 128),(R Z4838 u76 76)⟩,⟨⟨(R u27 (R u20 Z926 20) 27),Z7091,(R u27 (R u20 Z926 20) 27),(R u27 (R u20 Z926 20) 27)⟩,(R u57 Z2089 57),Z3534,(R Z5015 u106 106)⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R (R (R Z5378 u90 90) u106 106) u117 117),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u27 Z1358 27),Z7437,(R u27 Z1358 27),(R u27 Z1358 27)⟩,(R (R Z2504 u110 110) u128 128),Z3801⟩,⟨⟨Z453,(R Z5675 u107 107),Z453,Z453⟩,⟨Z1739,(R Z7651 u28 28),Z1739,Z1739⟩,(R (R Z2741 u54 54) u61 61),Z4425⟩,⟨⟨(R u71 Z746 71),Z6923,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1931,Z7849,Z1931,Z1931⟩,Z3341,(R (R Z4863 u76 76) u106 106)⟩,⟨⟨Z1046,Z7146,Z1046,Z1046⟩,Z2207,Z3596,Z5049⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z5248 u106 106),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u7 Z1132 7),Z7206,(R u7 Z1132 7),(R u7 Z1132 7)⟩,Z2260,Z3654⟩,⟨⟨(R u7 Z316 7),(R (R Z5413 u90 90) u117 117),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u126 (R u94 Z1542 94) 126),(R Z7502 u28 28),(R u126 (R u94 Z1542 94) 126),(R u126 (R u94 Z1542 94) 126)⟩,(R (R Z2612 u118 118) u122 122),Z3862⟩,⟨⟨Z547,(R Z5777 u106 106),Z547,Z547⟩,⟨(R (R Z1817 u67 67) u107 107),(R Z7734 u28 28),(R (R Z1817 u67 67) u107 107),(R (R Z1817 u67 67) u107 107)⟩,(R (R u56 (R Z2902 u54 54) 56) u64 64),(R (R Z4768 u76 76) u90 90)⟩,⟨⟨(R Z809 u76 76),(R Z6999 u28 28),(R Z809 u76 76),(R Z809 u76 76)⟩,(R u71 Z2007 71),Z3425,Z4935⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z5328 u90 90),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u71 Z1171 71),(R Z7248 u28 28),(R u71 Z1171 71),(R u71 Z1171 71)⟩,(R (R Z2345 u110 110) u125 125),Z3718⟩,⟨⟨(R u7 Z342 7),Z5587,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z7532,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,Z2663,Z3885⟩,⟨⟨Z652,Z5845,Z652,Z652⟩,⟨Z1847,(R Z7756 u28 28),Z1847,Z1847⟩,(R u62 (R u57 Z2971 57) 62),(R (R Z4794 u76 76) u90 90)⟩,⟨⟨Z873,Z7068,Z873,Z873⟩,Z2061,Z3470,(R Z4982 u107 107)⟩⟩,⟨⟨⟨(R (R u68 (R Z189 u67 67) 68) u76 76),(R Z5357 u90 90),(R (R u68 (R Z189 u67 67) 68) u76 76),(R (R u68 (R Z189 u67 67) 68) u76 76)⟩,⟨(R (R Z1233 u84 84) u120 120),Z7290,(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,Z2459,Z3762⟩,⟨⟨(R u1 Z398 1),Z5630,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u65 Z1701 65),(R Z7594 u28 28),(R u65 Z1701 65),(R u65 Z1701 65)⟩,(R u56 (R u20 Z2685 20) 56),Z4199⟩,⟨⟨(R u7 Z716 7),Z6895,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1865,Z7808,Z1865,Z1865⟩,(R (R u63 (R (R Z3233 u59 59) u61 61) 63) u64 64),(R Z4843 u76 76)⟩,⟨⟨(R (R (R Z968 u67 67) u84 84) u91 91),Z7102,(R (R (R Z968 u67 67) u84 84) u91 91),(R (R (R Z968 u67 67) u84 84) u91 91)⟩,(R u121 Z2126 121),Z3568,(R Z5021 u107 107)⟩⟩,⟨⟨⟨Z269,(R (R Z5384 u90 90) u107 107),Z269,Z269⟩,⟨(R (R (R (R Z1441 u76 76) u84 84) u90 90) u91 91),(R Z7445 u28 28),(R (R (R (R Z1441 u76 76) u84 84) u90 90) u91 91),(R (R (R (R Z1441 u76 76) u84 84) u90 90) u91 91)⟩,(R u57 Z2512 57),Z3809⟩,⟨⟨Z462,(R Z5698 u117 117),Z462,Z462⟩,⟨(R Z1759 u106 106),(R Z7688 u28 28),(R Z1759 u106 106),(R Z1759 u106 106)⟩,(R u63 (R u56 Z2827 56) 63),(R Z4571 u106 106)⟩,⟨⟨Z758,Z6937,Z758,Z758⟩,Z1957,Z3376,(R (R Z4869 u76 76) u107 107)⟩,⟨⟨(R Z1073 u117 117),Z7153,(R Z1073 u117 117),(R Z1073 u117 117)⟩,Z2242,Z3616,(R Z5196 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z5271 u106 106),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u7 Z1141 7),Z7218,(R u7 Z1141 7),(R u7 Z1141 7)⟩,Z2267,Z3670⟩,⟨⟨(R u71 Z321 71),Z5513,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u63 (R u27 Z1560 27) 63),Z7513,(R u63 (R u27 Z1560 27) 63),(R u63 (R u27 Z1560 27) 63)⟩,Z2623,Z3873⟩,⟨⟨(R Z569 u28 28),(R Z5791 u107 107),(R Z569 u28 28),(R Z569 u28 28)⟩,⟨Z1821,(R Z7739 u28 28),Z1821,Z1821⟩,(R u57 Z2946 57),(R (R Z4775 u76 76) u107 107)⟩,⟨⟨(R u1 Z823 1),Z7027,(R u1 Z823 1),(R u1 Z823 1)⟩,(R u71 Z2016 71),Z3437,(R (R Z4942 u90 90) u106 106)⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R Z5338 u90 90),(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨Z1182,(R Z7252 u28 28),Z1182,Z1182⟩,(R u63 Z2404 63),Z3727⟩,⟨⟨(R u71 Z362 71),(R (R Z5608 u106 106) u107 107),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1637,Z7548,Z1637,Z1637⟩,(R u20 Z2670 20),(R Z3983 u76 76)⟩,⟨⟨Z663,(R Z6409 u28 28),Z663,Z663⟩,⟨Z1852,(R Z7761 u28 28),Z1852,Z1852⟩,(R (R Z3092 u59 59) u64 64),(R Z4819 u76 76)⟩,⟨⟨Z882,Z7075,Z882,Z882⟩,Z2074,Z3512,Z4989⟩⟩,⟨⟨⟨(R (R (R u68 Z193 68) u76 76) u84 84),(R (R Z5363 u90 90) u106 106),(R (R (R u68 Z193 68) u76 76) u84 84),(R (R (R u68 Z193 68) u76 76) u84 84)⟩,⟨(R u57 Z1244 57),Z7303,(R u57 Z1244 57),(R u57 Z1244 57)⟩,(R (R Z2475 u46 46) u64 64),Z3778⟩,⟨⟨(R u65 Z422 65),(R Z5653 u106 106),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1724,Z7614,Z1724,Z1724⟩,Z2706,(R (R Z4275 u90 90) u106 106)⟩,⟨⟨(R u7 Z723 7),Z6899,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1899,Z7823,Z1899,Z1899⟩,Z3319,(R (R Z4849 u76 76) u106 106)⟩,⟨⟨(R u20 Z977 20),(R Z7128 u28 28),(R u20 Z977 20),(R u20 Z977 20)⟩,(R Z2157 u46 46),Z3574,(R Z5027 u107 107)⟩⟩,⟨⟨⟨Z292,(R Z5390 u90 90),Z292,Z292⟩,⟨Z1461,(R Z7449 u28 28),Z1461,Z1461⟩,(R u121 Z2542 121),Z3828⟩,⟨⟨(R (R (R Z489 u76 76) u90 90) u106 106),(R (R Z5721 u107 107) u117 117),(R (R (R Z489 u76 76) u90 90) u106 106),(R (R (R Z489 u76 76) u90 90) u106 106)⟩,⟨(R Z1764 u106 106),(R Z7692 u28 28),(R Z1764 u106 106),(R Z1764 u106 106)⟩,(R (R (R Z2872 u117 117) u120 120) u127 127),(R Z4695 u117 117)⟩,⟨⟨Z772,Z6957,Z772,Z772⟩,(R (R Z1975 u110 110) u118 118),Z3384,(R Z4881 u76 76)⟩,⟨⟨Z1079,Z7159,Z1079,Z1079⟩,Z2246,Z3620,(R Z5203 u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z5235,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R (R Z1100 u30 30) u54 54),Z7169,(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,Z2252,Z3641⟩,⟨⟨Z297,(R Z5398 u90 90),Z297,Z297⟩,⟨Z1485,Z7481,Z1485,Z1485⟩,(R Z2582 u54 54),Z3833⟩,⟨⟨(R u27 Z512 27),(R (R Z5756 u106 106) u107 107),(R u27 Z512 27),(R u27 Z512 27)⟩,⟨Z1790,Z7697,Z1790,Z1790⟩,(R (R Z2877 u117 117) u127 127),(R (R Z4742 u76 76) u107 107)⟩,⟨⟨Z782,(R Z6982 u28 28),Z782,Z782⟩,(R u7 Z1986 7),Z3412,(R Z4921 u90 90)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z5280 u107 107),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u7 Z1149 7),Z7225,(R u7 Z1149 7),(R u7 Z1149 7)⟩,Z2295,Z3696⟩,⟨⟨(R u71 Z331 71),(R Z5523 u107 107),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R (R Z1601 u91 91) u127 127),(R Z7524 u28 28),(R (R Z1601 u91 91) u127 127),(R (R Z1601 u91 91) u127 127)⟩,Z2645,Z3878⟩,⟨⟨Z625,(R (R Z5812 u107 107) u117 117),Z625,Z625⟩,⟨Z1830,(R Z7746 u28 28),Z1830,Z1830⟩,(R u121 Z2957 121),(R (R Z4787 u76 76) u90 90)⟩,⟨⟨(R u65 Z849 65),Z7044,(R u65 Z849 65),(R u65 Z849 65)⟩,(R u71 Z2023 71),Z3446,(R Z4947 u90 90)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z5345 u90 90),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u56 (R u20 Z1195 20) 56),Z7263,(R u56 (R u20 Z1195 20) 56),(R u56 (R u20 Z1195 20) 56)⟩,(R (R Z2448 u107 107) u127 127),Z3752⟩,⟨⟨(R u71 (R u68 Z367 68) 71),(R Z5615 u106 106),(R u71 (R u68 Z367 68) 71),(R u71 (R u68 Z367 68) 71)⟩,⟨(R u1 Z1663 1),(R Z7578 u28 28),(R u1 Z1663 1),(R u1 Z1663 1)⟩,(R u20 Z2676 20),(R Z4059 u90 90)⟩,⟨⟨(R u94 Z692 94),Z6888,(R u94 Z692 94),(R u94 Z692 94)⟩,⟨Z1858,(R Z7767 u28 28),Z1858,Z1858⟩,(R (R Z3119 u122 122) u128 128),(R Z4832 u76 76)⟩,⟨⟨(R (R Z916 u84 84) u90 90),(R Z7085 u28 28),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,(R Z2081 u120 120),Z3527,(R (R Z5012 u106 106) u107 107)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z5375 u90 90) u106 106),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R (R Z1311 u28 28) u30 30),Z7421,(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,Z2498,Z3786⟩,⟨⟨Z436,(R Z5670 u106 106),Z436,Z436⟩,⟨Z1736,(R Z7633 u28 28),Z1736,Z1736⟩,Z2732,Z4371⟩,⟨⟨(R u71 Z740 71),Z6915,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1924,Z7844,Z1924,Z1924⟩,Z3335,(R (R Z4860 u76 76) u106 106)⟩,⟨⟨Z1024,Z7141,Z1024,Z1024⟩,Z2196,Z3593,Z5036⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z5241,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1114,Z7186,Z1114,Z1114⟩,Z2256,Z3647⟩,⟨⟨(R u7 Z306 7),(R Z5406 u90 90),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u126 (R u94 Z1535 94) 126),(R Z7491 u28 28),(R u126 (R u94 Z1535 94) 126),(R u126 (R u94 Z1535 94) 126)⟩,(R (R Z2608 u118 118) u122 122),Z3859⟩,⟨⟨(R (R (R (R Z543 u67 67) u76 76) u91 91) u107 107),(R Z5769 u106 106),(R (R (R (R Z543 u67 67) u76 76) u91 91) u107 107),(R (R (R (R Z543 u67 67) u76 76) u91 91) u107 107)⟩,⟨(R Z1814 u67 67),Z7728,(R Z1814 u67 67),(R Z1814 u67 67)⟩,(R u56 Z2897 56),(R Z4746 u76 76)⟩,⟨⟨(R Z805 u76 76),(R Z6993 u28 28),(R Z805 u76 76),(R Z805 u76 76)⟩,(R u7 Z1993 7),Z3420,Z4929⟩⟩,⟨⟨⟨(R u1 Z40 1),Z5296,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u71 Z1165 71),Z7241,(R u71 Z1165 71),(R u71 Z1165 71)⟩,Z2336,Z3713⟩,⟨⟨(R u7 Z336 7),Z5564,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R (R Z1605 u91 91) u127 127),(R Z7529 u28 28),(R (R Z1605 u91 91) u127 127),(R (R Z1605 u91 91) u127 127)⟩,Z2660,Z3882⟩,⟨⟨Z647,Z5821,Z647,Z647⟩,⟨(R Z1844 u4 4),(R Z7752 u28 28),(R Z1844 u4 4),(R Z1844 u4 4)⟩,(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R Z4791 u76 76) u90 90)⟩,⟨⟨(R u65 Z856 65),(R Z7058 u28 28),(R u65 Z856 65),(R u65 Z856 65)⟩,(R u56 Z2044 56),Z3456,Z4971⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z5352 u90 90),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z1229 u84 84),Z7285,(R Z1229 u84 84),(R Z1229 u84 84)⟩,(R (R Z2452 u107 107) u127 127),Z3759⟩,⟨⟨Z387,Z5626,Z387,Z387⟩,⟨(R u65 Z1692 65),(R Z7591 u28 28),(R u65 Z1692 65),(R u65 Z1692 65)⟩,(R u20 Z2682 20),(R Z4107 u117 117)⟩,⟨⟨(R u7 Z710 7),Z6892,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u68 Z1862 68),Z7789,(R u68 Z1862 68),(R u68 Z1862 68)⟩,(R (R u62 (R (R (R (R Z3194 u30 30) u46 46) u54 54) u61 61) 62) u64 64),(R (R Z4839 u76 76) u106 106)⟩,⟨⟨(R (R (R Z964 u67 67) u84 84) u91 91),(R Z7097 u28 28),(R (R (R Z964 u67 67) u84 84) u91 91),(R (R (R Z964 u67 67) u84 84) u91 91)⟩,(R u57 Z2095 57),Z3563,(R Z5016 u106 106)⟩⟩,⟨⟨⟨Z247,(R (R Z5380 u90 90) u106 106),Z247,Z247⟩,⟨(R (R (R u27 Z1363 27) u28 28) u59 59),Z7439,(R (R (R u27 Z1363 27) u28 28) u59 59),(R (R (R u27 Z1363 27) u28 28) u59 59)⟩,(R Z2505 u128 128),Z3803⟩,⟨⟨Z456,(R (R Z5676 u107 107) u117 117),Z456,Z456⟩,⟨Z1744,Z7652,Z1744,Z1744⟩,(R (R Z2743 u54 54) u61 61),(R Z4455 u117 117)⟩,⟨⟨(R u71 Z748 71),Z6928,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1937,Z7851,Z1937,Z1937⟩,Z3372,(R (R (R Z4864 u76 76) u106 106) u117 117)⟩,⟨⟨Z1051,Z7147,Z1051,Z1051⟩,(R Z2210 u59 59),Z3613,(R Z5052 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z5249 u107 107),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u7 Z1135 7),Z7211,(R u7 Z1135 7),(R u7 Z1135 7)⟩,Z2261,Z3661⟩,⟨⟨(R u7 Z317 7),Z5510,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u126 (R u94 Z1546 94) 126),Z7503,(R u126 (R u94 Z1546 94) 126),(R u126 (R u94 Z1546 94) 126)⟩,Z2613,Z3864⟩,⟨⟨Z550,(R (R Z5779 u106 106) u117 117),Z550,Z550⟩,⟨Z1818,(R Z7736 u28 28),Z1818,Z1818⟩,(R (R u56 (R Z2904 u54 54) 56) u64 64),(R Z4771 u76 76)⟩,⟨⟨(R Z810 u76 76),(R Z7000 u28 28),(R Z810 u76 76),(R Z810 u76 76)⟩,(R u71 Z2010 71),Z3427,(R Z4939 u90 90)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z5331 u90 90) u107 107),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u71 Z1172 71),(R Z7249 u28 28),(R u71 Z1172 71),(R u71 Z1172 71)⟩,(R (R Z2346 u110 110) u125 125),Z3719⟩,⟨⟨(R u7 Z343 7),(R Z5589 u107 107),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z7534,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,Z2664,Z3886⟩,⟨⟨Z653,(R Z5853 u117 117),Z653,Z653⟩,⟨(R u68 Z1848 68),(R Z7758 u28 28),(R u68 Z1848 68),(R u68 Z1848 68)⟩,(R u62 (R u57 Z2972 57) 62),(R (R (R Z4795 u76 76) u90 90) u117 117)⟩,⟨⟨(R u20 Z875 20),Z7069,(R u20 Z875 20),(R u20 Z875 20)⟩,Z2067,Z3471,Z4983⟩⟩,⟨⟨⟨(R (R u68 (R Z190 u67 67) 68) u84 84),(R Z5358 u90 90),(R (R u68 (R Z190 u67 67) 68) u84 84),(R (R u68 (R Z190 u67 67) 68) u84 84)⟩,⟨(R (R Z1234 u84 84) u120 120),Z7294,(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,Z2461,Z3763⟩,⟨⟨(R u65 Z415 65),Z5632,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u65 Z1704 65),(R Z7595 u28 28),(R u65 Z1704 65),(R u65 Z1704 65)⟩,Z2694,Z4203⟩,⟨⟨(R u7 Z719 7),Z6896,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1871,Z7810,Z1871,Z1871⟩,(R (R u63 (R (R Z3234 u59 59) u61 61) 63) u64 64),(R Z4844 u76 76)⟩,⟨⟨(R (R Z969 u67 67) u91 91),Z7103,(R (R Z969 u67 67) u91 91),(R (R Z969 u67 67) u91 91)⟩,(R u121 Z2128 121),Z3569,(R Z5022 u107 107)⟩⟩,⟨⟨⟨Z270,(R (R Z5385 u90 90) u107 107),Z270,Z270⟩,⟨(R (R (R Z1442 u84 84) u90 90) u91 91),(R Z7446 u28 28),(R (R (R Z1442 u84 84) u90 90) u91 91),(R (R (R Z1442 u84 84) u90 90) u91 91)⟩,(R u57 Z2518 57),Z3823⟩,⟨⟨Z464,(R Z5715 u106 106),Z464,Z464⟩,⟨(R Z1760 u106 106),(R Z7689 u28 28),(R Z1760 u106 106),(R Z1760 u106 106)⟩,(R u63 (R u56 Z2830 56) 63),(R (R Z4575 u106 106) u117 117)⟩,⟨⟨Z765,Z6942,Z765,Z765⟩,Z1963,Z3378,(R (R Z4870 u76 76) u107 107)⟩,⟨⟨(R Z1075 u117 117),Z7154,(R Z1075 u117 117),(R Z1075 u117 117)⟩,Z2243,Z3617,(R (R Z5198 u90 90) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z5273 u106 106) u117 117),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u7 Z1143 7),Z7219,(R u7 Z1143 7),(R u7 Z1143 7)⟩,Z2268,Z3689⟩,⟨⟨(R u71 Z322 71),Z5514,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u63 Z1562 63),Z7518,(R u63 Z1562 63),(R u63 Z1562 63)⟩,Z2625,Z3874⟩,⟨⟨(R (R Z572 u4 4) u28 28),(R Z5797 u107 107),(R (R Z572 u4 4) u28 28),(R (R Z572 u4 4) u28 28)⟩,⟨Z1823,(R Z7740 u28 28),Z1823,Z1823⟩,(R u57 Z2947 57),(R Z4776 u76 76)⟩,⟨⟨(R u65 Z840 65),Z7039,(R u65 Z840 65),(R u65 Z840 65)⟩,(R u71 Z2018 71),Z3439,(R (R Z4943 u90 90) u107 107)⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R Z5340 u90 90),(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨Z1184,(R Z7253 u28 28),Z1184,Z1184⟩,(R u63 Z2407 63),Z3729⟩,⟨⟨(R u71 Z363 71),(R Z5609 u106 106),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u94 Z1644 94),Z7557,(R u94 Z1644 94),(R u94 Z1644 94)⟩,(R u56 Z2671 56),(R Z3995 u76 76)⟩,⟨⟨(R Z673 u30 30),Z6884,(R Z673 u30 30),(R Z673 u30 30)⟩,⟨(R u68 Z1853 68),(R Z7762 u28 28),(R u68 Z1853 68),(R u68 Z1853 68)⟩,(R (R (R Z3093 u28 28) u59 59) u64 64),(R Z4824 u76 76)⟩,⟨⟨Z897,Z7077,Z897,Z897⟩,(R Z2077 u120 120),Z3515,(R Z4992 u106 106)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z5364 u90 90) u107 107),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u57 (R u27 Z1248 27) 57),(R Z7322 u28 28),(R u57 (R u27 Z1248 27) 57),(R u57 (R u27 Z1248 27) 57)⟩,(R (R Z2477 u46 46) u64 64),Z3780⟩,⟨⟨(R u65 Z424 65),(R (R Z5663 u106 106) u107 107),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1726,Z7623,Z1726,Z1726⟩,(R (R Z2714 u84 84) u120 120),(R (R Z4279 u90 90) u107 107)⟩,⟨⟨(R u7 Z725 7),Z6900,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1919,Z7825,Z1919,Z1919⟩,Z3321,(R Z4852 u76 76)⟩,⟨⟨(R u20 Z983 20),(R Z7129 u28 28),(R u20 Z983 20),(R u20 Z983 20)⟩,(R Z2159 u46 46),Z3575,Z5030⟩⟩,⟨⟨⟨Z293,(R Z5391 u90 90),Z293,Z293⟩,⟨(R (R Z1469 u30 30) u61 61),(R Z7450 u28 28),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,(R u121 Z2548 121),Z3829⟩,⟨⟨(R (R (R Z490 u76 76) u90 90) u106 106),(R Z5723 u107 107),(R (R (R Z490 u76 76) u90 90) u106 106),(R (R (R Z490 u76 76) u90 90) u106 106)⟩,⟨Z1765,(R Z7693 u28 28),Z1765,Z1765⟩,(R (R (R Z2873 u117 117) u120 120) u127 127),(R Z4715 u117 117)⟩,⟨⟨Z774,(R Z6961 u28 28),Z774,Z774⟩,(R (R Z1976 u110 110) u118 118),Z3385,(R Z4883 u76 76)⟩,⟨⟨Z1082,Z7163,Z1082,Z1082⟩,Z2247,Z3632,(R (R Z5204 u90 90) u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z5237 u106 106),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R (R Z1102 u30 30) u54 54),Z7170,(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,Z2253,Z3642⟩,⟨⟨(R u7 Z302 7),(R (R Z5399 u90 90) u117 117),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨Z1487,Z7483,Z1487,Z1487⟩,(R Z2585 u54 54),Z3835⟩,⟨⟨Z515,(R (R (R Z5757 u106 106) u107 107) u117 117),Z515,Z515⟩,⟨Z1791,Z7703,Z1791,Z1791⟩,(R u56 Z2884 56),(R Z4743 u76 76)⟩,⟨⟨Z783,Z6983,Z783,Z783⟩,(R u7 Z1987 7),Z3413,Z4925⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z5283 u107 107),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u71 Z1158 71),Z7226,(R u71 Z1158 71),(R u71 Z1158 71)⟩,Z2310,Z3707⟩,⟨⟨(R u71 Z332 71),(R Z5549 u106 106),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R (R Z1602 u91 91) u127 127),(R Z7526 u28 28),(R (R Z1602 u91 91) u127 127),(R (R Z1602 u91 91) u127 127)⟩,Z2646,Z3879⟩,⟨⟨Z632,Z5817,Z632,Z632⟩,⟨Z1832,(R Z7747 u28 28),Z1832,Z1832⟩,(R u121 Z2961 121),(R (R Z4788 u76 76) u90 90)⟩,⟨⟨(R u65 Z851 65),Z7046,(R u65 Z851 65),(R u65 Z851 65)⟩,Z2030,Z3449,(R (R Z4948 u90 90) u117 117)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z5346 u90 90),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1196,Z7270,Z1196,Z1196⟩,(R Z2449 u107 107),Z3753⟩,⟨⟨(R u71 Z368 71),(R Z5617 u107 107),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u1 Z1666 1),(R Z7588 u28 28),(R u1 Z1666 1),(R u1 Z1666 1)⟩,(R u56 Z2677 56),Z4071⟩,⟨⟨(R Z700 u110 110),Z6889,(R Z700 u110 110),(R Z700 u110 110)⟩,⟨(R u68 Z1859 68),(R Z7768 u28 28),(R u68 Z1859 68),(R u68 Z1859 68)⟩,(R (R Z3120 u122 122) u128 128),(R Z4833 u76 76)⟩,⟨⟨Z917,Z7086,Z917,Z917⟩,(R Z2082 u120 120),Z3530,(R Z5013 u106 106)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z5376 u90 90) u106 106),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R Z1312 u28 28),(R Z7434 u28 28),(R Z1312 u28 28),(R Z1312 u28 28)⟩,(R (R Z2501 u110 110) u128 128),Z3787⟩,⟨⟨Z444,(R Z5673 u107 107),Z444,Z444⟩,⟨Z1737,Z7641,Z1737,Z1737⟩,Z2735,(R Z4383 u106 106)⟩,⟨⟨(R u71 Z742 71),Z6919,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1925,Z7845,Z1925,Z1925⟩,Z3337,(R (R Z4861 u76 76) u106 106)⟩,⟨⟨Z1032,Z7143,Z1032,Z1032⟩,Z2198,Z3594,Z5037⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z5242,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R Z1125 u118 118),Z7189,(R Z1125 u118 118),(R Z1125 u118 118)⟩,Z2257,Z3651⟩,⟨⟨(R u7 Z312 7),(R (R Z5408 u90 90) u117 117),(R u7 Z312 7),(R u7 Z312 7)⟩,⟨(R u126 (R u94 Z1536 94) 126),Z7497,(R u126 (R u94 Z1536 94) 126),(R u126 (R u94 Z1536 94) 126)⟩,(R Z2610 u122 122),Z3860⟩,⟨⟨(R (R (R (R Z544 u67 67) u76 76) u91 91) u107 107),(R (R Z5770 u106 106) u117 117),(R (R (R (R Z544 u67 67) u76 76) u91 91) u107 107),(R (R (R (R Z544 u67 67) u76 76) u91 91) u107 107)⟩,⟨(R (R Z1815 u67 67) u107 107),Z7729,(R (R Z1815 u67 67) u107 107),(R (R Z1815 u67 67) u107 107)⟩,(R (R u56 (R Z2899 u54 54) 56) u64 64),(R (R Z4747 u76 76) u117 117)⟩,⟨⟨(R Z806 u76 76),(R Z6995 u28 28),(R Z806 u76 76),(R Z806 u76 76)⟩,(R u7 Z1995 7),Z3422,Z4931⟩⟩,⟨⟨⟨(R u1 Z41 1),Z5301,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u71 Z1167 71),Z7243,(R u71 Z1167 71),(R u71 Z1167 71)⟩,(R (R Z2342 u110 110) u125 125),Z3715⟩,⟨⟨(R u7 Z337 7),Z5570,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1606,(R Z7530 u28 28),Z1606,Z1606⟩,Z2661,Z3883⟩,⟨⟨Z649,(R Z5833 u117 117),Z649,Z649⟩,⟨Z1845,(R Z7753 u28 28),Z1845,Z1845⟩,(R u62 (R u57 Z2966 57) 62),(R (R Z4792 u76 76) u90 90)⟩,⟨⟨Z864,Z7059,Z864,Z864⟩,(R u56 Z2047 56),Z3458,Z4977⟩⟩,⟨⟨⟨(R u68 Z180 68),(R (R Z5353 u90 90) u106 106),(R u68 Z180 68),(R u68 Z180 68)⟩,⟨(R (R Z1230 u84 84) u120 120),Z7287,(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,(R (R Z2453 u107 107) u127 127),Z3760⟩,⟨⟨(R u1 Z389 1),Z5627,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u65 Z1698 65),(R Z7592 u28 28),(R u65 Z1698 65),(R u65 Z1698 65)⟩,(R u56 Z2683 56),Z4115⟩,⟨⟨(R u7 Z713 7),Z6893,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u68 Z1863 68),Z7792,(R u68 Z1863 68),(R u68 Z1863 68)⟩,(R u63 Z3231 63),(R (R Z4840 u76 76) u107 107)⟩,⟨⟨(R (R Z966 u67 67) u84 84),Z7098,(R (R Z966 u67 67) u84 84),(R (R Z966 u67 67) u84 84)⟩,(R u57 Z2100 57),Z3564,(R (R Z5017 u106 106) u117 117)⟩⟩,⟨⟨⟨Z267,(R (R Z5382 u90 90) u107 107),Z267,Z267⟩,⟨(R (R (R u27 Z1364 27) u28 28) u59 59),Z7440,(R (R (R u27 Z1364 27) u28 28) u59 59),(R (R (R u27 Z1364 27) u28 28) u59 59)⟩,(R (R Z2506 u110 110) u128 128),Z3805⟩,⟨⟨Z459,(R Z5678 u107 107),Z459,Z459⟩,⟨Z1750,Z7653,Z1750,Z1750⟩,Z2825,(R Z4473 u106 106)⟩,⟨⟨(R u71 Z749 71),Z6935,(R u71 Z749 71),(R u71 Z749 71)⟩,Z1951,Z3373,(R (R Z4866 u76 76) u106 106)⟩,⟨⟨Z1070,Z7148,Z1070,Z1070⟩,(R Z2212 u59 59),Z3614,(R Z5194 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z5269 u106 106),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u7 Z1137 7),Z7214,(R u7 Z1137 7),(R u7 Z1137 7)⟩,Z2262,Z3663⟩,⟨⟨(R u71 Z318 71),(R Z5511 u106 106),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u27 Z1554 27),Z7510,(R u27 Z1554 27),(R u27 Z1554 27)⟩,Z2619,Z3866⟩,⟨⟨Z553,(R Z5781 u106 106),Z553,Z553⟩,⟨Z1819,(R Z7737 u28 28),Z1819,Z1819⟩,(R u57 Z2935 57),(R Z4773 u76 76)⟩,⟨⟨Z811,Z7001,Z811,Z811⟩,(R u71 Z2012 71),Z3430,(R Z4940 u90 90)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z5333 u90 90),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u71 Z1174 71),(R Z7250 u28 28),(R u71 Z1174 71),(R u71 Z1174 71)⟩,Z2401,Z3722⟩,⟨⟨(R u7 Z344 7),(R Z5594 u117 117),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R (R Z1630 u30 30) u64 64),Z7535,(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,Z2666,Z3898⟩,⟨⟨Z654,(R Z5858 u117 117),Z654,Z654⟩,⟨Z1849,(R Z7759 u28 28),Z1849,Z1849⟩,(R u121 Z3046 121),(R (R Z4797 u76 76) u90 90)⟩,⟨⟨(R u20 Z877 20),(R Z7072 u28 28),(R u20 Z877 20),(R u20 Z877 20)⟩,Z2069,Z3472,Z4985⟩⟩,⟨⟨⟨(R (R (R u68 (R Z191 u67 67) 68) u76 76) u84 84),(R (R Z5359 u90 90) u117 117),(R (R (R u68 (R Z191 u67 67) 68) u76 76) u84 84),(R (R (R u68 (R Z191 u67 67) 68) u76 76) u84 84)⟩,⟨(R u57 (R u27 Z1239 27) 57),(R Z7297 u28 28),(R u57 (R u27 Z1239 27) 57),(R u57 (R u27 Z1239 27) 57)⟩,Z2463,Z3775⟩,⟨⟨(R u65 Z418 65),Z5633,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1712,(R Z7596 u28 28),Z1712,Z1712⟩,Z2695,(R Z4215 u106 106)⟩,⟨⟨(R u7 Z720 7),Z6897,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1893,Z7813,Z1893,Z1893⟩,(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R Z4845 u76 76) u117 117)⟩,⟨⟨(R u20 Z971 20),Z7105,(R u20 Z971 20),(R u20 Z971 20)⟩,Z2145,Z3570,(R Z5023 u107 107)⟩⟩,⟨⟨⟨Z271,(R (R (R Z5386 u90 90) u107 107) u117 117),Z271,Z271⟩,⟨(R (R (R (R Z1444 u76 76) u84 84) u90 90) u91 91),(R Z7447 u28 28),(R (R (R (R Z1444 u76 76) u84 84) u90 90) u91 91),(R (R (R (R Z1444 u76 76) u84 84) u90 90) u91 91)⟩,(R u121 Z2535 121),Z3826⟩,⟨⟨(R (R Z487 u76 76) u90 90),(R Z5719 u107 107),(R (R Z487 u76 76) u90 90),(R (R Z487 u76 76) u90 90)⟩,⟨(R Z1762 u106 106),(R Z7690 u28 28),(R Z1762 u106 106),(R Z1762 u106 106)⟩,(R u63 (R u56 Z2834 56) 63),(R Z4583 u106 106)⟩,⟨⟨Z770,(R Z6949 u28 28),Z770,Z770⟩,(R (R Z1971 u110 110) u118 118),Z3380,(R (R Z4871 u76 76) u107 107)⟩,⟨⟨Z1076,Z7156,Z1076,Z1076⟩,Z2244,Z3618,(R (R Z5199 u90 90) u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z5275 u106 106),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u7 Z1145 7),Z7220,(R u7 Z1145 7),(R u7 Z1145 7)⟩,Z2285,Z3690⟩,⟨⟨(R u71 Z324 71),Z5515,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u63 (R u27 Z1566 27) 63),Z7520,(R u63 (R u27 Z1566 27) 63),(R u63 (R u27 Z1566 27) 63)⟩,Z2632,Z3875⟩,⟨⟨Z599,(R Z5802 u107 107),Z599,Z599⟩,⟨Z1824,(R Z7741 u28 28),Z1824,Z1824⟩,(R (R (R u57 Z2948 57) u59 59) u61 61),(R Z4777 u76 76)⟩,⟨⟨(R u65 Z843 65),Z7040,(R u65 Z843 65),(R u65 Z843 65)⟩,(R u71 Z2019 71),Z3441,(R Z4944 u90 90)⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R (R Z5342 u90 90) u106 106),(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u56 (R u20 Z1189 20) 56),(R Z7254 u28 28),(R u56 (R u20 Z1189 20) 56),(R u56 (R u20 Z1189 20) 56)⟩,(R u63 Z2413 63),Z3732⟩,⟨⟨(R u71 Z364 71),(R Z5610 u106 106),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1649,Z7561,Z1649,Z1649⟩,(R u56 Z2672 56),(R Z3999 u76 76)⟩,⟨⟨(R (R Z676 u30 30) u46 46),Z6885,(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨(R u68 Z1854 68),(R Z7763 u28 28),(R u68 Z1854 68),(R u68 Z1854 68)⟩,(R (R (R Z3094 u28 28) u59 59) u64 64),(R (R Z4828 u76 76) u106 106)⟩,⟨⟨(R (R Z911 u84 84) u90 90),Z7078,(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,Z2078,Z3519,(R Z4993 u107 107)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z5369 u90 90) u117 117),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u121 Z1279 121),(R Z7357 u28 28),(R u121 Z1279 121),(R u121 Z1279 121)⟩,Z2485,Z3782⟩,⟨⟨(R u65 Z427 65),(R Z5665 u106 106),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1729,Z7627,Z1729,Z1729⟩,(R (R Z2715 u84 84) u120 120),(R Z4291 u90 90)⟩,⟨⟨(R u71 Z733 71),Z6904,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R Z1920 u117 117),Z7828,(R Z1920 u117 117),(R Z1920 u117 117)⟩,Z3323,(R Z4853 u76 76)⟩,⟨⟨(R (R u20 Z992 20) u28 28),(R Z7130 u28 28),(R (R u20 Z992 20) u28 28),(R (R u20 Z992 20) u28 28)⟩,(R Z2161 u46 46),Z3579,Z5031⟩⟩,⟨⟨⟨Z294,(R Z5392 u90 90),Z294,Z294⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z7451 u28 28),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,Z2560,Z3830⟩,⟨⟨(R (R (R Z492 u76 76) u90 90) u106 106),Z5733,(R (R (R Z492 u76 76) u90 90) u106 106),(R (R (R Z492 u76 76) u90 90) u106 106)⟩,⟨Z1773,(R Z7694 u28 28),Z1773,Z1773⟩,(R (R Z2874 u117 117) u120 120),(R Z4734 u76 76)⟩,⟨⟨Z777,(R Z6972 u28 28),Z777,Z777⟩,Z1977,Z3386,(R Z4884 u76 76)⟩,⟨⟨Z1088,Z7165,Z1088,Z1088⟩,Z2248,Z3633,(R Z5206 u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z5238 u107 107),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1103,Z7175,Z1103,Z1103⟩,Z2254,Z3644⟩,⟨⟨(R u7 Z303 7),(R Z5401 u90 90),(R u7 Z303 7),(R u7 Z303 7)⟩,⟨Z1490,Z7484,Z1490,Z1490⟩,(R Z2586 u54 54),Z3854⟩,⟨⟨(R (R (R Z540 u67 67) u76 76) u91 91),(R Z5766 u106 106),(R (R (R Z540 u67 67) u76 76) u91 91),(R (R (R Z540 u67 67) u76 76) u91 91)⟩,⟨Z1797,Z7723,Z1797,Z1797⟩,(R u56 Z2885 56),(R Z4744 u76 76)⟩,⟨⟨Z800,Z6990,Z800,Z800⟩,(R u7 Z1990 7),Z3415,(R Z4927 u106 106)⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u67 67),Z5290,(R (R u65 Z34 65) u67 67),(R (R u65 Z34 65) u67 67)⟩,⟨(R u71 Z1161 71),(R Z7238 u28 28),(R u71 Z1161 71),(R u71 Z1161 71)⟩,(R (R Z2316 u46 46) u61 61),Z3708⟩,⟨⟨(R u71 (R Z333 u67 67) 71),(R Z5552 u107 107),(R u71 (R Z333 u67 67) 71),(R u71 (R Z333 u67 67) 71)⟩,⟨(R Z1603 u127 127),(R Z7527 u28 28),(R Z1603 u127 127),(R Z1603 u127 127)⟩,Z2647,Z3880⟩,⟨⟨Z644,Z5818,Z644,Z644⟩,⟨Z1835,(R Z7750 u28 28),Z1835,Z1835⟩,(R u121 Z2962 121),(R (R (R Z4789 u76 76) u90 90) u106 106)⟩,⟨⟨(R u65 Z853 65),Z7049,(R u65 Z853 65),(R u65 Z853 65)⟩,(R u56 Z2038 56),Z3451,(R Z4950 u90 90)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z5348 u90 90) u117 117),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u56 Z1197 56),Z7279,(R u56 Z1197 56),(R u56 Z1197 56)⟩,(R (R Z2450 u107 107) u127 127),Z3756⟩,⟨⟨(R u71 Z369 71),(R Z5623 u107 107),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u1 Z1672 1),(R Z7589 u28 28),(R u1 Z1672 1),(R u1 Z1672 1)⟩,(R u56 Z2678 56),(R Z4083 u106 106)⟩,⟨⟨Z705,Z6890,Z705,Z705⟩,⟨(R u68 Z1860 68),Z7774,(R u68 Z1860 68),(R u68 Z1860 68)⟩,(R Z3121 u122 122),(R Z4836 u76 76)⟩,⟨⟨(R u27 (R u20 Z919 20) 27),Z7088,(R u27 (R u20 Z919 20) 27),(R u27 (R u20 Z919 20) 27)⟩,(R u57 Z2086 57),Z3531,(R Z5014 u106 106)⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z5377 u90 90) u106 106),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R (R Z1314 u28 28) u30 30),Z7436,(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,(R (R Z2503 u110 110) u128 128),Z3789⟩,⟨⟨Z452,(R Z5674 u107 107),Z452,Z452⟩,⟨Z1738,(R Z7643 u28 28),Z1738,Z1738⟩,(R (R Z2740 u54 54) u61 61),(R Z4407 u117 117)⟩,⟨⟨(R u71 Z745 71),(R Z6922 u28 28),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1928,Z7846,Z1928,Z1928⟩,Z3339,(R (R Z4862 u76 76) u106 106)⟩,⟨⟨Z1044,Z7145,Z1044,Z1044⟩,Z2204,Z3595,Z5045⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z5245,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1129,(R Z7192 u28 28),Z1129,Z1129⟩,Z2258,Z3653⟩,⟨⟨(R u7 Z315 7),(R Z5410 u90 90),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u126 (R u94 Z1541 94) 126),Z7501,(R u126 (R u94 Z1541 94) 126),(R u126 (R u94 Z1541 94) 126)⟩,(R (R Z2611 u118 118) u122 122),Z3861⟩,⟨⟨(R (R (R Z545 u67 67) u91 91) u107 107),(R Z5772 u106 106),(R (R (R Z545 u67 67) u91 91) u107 107),(R (R (R Z545 u67 67) u91 91) u107 107)⟩,⟨(R (R Z1816 u67 67) u107 107),(R Z7733 u28 28),(R (R Z1816 u67 67) u107 107),(R (R Z1816 u67 67) u107 107)⟩,(R (R u56 (R Z2900 u54 54) 56) u64 64),(R Z4749 u76 76)⟩,⟨⟨(R Z807 u76 76),(R Z6996 u28 28),(R Z807 u76 76),(R Z807 u76 76)⟩,(R u7 Z1996 7),Z3424,(R Z4933 u117 117)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z5327 u90 90),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u71 Z1169 71),Z7244,(R u71 Z1169 71),(R u71 Z1169 71)⟩,(R (R Z2344 u110 110) u125 125),Z3716⟩,⟨⟨(R u7 Z338 7),Z5579,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1614,Z7531,Z1614,Z1614⟩,Z2662,Z3884⟩,⟨⟨Z651,Z5838,Z651,Z651⟩,⟨Z1846,(R Z7754 u28 28),Z1846,Z1846⟩,(R u62 (R u57 Z2970 57) 62),(R (R Z4793 u76 76) u90 90)⟩,⟨⟨Z869,Z7064,Z869,Z869⟩,Z2052,Z3469,(R Z4981 u106 106)⟩⟩,⟨⟨⟨(R (R (R u68 (R Z188 u67 67) 68) u76 76) u84 84),(R (R Z5354 u90 90) u107 107),(R (R (R u68 (R Z188 u67 67) 68) u76 76) u84 84),(R (R (R u68 (R Z188 u67 67) 68) u76 76) u84 84)⟩,⟨(R (R Z1231 u84 84) u120 120),Z7288,(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,Z2454,Z3761⟩,⟨⟨(R u1 Z392 1),(R Z5628 u117 117),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u65 Z1700 65),(R Z7593 u28 28),(R u65 Z1700 65),(R u65 Z1700 65)⟩,(R u56 (R u20 Z2684 20) 56),(R Z4191 u90 90)⟩,⟨⟨(R u7 Z714 7),Z6894,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u68 Z1864 68),Z7794,(R u68 Z1864 68),(R u68 Z1864 68)⟩,(R (R u63 (R (R Z3232 u59 59) u61 61) 63) u64 64),(R Z4842 u76 76)⟩,⟨⟨(R (R (R Z967 u67 67) u84 84) u91 91),Z7099,(R (R (R Z967 u67 67) u84 84) u91 91),(R (R (R Z967 u67 67) u84 84) u91 91)⟩,(R u57 Z2102 57),Z3566,(R Z5019 u106 106)⟩⟩,⟨⟨⟨Z268,(R (R Z5383 u90 90) u107 107),Z268,Z268⟩,⟨(R (R (R u27 Z1365 27) u28 28) u59 59),(R Z7444 u28 28),(R (R (R u27 Z1365 27) u28 28) u59 59),(R (R (R u27 Z1365 27) u28 28) u59 59)⟩,(R u57 Z2509 57),Z3806⟩,⟨⟨Z461,Z5685,Z461,Z461⟩,⟨Z1757,Z7655,Z1757,Z1757⟩,(R u56 Z2826 56),Z4545⟩,⟨⟨(R u71 Z751 71),(R Z6936 u28 28),(R u71 Z751 71),(R u71 Z751 71)⟩,Z1954,Z3375,(R (R Z4868 u76 76) u107 107)⟩,⟨⟨(R Z1072 u117 117),Z7150,(R Z1072 u117 117),(R Z1072 u117 117)⟩,(R Z2213 u59 59),Z3615,(R Z5195 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z5270 u106 106),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u7 Z1139 7),(R Z7217 u28 28),(R u7 Z1139 7),(R u7 Z1139 7)⟩,Z2264,Z3665⟩,⟨⟨(R u71 Z320 71),(R Z5512 u107 107),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u63 Z1557 63),(R Z7512 u28 28),(R u63 Z1557 63),(R u63 Z1557 63)⟩,Z2620,Z3868⟩,⟨⟨Z559,(R (R Z5784 u106 106) u117 117),Z559,Z559⟩,⟨Z1820,(R Z7738 u28 28),Z1820,Z1820⟩,(R u57 Z2945 57),(R (R Z4774 u76 76) u106 106)⟩,⟨⟨(R u1 Z817 1),Z7007,(R u1 Z817 1),(R u1 Z817 1)⟩,(R u71 Z2013 71),Z3433,(R Z4941 u90 90)⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R (R Z5336 u90 90) u117 117),(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u71 Z1175 71),(R Z7251 u28 28),(R u71 Z1175 71),(R u71 Z1175 71)⟩,Z2402,Z3725⟩,⟨⟨(R u71 (R u68 Z361 68) 71),Z5601,(R u71 (R u68 Z361 68) 71),(R u71 (R u68 Z361 68) 71)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z7537,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,(R u56 Z2667 56),(R Z3975 u76 76)⟩,⟨⟨Z657,(R Z5864 u117 117),Z657,Z657⟩,⟨(R u68 Z1851 68),(R Z7760 u28 28),(R u68 Z1851 68),(R u68 Z1851 68)⟩,Z3071,(R Z4813 u76 76)⟩,⟨⟨(R u20 Z879 20),Z7073,(R u20 Z879 20),(R u20 Z879 20)⟩,Z2071,Z3475,Z4986⟩⟩,⟨⟨⟨(R (R (R u68 (R Z192 u67 67) 68) u76 76) u84 84),(R Z5361 u90 90),(R (R (R u68 (R Z192 u67 67) 68) u76 76) u84 84),(R (R (R u68 (R Z192 u67 67) 68) u76 76) u84 84)⟩,⟨(R u57 Z1242 57),Z7298,(R u57 Z1242 57),(R u57 Z1242 57)⟩,Z2472,Z3776⟩,⟨⟨(R u65 Z421 65),Z5641,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1723,Z7608,Z1723,Z1723⟩,Z2700,(R Z4263 u90 90)⟩,⟨⟨(R u7 Z722 7),Z6898,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1894,Z7822,Z1894,Z1894⟩,Z3317,(R Z4847 u76 76)⟩,⟨⟨(R u20 Z974 20),Z7124,(R u20 Z974 20),(R u20 Z974 20)⟩,Z2151,Z3572,(R Z5024 u107 107)⟩⟩,⟨⟨⟨Z288,(R (R Z5388 u90 90) u107 107),Z288,Z288⟩,⟨Z1447,(R Z7448 u28 28),Z1447,Z1447⟩,(R u121 Z2541 121),Z3827⟩,⟨⟨(R (R Z488 u76 76) u106 106),(R Z5720 u107 107),(R (R Z488 u76 76) u106 106),(R (R Z488 u76 76) u106 106)⟩,⟨(R Z1763 u106 106),(R Z7691 u28 28),(R Z1763 u106 106),(R Z1763 u106 106)⟩,(R u63 Z2836 63),(R Z4595 u107 107)⟩,⟨⟨Z771,Z6950,Z771,Z771⟩,(R Z1973 u118 118),Z3382,(R (R (R Z4872 u76 76) u107 107) u117 117)⟩,⟨⟨Z1077,Z7158,Z1077,Z1077⟩,Z2245,Z3619,(R Z5201 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z5277 u107 107),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u7 Z1146 7),Z7222,(R u7 Z1146 7),(R u7 Z1146 7)⟩,(R (R (R Z2290 u76 76) u106 106) u107 107),Z3691⟩,⟨⟨(R u71 Z326 71),Z5516,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u63 (R u27 Z1572 27) 63),(R Z7522 u28 28),(R u63 (R u27 Z1572 27) 63),(R u63 (R u27 Z1572 27) 63)⟩,(R Z2635 u59 59),Z3876⟩,⟨⟨Z620,(R (R Z5803 u107 107) u117 117),Z620,Z620⟩,⟨Z1826,(R Z7742 u28 28),Z1826,Z1826⟩,(R u121 Z2955 121),(R Z4778 u76 76)⟩,⟨⟨(R u65 Z845 65),Z7042,(R u65 Z845 65),(R u65 Z845 65)⟩,(R u71 Z2021 71),Z3443,(R Z4945 u90 90)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z5343 u90 90) u107 107),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u56 Z1191 56),(R Z7256 u28 28),(R u56 Z1191 56),(R u56 Z1191 56)⟩,(R u63 Z2418 63),Z3733⟩,⟨⟨(R u71 (R u68 Z365 68) 71),(R Z5611 u106 106),(R u71 (R u68 Z365 68) 71),(R u71 (R u68 Z365 68) 71)⟩,⟨(R Z1657 u128 128),Z7562,(R Z1657 u128 128),(R Z1657 u128 128)⟩,(R u56 (R u20 Z2673 20) 56),(R (R Z4011 u76 76) u106 106)⟩,⟨⟨(R (R Z677 u30 30) u46 46),Z6886,(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨Z1855,(R Z7764 u28 28),Z1855,Z1855⟩,Z3117,(R (R Z4829 u76 76) u107 107)⟩,⟨⟨(R (R Z912 u84 84) u90 90),Z7080,(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,(R Z2079 u120 120),Z3524,Z5004⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R (R Z5373 u90 90) u106 106) u107 107),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u121 Z1280 121),(R Z7413 u28 28),(R u121 Z1280 121),(R u121 Z1280 121)⟩,Z2487,Z3783⟩,⟨⟨(R u65 Z428 65),(R Z5666 u106 106),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1734,Z7628,Z1734,Z1734⟩,(R (R Z2717 u84 84) u120 120),(R (R Z4300 u90 90) u117 117)⟩,⟨⟨(R u71 Z736 71),Z6906,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R Z1921 u117 117),Z7829,(R Z1921 u117 117),(R Z1921 u117 117)⟩,Z3328,(R Z4854 u76 76)⟩,⟨⟨(R (R u20 (R Z994 u4 4) 20) u28 28),(R Z7132 u28 28),(R (R u20 (R Z994 u4 4) 20) u28 28),(R (R u20 (R Z994 u4 4) 20) u28 28)⟩,(R Z2162 u46 46),Z3589,(R Z5032 u117 117)⟩⟩,⟨⟨⟨Z295,(R Z5395 u90 90),Z295,Z295⟩,⟨(R (R Z1471 u30 30) u61 61),Z7459,(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,Z2576,Z3831⟩,⟨⟨Z500,(R (R Z5753 u106 106) u107 107),Z500,Z500⟩,⟨Z1787,(R Z7695 u28 28),Z1787,Z1787⟩,(R (R (R Z2875 u117 117) u120 120) u127 127),(R Z4738 u76 76)⟩,⟨⟨Z779,Z6973,Z779,Z779⟩,(R u7 Z1981 7),Z3388,(R Z4889 u76 76)⟩,⟨⟨(R Z1097 u30 30),Z7167,(R Z1097 u30 30),(R Z1097 u30 30)⟩,Z2249,Z3635,(R Z5225 u106 106)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p19198 ok19198)
