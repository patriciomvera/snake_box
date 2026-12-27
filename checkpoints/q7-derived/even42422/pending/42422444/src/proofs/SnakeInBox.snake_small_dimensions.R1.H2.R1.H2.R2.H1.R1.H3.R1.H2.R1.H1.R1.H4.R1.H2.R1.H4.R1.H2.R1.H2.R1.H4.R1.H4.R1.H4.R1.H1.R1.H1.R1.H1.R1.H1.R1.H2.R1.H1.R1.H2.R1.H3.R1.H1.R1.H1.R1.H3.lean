import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1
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
private def s16958 : Store4 := (node (node (node (node (node (node (lf 9518817198302440800262) (lf 936845484885409804) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 14698537163) (lf 1153055660864929980) (lf 139648446742556)) (node (node (lf 120958896832669) (lf 14495809558) (lf 120958896832669) (lf 120958896832669)) (lf 122610379350219) (lf 3522871) (lf 123158187999296)) (node (node (lf 1062952877965025450) (lf 1044953872617766960) (lf 1062952877965025450) (lf 1062952877965025450)) (lf 131407143297191) (lf 3342703) (lf 1144040757645852726)) (node (lf 69823216672799) (lf 958547) (lf 102258474139659) (lf 127551604064276))) (node (node (node (lf 13825851550) (lf 999910174259494924) (lf 13825851550) (lf 13825851550)) (lf 129757137731789) (lf 1148553160883421374) (lf 11543429164)) (node (node (lf 53328528777241) (lf 127557845188630) (lf 53328528777241) (lf 53328528777241)) (lf 53332690034775) (lf 3195205) (lf 819284)) (node (node (lf 16040452263) (lf 130856380727406) (lf 16040452263) (lf 16040452263)) (lf 991337) (lf 3219847) (lf 918839882871832640)) (node (lf 175926223028272) (lf 1859763) (lf 1008918473160097803) (lf 127555697860712))) (node (node (node (lf 84023517438318590189256710) (lf 101165807435796) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 16040714439) (lf 3195149) (lf 918828888695078956)) (node (node (lf 6912532515) (lf 118759067353124) (lf 6912532515) (lf 6912532515)) (lf 1144036915530023070) (lf 3539285) (lf 126458870415456)) (node (lf 11437512784544503578646) (lf 893005) (lf 85765531074571) (lf 126450683117652)) (node (lf 9445602264933595545776) (lf 7986798647) (lf 442392) (lf 127550328307724))) (node (node (node (lf 119859250970779) (lf 14496071700) (lf 119859250970779) (lf 119859250970779)) (lf 1531287650685304900) (lf 3440925) (lf 16643981366)) (node (node (lf 11745468587) (lf 999900283486847014) (lf 11745468587) (lf 11745468587)) (lf 1859683) (lf 3490145) (lf 112155823800374)) (node (lf 846779546229620890) (lf 17114718415) (lf 1144008871808172043) (lf 1144034160576069722)) (node (lf 15638077639) (lf 9445854496202495295672) (lf 112156897542168) (lf 1071941381091704844)))) (node (node (node (node (lf 106507) (lf 1071953475719790604) (lf 106507) (lf 106507)) (lf 44535388921869) (lf 14093884496544902529086) (lf 918820092602056732)) (node (node (lf 6375612447) (lf 118758396182550) (lf 6375612447) (lf 6375612447)) (lf 122610245001371) (lf 3473723) (lf 139650862661696)) (node (node (lf 129754989985965) (lf 1044939579503476798) (lf 129754989985965) (lf 129754989985965)) (lf 9076843046387410583718) (lf 3482023) (lf 918836584202731578)) (node (lf 140200686117039) (lf 1007699) (lf 123151745204235) (lf 118757994225696))) (node (node (node (lf 5436088337) (lf 1071971067906097164) (lf 5436088337) (lf 5436088337)) (lf 7449747535) (lf 17249018081) (lf 126455380754476)) (node (node (lf 106113677910173) (lf 101165807468576) (lf 106113677910173) (lf 106113677910173)) (lf 123710025195727) (lf 3342663) (lf 14630469718)) (node (node (lf 401453) (lf 118761215098948) (lf 401453) (lf 401453)) (lf 15906463915) (lf 3441021) (lf 9371981922920320254016)) (node (lf 106115691421881) (lf 958565) (lf 119852807913483) (lf 936859781019861066))) (node (node (node (lf 153933775577108) (lf 14495809556) (lf 153933775577108) (lf 153933775577108)) (lf 6510223437) (lf 3211535) (lf 9371927868729675431980)) (node (node (lf 15436464295) (lf 14497021988) (lf 15436464295) (lf 15436464295)) (lf 193520556818464) (lf 3490135) (lf 16643981412)) (node (lf 2031801) (lf 7315497005) (lf 85767678558219) (lf 1035947767908483158)) (node (lf 9445602263833815416992) (lf 17114783975) (lf 688152) (lf 111055640641548))) (node (node (node (lf 15944730714125) (lf 118761215098900) (lf 15944730714125) (lf 15944730714125)) (lf 52232641372183) (lf 3408169) (lf 12482936890)) (node (node (lf 1417261) (lf 8560289140584953397286) (lf 1417261) (lf 1417261)) (lf 107598678076773038304280644) (lf 3391845) (lf 6711574582)) (node (lf 12953559213) (lf 1144045712428351662) (lf 13690830855) (lf 9371981940512506298464)) (node (lf 1908935) (lf 1007725) (lf 94568469331996) (lf 1071944679626637324)))) (node (node (node (node (lf 42334217805837) (lf 127555697704972) (lf 42334217805837) (lf 42334217805837)) (lf 12249124497688531386380) (lf 140204310388959) (lf 85768618557468)) (node (node (lf 12819112095) (lf 114361557975062) (lf 12819112095) (lf 12819112095)) (lf 990912328639266970) (lf 3375425) (lf 123158993305676)) (node (node (lf 11879702699) (lf 118760544862278) (lf 11879702699) (lf 11879702699)) (lf 7047274597) (lf 3375481) (lf 981886979388637242)) (node (lf 864796144299262110) (lf 2023669) (lf 102260219002891) (lf 134705744511012))) (node (node (node (lf 1812127763) (lf 1071984262045827084) (lf 1812127763) (lf 1812127763)) (lf 14027448523) (lf 3195139) (lf 864785692227010604)) (node (node (lf 105563922088092) (lf 972874287273082912) (lf 105563922088092) (lf 105563922088092)) (lf 140202833862815) (lf 3457357) (lf 16643981398)) (node (node (lf 105564995961004) (lf 1044953874094161990) (lf 105564995961004) (lf 105564995961004)) (lf 15235375275) (lf 3359103) (lf 112156897624140)) (node (lf 141300197744825) (lf 8523817079) (lf 139646433148939) (lf 1071978764957499486))) (node (node (node (lf 85232590831888008332066826) (lf 12348588052) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (lf 123709085573325) (lf 3326223) (lf 12885426230)) (node (node (lf 3288653861) (lf 122060286967844) (lf 3288653861) (lf 3288653861)) (lf 123710025179297) (lf 3440987) (lf 139654620758136)) (node (lf 11585104751532957909034) (lf 1957999) (lf 1144000075715018763) (lf 139646433263702)) (node (lf 1459221259950268482) (lf 206716307161204) (lf 819224) (lf 792718200033984524))) (node (node (node (lf 1279038238836817932) (lf 1044957166320730132) (lf 1279038238836817932) (lf 1279038238836817932)) (lf 16711950553) (lf 3391789) (lf 12483067962)) (node (node (lf 26941055082509) (lf 8191210146121038413866) (lf 26941055082509) (lf 26941055082509)) (lf 1892455) (lf 3539301) (lf 136347495612470)) (node (lf 35738356244535) (lf 7449944113) (lf 14630469639) (lf 96765278027788)) (node (lf 1908953) (lf 2105565) (lf 112160655638556) (lf 999890383049900044)))) (node (node (node (node (lf 81605370723245044590002182) (lf 999903577189629964) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (lf 120960239378634) (lf 1153061708850118878) (lf 102266124582956)) (node (node (lf 14966841503) (lf 127550328700950) (lf 14966841503) (lf 14966841503)) (lf 15101305037) (lf 3506497) (lf 139651667968076)) (node (node (lf 11745452199) (lf 118761215950928) (lf 11745452199) (lf 11745452199)) (lf 860263) (lf 3473785) (lf 9371927876426256826426)) (node (lf 1144019871287591070) (lf 2023651) (lf 105558888153099) (lf 101166881923120))) (node (node (node (lf 47830433718291) (lf 14495694868) (lf 47830433718291) (lf 47830433718291)) (lf 13893198023) (lf 3514795) (lf 9150449846254446313516)) (node (node (lf 123158188531868) (lf 999917875270238240) (lf 123158188531868) (lf 123158188531868)) (lf 1008928926708908190) (lf 3375445) (lf 126458467762266)) (node (node (lf 12886352044) (lf 1071984269159415912) (lf 12886352044) (lf 12886352044)) (lf 129757540335786) (lf 3473791) (lf 1144026463994675276)) (node (lf 106115557105825) (lf 8523800679) (lf 10469212184) (lf 4563566604))) (node (node (node (lf 120409073901723) (lf 130854232637460) (lf 120409073901723) (lf 120409073901723)) (lf 5839167571) (lf 3326231) (lf 14630469686)) (node (node (lf 1333122667527847972) (lf 891813892429758502) (lf 1333122667527847972) (lf 1333122667527847972)) (lf 9445746397716005191840) (lf 3375457) (lf 1035930175722176566)) (node (lf 105015911211163) (lf 13503584176538181550126) (lf 864785690750451723) (lf 1008926170010091610)) (node (lf 12027736546106338197510) (lf 9445854497302812360920) (lf 112155286749208) (lf 936833390257324044))) (node (node (node (lf 120957017759898) (lf 118757993480214) (lf 120957017759898) (lf 120957017759898)) (lf 12765696389844703002650) (lf 3359031) (lf 112163071557696)) (node (node (lf 11068532859376786292748) (lf 1044936280431722544) (lf 11068532859376786292748) (lf 11068532859376786292748)) (lf 61029808136231) (lf 3457383) (lf 126450683117622)) (node (lf 69823350956087) (lf 1657385143260479568) (lf 819211) (lf 130850138996748)) (node (lf 12175256455500754599946) (lf 2007229) (lf 123155772080156) (lf 118758664650764))))) (node (node (node (node (node (lf 188423) (lf 118759067353100) (lf 188423) (lf 188423)) (lf 119860593524939) (lf 2089087) (lf 85768618295324)) (node (node (lf 2214846491) (lf 127550328438806) (lf 2214846491) (lf 2214846491)) (lf 121510733373595) (lf 3359035) (lf 12885721152)) (node (node (lf 129754184655018) (lf 1071975470382039088) (lf 129754184655018) (lf 129754184655018)) (lf 9076870068535266394310) (lf 3408241) (lf 1144050653250650166)) (node (lf 106115691405487) (lf 1007735) (lf 105557411676171) (lf 114357061681174))) (node (node (node (lf 2214731789) (lf 1044946171204288524) (lf 2214731789) (lf 2214731789)) (lf 1695823) (lf 17249067257) (lf 119858310889516)) (node (node (lf 53328528777233) (lf 1044957166320730134) (lf 53328528777233) (lf 53328528777233)) (lf 69825498701915) (lf 3162439) (lf 15435874388)) (node (node (lf 16040583343) (lf 1044957171689521246) (lf 16040583343) (lf 16040583343)) (lf 16712016103) (lf 3375485) (lf 9371864829330008408128)) (node (lf 175926223028256) (lf 1728691) (lf 112156897542155) (lf 936853183950094398))) (node (node (node (lf 18143619768341) (lf 118757993480212) (lf 18143619768341) (lf 18143619768341)) (lf 16040845519) (lf 3244301) (lf 9150503889449974857772)) (node (node (lf 6912598055) (lf 1044931877552914468) (lf 6912598055) (lf 6912598055)) (lf 1843297) (lf 3359063) (lf 136354475212896)) (node (lf 11437512780695877238806) (lf 892973) (lf 837755296490422283) (lf 136347495727188)) (node (lf 9445602264933595545760) (lf 7986667575) (lf 12482723864) (lf 93461307113484))) (node (node (node (lf 1286173) (lf 118760543928340) (lf 1286173) (lf 1286173)) (lf 1531287650685304852) (lf 3473693) (lf 17046683702)) (node (node (lf 12550774955) (lf 1044936279760633894) (lf 12550774955) (lf 12550774955)) (lf 6913040483) (lf 3514795) (lf 112156897542198)) (node (lf 12953559227) (lf 17114718383) (lf 442379) (lf 9371981937213971415130)) (node (lf 1712327) (lf 1040507) (lf 6711574552) (lf 792721498568917004)))) (node (node (node (node (lf 221195) (lf 12348588044) (lf 221195) (lf 221195)) (lf 42336231399437) (lf 14093884496544902398014) (lf 85767679016988)) (node (node (lf 2080595991) (lf 1071947978161569814) (lf 2080595991) (lf 2080595991)) (lf 999920078253867210) (lf 3506491) (lf 13690896460)) (node (node (lf 4228243495) (lf 111063023042628) (lf 4228243495) (lf 4228243495)) (lf 9076870068535266164902) (lf 3359091) (lf 8043699252721969889338)) (node (lf 140200686117023) (lf 811091) (lf 139646432886795) (lf 1044923082735419424))) (node (node (node (lf 5436219409) (lf 130856380121100) (lf 5436219409) (lf 5436219409)) (lf 5302214727) (lf 17249018049) (lf 136350985551916)) (node (node (lf 123705863954589) (lf 118757993512992) (lf 123705863954589) (lf 123705863954589)) (lf 140202833862875) (lf 3195211) (lf 15033172054)) (node (node (lf 4362477613) (lf 1044949469739221060) (lf 4362477613) (lf 4362477613)) (lf 16040878283) (lf 3473789) (lf 112156897607756)) (node (lf 106115691421857) (lf 958549) (lf 139646433132555) (lf 999910175803162698))) (node (node (node (lf 1269787) (lf 101166210138132) (lf 1269787) (lf 1269787)) (lf 5436448785) (lf 3244303) (lf 1035922479141126188)) (node (node (lf 1884327) (lf 122058139484196) (lf 1884327) (lf 1884327)) (lf 1585320401457250336) (lf 3539287) (lf 17046683748)) (node (lf 16644571321) (lf 1941709) (lf 981870486713761803) (lf 123152013983830)) (node (lf 4765294659) (lf 2039929) (lf 704536) (lf 114354578178060))) (node (node (node (lf 18143888187405) (lf 1044949469739221012) (lf 18143888187405) (lf 18143888187405)) (lf 12618104422856248672326) (lf 3424553) (lf 12482953274)) (node (node (lf 26941055131685) (lf 8781695105466144456742) (lf 26941055131685) (lf 26941055131685)) (lf 107598678076773038304280612) (lf 3424613) (lf 139646433132598)) (node (lf 12953559197) (lf 7449976937) (lf 13690830859) (lf 9372063005305799114848)) (node (lf 15638143185) (lf 208915397509228) (lf 10469425180) (lf 111055640756236)))) (node (node (node (node (lf 9887652997286160605194) (lf 891817184522125324) (lf 9887652997286160605194) (lf 9887652997286160605194)) (lf 12249124496039062568972) (lf 140204310388927) (lf 8486511165991677591580)) (node (node (lf 14966595743) (lf 127555697704982) (lf 14966595743) (lf 14966595743)) (lf 15101305051) (lf 3408193) (lf 13691027532)) (node (node (lf 11879702695) (lf 1044943977549987910) (lf 11879702695) (lf 11879702695)) (lf 66527500755045) (lf 3408249) (lf 102261292974138)) (node (lf 1144019871287689390) (lf 2007267) (lf 102260353220619) (lf 127551604064292))) (node (node (node (lf 46730922074131) (lf 91262015422484) (lf 46730922074131) (lf 46730922074131)) (lf 14027448519) (lf 3227907) (lf 8265006130714777223212)) (node (node (lf 123156108132508) (lf 855785095008075808) (lf 123156108132508) (lf 123156108132508)) (lf 140202699612367) (lf 3490125) (lf 17046683734)) (node (node (lf 11879694508) (lf 1044953874765250640) (lf 11879694508) (lf 11879694508)) (lf 130857723248842) (lf 3383707) (lf 1035940071327055948)) (node (lf 106115691323553) (lf 8121147495) (lf 1144034160575987723) (lf 2416082956))) (node (node (node (lf 102815008792731) (lf 108863999754260) (lf 102815008792731) (lf 102815008792731)) (lf 15101206735) (lf 3227925) (lf 13690830902)) (node (node (lf 7046750245) (lf 828759099599880230) (lf 7046750245) (lf 7046750245)) (lf 141302345490593) (lf 3490139) (lf 102260219002934)) (node (lf 11585104751532957909018) (lf 8523735143) (lf 11543085067) (lf 1117019159478976598)) (node (lf 1630279) (lf 206716307144808) (lf 15435874328) (lf 101165404733452))) (node (node (node (lf 103914654638235) (lf 1044919782924828694) (lf 103914654638235) (lf 103914654638235)) (lf 16644833497) (lf 3440941) (lf 126456320278586)) (node (node (lf 11068262641749675245580) (lf 855785096081817648) (lf 11068262641749675245580) (lf 11068262641749675245580)) (lf 61029942616135) (lf 3359079) (lf 119853479051318)) (node (lf 69823350956091) (lf 7449747505) (lf 14630469643) (lf 114357061681164)) (node (lf 127557846040774) (lf 2105533) (lf 10469670940) (lf 855777391849848844)))) (node (node (node (node (lf 1433759) (lf 111055641018380) (lf 1433759) (lf 1433759)) (lf 129756332400842) (lf 1153061708850118846) (lf 105564659515436)) (node (node (lf 1318945) (lf 936859778536783894) (lf 1318945) (lf 1318945)) (lf 15101304989) (lf 3522881) (lf 704596)) (node (node (lf 12819226795) (lf 1044949475108126800) (lf 12819226795) (lf 12819226795)) (lf 8121032805) (lf 3506553) (lf 1008908577824047162)) (node (lf 1144019321196232862) (lf 2023635) (lf 981890277923356683) (lf 16443441336))) (node (node (node (lf 47830836387863) (lf 127550328324116) (lf 47830836387863) (lf 47830836387863)) (lf 14966972619) (lf 3547567) (lf 9371810775139363586092)) (node (node (lf 2617548835) (lf 101166210138148) (lf 2617548835) (lf 2617548835)) (lf 1144037465621479582) (lf 3391829) (lf 136354072559706)) (node (lf 3959873587) (lf 130857051963562) (lf 3506559) (lf 6711590996)) (node (lf 106115288670369) (lf 8523800663) (lf 85767678558232) (lf 111055640625164))) (node (node (node (lf 102265185861787) (lf 118760006991892) (lf 102265185861787) (lf 102265185861787)) (lf 6107603027) (lf 3522841) (lf 15033172022)) (node (node (lf 162734700544036) (lf 909828290939273254) (lf 162734700544036) (lf 162734700544036)) (lf 9445746397716005126304) (lf 3408225) (lf 918839882200645686)) (node (lf 855787295844221098) (lf 17114718439) (lf 94563637493771) (lf 8486511200076538052698)) (node (lf 15503843527) (lf 9445854497302812360888) (lf 119852807667736) (lf 118757590777868))) (node (node (node (lf 990895282853224602) (lf 1044923081459761174) (lf 990895282853224602) (lf 990895282853224602)) (lf 12765696389844702937114) (lf 3408183) (lf 12885590080)) (node (node (lf 11068532857727317475340) (lf 7453340386469849055280) (lf 11068532857727317475340) (lf 11068532857727317475340)) (lf 108203214782563847118798886) (lf 3211631) (lf 136347495727158)) (node (lf 69823350956063) (lf 1657385143260479536) (lf 15435874315) (lf 16443179028)) (node (lf 120410416455883) (lf 1941725) (lf 10469802012) (lf 999892582073188364))))) (node (node (node (node (node (lf 319495) (lf 999895880608120844) (lf 319495) (lf 319495)) (lf 1679437) (lf 69826438225983) (lf 864776896133988380)) (node (node (lf 2214846487) (lf 101166210138134) (lf 2214846487) (lf 2214846487)) (lf 122610245066955) (lf 3391803) (lf 126456722931776)) (node (node (lf 1062952877965025450) (lf 118760007991358) (lf 1062952877965025450) (lf 1062952877965025450)) (lf 9076870068535266394278) (lf 3441009) (lf 864793389747929146)) (node (lf 106115691405471) (lf 974947) (lf 5637586955) (lf 936833392740794394))) (node (node (node (lf 3288473613) (lf 1071967769371164684) (lf 3288473613) (lf 3288473613)) (lf 5436465227) (lf 17249067233) (lf 123156845821996)) (node (node (lf 53330676293661) (lf 972865490777276442) (lf 53330676293661) (lf 53330676293661)) (lf 69825498701911) (lf 3211591) (lf 16643981396)) (node (node (lf 1450033) (lf 1071984267011932264) (lf 1450033) (lf 1450033)) (lf 16644907238) (lf 3391869) (lf 8486511185782886891584)) (node (lf 1441187619047604256) (lf 1108019663920054450) (lf 1144026463994478603) (lf 936857581996605510))) (node (node (node (lf 1261025489527685140) (lf 1044923081459761172) (lf 1261025489527685140) (lf 1261025489527685140)) (lf 1712209) (lf 3260685) (lf 94564711563308)) (node (node (lf 6912663591) (lf 104465953177636) (lf 6912663591) (lf 6912663591)) (lf 53332689952801) (lf 3408215) (lf 139653010145376)) (node (lf 1573049) (lf 7315693645) (lf 864776894657298443) (lf 1117019159478976596)) (node (lf 9445602264933595480224) (lf 17114800375) (lf 12885426200) (lf 104457765568524))) (node (node (node (lf 18143888236565) (lf 1044943972181000212) (lf 18143888236565) (lf 18143888236565)) (lf 12544308434414017740820) (lf 3490077) (lf 105565599039546)) (node (node (lf 12550791339) (lf 1071957877524906022) (lf 12550791339) (lf 12550791339)) (lf 1892579) (lf 3539297) (lf 1035940071326974006)) (node (lf 12685107373) (lf 140203773452495) (lf 12482723851) (lf 1117015860944076896)) (node (lf 15638143175) (lf 1007707) (lf 119853479051288) (lf 936836688792256524)))) (node (node (node (node (lf 352267) (lf 111063023042572) (lf 352267) (lf 352267)) (lf 44535388872717) (lf 141304358887647) (lf 981870486714220572)) (node (node (lf 6375596055) (lf 118759067353110) (lf 6375596055) (lf 6375596055)) (lf 999920078253867162) (lf 3522875) (lf 13690912844)) (node (node (lf 7449468967) (lf 114361557975108) (lf 7449468967) (lf 7449468967)) (lf 9076870067985174806694) (lf 3424627) (lf 918836585276473402)) (node (lf 140200551866543) (lf 811059) (lf 864793387331960843) (lf 16443179044))) (node (node (node (lf 1543675923) (lf 1044957166320730124) (lf 1543675923) (lf 1543675923)) (lf 6375989319) (lf 17248821441) (lf 139649520484396)) (node (node (lf 123708011454623) (lf 828753601639006240) (lf 123708011454623) (lf 123708011454623)) (lf 123710025195679) (lf 3342667) (lf 819286)) (node (node (lf 532529) (lf 8781560015069509140550) (lf 532529) (lf 532529)) (lf 16040878251) (lf 3506557) (lf 1035940071327039564)) (node (lf 106115691389105) (lf 2040053) (lf 119852807929867) (lf 999913474338046032))) (node (node (node (lf 50031738724379) (lf 118758396182548) (lf 50031738724379) (lf 50031738724379)) (lf 12396644407632502292496) (lf 3260687) (lf 1116987273641754668)) (node (node (lf 15436464295) (lf 127555697704996) (lf 15436464295) (lf 15436464295)) (lf 193520556703776) (lf 3359067) (lf 136354877866086)) (node (lf 1531963) (lf 1941677) (lf 1008892084880637963) (lf 1035951066443415638)) (node (lf 5033746499) (lf 1693419988264583272) (lf 14630469656) (lf 127550328324108))) (node (node (node (lf 10477894764999764770828) (lf 122060286967828) (lf 10477894764999764770828) (lf 10477894764999764770828)) (lf 12618104422856248672278) (lf 3522857) (lf 119859250413626)) (node (node (lf 26941055131661) (lf 972874287944171562) (lf 26941055131661) (lf 26941055131661)) (lf 107598678076771388835266596) (lf 3457381) (lf 119852807929910)) (node (lf 12684992669) (lf 7449976913) (lf 688139) (lf 1117019159478976612)) (node (lf 1777873) (lf 2105589) (lf 102265050841116) (lf 14495809548)))) (node (node (node (node (lf 9887797112474236461066) (lf 909831583300042764) (lf 9887797112474236461066) (lf 9887797112474236461066)) (lf 121510062301387) (lf 140204310257855) (lf 1144000075715608604)) (node (node (lf 12819095707) (lf 111055641018390) (lf 12819095707) (lf 12819095707)) (lf 14832853197) (lf 3440961) (lf 126457528238156)) (node (node (lf 12819243183) (lf 1071965575314260038) (lf 12819243183) (lf 12819243183)) (lf 7047274597) (lf 3424633) (lf 981886980059775034)) (node (lf 1144019871287689374) (lf 2007251) (lf 1144016568389681163) (lf 101166881873968))) (node (node (node (lf 46731190542357) (lf 96760244650004) (lf 46731190542357) (lf 46731190542357)) (lf 14966989007) (lf 3449251) (lf 864785693166534700)) (node (node (lf 1008911880453079196) (lf 936849888300892192) (lf 1008911880453079196) (lf 1008911880453079196)) (lf 140202699612319) (lf 3178833) (lf 123159932829786)) (node (node (lf 105564995961004) (lf 1071975472529522768) (lf 105564995961004) (lf 105564995961004)) (lf 130857723248810) (lf 3408255) (lf 1008918473428697164)) (node (lf 141300197744801) (lf 8121147479) (lf 123152013983755) (lf 91262015406092))) (node (node (node (lf 120407194837147) (lf 114361557975060) (lf 120407194837147) (lf 120407194837147)) (lf 15101206733) (lf 3211543) (lf 688182)) (node (node (lf 7046832167) (lf 855785095410728998) (lf 7046832167) (lf 7046832167)) (lf 9445746397716005191888) (lf 3539291) (lf 981886979388424246)) (node (lf 11585104751532957843482) (lf 8523735119) (lf 94561624227851) (lf 1144040757645852758)) (node (lf 56630687883331) (lf 141303956185305) (lf 16643981336) (lf 855768595756695564))) (node (node (node (lf 121506840682651) (lf 792721498568917014) (lf 121506840682651) (lf 121506840682651)) (lf 1794139) (lf 3457325) (lf 136351925076026)) (node (node (lf 11068532859376786292772) (lf 936849889374634032) (lf 11068532859376786292772) (lf 11068532859376786292772)) (lf 61029942616103) (lf 3408231) (lf 1144034160575987766)) (node (lf 35738356211759) (lf 7315726417) (lf 15033171975) (lf 114357464334348)) (node (lf 1663051) (lf 2007277) (lf 10469687324) (lf 891806189405683724)))) (node (node (node (node (lf 1695903) (lf 909835981346619404) (lf 1695903) (lf 1695903)) (lf 1062970472298815690) (lf 1153061708849987774) (lf 112161729380396)) (node (node (lf 53328528793629) (lf 1044949469739221014) (lf 53328528793629) (lf 53328528793629)) (lf 14832738461) (lf 3547567) (lf 14630469716)) (node (node (lf 16040452267) (lf 122060287705182) (lf 16040452267) (lf 16040452267)) (lf 860261) (lf 3539321) (lf 1144016568390025274)) (node (lf 1581121) (lf 2023603) (lf 1008911876090232843) (lf 14497022075))) (node (node (node (lf 47832447000599) (lf 118757590777876) (lf 47832447000599) (lf 47832447000599)) (lf 16040714443) (lf 3383707) (lf 918828887621337132)) (node (node (lf 6778363941) (lf 118758664650788) (lf 6778363941) (lf 6778363941)) (lf 9371954918371161129118) (lf 3424597) (lf 139652607492186)) (node (lf 34638307581975) (lf 1941613) (lf 3539327) (lf 136347495612500)) (node (lf 141300197630113) (lf 8523800631) (lf 1035913683047514136) (lf 114354578161676))) (node (node (node (lf 119857371906203) (lf 111055641018388) (lf 119857371906203) (lf 119857371906203)) (lf 6107619411) (lf 3277083) (lf 819254)) (node (node (lf 1400875) (lf 936849888703545382) (lf 1400875) (lf 1400875)) (lf 9445746397715736690848) (lf 3440993) (lf 105559827677238)) (node (lf 855787295844221082) (lf 16040911055) (lf 94563771711499) (lf 1035947767908565082)) (node (lf 15436726471) (lf 9445854497302812229816) (lf 105558888153112) (lf 999883785980035084))) (node (node (node (lf 990895282853224602) (lf 12348325910) (lf 990895282853224602) (lf 990895282853224602)) (lf 12765696388194831515674) (lf 3424567) (lf 12885606464)) (node (node (lf 11068532859376786243596) (lf 972891880533131312) (lf 11068532859376786243596) (lf 11068532859376786243596)) (lf 131407277777095) (lf 3285391) (lf 139646433263670)) (node (lf 69823216705591) (lf 1657385143260282928) (lf 16643981323) (lf 12349038612)) (node (lf 13893214411) (lf 1941693) (lf 126454307012636) (lf 1071950177184858124))))) (node (node (node (node (node (lf 581639) (lf 1044931877552914444) (lf 581639) (lf 581639)) (lf 44535388921925) (lf 14093884496544902529118) (lf 8486367050803601473564)) (node (node (lf 4228128799) (lf 936839987327189014) (lf 4228128799) (lf 4228128799)) (lf 122610245066907) (lf 3440955) (lf 136352327729216)) (node (node (lf 129754989961386) (lf 999903583229689918) (lf 129754989961386) (lf 129754989961386)) (lf 8781695141208057757862) (lf 3457393) (lf 8486367067296275890234)) (node (lf 140200686117051) (lf 1007715) (lf 5771804683) (lf 936836691275677728))) (node (node (node (lf 5435957261) (lf 999913472794427404) (lf 5435957261) (lf 5435957261)) (lf 5436465223) (lf 17249067201) (lf 11543543852)) (node (node (lf 53330676293657) (lf 828753601236353050) (lf 53330676293657) (lf 53330676293657)) (lf 69825364451415) (lf 3227975) (lf 17046683732)) (node (node (lf 4362477613) (lf 1044953873557291070) (lf 4362477613) (lf 4362477613)) (lf 16040960171) (lf 3416479) (lf 1144019866924908608)) (node (lf 175926222913568) (lf 991349) (lf 5772050443) (lf 999907976779907142))) (node (node (node (lf 153933775577110) (lf 12348325908) (lf 153933775577110) (lf 153933775577110)) (lf 5436465229) (lf 3162383) (lf 1035922479141011500)) (node (node (lf 1425575) (lf 114361557975076) (lf 1425575) (lf 1425575)) (lf 193520556818512) (lf 3424599) (lf 15435874404)) (node (lf 16644571321) (lf 7315693613) (lf 918820090991050763) (lf 119853479051350)) (node (lf 9445602264933327044768) (lf 16712130791) (lf 13690830872) (lf 4563582988))) (node (node (node (lf 18143888236557) (lf 936859778536783892) (lf 18143888236557) (lf 18143888236557)) (lf 1531287650685190164) (lf 3522845) (lf 112162668904506)) (node (node (lf 102266259734699) (lf 999917875672891430) (lf 102266259734699) (lf 102266259734699)) (lf 57731139018789) (lf 3375461) (lf 1144026463994478646)) (node (lf 12685107357) (lf 140203773452463) (lf 12885426187) (lf 1144037459110953056)) (node (lf 1777863) (lf 1007675) (lf 1035951066443415576) (lf 118757993480204)))) (node (node (node (node (lf 614411) (lf 114361557975052) (lf 614411) (lf 614411)) (lf 12249124497688531386436) (lf 141304358887615) (lf 981870486714236956)) (node (node (lf 10805829787) (lf 1044931877552914454) (lf 10805829787) (lf 10805829787)) (lf 999920078253801626) (lf 3350935) (lf 119860458373196)) (node (node (lf 7449600047) (lf 127555697705028) (lf 7449600047) (lf 7449600047)) (lf 1908841) (lf 3252619) (lf 9371864826031473524794)) (node (lf 140200551866527) (lf 111830139851395718072385586) (lf 918836583665713163) (lf 16443441188))) (node (node (node (lf 1812111379) (lf 1071978764487606284) (lf 1812111379) (lf 1812111379)) (lf 7449731143) (lf 1157564758855778496) (lf 9371783753541599313964)) (node (node (lf 123708011454621) (lf 972868789714862112) (lf 123708011454621) (lf 123708011454621)) (lf 140202833862863) (lf 3391821) (lf 15435874390)) (node (node (lf 106114751783085) (lf 972891882009526342) (lf 106114751783085) (lf 106114751783085)) (lf 16040681643) (lf 3539325) (lf 1144026463994544204)) (node (lf 106115691389089) (lf 2023543) (lf 123151745466379) (lf 1071971068376105040))) (node (node (node (lf 85231410240267290920763402) (lf 118759067353108) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (lf 14027448525) (lf 3293455) (lf 12482723894)) (node (node (lf 15436464295) (lf 118760543928356) (lf 15436464295) (lf 15436464295)) (lf 123710025212113) (lf 3391835) (lf 139653412798566)) (node (lf 34638576050203) (lf 15906480301) (lf 85768618082315) (lf 1117015860944044118)) (node (lf 55531042086981) (lf 1693419988264583272) (lf 15033171992) (lf 765696601867108364))) (node (node (node (lf 1279039888305635340) (lf 130856380121108) (lf 1279039888305635340) (lf 1279039888305635340)) (lf 12618104419007622332438) (lf 3375405) (lf 123157785346106)) (node (node (lf 24741897609229) (lf 7453340383171314171946) (lf 24741897609229) (lf 24741897609229)) (lf 107598678076773038304034852) (lf 3506533) (lf 6711590966)) (node (lf 1564735) (lf 7449944145) (lf 704523) (lf 134705744666728)) (node (lf 1908945) (lf 2105581) (lf 105563585773596) (lf 101166210138124)))) (node (node (node (node (lf 9887797121270329483274) (lf 936853181466918924) (lf 9887797121270329483274) (lf 9887797121270329483274)) (lf 1062970472298815690) (lf 140203773386943) (lf 11543167020)) (node (node (lf 14966579355) (lf 114354578554902) (lf 14966579355) (lf 14966579355)) (lf 14832853149) (lf 3473729) (lf 136353133035596)) (node (node (lf 16040468655) (lf 936859785516154954) (lf 16040468655) (lf 16040468655)) (lf 8121032807) (lf 3449251) (lf 8486484160886587736122)) (node (lf 9371810785588751483038) (lf 2007219) (lf 918839882200645643) (lf 134702523875376))) (node (node (node (lf 1243008891927830546) (lf 108856348950548) (lf 1243008891927830546) (lf 1243008891927830546)) (lf 16040730831) (lf 3482023) (lf 8486367059599694495788)) (node (node (lf 123158188531870) (lf 1044936279357980704) (lf 123158188531870) (lf 123158188531870)) (lf 1144037465621479630) (lf 3342673) (lf 14630551642)) (node (node (lf 12886352046) (lf 1044957173837004894) (lf 12886352046) (lf 12886352046)) (lf 130857723052202) (lf 3441023) (lf 1117004865827799116)) (node (lf 106115557171361) (lf 8121147447) (lf 1144037459110920203) (lf 96760244633612))) (node (node (node (lf 120409073885339) (lf 127555697704980) (lf 120409073885339) (lf 120409073885339)) (lf 123159329751244) (lf 3277079) (lf 704566)) (node (node (lf 7046832165) (lf 101166210383910) (lf 7046832165) (lf 7046832165)) (lf 8302034753247350751392) (lf 3318163) (lf 102261292744758)) (node (lf 105015911276699) (lf 8523735087) (lf 837764092583575563) (lf 1144050653250650198)) (node (lf 12027664488512300269574) (lf 136904835801273) (lf 17046683672) (lf 909811792090447884))) (node (node (node (lf 103364831715482) (lf 101165807435798) (lf 103364831715482) (lf 103364831715482)) (lf 12765696389844703002698) (lf 3506477) (lf 139650460008506)) (node (node (lf 90673421184014633310388236) (lf 118759605272624) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (lf 57731273252903) (lf 3424615) (lf 123152013983798)) (node (lf 35738356211743) (lf 7047094321) (lf 15033171979) (lf 130849736343564)) (node (lf 12175202411205714526218) (lf 2007261) (lf 119857237147676) (lf 909820588183601164)))) (node (node (node (node (lf 1695919) (lf 999907975236206604) (lf 1695919) (lf 1695919)) (lf 129757137707210) (lf 1153061708313116862) (lf 11543412780)) (node (node (lf 35736342732825) (lf 122060286967830) (lf 35736342732825) (lf 35736342732825)) (lf 1826911) (lf 3178821) (lf 15033172052)) (node (node (lf 12819226791) (lf 127557845844072) (lf 12819226791) (lf 12819226791)) (lf 8121032805) (lf 3187075) (lf 9371981919621785370682)) (node (lf 35738356162593) (lf 1859795) (lf 1144019866924613643) (lf 134705745166440))) (node (node (node (lf 84022336846697872777953286) (lf 747685501624123412) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 14966972615) (lf 3178765) (lf 8265060173910305767468)) (node (node (lf 1368103) (lf 101166881308708) (lf 1368103) (lf 1368103)) (lf 1144037465621381278) (lf 3490133) (lf 15033204832)) (node (lf 11437512784544503578662) (lf 893029) (lf 10469212171) (lf 1035947767908483156)) (node (lf 7121298999747529801888) (lf 7986798679) (lf 11543085080) (lf 14495678476))) (node (node (node (lf 981886983952629915) (lf 114354578554900) (lf 981886983952629915) (lf 981886983952629915)) (lf 46734814781461) (lf 3375389) (lf 15435874358)) (node (node (lf 102816082665643) (lf 118759605190694) (lf 102816082665643) (lf 102816082665643)) (lf 9445746396616225063072) (lf 3473761) (lf 1035933474257109046)) (node (lf 855787295844155546) (lf 16040911023) (lf 1008900880973791243) (lf 1117012562409193562)) (node (lf 14564335815) (lf 9187586568371679461560) (lf 1035933474257109016) (lf 1044919782924828684))) (node (node (node (lf 120958896808090) (lf 114354578292758) (lf 120958896808090) (lf 120958896808090)) (lf 104576584825607806998102042) (lf 3473719) (lf 119859653066816)) (node (node (lf 103365905588394) (lf 999917876343980080) (lf 103365905588394) (lf 103365905588394)) (lf 131407277777063) (lf 3309935) (lf 1117019159478976566)) (node (lf 69823216672815) (lf 1657384043480219696) (lf 17046683659) (lf 114357061681172)) (node (lf 14698520779) (lf 1810621) (lf 136349911810076) (lf 101166881308684))))))
set_option maxRecDepth 524288 in
private def p16958 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1fa4bfc0e312fd28865108262944b02bc0e14a13852a284a511c36f080d09ee151827a944312fc28d83d0943f12f41314a1d87620f4250dc11b032d084612483410421286604082210136285e12282cc938f271c0d140ab8156008250ac12b01f1284e0ff828a942305bc0d14a0f81c60cd2506c0e302b5281e0078009140d282e1d4852a81f702f407d4a09938a0f42503c249042128160058009140702940374a018a2a0f424ffc25b04f9254e08d815912a527f614a829093f7110425249f9812610ca4fbc2e5066527d614d808085bb0d3c10f42d785ba0fc416b49f3822a04ca00bc027041a005a4f7c09313dd27c611a82be93df045c01041b9837a06e420049ed84b609da4f5c34b067126964d281a093d30d8420c49e7822e04ca4f2c185004126e608a8099086525c604c8970936f072c0eb44178486105a4b9c23f03b925c60918970882f105c4b949af841a00520d8c1b10801269e09d81530a1612024b9c12306d125a604c82b892cb072c0ec410389360faa07fc10307fa03fa49ec33f095d14ce1a584008a5f0d34082440f8246103c0cc45278846259221ec43d080d1496296852189c20b1a28fc4b30a5910fe004843e8a2f0f8c4dc419587c60652042c3ad12e500fe042803e8a1f0f9c4d7450987c626da280c3e3134d13fe1d6896884ff0f9413f427b87ca09ea13bc3e504ed0bb61d482ec802f002400b4051801601420ecc00703b1004e004801283ef003c0fb41d7800e075a020c00300810056004801489ef092449e42678756099a132c3ab04c9098e1d5826283f3003c0fc440787c6101a0a8c3e702a109f61f2827c84f30f9413c415587ce05520a9c3e702a50f4e1d383d284c30eac130440987c61022177c3a905dd0ba61d482e885d70ea417544eb8a2e13da263c517098d11f628b847c88d7145c23544e38a2e13aa257c5270a49127629384ae88e3149c23844538a1e114a223c51f088d126e24e849a891b1274246446d893a11b2233c49d08cd116e24e845a89c3138c27044d389c6134a264c4e3099112fe27184be8967138c259446589c6119227cc50909f112c628484b089db142427644f38a6613ca247c48f0a0112de24784b689af135c27f44a18a4212821f5c52f07d514b629683ea8a4b14941f5452b8a560faa294c52907d500be041802e93a70f944e9440b87c6102a4c2c3ad13090f861d683e087bf0eb41ef43d9875a0f621edc3ad07b50f761d683dc809f1094200402f801600bc032804e88eb142423a407988020e4c19c407780f20ffc03b49e381260b4405949e181260afa0e3c979057d06fe0e383f3037d12b624784ac807f00b4021803e93bf025c219444d847e0c3200cc44d003110ce11a8020800300042198442887f10fc00b49dd822e04da4edc4a50957148425549d9822200824ebc1130041275600f81328583090c160445188a20062219c50f0865112600d8132888f111c00c44318002006422484308953123c254443f887e00624e9c25d054209e24e8c2a10ecd273e00d813693870e9c4e149cd824e069a4e5c1730341272629a84858a4e12124e3c51509290f3e1e789c587d6144c2938524930f261c16449c387620f3a4e0c535099f149c26749bf825a068228ac5170a29113e227801889771324271853a8923149c25d448383421244241440b87760a9420549af827605f40a945318a6614c44d749bd846e00824ddc2430579254e04a819a8a1714cc24144418a4211021c7c38f07d6254c28549b9887a102a21fc4470a3e10fa225c01903b2112c253c50f094d00c601884578032113422b803e89fb047c063445d89fa1172251c51f0945112629084488a0f14e41bd8437886e141a4dbc3b1081225364a583cc8a47102421ec531087a120629183ea832b0ec44a64193832a006c0c9443b887612024dac03d1367031444449b181420b224d7c3b1133926564ca8482886b145421a8495034126b61d5825904c526ae00f82be933f0fac165899f0a4910e616484e1087212640d14491887a12424d4c3ab04b2137425e8262934f0ef420549a5892211e62998478934704b44b049a18976267e29384da933b0f8c20543d1874e0f420a0c03d028112f628b84bc899b1334299845e93370f1420d499989a6138c24549978a6613324cac5330a21264e21a847d0281143613c838f09a2145c28644b98972130e29984c293230f0c01e826c92b70e4c4ad498f82d610024c6c11b01cd262e1a5829503fe085a4c4c2c7130f145428b84dc930b108c1ed4983875609641304981830e05721f0c42907c125fe0b2816092fb109c4bdc169080125e600e80b288af13f422b497787d613ac28b852892eb0f1415b497387b20f1c0ee4971848600824b7c299043925b604982b887bf0f1c1ef496b853208824b4c27107c1259e1d683e092cb0eb41e283dc92c7045c1b442bb8472080a15bc2bb003a0ada4b0c3eb034214942938492872b0d3c1ca895f853a05b4200495d872a256e0b58959853a10024abc27712ab0fac26689538a66148a274c52709d103d607a895187d611d4284852a929f094c010494d879e10244a5c511129314cc2984947874e0ed41e84945874e0edc1e84943868604ac1bf494187ce04ec0b88150819f0464067493f87ca0a8412e8276927b0d04107493b818a03621e6c3a70799) (ReplayFast.packedGroup 6 0x49c1bd4633825204b43194b55824e2a924c4c24913120f424aac95514c529d612d8a74886b04ac21a44a7877a129a47fc1270341239e47f80d111cd2d4e11d823d16392d461db83b50cad2d3e5a786bd05421aca5a7c2a505461aa256cc3a715b12d360c381c29697108c2224b49823a106a5a3c427030e1072018c00300612d16152852115612d0e025827c962b097458a4b4182de107a59fc2a5058d26c615289b09647131c2684b1d88462c7256fc16315be109c5914b3d84ba09da3a3c2a30e8d2cee0bc840a8e9f0a9c151874e879f0e9c1e74b398742056a4c3c98707a1280e0088a02966f05e44b04435886a0f3259ac98913851cf612e873c966713b45244a87868e12ba277ca8709dd2cc61d584ae965f0d140e784c0965b0eac4aa4b2b839e28c23a5c2a70e950c2605f830896530a843a84b27806a175a592c39107260c0a591c187152512fe25f84ee96430a94203418f80b2063c146839b083929c624d89cc89830eac53840498982116c0244045807a130422d8044963f029404f85ce963b0f1420c4acb852e059c5654b1b824a040225fc4bf04cd0c4e1a28312963328dc1334b17854a2962549ca93083920c64bb82ea901320a4404837710612c56153827696270a8452c4b11803a06623a3c2a50e8d28061d88a00961f05a45214b0d88462b72585c11b161302540cb408d811a069a57dc33f15f52c1e1d6842908012c161de81790811286614e851b09c22862581c42708312c061328aff897e13ba57ec3c906192b7e0c38ade95f70c6c56c4af98a260f4a553c3b9154d2bde532837b01a20bea57ac3c706051d36153874c944309645104adf884e2b7a521c3ad1485040e08181a495e7006c05b45318a620f42578c25504e20b52577c323060928861da8a20938f271c4a24aed874e0eac3524aeb86a629b2574c3e3095e144c4e14ae787c60ec45044ae5822204da571c51307992b8605385b895bf0cbc20f4add878a107256dc84310d20b144364ad9938a0f4a56bc2a512992b561d883b70cc5293e0a3879a89570ef45274313862612aa569c23504ad2ae61a68ab88227044c0634a91852a2a424d7c027135d12e612c84b884ff097413f4acd852e2b3202ec09700b92ab614e8aac94cb0c44532430182420c02568c1790a0100fe001803e9303058c4c044ff885213fa559c4231565266e211899a959f04640734acd80ae0a3a565c057051a0e8c0b04ac984862b1e08e8020958b09241634ac387c60f942d94ac187ca14aa549c39d02b511ce28a83cc85df02bc54940f992a203e207bc0f7069a04a42a940f7867a0d341a580f70aa615e42b58473017a0c742718ac105dd03de19e8009001a03da560c1cf0ad903de1a685530af202f407b4abf830e106a524c315017a0d1c5244abd82260332234c315017a0d1c06dc0db149213a423448a586fe29741e947e7884a1072252c4a50fce22924a6c3b1129a101a55dc5e9017a17ea55cc0e30201129e1a984090a6e11f4275813f071a0bea21fc1cb044e083400b843f088600ec25381d68a1b0d1417444ab87660b8c28683cc80bb0a2402e44a580d601943ed408d89c21262020c08d04d20102220c33f07d5004e220801283ef129425581f6956f0d4c0bc8a6c956b14c44e14ab3878a0f62185c2e305d10c1e1858399060d2ac61d88406955f07fc1994aad869e08824c2c3c5130901ee0b3807a95570cfc52c4aa9825a069a553c353080d1486290853a954b05e428081a11547126c29e4aa182da293203dc29700ae01ea261c4c313212a7e0c381630389136614b84008987130c26c4a9d852e02024acc16712b12a6e0b689f4953317442fd80350d41143628984e905d113361f2813b009a1432037c4cd00dd2a5e0b18400952b0f2420c497b885a25ea549c29b05b5097e1c5825f05d92a460ff821e8a3f0a8c13b44f78a3e13da082c16d069e0412547c17903452a36092837a95170f1c44bc42b07b51f2e01a89ac871f0b8c1d4838e8f8f225c3e582070f8d225e104820b112d296652c82c89513095416f4a8587ce2a12543c4bf04c1087614e821c950b12bc289894489af0ae420f444f89ae113a0cac3a702fa0652504c3a714112a0e12d82629503028442141418786050225cc3c3007a00d413684b904c529fe295843706f129f629584ed05d129ee295843706f929e61f384ae9327264c29b4a77868214b253ac2a304f129ce21b852a943f287c2944a71946e0982537c3a7079a144c27484af070e0baa3f3c0690fcd276e4ed81f894db0ee42044a6b81220082534c0930041299e048811503660642532c33f149114c6298851094c7096c13c47b98412081c3dc4a618256258252fc37b14bb10dc28c4a5b938209e2222c14507b90c0618080c8802b1174222801494b313842964a578236008252ac34b0669294e212841894a302540ac811b0321293e0be894512962672526c29d0101292e190831d0d9126e64dc81c892c7090c4b149b993720b7a524c2e305d5291e27984e6948b0b24270853a948710ac2004a4182e60fac2468154947f046c0cc4a3d84860da251dc34d080128e6295843706fd28de25f852c946b0a8c1644a3387c612ba518c49109d20ba41c58260945f073c109427f854e09fa516c25909220982515c17302a928a61a08528940f0d045034a2780ae)) (q (ReplayFast.packedGroup 6 0x712077c3f101dd1efe1b4823d067111461a589f685a30b4422847b7869e25ea17fc119020d048611389648193048417f80c88f6b0d340844451847625b20fcc1cd03f211423d9c41907320cca38fc11713791c06380871f0f821ecc06b81130f6d1c063da87010e3f07c43df47018f82034c3d946df8dbe1c7c0b887008e0b1bf439381710e391b7649b86dd02fa1c1249bc17902e61b5a36cc6df02f205cc36c4867928a1bf242fc5bf0bd200d430f47bd852e24da3dcc7b910bd1eee3dd886704161ef23ddc20d040e1eea10dc02d0435293e1d68a4e964f09040ee46f585421bd24cacb270c0125860b98960859b0924166483d928a26544a044a5894a20f2601c29b009d210e4218ad0946f26b41d58a3692bf0d3c4af4999933209f2530c34314c112b60be851683f312b40fc4be782c6057a43dc3c905ca2f9a43cc87910f621da0fdc34f025e2edc59181fb12dd3006091833497f72fec3524bff83fa0cca5fec31b062e1b1a5fdc1cf0d2d25b6144896c93af275c1824b8b97161a825fcc6c9017a18aa5fbc6bf017a18925fac0af05b12fce251849e8e8b0cfc1a087308e871d0c18887448e830c5c18d874097e30d34172833485f70f0417d4bef91c6224c09e890897db0b945f5c35b06692c6e0b889410342037458d4be982e225861f38960972b061c0e04929972a24a2571ca3115c52f9e1ad830297cb0f9429449ef848627ba5f1c1ff15992f86121823b13ed03b604b80ec97bf0f241ad8304977303145dc4bdd85462ac225dc2590776102c15284ba97b705f409d815080bb0d34071815f02b60e8402e833895ef0eac2e44707823a26f236fc7290e0e05f436f4aa3810e00a422848d38782031457b4483928205c424140d581aa233447c80d111c5035606a80d701a6234a06ac8bf01aa22ea547c42717621072421caa3151d20f63df883d00ce210a3b6c3210ed92f6605e86c897af197405e86168edb0c7418c876c97ab05ac03e4871812a056402d444790e209a4432410b8216111a0ecc1cd045607620a9c13b02a5184e006800b0f9d181e0b6834d173516f630985bd014e181a302c5cf0b960a942eb45dd88520b7a08cc119018d08e611c81dc8b770a942ee80a7014a16ea2eec5dd014218125e9c29305560a325e8c1210199190619f864094df0cfc133c3a914de0e141c18830809301241334bcf8476080a5aec353062e0652521c34b14851c6e38d817d0ded288e26d853514460b1a0d1c4af14b2124c14f8b5d03452f3617c82f5122525661a5895883af08ac0e681d6836b06d40d5840090f70f5c43d4bcb961a09ca5e4c2e5141d264e1dd8993081513de1a084f6978f244417b88de978b0f4428e849b15512f0e02b8bc182ce05725dfc1f5066527f60ff89fc977b01344e94bbb8292070a56fcadf05152ee609d813e97230964135497792ee1432023c029008d2bde09d8171027d28360b28a0c89d70b8c19f85350a6e14e427484eb086e2bda59cca0f01c62ce2507c34d141d2bc614c8af0969b109c5a64a8985322a2256ec29717210bbe21682ee9573059455c4a9186962a42555c42315b903c61f180f0887f000c21f445787522aaa10dc00308ad086610d83fb04312a1e1d48a8696330eac58c4bb7825e00825d6c42505262eb25dac33d0a512d6e5ad899a95bb0f1420c812315b9123e228848f06b10d9e1e483670835297652e83d097670eac4d141a5825606925d8c18b175f06240104bad85560b6a5a6c16316992eae05282c897530a8c2804ba7974a04ca4fac16b015e27d2476ca1b117b024404a807c8ff3023c03047ed854a149238cc09700ed03c61f283e70e3103be1f9808081db02640ae40eb81d623b440180ef118103ae07680eb01e21fe2076c7ed01da22f25d2c111022e0cd25d1c11101cd2e8600d8130973f02540304ae9874e2ba25cec11f0191252e0b981a2926f015414649279272249c202893687630ec44a5499d82e626744e4815497370a6c5834b99828a0f6a5c2c3b117090b7614e82dc972f0a5c1454aa5825a2a925cac3d712192e4e328817d0cc927960c189e48a130c6c0bc85089723015c1484b8f91ee24641b9892083330b5416f82af0155045608a8198971b05e40d04b8b817a187a5b0cb6109012e2601e8b87877612ec2034b8587760ef43784b83878e10a41388b8186460f6252dc3bb054e097452d8406951310a41388a88969305144c2473d84b61cf20c6c18d1692056a591c25100412bee14f841e897712ec1364531876214c2500c40b140214da376c3b5076e1bb221ac31b086924ee1d48afa89e30974591827888db13c4236893a96d313c4274849b0a0606845b4837a96ff0eec12e82a714b626725bec04304d92dee2118add16ee0ae2532c4e314c92916522899c96f30eec1de865696e32dc40d04469818a11a217dc0c505f52dde211899b04862b72591cb2304d92dd611d82b896e7093c0104b4b878a2d2a4a5c3d1129610225b8c437092d04d612b801f02692dbe1a8829f16392db612182b889af109c26b44c389860b1a5b5c3c908352da61a8816f13352d9e591893e94bb29741bf4b6580860b22538ca7107d52d8e094837a914b09241908129114929ee0958a7a96c3265c13c4b5f854a2a9a5aec16f16192d6e0b789be96b309741508990947f058451f815c96af) (ReplayFast.packedGroup 6 0x245e0968b8c8f8310b405787c0921b0cfc574490b8902142c287480f815e26e45fa42dd853a0b721aec35d06be0082236c46d149101be037827c901b049455c480b87920d6c210420980a62eda0e1c9f3038506ce21381b318c9081e407880d0412081c405480d92160834406480f901e245c105890c8ff31fe403f4ca382920722650c06117a92ebe15782b1175d230e18e88c2992f05b464b4b6d830e109c5a38b6d08352b7e12c8c0c850f0a1c56f4c9f830e28960a48a2483332fd40cc82b10865323e1558c8e83330a6c0cc4aa9814a2aa264ec09f034d317e4e689430136317a64dc2ab142506662128198993309144a14447888e20ea63ac2490682149202dc05b051d307e0968c7496df0d3c4be4b43988a250402580dd183d2c3e1a78b0e9463073c19f8a3109b6140c5628b6f18290b760b682dd00fe07d45a14beb86962faa521c16b053a290a50fc065143d0bae271838b05d5325e1a7810695f32cac57c4af190f62bc415d8c2e96672ccc2954c9586c22c7219dc2e506b60cea5a7c33f079d25b60b28b4e882f2e940984159882e05644fe4417869607fc4b6833705ca105a649ca1317c60e7c4384c9184860afa438c29503fe25b4438828e86570a4c155839f07320a2c1958a52944f059c5134c35855630d45294c6b86b62f22529c2ab14a52dc60968b70969b0a5429949a993522eaa4f4c2af13d129a649f8b4d073a29a40728c6a952f0a541a58a96991f2d1c1cd829315bd32361ad8a9499170aac21282d899130b941ad833507de2a523fcc7f90101255e1f28956990f244446f82f91241321614f83511605129e0628319094d320e1a6833499030f941e74c7f81c6056c63ec3a1137920fe01a80a1018a20fa63dc275040531e619f831b079d31de0b6834f02112dae2128b6a95c70d145714977868a0b8c4bb4c6d878e0f72610c24513152fce1ad8afc926301441cf8a12914322841348930969f0d34071897f02be0e5c1d080990802103c507493f82c63082496cbb11831240e1998339023b047407348f583ea24fa44dc13b0cb5225645f83d711811ffe1b78377120500ae5a78c6d0d690096012880f00561ffa012c025004e23d23ebc1911606066a090c20d039604845f981d08943002400787d68063002c0184285850a2f3a22ac04d16fd056e0b2815a8897115425081d0845f001c117844a8f8f1f1c44a87c9041a226a3adc34f0eb508961138229044a24b263ac34104920df41a88b1d18e70a7c5624c7185be024c16a4c4f989e30b261ac4250fce0b6461a82d498df26f411e8a0e93f72f7c4fd801698db1b1415386aa8e971d2c3b34c6b830e31a60b1815a98cf02f43164935807a17d247ec93506e223f24b8c201051e0a444b8839f0675319620d89ef0839318e03b8081052e2e7a3fac00d00121fd225fc1cf097e1432630c39d07420c12321c6430e6e0d243264643868e0d143214c5f848a2eb262ec3410901316e0ff8450871f0cfc1c74c5987ca0f9c33649a587520cfc53c48d382e226944694c578cfe17bc026866486ff09241bf4c5586b627da464c8c911ee034446f4c538246065a628c341067e1ce24cac9950d4d268e19f89a2989f0d7c4fb4c0b98161732626c5d50bfe00d43524c4b82f205cc3274c498cca143c3284c4787ce2b62622c17102a5310e0528a5898831afc2fd80a50d051c1619f85e08dbb1b743824c3f84ba0a9c135440b82fa102a280c17d0a011c0e5c283c30e052d5e1a18b56985f0b946174b2b868a2caa590c3bb164101760b2805c97eb10b45fa40238532008a5efc227136d2bc61728bde94f710a45784419884a1062309c0090c2522961a18a7a856b0d0c452418f856a063a563c333067209045634c058512301261ec09514ad040e1f3810295c7073c5714aff848a07d410e498185c609841888aff0a19210e1528842850f0e8c1cd8b47050e260260cc42718312ee61e08bb8895b0a942564993807a264a61dc3231515071e04981c6932705f409d8992908702944214c1586823052553c35309d62a9a0a0c13b028126e6216829b02d626e4512404f8532013a61cc04d16c1297e52f83cc981b0eac6064bf585362fd217dc2e305f530de1a18528986b08dc49b4a21806a2882619c2b518660a3c145809507361082619c3fb07e21eca618cc3100420ad45474c3185660d8458140fd8022254407e4c2f86b627dc19d834d159d30b619c8333185704741b44c29825a124c4e54c2787aa100250fc3ab143d30960328a589833306420e4c23876e0f3a610c18718322d1a5cac42702c62e5260fc96d183b0e7c4fe4c1b82e6102a20cc3c9055e0d9420c4c19884e070c0e089ef083522563e38894955f17f435180350ba51ef611882028f6f007412b42e98a520e1c17442ad869a2c3a033c2ad0f7901461a58aae80470e443db40158046019c00a8050982f0d340718165020d3056124837898270d045744c118d6e188c52486b88a1b073c2864b7196e20dea607c38315b1303601a8a1e98171a74604c0350bed301e11d8a68906f000c00388368eb709544b547498e920a943ad4c05812e2dd2512c42d02d6289247fc17911fd2a361a68bf102020d44546426184b2073c1304a6b81320afa4dec34d01c60ce24b6c1ff13d525561f283ab12a925961a7821c926f048c53547c182d6))) (q (q (ReplayFast.packedGroup 6 0x52437f83cb0c8f2e74192813301a918660c3818b156d10562138ca1083e11244ea82b9193e2ada15ac6090eb2062415a841518610ad63ac8609084e0f2c0a4832109fa186414b8c8d16060c945ce839b119a238c492889312460a2c5fb823912262f341348733056a191a3acc3cb0c120c8427e84271942106c1e48325157a05244668bef17ad1866155896889fb2c4c304861909fa1d645a8833f074e0f343b7c51316460e9c2898af90e151d660b48427074e1afc32e869304920edc4a2834114ba144c28c851b024a29e421b84e10ce230540c38afa8e1729e433344fd87961824534833f09fa2c4c30c8169084e0d341ad832516a21c2a27ec6090c322c4c53483cb172a05a4213834d09fa1d641e489f705ca2fcc52982ba8eb32d441e58325067e1c2e1e7870b0ede1d62589c61902d22c4c3044a698c1229a430c4b9582d2109c20f82af05622edc6444b13884e2a4e0c3805d81c601745494a6987960e9c32e8693076e25141a0851314f219c40c38cbf024a32e452f46199626182453486410c32099c0c38163084e185c312861d076e251412485190a36297421b84e1024a305457dcb95038a0d4457d4a858c3a2be430f4a698c8229a458986198c32099e05e82668c330e9c30b8a850c3129a61e58609197e061c5b58ca90c820494534835114bd2c4e65e8b1281fb04a407e4b138c82189c34986bf0cba04a45894cbf82922e5265eccbd0c112dae1ad8b6a94d3061c213841f055e05245344cbd8c8232f433883e719560f3a65ecc8f0d5a1adc1da83e514110dd614d837500cd1bae1db86ea8c131824365831f0d322be43534cbb8a36138416646098796292c48686088413038c63f8be7167208f41044cb986a22ce2609c9a50ccd1cc61a986948c130c8460986928bc3178430489b10e610dfe094837e994305ac644c149038131b60628aae8c930e9c5748649095d2fae09181c4978b05ac26c4b2986a22efa324c3e50c912ade057829b194119ce33b8673156e1992591ca790cd12c7e1a0837e96330f9456c4b13876e0f3428c843706fd18fe1a083430c7d23ce354804d0be923561ff8108918b231446a80d111e511ce1c184728c9710b43ac428585ca2fac14243a5867e192a19dc1ef04310a1617283a519120a1419d4235846e08d420f4639825a18e2588c1fd00412bf6072802086c30d8c1b0802092ef04644444969884e0bbc1298bb10f82107c1b181328dff0f241ad8c8d08361bfc4b4473586821cd21b3c42703120d9a31cc1290c711c5e06287168c1f0ecc5e2428187920d341ad828118a9183621383c9069a0d6c62a8c8d083608ec0c582b885030a044be460b8c1e182c12e860c8dff0d6c17286fe8ea702f43b146ff83b608ec6178afc8de30e7c199460f84b6096430743c3839e25da1dfc3c30de20efc37f43c387820f0c3a94afb884e026c0d78afb05911c460528b128e170f341e7851307ca0e1c1f3871509d21c44286870a85030a045814b0183e608c412b49d1884a0d6c5f88c8d16d603844e8496f964625ba532ca650a512746158819092d7080c19b405f80be025404b841c9273090c616473b84ee2cf412d873a90e307ac4c5432b85560cac64d8871163d1d261e48748922b0e9c21a838314c1217614f835112611da60e78b010a1903e600880f880cf019c010474985ca295456783048e570d0c19f864c8983007c588425f8a562c6426084ed04bd10f61f1843c8c8b1d243b4463d8c8a0d141a3863c8c8b19141a4872a9063308c37e411d869627ac08e83328f7709541a5896a8e0b0d043824763875220c22efc09f0bbd1c561f283e70e291d864e887608eab1ef415d81f28e970f9c38e464186860d0432047478e961d24188874716511d263a4876305421d523a5c76906221d2a3b4c7490ed11ee63dd87b910b923962158c6c85eb239417a82f71229239646c82f311c924ce48d890f041a204244cc89d113208343e647bf8f7e0cd2480c01b01651ffe3ff893912020dcc4994cb7922a239417b8924986f0a9457042eb867e0eac05e8c3705d630320e1c1c3039112fe01a831105c612fa055c0ab00f932d61da83ce95d705f457542e9879a144c28a84e905d1322e1498c8a99670f9c6114cb187ce0f3a4dfc171137d32be06e8bda8c6304a43184ae598ee2b9464b4b1f87361f9a30dc0bd0c35179e2f386c492132c7c4844b4186a20aac5a04703876a1c0a61fc3bb187d2b861dc8aa6944f0a5c51344a180161282174c3a905d113ae18e84ea887f009c21f4aa7863a2a9a484cae10bf10d961b2892c91fb05e448447ff8ffe23f2656ca83146a00bc53a430983a60c2261cc25d054e30e2655c3b5076e1bba207c095081d31860638c608e9b1d1c3a546df876e0ecc37c40ed80b21b7c14783a301d91b7e02c82908db31b6436f47498e920a8c3a64c5798ae3122374c31f0dd12ca6594876099530ed41d986ae994f0f94530498f853610b44c74ca5803e095a0d8c1a90361179e33781730d01027e2de809f014a179a629c09518a51d6614984008e971d2c3ac4a9d82d62a72516ca2d0a6930d62488260968b0f9c54340fd869203f2511c29318690dd6154820105150dae15283a7144612bc1ba836b168931961a18ae69673059459c4b8d82da0a7403e49f38a6a121428749b980ca143a485c04d1215) (ReplayFast.packedGroup 6 0x5240b580a904e6247c19283c906ce027c0d98b73171d06160c680f1030a0f2c0b58427194506160788185031204ca0c2c18d02d60f2c0788427177503c60c68013030a03c40cdc0a918ee04bc5db8b7303fa25920c2c18d00262a84078418384122ae2078c18d00260a741a580f1030606141c981b5043d06161e5814901520d2c5d381fb03722f44144418381e2004c1a5818d053a0f2c0c2839305ca087c0d881830c8d061607883cb031e004c0c68149030a066c19281b986ba07ea0cdc8cd123e066c5fb4185889206140df419b916e05ac08e819b12460b140f6891a81e30f2c009834b031a0a740e180f102920e4c17281b901960a2619280d4838706340b583cb029203bc0e1421f87420d2c14e8c690662087a128c1ff15b907ee1a58a5506660394588419b86960af44dd8bfe823b0a740ff805117c603b464840f180260474078833f15b104760ff811c831f0634009829d015e066c144802317aa094404b81fb031e2ada144c18d079610b414e816b069614cc4ae83911936094415782b117620d8420a425185de0944547419b831a004c1e5819b06c907ee057829d17aa025c1a781fb051204143e0811b12dd066e14e834f085a256c0578bd5072a063c1bc8097033601840fd87c086f3284c5cf8a2486cb06341e5842d02d602bc0a481c2833702640cd811b024629520ccc365025e06621b2cbf5175e1f02195c3470ea50ace0268a74842f2d0c10b8050831b0c6c0c64217891a0d4424a418d86ca0edc0c683cd042e0684195839705660cfc1db83cd0a3a126c28c84370a2608141d484af07ca305c33f85730ae2188c21a8b57128627340ba82290052029455184b704990ace28c8437067e07fc1a5898b048a0de41a8893118660cdc1598afc872f0cac1b283b7031a0f3428c8437034217bc19f83970bee0f9448a4397811217a46108942865706341b2821703420e5c1db833f065631641e7432b876e0f3428d84e10a260cac4d2866f0cca262c0528a16872f0d942f6833f19650d960c682170342194419f8c470c9e0d9430b8c6b011232a4640865886cb04ac1b28b190cb10d962f5832b0cb602941b281a6842f06340d085290c320edc1e6851507522434344833f042e18b40448be50d79085e1e68519086e0d2c1cb8943052a07fc12282168c332b5433183cd07c60cfc2898b310ca914a60c681a115aa0f3428985110a2a12144a4880b0c3219cc07883a9067e14a2339c1ff168619dc284876f0ce51866344866518921d2430c804b1839202e56a83cd0a262694327474b960a2174568474998ae1a221cbc3cd0a260a1e54383e50d79063618d818c84cf0d6c3a4418f869e0a644bd839707261d2a0c6c18d02d2063c2138a93031e068419f826718b22b62133c42702d20d3c0ff8b4d07220e4c19c80e11861063e48681a110620cfc0448b190d79063648681a104ce18b419f880b031a2c64311418d82c6109c14a818f050e2a5c159839707220634010480b8342202c1db83cf15223162133c34704cd245661185ea90632b5433b83e7169d202e30b864f068e311a3b7c35108a11d661a88bc88a3f2f74594851e811307fc4de8c7f073e02223a5ca0d18de2792399ca8314ea019451a470b87c61bfe1d4893c8c33270c2898485032a2f6c304c35101ba295227dc2810c19068627d81a10d2513ee00981a109f61afc6208cbb0c1113ee37f8013034218646558341074e197436584250e162ff427d8c8d16d6189c155816f194e1ada385c1a118460f341b283e507ce146435b8671086e305c62f86268dff0d045734619802606843414609928e1ab227ec6ef14021bda26bcae91061125629e8b0488e70f8c3a5444f876a2b8a1b2c3a70926125423984ae86b30d4c15a41a1889e0d9418f80130ca60edc1e685130a3a126c27e8359157204944ee84d703410d6618f861d06b2099a27ec3a705f61c2a227c365002619e21b2c345063e0ba40e78ae900260f2c0a38655076e308c1e683e50f421a9c1928365089e13ee63589d089af05bc59c44ad853e05bc405436580260edc1e6851d09360d1433d83650d3e17cc05281a7024a2ae44e68a8485d30e9c1748385070629f2227c519086e19ec353861f0d3a109448a8b4116ad10ce640868e86d70f8c2944365874e1dba17dc33f05f50d661a383450c390bee1a08692850b0f2414242b5862a0bea111c3bb06d5062e1f3890a82b30f945b0410d877612b204fc3c906c9022e0ce809e811305646494031811600c2041c0631815005604180148027182426b801303160d82009c609056a135c37f84270026062c54a834d17c22eda009c609084e0c8427e82b509ae061c30c86ff14ce06b40c4818b00c60f2c1928b9d11c622dc5db8223124a04340748403069a0224219823f12362f3401483591022004c27d40898446249408680050806248c3d98089057608c45e6891b0af60d64014844e8dff0c8427e82b502d61ed230cc60909ae062415a832109fa0a5c1a6897d072230c226bc2b50796182419084fd084e05ac26b836101522eea26bc34d084e32840978b950836107c1cc8333180a301c03b42b58c120c8427e82b507960d6c1b184d70292191a26bc3cb06c6109c0998ca0882b05ac2138ca1083611244ea83911806135a15ac2b50c120c8427e8427079610540c481870c32)) (q (ReplayFast.packedGroup 6 0xcfc2e3845306a2170415a84f509f213a452485bf070e2b042e6445382a2174c4cd85c1030e0f042e183e70276172c2e4838f84b20e3a0a8c1510b8e0c7422141518b96172412c8b830b9e0cfc1d481510b7e0d741c385b90b9a0f941508955143e29620a8c33f06b60542189c313039e1722221c5d108a617241e284430ba62e0c51885ce88b30c2c2e044538ba2027c2ea430b856a291c185444385c60d14213850d09ce13b427984430b86061c20d8351056a1702221c3e7141510e663386ca849f093c2e8437d93ca31a21bacbf91199024e04980b284370eac32a408784921b9a014c3bb054a09641f183ab162e28dc0e1852d087a145c0438029099208a4087821b04d90bd601a865485bb1f5c55b839b06e90b464b584c116710a1606280368347173c2e28af7033e18d42f4408d811a2eaa0c4c35b0311067e2e2819f0b8506264cd816f163a0a7c5c185cb0b9e068c21c41518312266c1d6818702a106262e981890b860f9c14241898ba60f141d6818914a617341f2828587522cca0c4c99b030e17142e583a9163a0a7c21185cf045a171c4ac85b9121202e42f68c4305de1e243c588710b9905462e1818902de0ea42e0813b07ce0fac246815101ba0c8c6308284845b172c2e785c903460b3426d849104c217420d1c19f0b862bdc04d890905a201ec2e6419f8b9e2bdc1f38481095e2524289822d0b96306c2eb819f03450b461f282d10b9d067e0538af71212026c1f3852d090212bc27089490a06144c11685cb1836175c16885cd033e307c2e3419f87ce12bc289822d090225242e58c1b0bae0f142118503154216fc4c58245033e2982168c52d09a6274c0258076845b17544a285c083fb0cfc1a1862705f607f419f86a10d9628742898491045a2a644d686ac845b287428984cf04562a4435b422b84b60b720fec33f0d4217440fe85fb14421ab20fec33f05f60d0c313833d053a05b4550807f011e05b463b8c97096e2764318836103fa1ecc4b78427016d07de19083d2827b0a6458340d9827a03620efc0910165075e14b837c8297052c0fb81df14de075a0a5c26b025a04e40a5814711ed052e0ef8139029607c447c420b817a18820fbc44b03be075c09c81470f322b641a1862683bf0c840ebc1390c722fe40a388be83a30aac52981230fcd01ae2138abe80d300dc5e68cb68083045c4eb403791be079c46c8037115a2214020826911c2237c4f1806303a21fba020c04111b6236403481d70082236c0e6822b03ed01a602088db11ae082c3f7403785ea1fbc425806b006d01063f78041115a212c03582f5006d01063f788df10960104453806903a307b401b404191ae237c42581d1110a00b416888e10886077c46c822d0081077e0ef88de8887237c44282d111c2212c01688d703a223743238227008301041348459095226da01bc8dd11ae26bc221845303a2212c01b884b005a22120e8c1d111ba0bd60f688de83a3235c3f788bb0ca2238c17380d50c92083432788ad03a6072c09081d105ea127c4f784a311c22f7c13488848ca307c446f464f910a010c425464991be191e0f388d88c6b0eb4211895888db04a405e846c8c5f07fc1a78051066e0e7c070862f13f918c660389f912c90df602b80e306f9177e1a6816d0211022e04585de8c5f0a744b289df05150df64b68aca833f05bc20e841b053e0d444cf819f06f918b61a68a0d01c60e843df461b87c62cda30cca9901e23132290c2a50a422c82304c3110d7d17b62e883110ba50abe1d482ae8bd324240d145bd84ea0ada16dc71f04860b6a2b8cbf90f2114de04c8a56889704b4094863487730c74620426b8c361a0a045c5bd01160284392425187e60fbc09c89cf13b2041a0eac5710e9a1d420c1c33f14c901760b28427030e060c02e40f5857a182407a41b998fa25fa0c7c53d183503b60b3829703fe09445f180ed073e063a01fc25907720a9459081b9170e14d429b853b0922131c27089ad04d60b2401f81d508951796152825916422e1c29a853b092213845b289ac8a3f144c28884cf1292147a2b8c74d0ec114a60488093161913be47388d0896f03840834495825a18c2226c01f026d10564e780b687fb046455e80fe87e32e745e8899a86cb031401e883281df0fcc1f880ef06ca01fa1e1c23706d10e5e121844c845b236411688e0872b26541a98aae86db0f8c65a8ad706da2cd21c3c295161d0de605085e486cb023c05b435d875a108c4af42ef87ca1c42176c25b07ca149457f8956857b0d0c5398b62855f0eac3504103824a040a144c3e307ce18ba143c9ad134226c20dac3a90369097e1f18b16849f02f42df422187de0ff40e4421f93e20862104c3a9078507ee1dd82a70879070e1f187ec837328b459041b584be0e1c1c484ef05d906c61a581ff1316093c616839f13fa284c04b89f083370a7411040f18f7603c20c7c34b06662b244f5418592720cca078c31b013e063457280f0823b038409b40f1867e0d2c0c680f103fe066c62a8ad5023a063a078c33f0336303c1a5809f05ca0f2c0a3818514120f241ad8bed0f3a0464078419b813e0f2c0a383250f4232a463c418f94122ba41f38676823b059c128839f023906161e9851315d20a1c32440f1861a0794182409f86360634009809f03362a8204fc18d030a004c078818f0796) (ReplayFast.packedGroup 6 0x28c04e800714d60afc3d1809702fa1e140188782800f08ec11f87a90f4a003c00381f880c7100c16181cd007e0814569824900c6071c3c341cd807e08141a0824903620d5c1aa835305860a943d681d30596095c26d82330462133c3d387ab177a07344ed81d883a70b0c051809d04ae08cc11887a70f560734007822e83630a941dd840305862c8421e853b09c20b2c0d887b10f5a08dc12b41b195a61ebc12182bf012e1e14032877e807f00fc13182a503a606c415a84db0a6a26c428082dd0df106c620182c30361074e1318a9104460c8c1e382e505c201345de8a5b09a20d44263830303a630fa170c2a507760b84379817d06f22912170c2a507c60ea419f8457021a02842ed42dd8af60ea419f81d100521cfa15ac03f07c6133c37f8bbd0eb9088e1318223054a2a4415a85350a021bec1d4833f03a21aea15ac22307c6133c37f8bbd0ebd00fe1a98b5f186e14d429d8485092213844d8803f0bc5098e03182a507c6098c28085350a761bfc27085e084c70a941f185d90142115c3714223854a0f8c111836c807f0a9412c803f04c626e416442ab80ba0924261838106820e24292428382da0fec083426f854a1b3a125c3c71701091e0b68a3a846b32a41df41d187ca30e20bac34106fd01ee1a18a1480bb05d403d805d0d8208d41d684fb048e1b1432d83bd02ea01ec02e86c1046a0ab417281d10a7205a45e480e3137a0d44204840702de057c141802a848f1b1432d83bd00ba1b0417281d10a72122403d866f02fa10241a88caf1905050e0b78bb880bb01ec0ba865b048e017433783c103a2226c062847f0286062401e86aa848f0bc40e8853900f60d340ba81690d8a0d4c5758a6d0cde05bc071862d025e04020e8c1d1046b05d4361809f0d7d074621b81d1046a196c362817500f6290c1c386b5048e1b0435f817500f61a7c1d583870d6a0f9452185f9067e0c74485866f17920d4412542478d8a17e403d8353048e1afc19f8609049720341bd42478cde01344f98aea846b1afc03d81750cb60f140e8869f07560e1c35a825b148617e427c860d0d820b8c60b866f07820ad464284cc83a31afc34884ed063a196c0e8850d0d3d0746170838507160e3417186c106460f1c355869f031200f4595847b098a050c184826e82eb05dc34883410d0205d4360807b069a074433783e7048e2fb406e82350d860e9c1f5848d1282196a11ac24703a219bc34081750d8208d435f89a50925091e0e885e70cde0f9c0bb869106821a045d9869e842f01344cc8a2a83a305d4360807b0d0205dc348834118d61b141f1865b042e074429a42178eb22c120dfc4cf045505de0bb831d0d7d05de0bb868102ea1b0403d812d069e2fb463580dd0cde120c32d41778d7e0cfc1d486810d8a196c0bc83bd07c605d4360807b02ee17e40df866f17920d4429141bf82ea1b04172833f07520f8c340890b042e1ad20bbc1750d820b9419f865b0d8a1a0403d817701ba038c3378bdb042e123429e802b0a0105de5f8810506a204942838b0482eb1a0432d812d02ea305c03d4175837e1a0203dc07b0d820c64312865b08da1afa03dc1750c6601ec361813917ee225431986bf02722fdc461417582ea01ec61d86c282eb01ec361842b078e2e0432d81890d5600f403d86c307ae1afc5fb831d110501ee03d818d0d7d01ee0ba86c10766189418b83cd0a26147424d86bf013e2d14340866f150e27341f2809b00f61ad20bac6250d7e196c04f83b70d0205d43628179086905d620186bf013e1a0407886910cb60edc312834705e215d42bb8633063610d452e8a5f02ea05dc123824b091d08d61ad8b5a83a32cc434f41bf91a619ba091c33f0e6902c66038c2f072d016e02d8bad03da322a02dc2ab084a016c3f3841f07362f4c0478360812331340c68a9880b7024402d82ab037e24dc091823d03222b3405841bf80b6294c1cd839917a6294464182ab00b62c740a5405b8556109402d81bf015a2ec40108363083d06fe02d82ab084a06fc5d8841e837f0aac02d8bb1161a07440a481be83a307444f3405b8556323c2128293003e00741898bad046208d411b82dd00b50c4e00e82ab191e0a4c057820100b50746149842502d228ec1c881d1186108b60b48a3a83472d9c5ac419f8a4e06bc58641898ba205460c481a3088605442ea4189845a17140d185d1067e067c0c485ec834f109c54f41a38ba2110c2ea85c90346171c0e783410bae0c740d38b830ba60d4c22c42ef825a25820d1c1a3045b175422185d08347175c0d185d70b960eec5c18a7b0ba60a7c2e88aa70bad069e2eb81a38ba2100c30284430baa068c1918ae10ba5068e2e485cb0776100c3028af70b9e174422185d515c2174c0d184c50a6a2e4459081d306a20b9457a41a3867e28ca0cfc4430baa05440cf83130886175413884430baa171414c81a7025a068a0d3c3e307ca175c2e683c51445068e22185d5067e0ea41f58a39093609140d3809b0bb9067e22185d508460f1422281a30b9e110c2ea8423067e0eb42e4819f146225642e341a38b9e110c2ea85c5067e0ea42dc8909017208b42e585c705de1734438878b0345110e1e580f10b8e175418d85c9089e172a189c3130ba6171c1a281890b890c4e2e3844306261752221c425078a09c42224151875205442e983150886)))) (q (q (q (ReplayFast.packedGroup 6 0x3dc5cd407180e2118425e81890f9615ba038c00b001201c4056c0350311029e59689fe80db017403685730312003c2b781a30ac501b62be818908560eb42b680f7178a017429f800b0012028401a806d08c212f44d6856e810f12cc53b408581ee1362041c0e3069a31fc0dc840f066d01de18f8af880bf0f2c0a540538636063404f805300be0d1417481cf15b20f9403b861f03ae1a7203bc34505d2073c5a88cb10cd1017e07883d30a26304c02f80f100a61874078818d013e0f2c0eb8c6b046a0bec219405f87a6144c078870b0d31014e18d834715b20f941c1805300be03c4347405f95c61a72029c34715b20e0c1e98513168a063428c8437013e014c02f867915c619ea02fc05d07a6147424d89cd014e0622029c0ed13163264332403f852a2dba01dcbfd079d00e61718315065500c63bd8400804f2e143818756804710ac125805300622acc0f481ef07e2062402f802302161c0441c8869109a21844318837001200ec01e8039004e083411381cb0dca030406184308047008c01880ad007e01dc0d780a906c2266a03bc16b078a2a7403b809716f62db4631403f82d600c41e28b47161a067c63140318046014c0568189006206ec0898083153a00fc15b820b0c8a017406282a50de9020e011803100a602b40c481ad0226017c2158083010a078c0f787b70e3e036c0ec8a99132a2abc1888926810b10ac011805300be02b40c48031035a044c04181bb0399020e14f808515a6258c041810b10de03a4380883910d22184431885b021e10fa018c053015a0624065808701a2024c085803081a302b4043842b00ba0adc14f82af075a05ac54e8bc5144e026c4f0833d003e1ed407380eb05122962043c0cb00a602b40c4805f085613bc06881b7036210ac029805f015a062406584ef01a206dc0d4805d054a10e40e9803d04d2021c49741b783c607bc1ec8b0107362e5c3a388a081a303440f181ef194a06a41e181d9036e0662068c0d103632c9c0d840d189de06a4085886304d203420e6c10b15b601720d8c1e90ffd06a6277888104d2233a056c05f00a62e0c0d4829b015a2acc1f8830f03622a64363818906ca19720d8c189021606c434a86a3039e21820d8c2e306ca194c0d88654821706644da8aae81b70abc06d884907d22a640c18aae815b06a4029829b0526017c056829f059e2f3c0c4810b0f7207e43e3410b8be21a2c25c8652815b06a41fd805300460a6c1ff80ad03de0b5c0dd810902160622056c42b03520fec1498b8300be0f641cc81cd003602b416b83c30f7a0cca0ecc44701a621320e6c42b07b20e640d483fb0526017c0e68253129e1ef462741cd88560f641cc81a907f60a4c02f81f30eaa2b1a0d4c42b03520b6414f80531706017c1d689f5045a020e32080db049e2f5c0418aba835306a4057842b1706017c1d6870501b608b412741a9855a06a20dbc03d01a22abc1ca80c51115034641a80d11065036e4248199155e2a6406280da835302bc029810b821621240cc803d1101042e0d4810a80bf1eec02f408389722e2a02fc05300be0624041842b036e024c0ec8097094a092c2f580cb0bfa07344d941d980be0764559833b04762a4415c41d993e20afc11d8218836f017c0b5829d00fe02040478c0506762acc10f41a990be02f454c405f80be0a5402e842b075a290c2998053004606240d481b7161a082c15289951502180202fc42b075a017c0b5829d12b21fe202fc0530312017421581d9041600ac15083c5168e17dc02f84a4841721b444f80431171076601181bb1202067c01580c709dd020e0ec821500462c3c14e80530312082c02e8387069e05a4215824b021206ec0d68adb161a06644ca8083072a00ac5c441d98046082c1c3834f02d20adc0848107035a076210acb0f053a082c1c3842b042a086c4ba833b07b1086e1228053043607bc559421b83120174015886d0332020c261420b869e05a409e41f9807a06620eccab313360cbc19d410182322af4080408384ba020c3054085847e25cc1918084807f00fc45741d3911a03444bb80fe839b00f45eb88ab0086042e41c8849007a2f5a029c0530856092a029c6af00a6042c0c485f50d1a1ab425f869a81b70c5406d410b8216195c357862108d21ab2085c0230216014c0b4834f031204240dd8a890bea195c357869b107e0172085c0cf157a0ff40758620800b001408541998b820bd42f5403180622134068884880a7014c215824b0d5d028e10586ac80a7028c55986b308560f641ce8657018a0bc418c8353094e05bc0be866b18d22f045e180cf00a623ac1608bf5005623a2051c6ad061e195c236862108560eb44af868d01460d4c359819900ba28c434d40a3867e0c3c32b830b039e1a6a011c0a3004506c612c87688147028c47286af11ca06c432f8189007a20e20d8c8e50a4e008c0d881cd0d9e074c407805d03120a941558a430d29074e0d888e5155d073647281b10d5d071e5ce8abd038106c601180a391ca031406580368047239421583dd0cbe028c1a9865707c6259c18783af0436195432e84eb057a260459086170ca6008c02e40a38a4e198a04ec7410e85018e12484c2807f21340218888806322c44468043109d001e15283e3007e31d401f8205068209240d8835706aa0b0c20181cd056e2b4c13a80630142) (ReplayFast.packedGroup 6 0x1840388ac3012a023c2d38095011e002c007800d075627fc12d8997042e01ec62e8086812b01c42b9408f8016003c13f84d30a760a9c12e800d042e2b445bf8a5b02de0d4459c8580810f0d342be813d0ad501ee0b2859280c301ec269806080f701c402a807b0a95018602a8541069a01cc2a6806d0a8a01c42be848b0a760184582816501c60d4409e82d0810b13044b5407b8016003c13f854880e701c402a806d00f615142a8854b00e6150203dc06d00e2002c007800900f616cc2cf80a500de09742d8407b80e2002c0078075140a117c4cb827b0ae501c6038857f0afa0154036805b0a7e159c02e8a05014a119424c8a11140a119c2728b0d053e2eaa038c07100eb01b42b34071801600340388075140a117c2858a2b1292118c258846707c6003c004821100f6168c044874b0b0101ee1d4844080eb01c41f18055001e002403a80890a8e021c2a7407580aa01c42a180610a9212340c7407180da159c1a683e30afa01c40b2808900ea16842da83450752003c004852b0962084c0e7869e80eb0a4c58340718aca002c0068a2b090a30a2030c05500da002c00685431456151202ac57d00da0304038857300c201d431a805507ca002c00785530ad615b41a480a680eb01742b380710ae6158c2bf807382f2002c007827b13822ea2038c06102ce0eb4042806100aa03b42b380710d3e16dc2af8589075618fc095861a80e3154c0078009001a01ec23b84b3042215aa030c07300c20154007800d032601d403885570b2a16040bc88ef0256026447d407180aa018403a800b0012003404785610b1605c40388152811f0154030807500160034515848d0a7a023c2c48c1b0b0d023e005800d1456123429e848908ea036c2af8b3b0ab901d6005858d0b3e16742c1850f091a14f4205859880e7002c039829f00ea023c2c685830a1e2724280408f80aa01cc14f8075011e018404a80c2811f002c00680d10aad01d6030857e80e701842bf800d00e601d4030808f0b1a064c2c0817911e1023e03a800d0016023c1dd899d0acd023e2cc806100aa01d4047809582e602da047c00b001a15642ab80d10ac101d60308055012a01d4047855f054a1572047c05500c2025403a808f0cde0a942c9408f80c20154047805500c2025403a82a3001600340aa8489096202dc2cd81ff140e165a05bc00b001a05542448475001201ea03ac00b001200342cf856100ea165204ac06100aa048c2bf82a5011d01d6038815480e70154197807300ea0024417882706e604e4402407580e60cc4194832f001220bc02a8acf082e20141b8882d001202dc0f0810b0af501ce02a809500c204440398331065e2b3c03a80b7878e2bba03ac33116160cbc03a8051016e08e40874075994a039a039c1110652015404a813900aa01840478b0b075a00240758113058a0dcc1b787e3100e01d40398c26822700240758373100503ae004880101d6205a088c09500120154030808f06520cbc3bc87770222091408982a50aba22942cc41138b3e22942b04111865e0eb40048829058a20ac3f4807500e610041ea8ba310110256309832f0c26015404a8099822204c204ac095001600243f087df06e21f4204ac00b00121f6c005800907ae1f4a047c00b001200342ce85b70cde157c0388a2a80c3023c03080550c260cbc4c6899a811f01846028b0d155602540c8406180aa003c004800d0fee01844cd8327065a240a030c009001e00344c687f680ab015460b809900c212840478b9f1619023e047806109420024007800d0fee044c61e88148227003c03080090226209402a8c17013202dc41041138012003c0308c170942314c40a808f00aa1f2404c8821024609a440e881b032e044c0ea41978012003c0068c2b0fed044e004800f05fa208c17387ea811f015460b806101323254004800f003e12843e4882116122054047824103522072047c00f0012208405b882480c3305c02a808f003e00745a9823d032e0182047c099182e01540478113033e0d74101419f82da184c0cf8009001a314c3f981b1026e04120d8c00d00121f0c3fd82bb0fea06a61348122833f045c29741138132305c58e8193001200343fe8099163a1fec60b8055016e1fca047c099182e01541978b1d011e286c030c06101322c7460b8055001600243ee87e1016e1f52047c099182e0cbc58e816d00160024089829d11da023c3ee87e10faa10142bf408f82da023c526411380aa080a087c0091032204c3e282690b5e16c415185ac816f101409185b7054216ca04cc0550016002400680b7012e026425087cf065e266c15b40b780aa305c5ba8061094101560eb80b7021e01541a7800f001200340ff862f043a1c1c3fb410f83fe128205bc16d075a02dc042c423010902de14b816d001600240068567021e02dc3e788ed0faa044c250800b0012092410082570fb1043e005800d021d048e2cc85b102e6164a05bc055052e05b405b8080822716940b9858e810f08441d48086821f16dc09185b50cde0f8c1d48a408183181c060410b8fe220bc17c881e818301b406040eb880a1584095859e81b70024006807a81a315541de899c818716342c08b550b29030606081670ada159c2a9856507ce0eac004800d00f60d0c4a84071891211d403d406d80da15f42b683ad00e203dc4c7853e8183)) (q (ReplayFast.packedGroup 6 0x1c61d6808717f201c409b81490001021e1d68071026e021c0dd8a4b0f3d021e038802107ee0fb41d687910f1e1db413981db05b62c9202dc3210f3d01061c98391075a11244ea813300b601043b64079839e06d2038c39307ea2e9202dc3ad0ae100fe01a82868077016c01f803b00e201e462086830c1e1b1a03cc03b031901c601f803b031a016c02e8c410cba1a0c1db89c7095a261a01dc03b010e059c1a680e3020d00ee043816d00b6014c655834d011e01c404e805b00a600fc028807901622fb4029803a81630a5c19780e1084222f40c84079869a00fc5cb839f01620ce2038c05b00a6023c14b829f19560f4428d84e100ba0b2404d808702da01c406080b7081a023c14b80bb00f103061a680868177016c029803f016102de02d8053007e0174058805b00a6023c65583d10a36138414f82970592026c043816d069a01c419b40b181ba02da04eca91011f021c02d8053074e1c54047830f03fa12045048997076e1b7c37486f304562bc2047c08700b6014c38a8ad907a6144c04782fb037e1ada02dc09d002f016c00b409d87ca01ce49d8072810f00fc02f405187220f14576805100b61094058809d007e02ec04380a705f6316424084af0a16144c4a386570cfa19ac4798c4481770274028805b01620f241d78bfd0c820f3c1f28016816f1a0c32e883d0ce102761e286c9078a014402d86bb07ca02c434b83c90d9a02743b6820881631eec028409d878a027435240a78536091a04ec6a1014e0144212818d05360e44123863d00b60ebc201809d1902018204ec3c9078a0272053c0f10d41023e02986a080a3023c029803f07920ebc02883d10a32146c21b84e117fa01743418693163e0b34092812b1882177c3134051811e01441e28aed075e0f4428a81fd17ca005a04cc011034d01461cc839b00a21044509409787ca0a844aa8c25146d023e1e283c90d9a1a94358805d07320c64047862b0e5604a404b869701321344282837b06a20d2c028833311ea1aea04cc6cd09c62924364409793021b22047c3c507921b3435286b10cc20ebc043808f0d91025623e8bb8811f19d409d83e7071d021e1cc839d141a104c507401180220f24213835b083606bc0d58187191a0b941b380b112590046043808f012a1db40088b9d007e1b3414286608023025c21381c1002206ca04bc03f02d20dd204ac0870649023e0a48087810e14a41b040878046266c0d781f1130900460dd8010810b02bc54d403f807e100c03083e5013e01ce655807280f7045c5f54075976e0ac4547403f807e027c655867107ce01ce0fe8a0880e3301403e403f830e058c1e58149007e3062037c3a3147d002615084c2800b00240024029801200a200cc009003101b6094812d0c7501a60118b4a80c31af400bc017009f1aec19080610d1e013c35d406180c21aec03485f700da01bc4a386a880df052c1a7816d143101b603081770d7601a42fb8255155a052a034c67f025a1bb41e8851d093632740c440618d76027c35b404f8d3a2be435b40178d6e005c33f802300d209c402e81890cb21aa401e869d04b20cfc18e8a310d1e013c62c80610252188c1ae8c0d0bed01a632c832307ae00b435c406180ba108c1e28897111e06b40d9841d16f621e404b844901422e342fb404f88460eb40a68959009e302441d40178d3a0eac21183c5033a04b435b833f063a2e6432c8323002e2fa460b866c809f008c1e2832307ae0fc449f80370e2e1b52016c3f10509005e6088b690cfd000e1a180a514e100061a68001000607b4525891e800700040018857108e214438088550eda034c17382f1006e0484429830106de2162001c0010006066c30c40038002004c00189330d2d000e525800182d210ac54580010006072455e803701a617b4454887d0086211a001c00100462a2c2158985075a05a40e384ff03ce000c097802d069a005a016c03712f20da40348aaf01a6211a00bc037178a0adc3a380d31195000e0b481c1021203fc0ef83fb12a601fa000c0090046243c0b4842b1126000c54580e9038e07b401b88cd10ae20440f3891b017600b448980170396000201fc04f072200fc04f83c9075e0e74506803b85f600ec1f38670809f013c2138391169a004a027c05b078a109c1e483910d9a2d343218aed17f21db41928793030614ac3b2864d0e6e10dc0ba4011884e0f240e383c50eda0c945f78661013e1972007c12901e9003634b85ff002218aa005c1af0171002600580090a260182004c00903ee002a004c0090ad6002c0788578801315e410285111292145424e848508e2013c0058009001a0d14007818d00a616140368941160a100c2c8835100de03ec2ad406f809e06741a680e31672075c042406d80160e9c2d5805b17ca16a2030c3d100160edc1da8586801f003c0048345145d013e2b3800b013e15e2005c075009e002c2a9405588ca12644e6400b801602f42bc400b80aa049c004800d01e611dc2328a0508ea125c23789970016003c02e856311fe15fc02d80610ae5015602a853e809f013c038805500da002c00780090ae6159c29f805d0ada096c052806e809f01c403a85730016003c027806193fe09f412e85a6809f15b426a848d132e0f9403080f70afa0eb400683ab0ac625042b28165009e31742b540618afe01cc02e806d0ace) (ReplayFast.packedGroup 6 0x13dc107805d06e602144e58076823b0464071807300822bb409180e902390466093802b00822bb41f180e90902265c1a6811906a6038409089f6824f0d4408cc02b00822bb40748118824b01041a8835318b60382091c08500ba09240208521010d04860fa8b15010d04761778076823307ec0434007800e017208bc48d0227311403840e9867e000201cc0e901c2000403983e7007103a607480bb00e60f9c1728267061e2bb406d800e821f01cc1f38481132e25241a5810f00560a8c15982ed0061043e08780e1186e021a087cc5b06a2043a088c2490105001e003808680d70d6c1e4806a821f2c8404340b5974200c40068077014a02d409a87e4821700343b9410983da0862083c259010d03ee06d876280030004364408f8002023a078c00106e90036000800c804f000401340e180021b3206dc00117f102fe0008bfa81770004395409f80022f6204ec0010e790226000874e810f0004358408380021a5a03bc0010d0d01ce000867480e30004330406780021a92029c0010ead013e000876a80830004368403b800218aa018c0010bfd004e14c80d6800300ec009800108e601ca009cc17008204e401881670026030414e81bd0101010602080cb07960c940a480d4806306840278041000200ec01886c70cba1b2c0448b5d0ce100c6027802b000217ec32e803100761a8405b86cb00a6017202fc01f010d016e094812d0c6d0106020804f800200ec3138c650d95010660b80010076017c02080b700b6146c270804f0a22252404e82c7048a144c2678321152200ac39d81f508a225941a8894d0e3a1d445de8614809f000401d805f008202dc54881d4808300ec02f8169069a0104075804f00021b2c1a6816901d6019c152805c80cf0004356404f800232ac02780670a620c841e6851b09c201c40be8ac50dc501c60008ac50e19019e00083210e362ad2027c0010e7226243b340418076000423980410642314426b4041800232ac015834d05ca019c020804f054e0c841e6894d0a260d442678106809f00041d387130c221d140c540418056019c000805f007602140ea804100be02140158067000232ac01d834d05ca097402783210cde147c1e6404f869a05f40274067800232ac02f834d05ca0e9c36b86e30dde0d041e8825d03a2147c30180850ded017e01d809f00ce000402f86dd01060004655802b069a0b94641833301ba07d415d8307061e0f342898485099e1cec03882a700ee1bba038c51d0936000438e8727137e1bf202fc2e50232031c1af8c82809f0004015807103aa013c02d825d00bd027e033803b0796027c05d875b085d027e01580010dba00c436b86fd0c0611543774067952200ec00086dd00ce020e1a883b100021c9c1908c5116e101de33e89410e2501c600084fd0df9019e01d8077073600041d38067006203ec36b86fd0dc60d04177406785ca0d341998201190601c4070803b0796036c033842e80ef0b946418119060a07a4186407182da068202fc51b09c214444a48513099e000401581d504ee07d44fb835115621d9c562873880a7287428d84e10a26133c248873280030c6c03b8071031a017c02980010076027c07881090e46270c28984cf017e038c041802b03ea27b41538720817f01c4078809f02121b6c01d80be82130cfc038818d00be00ec078890d0dce0edc1e6851d093604244df870e82131b9c1db80e3190200aa03bc07100be027c01d80f10cf61b84397831b138614241a9851d06a21cb424d8bc9137e1c22038c18d00be0e9c1a2810901c600ac1f28077063601c2084c07702120c6c1f38345074e01c64e280708213027c01d80770cf604243694107977e2cf2076c0ed0055017e04f805e81eb0a2c01540bf813e06341e580f5013e0f2c0a5810b0796027c09d83b7063e0f3428e849b0a2211e428c84f90a2612141a6814703262c6c3448b93032a0d6409f83510d0a02fc0838bf08217027c3328109928a14540c6809f01e20c841e5814b021605b4084410b879606740a3819311fa19da084c3cb0a0a0c3c19282fb021204645464109833a051c0c9867705f605e45468107823a231207dc18d0d0503de1388022808b00d402287ca81c7015c14b80e303ae2f9c4b889e481eb05b40a540b7869e0a6405b406984e201a2053c3fb11a9000600080a681e7000411640ed80022f12075c0010c95039e000828081b7000426c40d7800214ca068c001131d030e0008b6e818300044ac40bb8002257a05bc00112f502c60008400813b19bc37b85010ecd023e02e85ff0cea2ef4358408781ca0df2038c03b13861bac1e64061852a00aa02dca1d10cd013e3a8804189561c4a015c04f005609c4011805a8057000435b80610806013c020805b08561aa402e802b02a21a745bc8659132600f412c866d04da25642628c350d1d016e33f805b0d6d010635b804100b704b432c805b0752186c0304041808219fa02dc33f0d6d010602086bb031a1ada020c0610bee008c13881890d3a017401f86a880630634341803b00620634365403186420edc1e6851d0936245a000c087000200c43cf400180021e5c06b878c806307c43cd4001806200040f88a4f03761e6a018c3f707f202041fb83f907da0eb41fa8041029200c2020c3ad01210006000808700b5000603889cf00820004043c3ad0291))) (q (q (ReplayFast.packedGroup 6 0x4e34d800b0d1a004c0e786ac8027000401181ed0002008c07b805d00161a34124801312560c743564013800207ac494400b8002290c0058001031203dc02e86ad0d4217ec009865c801f028401f80450cc5002e000818900460cfc007800b063a005401a877d10ae03ac0f281eb10a6214442a8adf13f61c0200ac001187603dc02e85f50bfa30dc30083f1050a17aa009c0a10089002e000802307ae03dc02e8189040a0c7400985f50bd6096401e800b053e264441d84c70066137416481090f9a07d460281a3002a21ca005c001031217d42f5803d00460f5c07b805d0016228c162801783da2272005c001031217d42f5803d00460f5c07b805d10f2228c00582a517961802009c001063a008c1eb80f7014200d43c0884503ce07b404980eb00921c04432886b088e27ea007c31d0002062434d85f30caa00f407b805d0142003c35388790a5202ca007c00103121a6c2f980f700ba028419f83a904bd00360008c3b0d4600b432a4007803626aa001c2a500c50006000804107c6019c0748087000600c456f81888007000c0b58067010e0964000804115da03a41b584bd000e0224216801300a20992003caed000e000402080e906d6131c04383bb00ce0964039805d004e0a940148b7d002d001e043800100820f8c033800301d200ac0448a368003001c0338aed000603a40068427000201cc0b1801d010e00c4047805d012e00e2000c00f000100ae020808707760f8c0338aed01d2017400e84af054a070c0188535080e00ac04b8058800f001c001800d01862bb414e80b68073018406b4017946e0f8c020400380ce00e40188077075600e4074804d000600ec14f812b009e017c0438259002e01545988075011a017202ac0390756013402a405f8756000c14f80e900820f8c598853515a201c2027c3ab0072000c14f80e9010e013c4d4805c809f01d451b4017814a01740328159002d012e092834b012a049c1cf8184807300e400e8072807301dc038817115da0f9c074848101c6142c025894101ba00e4003800d171a041404d8102807301dc0388aed07ce05c4530803a80530434014400d801a0f9c0418067020e013a006c03900e6020c0a5809913aa00ec048801d04ae00ac018800d0eea042c04f80fc8073305c039400f8072052c0a68041075203a4007805d021e019a007c3e7010a0b941d4803b01d2036c525800e807300ec0a68038809f019c59780008057044402e40278082017412f8086803b02d400e805f0002021c05f80670106260c24884db00ba260412480e100d62cfc020401d80be305c03f829d01820d2c213801d0056012c027809d04f213442358027010e01c40208a4b01b62dfc278812901b1017e60b814b00be0a6c0578167144a055c03e405f982e01bc057805f0266052411040918296023e035808480ff305c01d406f81a202d200ec057003900ae0b3807e803b059c08e80b1011e007401583a302ba058408d80aa8057059c08e802b05a601f200ec0d102ce0474048801d024201bc015408f82ce04740588091017602a4091808f024e090c37840bb82ce03940b0815f07423002054c11d02ce01f421780a9004102460b3809100ae047403f4091982e02ec1f28c170122038400082e30eda03ea05acc170295024660b806b0295023e02b811d025d0216042876d064a05240784085810a2bb4026408993ea03dc04840439122010c45a405386320c7437c404f8112013c150805280a302fc0004003809a00ec001807514c2000c0b78051008205e4038405180a21f9a03ac3e307ca005c020405980820d441a980e1024a114202ac493139a00ea001c05d0062023c026807500e6015402c8003007501661f183e50082018404a81250696016407a839f06c20cca02ac03100ba0294026803b01060154501408f80ba0674026803b0096023c1f2812b012a020c0068249016a1dc204ac061024a04ba047c04d007600c402e80a501d229c203ac03100ba0294026803b01d20f9c53c83eb0926119c03a894b008101d61f3814d00ba029407480390106069409580f9029e280a026c03101d2305c0038073016e020c03a807714f2124c04783e718ba142c00b804d0225023e554805c80eb02dc0418c1700e60f9c0748075145229e423e84db0106001c0288095000e01c42138c8d011d025600b8c7300b9023e0708007084e305c0398143083901d60038427016e305c0398031009a023c07983fb00a2045c07089e9000e01c460b8073002201440b4842700ea07140b78153012a121a08bc41918f63152079c007084e03ca047cc1700e60f9c0748481132e023a05bcc1700e60f9c003803101d212044cb80b7084e030c030806700a20134531829f083a01c40b780e2816f305c03980e9016e00c453c849300ba2aa403b40b7800e305c03983e7006203a400b80b7009a01dc08b83ea80570a34015412f851e00aa093c291005504960ff802a82470804015405980b200aa090c2a90055015e02b802a823b0a5c0154119852600aa075c31d05d5039e073860c81c70f9c4d3400781c600c41a68aed008203a408c8c1700e60bbc03b816901d6001a071c0e900820f8c576811901c604940ff8965048a292c53f40e3810604640718073069a2bb402083e301d214ac25884af0926000408e835106a603844fb81f5017e) (ReplayFast.packedGroup 5 0xc045406580061252031c0030229017e001825080b3000c20a40578006113202ac003139d014e00180ee80a3000c260404f80063102026c0030db10126001826a808f000c4ee4045800616ea000c5270001010e1f0800080830f7c000403f84e2000201ec967000100ee214800080730f1c000403580061b6a019c0030cf500c60018136805f000c05c402d86460002015c003027100a61ed8000804f0f74000402380061ca2010c3d500010076001814480370fc4000401980060ee200bc16d01010056001844a8027000c6258b928023062401a89350331002600485f2801f046416a400d831200340218854801b000400188c7123209c40f88af31236031c06980368017000c21c806d02722302004c69b00160024001867b0d3e210c32a40098caa000c00086a7001619ec34f80a516920c8c1f880088017000403486a70caa1a8400183a90cf605e41f189a28013000c05c8145108231b401b4003801a0004001800b031203dc02e868b0026002434c803f0be2179415282590ad2008c1eb8653007a264c26189910976199c11484c50996131c0bf81810922133c22d84dd008e006422e8cad135a0b24017836f00ae21ca006c0010016000c3458013031203dc02e80090d32179461d873080130004009800b00061a2c0c480f7004610ac1e280110ca6002425c85f102d600345bb8bcb083601ec38c8020801b004c00580030d1609640c4865300122644265843b02de061c0a086668013000400481890026002c0018653007a004407b805d00460a7c1628bcb10ee21e40d6837710e90026000800b00060f1407b805d0ca610ac009868b04b20eac0c4802309860a7c1508bcb168e05bc333814107ce11ec23e84910f9617c45da80ec800700340008015069a004c0c480f700ba10ac124801704b2003c0018663001203b2007c0010026005c12c80f700ba09240c482a5158a136c2488261001d00360068001031203dc02e824900360f14009825909860a7c64a8a8e8037000407b801501ce017400e8654802b000401181f10002008c0f68001002a03dc02e82490026006c0c4802303ce21ec1f8801d007a226443f80d3110d0076000865d00a628c200dc015001b003435040158002004c07b805d002a187c35382a5158a137c21b8175063a1a8200ac0010026096407b800b0c82062402e8249001e098424884db158a0a9421c8078801f1b2c32e82a50985000e000801304b203dc0c4805d002a003c0018600802f000400980f700ba1a9c1f182a5055e31d200ac0010026062407b805d0caa003c2f5400d8002004c0c480f700ba008c006865507ae092401e831d002d)) (q (ReplayFast.packedGroup 4 0x3400f8005048a000401183e306a6016c3ca8a3906860e92006c0010055001600f80230016003c0068004801f000401580a300ca22fa006c03b053e0a9c0074005800200ac0118005002a22fc5eb8aa500910016000802b00462b8402d88bf017a18a2000c01f00620004002805500ae011c03189d9002600340ad839d00be009a009c00500ae07a402f803c801b00044828c8700990016005875b001600ec161804103de07a40008025014e03fc16f8c7105aa2b2401a8905001a00c401b80230026301c1128207049a001425a40138046037c009403580a214da002c00502f6060401a404181aa00c61fe8039004e0fbc1f982fe80470004011801f008e00ac02a8063120a00c459c804c8063008c00f8abd008e015c0ee8c868047007c0008031004604b447b40318196000401b80c50cc5001e003811f120d002e005801f805a0102005c00100162474003806900622e3c00080070b7a2b4c4ef80610095002e00586af000209bc02e400b803e247c00580c9008e2322005c92100d6321c1a9800100160d3400080cf00da009c1cc833480db0fcc080800a80d7077402b8233171d007e00f806b12420bcc0ee891080d72f445938bc6803f007c02b80cd11ee00dc1b882f712422c9c4884069800e28f2001c0030bdd016e001805a80cf) (q (ReplayFast.packedGroup 2 0xc4208067009e0c540f88856800700bc557819900ba031401b801b173a03344ca8003116601140034009800a00040058021001a2a6418e889300220022006c02f10ae0064420400b807200b40144003932a06640bc8003015a00ca002c03f0003002c0218005055e000412a8641061e091401183e314fe) (ReplayFast.packedGroup 1 0x3a00140018001007200b402980288003000c002800100b2015c02a802b13b20a0c00b4001800207c406580d4800700240028001005e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok16958 : (runProg 6 (evenMask 217) (s16958,get4 s16958 0) p16958).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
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
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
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
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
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
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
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
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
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
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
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
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2890 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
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
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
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
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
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
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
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
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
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
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4269 := (m.poolC true [25, 37] [2] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4281 := (m.poolC true [25, 44] [2] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4285 := (m.poolC true [25, 47] [2] 0 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4335 := (m.poolC true [26, 42] [4] 0 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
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
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5947 := (m.poolC false [51] [57, 60] 1 0 (by decide))
  have Z6059 := (m.poolC false [5, 23] [60] 0 0 (by decide))
  have Z6081 := (m.poolC false [5, 39] [57] 0 0 (by decide))
  have Z6083 := (m.poolC false [5, 39] [60] 0 0 (by decide))
  have Z6097 := (m.poolC false [5, 54] [57] 0 0 (by decide))
  have Z6099 := (m.poolC false [5, 54] [60] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 27] [60] 0 0 (by decide))
  have Z6149 := (m.poolC false [9, 39] [57] 0 0 (by decide))
  have Z6163 := (m.poolC false [9, 51] [60] 0 0 (by decide))
  have Z6213 := (m.poolC false [10, 39] [57] 0 0 (by decide))
  have Z6273 := (m.poolC false [12, 39] [57] 0 0 (by decide))
  have Z6329 := (m.poolC false [15, 39] [57] 0 0 (by decide))
  have Z6335 := (m.poolC false [15, 43] [60] 0 0 (by decide))
  have Z6343 := (m.poolC false [15, 51] [60] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6395 := (m.poolC false [17, 51] [60] 0 0 (by decide))
  have Z6493 := (m.poolC false [23, 27] [57] 0 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6495 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6555 := (m.poolC false [27, 43] [60] 0 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6563 := (m.poolC false [27, 51] [60] 0 0 (by decide))
  have Z6581 := (m.poolC false [30, 39] [57] 0 0 (by decide))
  have Z6633 := (m.poolC false [34, 39] [57] 0 0 (by decide))
  have Z6641 := (m.poolC false [34, 46] [57] 0 0 (by decide))
  have Z6653 := (m.poolC false [36, 39] [57] 0 0 (by decide))
  have Z6661 := (m.poolC false [36, 46] [57] 0 0 (by decide))
  have Z6677 := (m.poolC false [39, 46] [57] 0 0 (by decide))
  have Z6685 := (m.poolC false [39, 54] [57] 0 0 (by decide))
  have Z6705 := (m.poolC false [46, 54] [57] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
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
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 30, 46] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h20 h26 h28 h30 h44 h46 h56 h64 h68 h72 h76 h84 h90 h91 h106 h107 h114 h117 h120
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := (R u68 Z141 68)
  have u7 := Z300
  have u71 := Z301
  have u53 := (R u117 Z2719 117)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u67 := (R u71 (R u68 (R u65 Z115 65) 68) 71)
  have u66 := (R (R (R (R u68 (R Z188 u67 67) 68) u72 72) u76 76) u84 84)
  have u100 := (R (R (R (R u68 (R Z192 u67 67) 68) u72 72) u76 76) u84 84)
  have u36 := (R u100 Z1818 100)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have u69 := (R u66 (R u65 Z20 65) 66)
  have u73 := (R u66 (R u65 Z21 65) 66)
  have u81 := (R u66 (R u65 Z22 65) 66)
  have u97 := (R u66 (R u65 Z23 65) 66)
  have u2 := (R u66 Z35 66)
  have u70 := (R u68 (R u66 (R u65 Z62 65) 66) 68)
  have u74 := (R u68 (R u66 (R u65 Z63 65) 66) 68)
  have u82 := (R u68 (R u66 (R u65 Z64 65) 66) 68)
  have u98 := (R u68 (R u66 (R u65 Z65 65) 66) 68)
  have u75 := (R (R (R (R (R Z543 u67 67) u73 73) u76 76) u91 91) u107 107)
  have good : Claims4 f s16958 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R Z6987 u70 70),(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,(R u117 Z1911 117),(R u126 (R Z3210 u125 125) 126),(R (R Z4951 u26 26) u90 90)⟩,⟨⟨(R (R Z704 u70 70) u74 74),(R (R (R Z7211 u44 44) u75 75) u82 82),(R (R Z704 u70 70) u74 74),(R (R Z704 u70 70) u74 74)⟩,Z2323,Z3579,(R (R Z5345 u26 26) u90 90)⟩,⟨⟨(R Z1124 u82 82),(R Z7728 u44 44),(R Z1124 u82 82),(R Z1124 u82 82)⟩,Z2658,Z3825,(R Z5502 u91 91)⟩,⟨Z1572,(R u57 Z2936 57),(R Z4315 u91 91),(R Z6163 u74 74)⟩⟩,⟨⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u72 72),(R Z7024 u70 70),(R (R u71 (R (R Z333 u67 67) u69 69) 71) u72 72),(R (R u71 (R (R Z333 u67 67) u69 69) 71) u72 72)⟩,(R (R Z1976 u70 70) u98 98),(R Z3263 u125 125),(R (R (R Z5199 u26 26) u90 90) u107 107)⟩,⟨⟨Z771,(R (R Z7288 u44 44) u75 75),Z771,Z771⟩,Z2402,Z3633,(R (R (R (R Z5376 u26 26) u90 90) u106 106) u114 114)⟩,⟨⟨(R u71 Z1174 71),(R (R Z7765 u28 28) u44 44),(R u71 Z1174 71),(R u71 Z1174 71)⟩,(R u56 (R u20 Z2684 20) 56),Z3868,(R Z5599 u107 107)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R u121 Z2962 121),Z4527,(R Z6563 u28 28)⟩⟩,⟨⟨⟨Z515,(R (R Z7072 u28 28) u74 74),Z515,Z515⟩,(R u71 Z2022 71),Z3373,(R Z5262 u114 114)⟩,⟨⟨(R u20 Z921 20),(R (R Z7518 u44 44) u82 82),(R u20 Z921 20),(R u20 Z921 20)⟩,(R Z2453 u107 107),Z3715,(R (R Z5398 u26 26) u90 90)⟩,⟨(R Z1364 u28 28),(R u62 (R u56 Z2786 56) 62),(R Z4063 u91 91),(R (R Z5774 u106 106) u114 114)⟩,⟨Z1654,(R u57 Z3033 57),(R (R (R (R Z4784 u26 26) u76 76) u90 90) u91 91),(R (R Z6899 u70 70) u74 74)⟩⟩,⟨⟨⟨(R (R Z651 u69 69) u73 73),(R (R (R Z7148 u44 44) u74 74) u98 98),(R (R Z651 u69 69) u73 73),(R (R Z651 u69 69) u73 73)⟩,(R (R Z2157 u44 44) u46 46),Z3454,(R (R (R Z5325 u26 26) u90 90) u91 91)⟩,⟨⟨(R u117 Z1053 117),(R Z7594 u28 28),(R u117 Z1053 117),(R u117 Z1053 117)⟩,Z2507,Z3762,(R (R Z5454 u91 91) u106 106)⟩,⟨(R Z1498 u125 125),(R u117 Z2865 117),Z4251,(R Z5827 u114 114)⟩,⟨(R u100 Z1850 100),Z3123,(R (R Z4853 u76 76) u114 114),(R Z6931 u70 70)⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z6991 u70 70),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,Z1928,(R Z3233 u64 64),(R Z5006 u114 114)⟩,⟨⟨(R u7 Z714 7),(R (R Z7223 u44 44) u75 75),(R u7 Z714 7),(R u7 Z714 7)⟩,Z2336,Z3594,(R (R Z5351 u26 26) u90 90)⟩,⟨⟨(R (R Z1128 u70 70) u82 82),(R Z7739 u28 28),(R (R Z1128 u70 70) u82 82),(R (R Z1128 u70 70) u82 82)⟩,Z2663,Z3830,(R Z5532 u106 106)⟩,⟨Z1588,(R u57 Z2943 57),(R Z4343 u91 91),(R Z6335 u44 44)⟩⟩,⟨⟨⟨(R u7 Z343 7),(R Z7030 u70 70),(R u7 Z343 7),(R u7 Z343 7)⟩,(R u7 Z1987 7),(R u126 Z3302 126),(R (R Z5203 u26 26) u90 90)⟩,⟨⟨Z787,(R (R Z7401 u28 28) u82 82),Z787,Z787⟩,Z2429,Z3651,(R (R (R Z5382 u26 26) u90 90) u107 107)⟩,⟨⟨(R u56 (R u20 Z1195 20) 56),(R (R Z7808 u44 44) u98 98),(R u56 (R u20 Z1195 20) 56),(R u56 (R u20 Z1195 20) 56)⟩,(R u117 Z2755 117),Z3876,Z5646⟩,⟨Z1633,(R u62 (R u57 Z2970 57) 62),(R Z4559 u106 106),Z6653⟩⟩,⟨⟨⟨(R (R (R Z572 u4 4) u28 28) u44 44),(R (R (R Z7091 u44 44) u74 74) u82 82),(R (R (R Z572 u4 4) u28 28) u44 44),(R (R (R Z572 u4 4) u28 28) u44 44)⟩,(R u56 Z2044 56),Z3384,Z5291⟩,⟨⟨(R (R (R Z966 u67 67) u81 81) u84 84),(R (R (R Z7527 u28 28) u44 44) u82 82),(R (R (R Z966 u67 67) u81 81) u84 84),(R (R (R Z966 u67 67) u81 81) u84 84)⟩,(R (R (R Z2477 u44 44) u46 46) u64 64),Z3722,(R (R (R Z5406 u26 26) u90 90) u114 114)⟩,⟨(R (R (R (R Z1444 u76 76) u84 84) u90 90) u91 91),(R u62 Z2792 62),(R Z4087 u107 107),(R Z5791 u107 107)⟩,⟨Z1658,(R u121 Z3055 121),(R (R (R (R Z4789 u26 26) u76 76) u90 90) u106 106),(R (R Z6911 u70 70) u75 75)⟩⟩,⟨⟨⟨Z657,(R (R Z7163 u44 44) u74 74),Z657,Z657⟩,Z2207,Z3509,(R (R (R Z5330 u26 26) u90 90) u106 106)⟩,⟨⟨Z1076,Z7630,Z1076,Z1076⟩,Z2581,Z3776,(R (R (R Z5467 u91 91) u106 106) u114 114)⟩,⟨(R u126 Z1541 126),(R Z2876 u120 120),(R (R Z4269 u26 26) u90 90),Z5846⟩,⟨(R u100 (R u68 Z1854 68) 100),(R u62 Z3181 62),(R (R Z4921 u26 26) u90 90),(R Z6945 u70 70)⟩⟩⟩,⟨⟨⟨⟨Z267,(R (R Z6999 u28 28) u70 70),Z267,Z267⟩,(R Z1948 u46 46),Z3254,(R (R Z5023 u107 107) u114 114)⟩,⟨⟨(R u71 Z739 71),(R (R Z7252 u28 28) u75 75),(R u71 Z739 71),(R u71 Z739 71)⟩,(R Z2346 u125 125),Z3614,(R (R Z5366 u26 26) u90 90)⟩,⟨⟨(R u71 Z1158 71),(R (R Z7750 u28 28) u44 44),(R u71 Z1158 71),(R u71 Z1158 71)⟩,(R u56 Z2667 56),Z3858,(R Z5543 u106 106)⟩,⟨(R Z1600 u91 91),(R u121 Z2949 121),(R Z4383 u106 106),(R Z6394 u82 82)⟩⟩,⟨⟨⟨(R u1 Z398 1),(R Z7036 u70 70),(R u1 Z398 1),(R u1 Z398 1)⟩,(R u71 Z2007 71),Z3319,(R Z5238 u107 107)⟩,⟨⟨(R (R Z805 u72 72) u76 76),(R Z7440 u44 44),(R (R Z805 u72 72) u76 76),(R (R Z805 u72 72) u76 76)⟩,Z2437,Z3675,(R (R (R Z5388 u26 26) u90 90) u107 107)⟩,⟨⟨(R (R Z1229 u72 72) u84 84),(R Z7828 u44 44),(R (R Z1229 u72 72) u84 84),(R (R Z1229 u72 72) u84 84)⟩,(R u117 Z2764 117),Z3880,(R (R Z5719 u107 107) u114 114)⟩,⟨Z1639,(R u57 Z3019 57),(R Z4619 u107 107),Z6705⟩⟩,⟨⟨⟨Z621,(R (R (R Z7129 u28 28) u74 74) u98 98),Z621,Z621⟩,Z2058,Z3390,(R (R (R Z5314 u26 26) u90 90) u91 91)⟩,⟨⟨(R u20 Z971 20),(R (R Z7561 u44 44) u82 82),(R u20 Z971 20),(R u20 Z971 20)⟩,Z2487,Z3737,(R (R Z5417 u26 26) u90 90)⟩,⟨(R Z1469 u30 30),Z2825,Z4119,(R (R Z5806 u107 107) u114 114)⟩,⟨(R (R Z1735 u2 2) u36 36),(R (R (R Z3094 u28 28) u44 44) u64 64),(R (R (R (R Z4793 u26 26) u76 76) u90 90) u114 114),(R Z6921 u70 70)⟩⟩,⟨⟨⟨(R (R Z677 u30 30) u46 46),(R Z7170 u74 74),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,(R u100 Z2285 100),Z3528,(R (R (R Z5334 u26 26) u90 90) u114 114)⟩,⟨⟨Z1088,Z7657,Z1088,Z1088⟩,Z2613,Z3783,(R (R Z5479 u91 91) u107 107)⟩,⟨Z1554,(R u56 Z2885 56),(R (R Z4281 u26 26) u90 90),(R Z6059 u70 70)⟩,⟨(R u100 (R u68 Z1864 68) 100),(R u126 Z3202 126),(R (R Z4941 u26 26) u90 90),(R Z6968 u70 70)⟩⟩⟩,⟨⟨⟨⟨(R u7 Z317 7),(R Z7006 u70 70),(R u7 Z317 7),(R u7 Z317 7)⟩,(R (R Z1972 u70 70) u98 98),(R Z3258 u125 125),(R (R Z5194 u26 26) u90 90)⟩,⟨⟨(R u71 Z751 71),(R (R Z7270 u75 75) u98 98),(R u71 Z751 71),(R u71 Z751 71)⟩,(R u126 Z2388 126),Z3618,(R (R Z5372 u26 26) u90 90)⟩,⟨⟨(R u71 Z1167 71),(R (R Z7759 u28 28) u44 44),(R u71 Z1167 71),(R u71 Z1167 71)⟩,(R u56 (R u20 Z2673 20) 56),Z3862,Z5565⟩,⟨(R Z1604 u91 91),(R u121 Z2955 121),(R Z4435 u107 107),(R Z6495 u28 28)⟩⟩,⟨⟨⟨Z497,(R (R (R Z7049 u44 44) u74 74) u75 75),Z497,Z497⟩,(R u71 Z2016 71),Z3337,Z5245⟩,⟨⟨(R (R Z810 u72 72) u76 76),(R Z7483 u44 44),(R (R Z810 u72 72) u76 76),(R (R Z810 u72 72) u76 76)⟩,(R Z2449 u107 107),Z3707,(R (R Z5392 u26 26) u90 90)⟩,⟨⟨(R (R (R Z1234 u72 72) u84 84) u120 120),(R Z7851 u44 44),(R (R (R Z1234 u72 72) u84 84) u120 120),(R (R (R Z1234 u72 72) u84 84) u120 120)⟩,(R (R u117 Z2770 117) u125 125),Z3884,(R Z5742 u114 114)⟩,⟨Z1646,(R u57 Z3029 57),(R (R (R Z4735 u26 26) u76 76) u90 90),(R (R (R Z6893 u70 70) u74 74) u98 98)⟩⟩,⟨⟨⟨Z641,(R (R Z7136 u28 28) u74 74),Z641,Z641⟩,(R u57 Z2086 57),Z3430,(R (R (R Z5319 u26 26) u90 90) u91 91)⟩,⟨⟨(R (R u20 Z992 20) u28 28),(R Z7590 u28 28),(R (R u20 Z992 20) u28 28),(R (R u20 Z992 20) u28 28)⟩,Z2503,Z3758,(R Z5426 u91 91)⟩,⟨Z1487,(R Z2851 u53 53),Z4203,(R Z5817 u114 114)⟩,⟨(R Z1788 u36 36),Z3118,(R (R Z4802 u76 76) u91 91),(R Z6927 u70 70)⟩⟩,⟨⟨⟨(R (R Z700 u70 70) u74 74),(R (R Z7198 u44 44) u75 75),(R (R Z700 u70 70) u74 74),(R (R Z700 u70 70) u74 74)⟩,(R Z2318 u46 46),Z3572,(R (R Z5341 u26 26) u90 90)⟩,⟨⟨(R Z1100 u30 30),(R Z7695 u28 28),(R Z1100 u30 30),(R Z1100 u30 30)⟩,Z2632,Z3789,(R (R Z5494 u91 91) u114 114)⟩,⟨Z1560,(R (R u56 Z2899 56) u64 64),(R (R (R Z4291 u26 26) u90 90) u114 114),(R Z6099 u70 70)⟩,⟨(R Z1897 u53 53),(R u126 Z3206 126),(R (R Z4945 u26 26) u90 90),(R (R Z6978 u44 44) u70 70)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z6988 u44 44) u70 70),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R (R Z1919 u69 69) u97 97),Z3211,(R (R Z4960 u91 91) u114 114)⟩,⟨⟨(R u7 Z707 7),(R (R Z7213 u75 75) u82 82),(R u7 Z707 7),(R u7 Z707 7)⟩,Z2330,Z3589,(R (R (R Z5346 u26 26) u90 90) u114 114)⟩,⟨⟨(R (R Z1125 u70 70) u82 82),(R Z7729 u44 44),(R (R Z1125 u70 70) u82 82),(R (R Z1125 u70 70) u82 82)⟩,Z2660,Z3827,(R Z5508 u91 91)⟩,⟨Z1581,(R u57 Z2938 57),(R Z4319 u91 91),(R Z6213 u75 75)⟩⟩,⟨⟨⟨(R u7 Z336 7),(R Z7025 u70 70),(R u7 Z336 7),(R u7 Z336 7)⟩,Z1977,(R u126 Z3291 126),(R (R Z5200 u26 26) u90 90)⟩,⟨⟨Z773,(R Z7290 u75 75),Z773,Z773⟩,Z2404,Z3642,(R (R (R Z5377 u26 26) u90 90) u106 106)⟩,⟨⟨(R u71 Z1175 71),(R Z7766 u28 28),(R u71 Z1175 71),(R u71 Z1175 71)⟩,(R u100 Z2700 100),Z3873,Z5607⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R u121 Z2963 121),(R Z4531 u114 114),Z6581⟩⟩,⟨⟨⟨Z547,(R (R Z7078 u44 44) u74 74),Z547,Z547⟩,(R u71 Z2023 71),Z3375,Z5266⟩,⟨⟨(R u20 Z924 20),(R Z7520 u82 82),(R u20 Z924 20),(R u20 Z924 20)⟩,Z2454,Z3716,(R (R Z5401 u26 26) u90 90)⟩,⟨(R Z1365 u28 28),(R u62 (R u56 Z2787 56) 62),Z4067,(R (R Z5777 u106 106) u114 114)⟩,⟨Z1655,(R u57 Z3034 57),(R (R (R Z4785 u26 26) u76 76) u90 90),(R (R Z6905 u70 70) u75 75)⟩⟩,⟨⟨⟨Z652,(R (R Z7154 u44 44) u74 74),Z652,Z652⟩,(R (R Z2159 u44 44) u46 46),Z3455,(R (R (R Z5326 u26 26) u90 90) u91 91)⟩,⟨⟨(R u117 Z1058 117),(R Z7595 u28 28),(R u117 Z1058 117),(R u117 Z1058 117)⟩,(R u57 Z2509 57),Z3763,(R (R Z5458 u91 91) u114 114)⟩,⟨(R u126 Z1530 126),(R u117 Z2866 117),(R (R (R Z4255 u26 26) u90 90) u91 91),Z5831⟩,⟨(R u100 (R u68 Z1851 68) 100),(R u62 (R u57 Z3125 57) 62),(R (R (R Z4862 u76 76) u106 106) u114 114),(R Z6935 u70 70)⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R (R Z6993 u28 28) u70 70) u98 98),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,Z1931,(R Z3234 u64 64),(R (R Z5012 u106 106) u107 107)⟩,⟨⟨(R u7 Z716 7),(R Z7226 u75 75),(R u7 Z716 7),(R u7 Z716 7)⟩,(R Z2342 u125 125),Z3595,(R (R (R Z5363 u26 26) u90 90) u106 106)⟩,⟨⟨(R u7 Z1146 7),(R (R Z7742 u28 28) u98 98),(R u7 Z1146 7),(R u7 Z1146 7)⟩,Z2664,Z3833,Z5534⟩,⟨Z1589,(R u57 Z2945 57),(R Z4367 u91 91),Z6343⟩⟩,⟨⟨⟨(R u7 Z344 7),(R (R Z7033 u44 44) u70 70),(R u7 Z344 7),(R u7 Z344 7)⟩,(R u7 Z1990 7),(R u126 Z3303 126),(R (R Z5206 u26 26) u90 90)⟩,⟨⟨Z788,(R (R Z7407 u44 44) u82 82),Z788,Z788⟩,Z2430,Z3663,(R (R (R Z5383 u26 26) u90 90) u107 107)⟩,⟨⟨(R u56 Z1197 56),(R Z7810 u98 98),(R u56 Z1197 56),(R u56 Z1197 56)⟩,(R u117 Z2757 117),Z3877,(R (R Z5711 u106 106) u114 114)⟩,⟨Z1635,(R u62 (R u57 Z2971 57) 62),(R Z4587 u106 106),Z6661⟩⟩,⟨⟨⟨Z599,(R (R Z7097 u28 28) u74 74),Z599,Z599⟩,(R u56 Z2046 56),Z3385,(R Z5298 u114 114)⟩,⟨⟨(R (R (R (R Z967 u67 67) u81 81) u84 84) u91 91),(R (R Z7528 u28 28) u82 82),(R (R (R (R Z967 u67 67) u81 81) u84 84) u91 91),(R (R (R (R Z967 u67 67) u81 81) u84 84) u91 91)⟩,(R (R Z2478 u46 46) u64 64),Z3724,(R (R (R Z5407 u26 26) u90 90) u114 114)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),(R u126 (R u117 Z2806 117) 126),Z4091,(R (R Z5796 u107 107) u114 114)⟩,⟨(R u1 Z1663 1),Z3071,(R (R (R (R Z4790 u26 26) u76 76) u90 90) u107 107),(R (R Z6912 u70 70) u75 75)⟩⟩,⟨⟨⟨Z663,(R Z7165 u74 74),Z663,Z663⟩,(R Z2210 u44 44),Z3510,(R (R (R Z5331 u26 26) u90 90) u107 107)⟩,⟨⟨Z1077,Z7632,Z1077,Z1077⟩,Z2582,Z3778,(R (R Z5472 u91 91) u106 106)⟩,⟨(R u126 Z1542 126),(R u56 Z2879 56),(R (R Z4271 u26 26) u90 90),Z5852⟩,⟨(R u100 Z1861 100),(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64),(R (R (R Z4937 u26 26) u90 90) u91 91),(R (R Z6953 u70 70) u82 82)⟩⟩⟩,⟨⟨⟨⟨(R Z268 u2 2),(R Z7002 u70 70),(R Z268 u2 2),(R Z268 u2 2)⟩,(R Z1949 u46 46),Z3255,Z5037⟩,⟨⟨(R u71 Z740 71),(R (R Z7255 u28 28) u75 75),(R u71 Z740 71),(R u71 Z740 71)⟩,(R u126 Z2377 126),Z3615,(R (R (R Z5367 u26 26) u90 90) u114 114)⟩,⟨⟨(R u71 Z1161 71),(R Z7752 u28 28),(R u71 Z1161 71),(R u71 Z1161 71)⟩,Z2668,Z3859,(R (R Z5553 u107 107) u114 114)⟩,⟨(R Z1601 u91 91),(R u121 Z2951 121),(R Z4387 u107 107),(R Z6395 u82 82)⟩⟩,⟨⟨⟨Z444,(R (R Z7040 u74 74) u75 75),Z444,Z444⟩,(R u71 Z2010 71),Z3321,Z5240⟩,⟨⟨(R (R Z806 u72 72) u76 76),(R Z7444 u28 28),(R (R Z806 u72 72) u76 76),(R (R Z806 u72 72) u76 76)⟩,Z2441,Z3677,(R (R (R Z5389 u26 26) u90 90) u107 107)⟩,⟨⟨(R (R (R Z1231 u72 72) u84 84) u120 120),(R Z7844 u44 44),(R (R (R Z1231 u72 72) u84 84) u120 120),(R (R (R Z1231 u72 72) u84 84) u120 120)⟩,(R (R u117 Z2766 117) u125 125),Z3881,(R Z5720 u107 107)⟩,⟨Z1640,(R u57 Z3020 57),Z4647,(R (R (R Z6887 u70 70) u74 74) u82 82)⟩⟩,⟨⟨⟨Z628,(R (R Z7130 u28 28) u74 74),Z628,Z628⟩,(R u100 Z2061 100),Z3415,(R (R (R Z5316 u26 26) u90 90) u91 91)⟩,⟨⟨(R u20 Z974 20),(R Z7578 u28 28),(R u20 Z974 20),(R u20 Z974 20)⟩,Z2490,Z3739,(R (R Z5421 u91 91) u106 106)⟩,⟨(R Z1470 u30 30),(R u56 Z2830 56),(R (R Z4191 u26 26) u90 90),(R Z5809 u107 107)⟩,⟨Z1765,(R (R (R Z3097 u28 28) u44 44) u64 64),(R (R (R Z4794 u26 26) u76 76) u90 90),(R (R Z6922 u28 28) u70 70)⟩⟩,⟨⟨⟨Z681,(R Z7186 u75 75),Z681,Z681⟩,(R (R (R Z2291 u76 76) u106 106) u107 107),Z3530,(R (R Z5335 u26 26) u90 90)⟩,⟨⟨(R Z1097 u30 30),(R Z7688 u28 28),(R Z1097 u30 30),(R Z1097 u30 30)⟩,Z2619,Z3784,(R (R Z5482 u91 91) u114 114)⟩,⟨Z1557,(R u56 Z2888 56),(R (R Z4283 u26 26) u90 90),(R Z6081 u70 70)⟩,⟨(R u100 (R Z1865 u98 98) 100),(R u126 Z3203 126),(R (R (R Z4942 u26 26) u90 90) u106 106),(R Z6973 u70 70)⟩⟩⟩,⟨⟨⟨⟨(R u71 Z330 71),(R (R Z7010 u70 70) u98 98),(R u71 Z330 71),(R u71 Z330 71)⟩,(R (R Z1973 u70 70) u98 98),(R Z3259 u125 125),(R (R Z5195 u26 26) u90 90)⟩,⟨⟨Z758,(R Z7278 u75 75),Z758,Z758⟩,(R u126 Z2390 126),Z3619,(R (R (R (R Z5373 u26 26) u90 90) u106 106) u107 107)⟩,⟨⟨(R u71 Z1169 71),(R Z7761 u28 28),(R u71 Z1169 71),(R u71 Z1169 71)⟩,(R u56 Z2677 56),Z3863,(R Z5566 u114 114)⟩,⟨(R Z1605 u91 91),(R u121 Z2956 121),Z4439,(R (R Z6554 u28 28) u44 44)⟩⟩,⟨⟨⟨Z500,(R (R Z7051 u74 74) u75 75),Z500,Z500⟩,(R u71 Z2018 71),Z3339,Z5246⟩,⟨⟨(R u1 Z814 1),(R (R Z7491 u28 28) u82 82),(R u1 Z814 1),(R u1 Z814 1)⟩,(R Z2450 u107 107),Z3708,(R (R Z5395 u26 26) u90 90)⟩,⟨(R u57 Z1248 57),(R (R u117 Z2771 117) u125 125),Z3885,(R (R (R Z5755 u106 106) u107 107) u114 114)⟩,⟨Z1649,(R u57 Z3030 57),(R (R Z4742 u76 76) u107 107),(R (R Z6895 u70 70) u74 74)⟩⟩,⟨⟨⟨(R (R Z646 u69 69) u73 73),(R (R Z7141 u44 44) u74 74),(R (R Z646 u69 69) u73 73),(R (R Z646 u69 69) u73 73)⟩,(R u57 Z2089 57),Z3439,(R (R (R Z5320 u26 26) u90 90) u91 91)⟩,⟨⟨(R (R u20 (R Z994 u4 4) 20) u28 28),(R Z7591 u28 28),(R (R u20 (R Z994 u4 4) 20) u28 28),(R (R u20 (R Z994 u4 4) 20) u28 28)⟩,Z2504,Z3759,(R Z5432 u91 91)⟩,⟨(R Z1495 u125 125),(R u117 Z2862 117),(R Z4215 u106 106),Z5818⟩,⟨(R u100 Z1797 100),Z3119,(R (R Z4805 u76 76) u91 91),(R (R Z6928 u44 44) u70 70)⟩⟩,⟨⟨⟨(R Z701 u74 74),(R Z7200 u75 75),(R Z701 u74 74),(R Z701 u74 74)⟩,(R Z2319 u46 46),Z3574,(R (R (R Z5342 u26 26) u90 90) u106 106)⟩,⟨⟨(R Z1101 u30 30),Z7699,(R Z1101 u30 30),(R Z1101 u30 30)⟩,Z2635,Z3820,(R (R Z5497 u91 91) u114 114)⟩,⟨Z1563,(R (R u56 Z2900 56) u64 64),(R (R Z4295 u26 26) u90 90),(R (R Z6130 u28 28) u74 74)⟩,⟨Z1899,(R u126 Z3207 126),(R (R (R Z4946 u26 26) u90 90) u114 114),(R Z6979 u70 70)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z6989 u70 70),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z1924,Z3231,(R Z4982 u107 107)⟩,⟨⟨(R u7 Z710 7),(R (R Z7217 u28 28) u75 75),(R u7 Z710 7),(R u7 Z710 7)⟩,Z2332,Z3591,(R (R Z5347 u26 26) u90 90)⟩,⟨⟨(R Z1126 u70 70),(R (R Z7737 u28 28) u44 44),(R Z1126 u70 70),(R Z1126 u70 70)⟩,Z2661,Z3828,(R Z5515 u114 114)⟩,⟨Z1582,(R u57 Z2939 57),(R (R Z4331 u91 91) u106 106),Z6273⟩⟩,⟨⟨⟨(R u7 Z337 7),(R Z7026 u70 70),(R u7 Z337 7),(R u7 Z337 7)⟩,(R u7 Z1981 7),(R u126 Z3293 126),(R (R Z5201 u26 26) u90 90)⟩,⟨⟨Z774,(R Z7303 u44 44),Z774,Z774⟩,Z2407,Z3644,(R (R (R Z5380 u26 26) u90 90) u106 106)⟩,⟨⟨Z1182,(R Z7768 u28 28),Z1182,Z1182⟩,(R (R (R Z2714 u84 84) u114 114) u120 120),Z3874,Z5633⟩,⟨(R (R Z1630 u30 30) u64 64),(R (R u121 Z2964 121) u125 125),Z4551,Z6633⟩⟩,⟨⟨⟨(R (R Z569 u28 28) u44 44),(R Z7080 u74 74),(R (R Z569 u28 28) u44 44),(R (R Z569 u28 28) u44 44)⟩,Z2030,Z3376,(R (R Z5271 u106 106) u114 114)⟩,⟨⟨(R u20 Z926 20),(R (R Z7522 u28 28) u82 82),(R u20 Z926 20),(R u20 Z926 20)⟩,Z2463,Z3718,(R (R Z5402 u26 26) u90 90)⟩,⟨(R (R (R (R Z1441 u76 76) u84 84) u90 90) u91 91),(R u62 Z2789 62),Z4071,(R Z5781 u106 106)⟩,⟨Z1656,(R u121 Z3045 121),(R (R (R Z4786 u26 26) u76 76) u90 90),(R (R Z6908 u70 70) u75 75)⟩⟩,⟨⟨⟨Z653,(R Z7156 u74 74),Z653,Z653⟩,(R Z2161 u46 46),Z3456,(R (R Z5327 u26 26) u90 90)⟩,⟨⟨(R u117 Z1064 117),(R Z7596 u28 28),(R u117 Z1064 117),(R u117 Z1064 117)⟩,(R u121 (R u117 Z2544 117) 121),Z3764,(R Z5459 u91 91)⟩,⟨(R u126 Z1535 126),Z2868,(R (R Z4259 u26 26) u90 90),(R Z5841 u114 114)⟩,⟨(R u100 Z1852 100),(R u62 (R u57 Z3130 57) 62),(R (R Z4877 u76 76) u114 114),(R Z6941 u70 70)⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z6995 u28 28) u70 70),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,Z1937,Z3245,(R Z5013 u106 106)⟩,⟨⟨(R u7 Z723 7),(R (R Z7244 u44 44) u75 75),(R u7 Z723 7),(R u7 Z723 7)⟩,(R Z2344 u125 125),Z3596,(R (R (R Z5364 u26 26) u90 90) u107 107)⟩,⟨⟨(R u7 Z1148 7),(R (R Z7743 u28 28) u98 98),(R u7 Z1148 7),(R u7 Z1148 7)⟩,Z2665,Z3837,(R Z5536 u114 114)⟩,⟨Z1594,(R u57 Z2946 57),Z4371,(R (R Z6362 u28 28) u82 82)⟩⟩,⟨⟨⟨(R u1 Z389 1),(R Z7034 u70 70),(R u1 Z389 1),(R u1 Z389 1)⟩,(R u7 Z1995 7),(R u126 Z3306 126),(R (R Z5207 u26 26) u90 90)⟩,⟨⟨Z794,(R Z7413 u28 28),Z794,Z794⟩,Z2431,Z3670,(R (R (R (R Z5384 u26 26) u90 90) u107 107) u114 114)⟩,⟨⟨(R u56 (R u20 Z1200 20) 56),Z7822,(R u56 (R u20 Z1200 20) 56),(R u56 (R u20 Z1200 20) 56)⟩,(R u117 Z2758 117),Z3878,(R Z5712 u106 106)⟩,⟨Z1637,(R u126 (R u121 Z2992 121) 126),(R Z4591 u107 107),Z6677⟩⟩,⟨⟨⟨Z609,(R (R Z7103 u44 44) u74 74),Z609,Z609⟩,(R Z2052 u36 36),Z3386,(R Z5301 u114 114)⟩,⟨⟨(R (R (R Z968 u67 67) u84 84) u91 91),(R (R Z7529 u28 28) u82 82),(R (R (R Z968 u67 67) u84 84) u91 91),(R (R (R Z968 u67 67) u84 84) u91 91)⟩,(R (R (R Z2480 u44 44) u46 46) u64 64),Z3733,(R (R Z5410 u26 26) u90 90)⟩,⟨Z1447,(R u126 (R u117 Z2807 117) 126),Z4095,(R Z5797 u107 107)⟩,⟨(R u1 Z1672 1),(R (R Z3092 u44 44) u64 64),(R (R (R Z4791 u26 26) u76 76) u90 90),(R (R Z6915 u70 70) u75 75)⟩⟩,⟨⟨⟨(R Z674 u46 46),(R (R Z7167 u44 44) u74 74),(R Z674 u46 46),(R Z674 u46 46)⟩,(R Z2212 u44 44),Z3515,(R (R Z5332 u26 26) u90 90)⟩,⟨⟨Z1079,(R Z7639 u44 44),Z1079,Z1079⟩,Z2585,Z3780,(R (R Z5473 u91 91) u107 107)⟩,⟨(R u126 Z1546 126),(R u56 Z2881 56),(R (R (R Z4275 u26 26) u90 90) u106 106),(R Z5855 u114 114)⟩,⟨(R u100 (R u68 Z1862 68) 100),(R u126 Z3200 126),(R (R Z4938 u26 26) u90 90),(R (R (R Z6955 u44 44) u70 70) u82 82)⟩⟩⟩,⟨⟨⟨⟨(R Z269 u2 2),(R Z7003 u70 70),(R Z269 u2 2),(R Z269 u2 2)⟩,Z1952,Z3256,(R Z5046 u114 114)⟩,⟨⟨(R u71 Z745 71),(R (R Z7266 u75 75) u98 98),(R u71 Z745 71),(R u71 Z745 71)⟩,(R u126 Z2382 126),Z3616,(R (R Z5368 u26 26) u90 90)⟩,⟨⟨(R u71 Z1163 71),(R Z7753 u28 28),(R u71 Z1163 71),(R u71 Z1163 71)⟩,(R u20 Z2670 20),Z3860,(R Z5560 u114 114)⟩,⟨(R Z1602 u91 91),(R u121 Z2952 121),Z4419,(R Z6493 u28 28)⟩⟩,⟨⟨⟨Z453,(R (R Z7042 u74 74) u75 75),Z453,Z453⟩,(R u71 Z2012 71),Z3333,(R Z5241 u114 114)⟩,⟨⟨(R Z808 u72 72),(R Z7448 u28 28),(R Z808 u72 72),(R Z808 u72 72)⟩,Z2443,Z3689,(R (R Z5390 u26 26) u90 90)⟩,⟨⟨(R (R Z1232 u72 72) u120 120),(R Z7845 u44 44),(R (R Z1232 u72 72) u120 120),(R (R Z1232 u72 72) u120 120)⟩,(R (R u117 Z2767 117) u125 125),Z3882,(R Z5732 u114 114)⟩,⟨Z1642,(R u57 Z3021 57),(R Z4651 u114 114),(R (R Z6888 u70 70) u74 74)⟩⟩,⟨⟨⟨Z629,(R (R Z7132 u28 28) u74 74),Z629,Z629⟩,(R u100 Z2067 100),Z3424,(R (R (R (R Z5317 u26 26) u90 90) u91 91) u106 106)⟩,⟨⟨(R u20 Z977 20),(R Z7588 u28 28),(R u20 Z977 20),(R u20 Z977 20)⟩,Z2501,Z3741,(R Z5423 u91 91)⟩,⟨(R Z1471 u30 30),(R u56 Z2833 56),(R Z4195 u91 91),(R Z5810 u107 107)⟩,⟨Z1779,Z3114,(R (R (R Z4797 u26 26) u76 76) u90 90),(R Z6923 u70 70)⟩⟩,⟨⟨⟨Z682,(R Z7191 u75 75),Z682,Z682⟩,Z2295,Z3531,(R (R Z5338 u26 26) u90 90)⟩,⟨⟨(R Z1098 u30 30),(R Z7692 u28 28),(R Z1098 u30 30),(R Z1098 u30 30)⟩,Z2620,Z3786,(R Z5487 u91 91)⟩,⟨Z1558,(R u56 Z2890 56),(R (R Z4285 u26 26) u90 90),(R Z6083 u70 70)⟩,⟨Z1871,(R u126 Z3204 126),(R (R (R Z4943 u26 26) u90 90) u107 107),(R Z6975 u70 70)⟩⟩⟩,⟨⟨⟨⟨(R u71 Z331 71),(R Z7016 u70 70),(R u71 Z331 71),(R u71 Z331 71)⟩,(R Z1974 u70 70),(R Z3260 u125 125),(R (R Z5197 u26 26) u90 90)⟩,⟨⟨Z762,(R Z7285 u75 75),Z762,Z762⟩,(R u126 Z2394 126),Z3620,(R (R (R Z5374 u26 26) u90 90) u106 106)⟩,⟨⟨(R u71 Z1171 71),(R (R Z7763 u28 28) u44 44),(R u71 Z1171 71),(R u71 Z1171 71)⟩,(R u56 (R u20 Z2679 20) 56),Z3864,(R Z5576 u114 114)⟩,⟨Z1606,(R u121 Z2957 121),Z4443,(R (R Z6555 u28 28) u44 44)⟩⟩,⟨⟨⟨Z503,(R (R Z7064 u44 44) u74 74),Z503,Z503⟩,(R u71 Z2019 71),Z3341,(R Z5258 u106 106)⟩,⟨⟨(R u20 Z877 20),(R (R Z7508 u44 44) u82 82),(R u20 Z877 20),(R u20 Z877 20)⟩,Z2451,Z3710,(R (R Z5396 u26 26) u90 90)⟩,⟨Z1358,Z2772,Z3886,(R (R Z5759 u106 106) u107 107)⟩,⟨Z1652,(R u57 Z3031 57),(R Z4746 u76 76),(R (R Z6896 u70 70) u74 74)⟩⟩,⟨⟨⟨(R (R Z647 u69 69) u73 73),(R (R Z7146 u74 74) u98 98),(R (R Z647 u69 69) u73 73),(R (R Z647 u69 69) u73 73)⟩,(R u57 Z2095 57),Z3446,(R (R (R (R Z5321 u26 26) u90 90) u91 91) u114 114)⟩,⟨⟨Z1023,(R Z7592 u28 28),Z1023,Z1023⟩,Z2505,Z3760,(R (R Z5437 u91 91) u114 114)⟩,⟨(R Z1496 u125 125),(R u117 Z2863 117),(R Z4219 u107 107),(R Z5823 u114 114)⟩,⟨(R (R (R Z1817 u67 67) u97 97) u107 107),Z3120,(R (R Z4829 u76 76) u107 107),(R Z6929 u70 70)⟩⟩,⟨⟨⟨(R Z702 u70 70),(R (R (R Z7205 u28 28) u75 75) u82 82),(R Z702 u70 70),(R Z702 u70 70)⟩,(R Z2320 u46 46),Z3575,(R (R (R Z5343 u26 26) u90 90) u107 107)⟩,⟨⟨(R Z1102 u30 30),(R Z7723 u44 44),(R Z1102 u30 30),(R Z1102 u30 30)⟩,Z2645,Z3823,(R (R Z5498 u91 91) u114 114)⟩,⟨Z1566,(R (R u56 Z2902 56) u64 64),(R (R Z4307 u26 26) u90 90),(R (R Z6131 u28 28) u74 74)⟩,⟨(R u117 Z1900 117),(R u126 Z3208 126),(R (R Z4947 u26 26) u90 90),(R Z6981 u70 70)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z6990 u70 70),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z1925,(R Z3232 u64 64),Z4986⟩,⟨⟨(R u7 Z713 7),(R Z7222 u75 75),(R u7 Z713 7),(R u7 Z713 7)⟩,Z2334,Z3593,(R (R Z5350 u26 26) u90 90)⟩,⟨⟨(R (R Z1127 u70 70) u82 82),(R Z7738 u28 28),(R (R Z1127 u70 70) u82 82),(R (R Z1127 u70 70) u82 82)⟩,Z2662,Z3829,Z5516⟩,⟨Z1583,(R u57 Z2942 57),(R (R Z4335 u91 91) u107 107),Z6329⟩⟩,⟨⟨⟨(R u7 Z338 7),(R Z7028 u70 70),(R u7 Z338 7),(R u7 Z338 7)⟩,(R u7 Z1984 7),(R u126 Z3294 126),(R (R (R Z5202 u26 26) u90 90) u114 114)⟩,⟨⟨Z777,(R Z7322 u28 28),Z777,Z777⟩,Z2413,Z3645,(R (R (R Z5381 u26 26) u90 90) u106 106)⟩,⟨⟨(R u20 Z1193 20),(R Z7792 u44 44),(R u20 Z1193 20),(R u20 Z1193 20)⟩,(R u117 Z2749 117),Z3875,(R Z5642 u114 114)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R u62 (R u57 Z2966 57) 62),(R (R Z4555 u106 106) u107 107),Z6641⟩⟩,⟨⟨⟨(R (R (R Z571 u4 4) u28 28) u44 44),(R (R (R Z7085 u28 28) u74 74) u82 82),(R (R (R Z571 u4 4) u28 28) u44 44),(R (R (R Z571 u4 4) u28 28) u44 44)⟩,(R u56 Z2033 56),Z3382,(R Z5280 u107 107)⟩,⟨⟨(R (R (R (R Z964 u67 67) u81 81) u84 84) u91 91),(R (R Z7526 u28 28) u82 82),(R (R (R (R Z964 u67 67) u81 81) u84 84) u91 91),(R (R (R (R Z964 u67 67) u81 81) u84 84) u91 91)⟩,(R (R (R Z2475 u44 44) u46 46) u64 64),Z3719,(R (R (R Z5403 u26 26) u90 90) u114 114)⟩,⟨(R (R (R Z1442 u84 84) u90 90) u91 91),(R u62 Z2790 62),Z4079,(R (R Z5790 u107 107) u114 114)⟩,⟨Z1657,(R u121 Z3046 121),(R (R (R Z4788 u26 26) u76 76) u90 90),(R (R (R Z6909 u70 70) u75 75) u98 98)⟩⟩,⟨⟨⟨Z654,(R Z7158 u74 74),Z654,Z654⟩,(R (R Z2162 u44 44) u46 46),Z3458,(R (R Z5329 u26 26) u90 90)⟩,⟨⟨(R (R Z1070 u69 69) u81 81),(R Z7627 u44 44),(R (R Z1070 u69 69) u81 81),(R (R Z1070 u69 69) u81 81)⟩,Z2576,Z3775,(R Z5463 u91 91)⟩,⟨(R u126 Z1536 126),Z2869,(R (R Z4263 u26 26) u90 90),(R Z5842 u114 114)⟩,⟨(R u100 (R u68 Z1853 68) 100),(R u62 (R u57 Z3131 57) 62),(R Z4884 u76 76),(R (R Z6942 u44 44) u70 70)⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z6996 u28 28) u70 70),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,(R Z1945 u46 46),Z3246,(R Z5021 u107 107)⟩,⟨⟨(R u71 Z733 71),(R Z7246 u75 75),(R u71 Z733 71),(R u71 Z733 71)⟩,(R Z2345 u125 125),Z3613,(R (R Z5365 u26 26) u90 90)⟩,⟨⟨(R u7 Z1149 7),(R (R Z7746 u28 28) u98 98),(R u7 Z1149 7),(R u7 Z1149 7)⟩,Z2666,Z3854,Z5541⟩,⟨Z1595,(R u57 Z2948 57),Z4379,(R (R Z6386 u44 44) u82 82)⟩⟩,⟨⟨⟨(R u1 Z392 1),(R Z7035 u70 70),(R u1 Z392 1),(R u1 Z392 1)⟩,(R u7 Z1996 7),(R Z3315 u120 120),Z5234⟩,⟨⟨Z800,(R Z7419 u44 44),Z800,Z800⟩,Z2435,Z3672,(R (R (R Z5385 u26 26) u90 90) u107 107)⟩,⟨⟨Z1210,(R Z7823 u44 44),Z1210,Z1210⟩,(R u117 Z2761 117),Z3879,(R Z5716 u106 106)⟩,⟨Z1638,Z3018,(R Z4595 u107 107),Z6685⟩⟩,⟨⟨⟨Z620,(R (R Z7124 u44 44) u74 74),Z620,Z620⟩,(R u100 Z2057 100),Z3388,(R (R (R Z5313 u26 26) u90 90) u91 91)⟩,⟨⟨(R (R (R Z969 u67 67) u81 81) u91 91),(R (R Z7548 u44 44) u82 82),(R (R (R Z969 u67 67) u81 81) u91 91),(R (R (R Z969 u67 67) u81 81) u91 91)⟩,Z2482,Z3735,(R (R Z5411 u26 26) u90 90)⟩,⟨Z1461,(R u126 Z2818 126),(R Z4099 u114 114),(R Z5800 u107 107)⟩,⟨Z1729,(R (R Z3093 u28 28) u64 64),(R (R (R Z4792 u26 26) u76 76) u90 90),(R Z6920 u70 70)⟩⟩,⟨⟨⟨(R (R Z676 u30 30) u46 46),(R (R Z7169 u44 44) u74 74),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,(R Z2213 u44 44),Z3527,(R (R Z5333 u26 26) u90 90)⟩,⟨⟨Z1082,Z7654,Z1082,Z1082⟩,Z2586,Z3782,(R (R (R Z5475 u91 91) u107 107) u114 114)⟩,⟨Z1553,(R u56 Z2884 56),(R (R (R Z4279 u26 26) u90 90) u107 107),Z5947⟩,⟨(R u100 (R u68 Z1863 68) 100),(R u126 Z3201 126),(R (R Z4939 u26 26) u90 90),(R (R Z6961 u28 28) u70 70)⟩⟩⟩,⟨⟨⟨⟨(R Z270 u2 2),(R Z7004 u70 70),(R Z270 u2 2),(R Z270 u2 2)⟩,(R Z1971 u98 98),Z3257,(R (R (R Z5193 u26 26) u90 90) u91 91)⟩,⟨⟨(R u71 Z746 71),(R (R Z7267 u75 75) u98 98),(R u71 Z746 71),(R u71 Z746 71)⟩,(R u126 Z2384 126),Z3617,(R (R Z5371 u26 26) u90 90)⟩,⟨⟨(R u71 Z1165 71),(R Z7754 u28 28),(R u71 Z1165 71),(R u71 Z1165 71)⟩,(R u56 Z2671 56),Z3861,Z5561⟩,⟨Z1603,(R u121 Z2953 121),Z4427,(R Z6494 u28 28)⟩⟩,⟨⟨⟨(R (R Z461 u2 2) u26 26),(R (R Z7046 u74 74) u75 75),(R (R Z461 u2 2) u26 26),(R (R Z461 u2 2) u26 26)⟩,(R u71 Z2013 71),Z3335,Z5242⟩,⟨⟨(R (R Z809 u72 72) u76 76),(R Z7451 u28 28),(R (R Z809 u72 72) u76 76),(R (R Z809 u72 72) u76 76)⟩,(R Z2448 u107 107),Z3696,(R (R (R Z5391 u26 26) u90 90) u114 114)⟩,⟨⟨(R (R (R Z1233 u72 72) u84 84) u120 120),(R Z7849 u44 44),(R (R (R Z1233 u72 72) u84 84) u120 120),(R (R (R Z1233 u72 72) u84 84) u120 120)⟩,(R (R u117 Z2769 117) u125 125),Z3883,(R Z5741 u114 114)⟩,⟨Z1644,(R u57 Z3022 57),Z4671,(R (R Z6890 u70 70) u74 74)⟩⟩,⟨⟨⟨Z635,(R (R Z7135 u28 28) u74 74),Z635,Z635⟩,(R (R Z2080 u72 72) u120 120),Z3427,(R (R (R (R Z5318 u26 26) u90 90) u91 91) u107 107)⟩,⟨⟨(R u20 Z983 20),(R (R Z7589 u28 28) u98 98),(R u20 Z983 20),(R u20 Z983 20)⟩,Z2502,Z3756,(R (R Z5425 u91 91) u114 114)⟩,⟨Z1485,(R u56 Z2834 56),Z4199,(R Z5816 u107 107)⟩,⟨(R Z1787 u36 36),Z3117,(R (R (R Z4798 u26 26) u76 76) u90 90),(R Z6926 u70 70)⟩⟩,⟨⟨⟨(R (R Z699 u70 70) u74 74),(R (R Z7192 u28 28) u75 75),(R (R Z699 u70 70) u74 74),(R (R Z699 u70 70) u74 74)⟩,(R Z2316 u46 46),Z3533,(R (R Z5339 u26 26) u90 90)⟩,⟨⟨Z1099,(R (R Z7693 u28 28) u44 44),Z1099,Z1099⟩,Z2623,Z3787,(R (R Z5488 u91 91) u114 114)⟩,⟨Z1559,(R u56 Z2897 56),(R (R Z4287 u26 26) u90 90),(R Z6097 u70 70)⟩,⟨(R Z1894 u53 53),(R u126 Z3205 126),(R (R Z4944 u26 26) u90 90),(R Z6976 u70 70)⟩⟩⟩,⟨⟨⟨⟨(R u71 Z332 71),(R Z7019 u70 70),(R u71 Z332 71),(R u71 Z332 71)⟩,(R (R Z1975 u70 70) u98 98),(R Z3261 u125 125),(R (R (R Z5198 u26 26) u90 90) u106 106)⟩,⟨⟨Z770,(R (R Z7287 u44 44) u75 75),Z770,Z770⟩,Z2401,Z3632,(R (R (R Z5375 u26 26) u90 90) u106 106)⟩,⟨⟨(R u71 Z1172 71),(R (R Z7764 u28 28) u44 44),(R u71 Z1172 71),(R u71 Z1172 71)⟩,(R u20 Z2681 20),Z3866,Z5580⟩,⟨Z1614,(R u121 Z2961 121),Z4467,(R Z6562 u28 28)⟩⟩,⟨⟨⟨Z514,(R Z7069 u74 74),Z514,Z514⟩,(R u71 Z2021 71),Z3372,Z5261⟩,⟨⟨Z917,(R (R Z7512 u28 28) u82 82),Z917,Z917⟩,(R Z2452 u107 107),Z3713,(R (R (R Z5397 u26 26) u90 90) u114 114)⟩,⟨(R Z1363 u28 28),(R u62 (R u56 Z2783 56) 62),(R (R Z4059 u26 26) u90 90),(R Z5763 u106 106)⟩,⟨Z1653,(R u57 Z3032 57),(R (R (R Z4768 u26 26) u76 76) u90 90),(R (R (R Z6897 u44 44) u70 70) u74 74)⟩⟩,⟨⟨⟨(R Z649 u69 69),(R (R Z7147 u74 74) u98 98),(R Z649 u69 69),(R Z649 u69 69)⟩,Z2145,Z3451,(R (R (R Z5322 u26 26) u90 90) u91 91)⟩,⟨⟨Z1051,(R (R Z7593 u28 28) u44 44),Z1051,Z1051⟩,Z2506,Z3761,(R Z5438 u91 91)⟩,⟨(R Z1497 u125 125),(R u117 Z2864 117),Z4227,(R Z5826 u114 114)⟩,⟨(R u100 Z1849 100),Z3121,(R Z4833 u76 76),(R Z6930 u70 70)⟩⟩,⟨⟨⟨(R (R Z703 u70 70) u74 74),(R (R Z7210 u75 75) u82 82),(R (R Z703 u70 70) u74 74),(R (R Z703 u70 70) u74 74)⟩,Z2321,Z3577,(R (R Z5344 u26 26) u90 90)⟩,⟨⟨(R (R Z1123 u70 70) u82 82),(R Z7727 u44 44),(R (R Z1123 u70 70) u82 82),(R (R Z1123 u70 70) u82 82)⟩,Z2646,Z3824,(R Z5501 u91 91)⟩,⟨Z1571,(R (R u56 Z2904 56) u64 64),(R (R Z4311 u26 26) u90 90),(R Z6149 u74 74)⟩,⟨(R u117 Z1905 117),(R u126 Z3209 126),(R (R Z4950 u26 26) u90 90),(R (R Z6982 u28 28) u70 70)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p16958 ok16958)
