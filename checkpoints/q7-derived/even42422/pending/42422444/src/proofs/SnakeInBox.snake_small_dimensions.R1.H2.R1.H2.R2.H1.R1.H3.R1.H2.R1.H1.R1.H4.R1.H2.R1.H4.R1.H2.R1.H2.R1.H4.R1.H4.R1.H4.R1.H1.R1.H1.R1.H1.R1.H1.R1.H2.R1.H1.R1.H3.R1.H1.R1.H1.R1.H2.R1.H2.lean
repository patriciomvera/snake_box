import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1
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
private def s22897 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 774704903452196892) (lf 90117) (lf 90117)) (node (lf 1351717) (lf 1130514566271811592) (lf 1351717) (lf 1351717)) (node (lf 47834326425623) (lf 828753600967917590) (lf 47834326425623) (lf 47834326425623)) (lf 3522861)) (node (node (lf 900799099506311300) (lf 16643981396) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 11879702695) (lf 1130525562327777302) (lf 11879702695) (lf 11879702695)) (lf 128108474179749) (lf 3482023)) (node (node (lf 1812127763) (lf 1144039658134208564) (lf 1812127763) (lf 1812127763)) (node (lf 21475368992) (lf 138003608895582) (lf 21475368992) (lf 21475368992)) (lf 2023603) (lf 15436144742)) (node (node (lf 86322065875085) (lf 136347495776340) (lf 86322065875085) (lf 86322065875085)) (node (lf 119310502125765) (lf 118759604944904) (lf 119310502125765) (lf 119310502125765)) (lf 140754603163894) (lf 7114276875))) (node (node (node (lf 1204359) (lf 1144000075715477532) (lf 1204359) (lf 1204359)) (node (lf 10847144907794593103878) (lf 1130496974353940492) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 12765696389844703002650) (lf 101166882258980) (lf 12765696389844703002650) (lf 12765696389844703002650)) (lf 3547567)) (node (node (lf 81000833945388945089052676) (lf 139653278580836) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 12550824083) (lf 1130494776672829472) (lf 12550824083) (lf 12550824083)) (lf 1108013067185963206) (lf 3506557)) (node (node (lf 46732801187861) (lf 102261695660090) (lf 46732801187861) (lf 46732801187861)) (node (lf 6644359235) (lf 118760544362566) (lf 6644359235) (lf 6644359235)) (lf 8121147479) (lf 109960223064116)) (node (node (lf 6375612447) (lf 1117015860944044122) (lf 6375612447) (lf 6375612447)) (node (lf 58829979623499) (lf 6051198665889813790732) (lf 58829979623499) (lf 58829979623499)) (lf 3350935) (lf 85767946993688))) (node (node (node (lf 2483134469) (lf 704564) (lf 2483134469) (lf 2483134469)) (node (lf 783720904639398026) (lf 96766956363796) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 139653010940110) (lf 14497022128) (lf 139653010940110) (lf 139653010940110)) (lf 3490125)) (node (node (lf 1187979) (lf 1035922479141044268) (lf 1187979) (lf 1187979)) (node (lf 16644571321) (lf 1130514568150859812) (lf 16644571321) (lf 16644571321)) (lf 7181262891) (lf 112155286503435)) (node (node (lf 10671546515) (lf 9150611991234194735176) (lf 10671546515) (lf 10671546515)) (node (lf 55531042086981) (lf 7231790284410349322248) (lf 55531042086981) (lf 55531042086981)) (lf 136904835801273) (lf 102260621656075)) (node (node (lf 53328528777241) (lf 1117019159479009382) (lf 53328528777241) (lf 53328528777241)) (node (lf 1495237412451287052) (lf 7453205258689818394636) (lf 1495237412451287052) (lf 1495237412451287052)) (lf 3326223) (lf 868376))) (node (node (node (lf 1105927) (lf 12885770304) (lf 1105927) (lf 1105927)) (node (lf 103915728511117) (lf 1103469879702585366) (lf 103915728511117) (lf 103915728511117)) (lf 1153045214430691488) (lf 3539291)) (node (node (lf 1140957193) (lf 136347495596084) (lf 1140957193) (lf 1140957193)) (node (lf 1126002723126591642) (lf 138000118300714) (lf 1126002723126591642) (lf 1126002723126591642)) (lf 974931) (lf 85767946993675)) (node (node (lf 102815008792731) (lf 1117004865827848268) (lf 102815008792731) (lf 102815008792731)) (node (lf 56630687883331) (lf 972865489569316872) (lf 56630687883331) (lf 56630687883331)) (lf 2105589) (lf 7114227723)) (node (node (lf 1008911880453062800) (lf 1130484879457419272) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 794701) (lf 828753600833699860) (lf 794701) (lf 794701)) (lf 3211553) (lf 123151745466392)))) (node (node (node (node (lf 155659) (lf 1144000075715215388) (lf 155659) (lf 155659)) (node (lf 10773348923200854310916) (lf 1130525561388253192) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 65426780905495) (lf 7305793441184017317910) (lf 65426780905495) (lf 65426780905495)) (lf 3522869)) (node (node (lf 109960827576452) (lf 15435874390) (lf 109960827576452) (lf 109960827576452)) (node (lf 864788446912544912) (lf 1130494776270176282) (lf 864788446912544912) (lf 864788446912544912)) (lf 9003074083391570215076) (lf 3408249)) (node (node (lf 10403094675) (lf 1144050653250650164) (lf 10403094675) (lf 10403094675)) (node (lf 106115288670369) (lf 16443441336) (lf 106115288670369) (lf 106115288670369)) (lf 1859795) (lf 1138794)) (node (node (lf 103914654638229) (lf 7114276950) (lf 103914654638229) (lf 103914654638229)) (node (lf 119310502125705) (lf 972885280778911752) (lf 119310502125705) (lf 119310502125705)) (lf 17249067233) (lf 139647305891930))) (node (node (node (lf 1335435) (lf 85769021243420) (lf 1335435) (lf 1335435)) (node (lf 1400875) (lf 1130512367516958732) (lf 1400875) (lf 1400875)) (node (lf 15101305037) (lf 828755801064947750) (lf 15101305037) (lf 15101305037)) (lf 3342661)) (node (node (lf 95118293082253) (lf 16643981418) (lf 95118293082253) (lf 95118293082253)) (node (lf 12416606375) (lf 137999447212064) (lf 12416606375) (lf 12416606375)) (lf 1108013067185733798) (lf 3408255)) (node (node (lf 85771907383428) (lf 1035930175990972474) (lf 85771907383428) (lf 85771907383428)) (node (lf 13624713411) (lf 16443572440) (lf 13624713411) (lf 13624713411)) (lf 16712130791) (lf 5637570571)) (node (node (lf 4228112407) (lf 126450951569498) (lf 4228112407) (lf 4228112407)) (node (lf 12175328519691929477130) (lf 828743704692031500) (lf 12175328519691929477130) (lf 12175328519691929477130)) (lf 3260681) (lf 11543085080))) (node (node (node (lf 4630814725) (lf 15435874356) (lf 4630814725) (lf 4630814725)) (node (lf 1417261) (lf 138001058529300) (lf 1417261) (lf 1417261)) (node (lf 1144037465621381278) (lf 999907981276201030) (lf 1144037465621381278) (lf 1144037465621381278)) (lf 3342673)) (node (node (lf 1695889) (lf 9150593961442522431532) (lf 1695889) (lf 1695889)) (node (lf 34638576050203) (lf 134701986922534) (lf 34638576050203) (lf 34638576050203)) (lf 15906480301) (lf 6039994379)) (node (node (lf 18143619768329) (lf 112155958083660) (lf 18143619768329) (lf 18143619768329)) (node (lf 125907840311491) (lf 8191020976244990836744) (lf 125907840311491) (lf 125907840311491)) (lf 2056315) (lf 105562176667712)) (node (node (lf 87045020344130017658339344) (lf 137999045009434) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 130305886822541) (lf 909804095509348364) (lf 130305886822541) (lf 130305886822541)) (lf 3162391) (lf 94563637493784))) (node (node (node (lf 581639) (lf 13422641224) (lf 581639) (lf 581639)) (node (lf 8707709976289488486564) (lf 1130494776001740822) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 15504023779) (lf 3408225)) (node (node (lf 139273) (lf 125351037157428) (lf 139273) (lf 139273)) (node (lf 12953559213) (lf 138003206193194) (lf 12953559213) (lf 12953559213)) (lf 1007667) (lf 1105972)) (node (node (lf 711654513434574986) (lf 123151745466452) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 12027736550504384708614) (lf 828753600028393480) (lf 12027736550504384708614) (lf 12027736550504384708614)) (lf 2007277) (lf 139646433132555)) (node (node (lf 3422855203) (lf 1103472077786349576) (lf 3422855203) (lf 3422855203)) (node (lf 1728595) (lf 891813891221798932) (lf 1728595) (lf 1728595)) (lf 3309861) (lf 136347495645208)))) (node (node (node (node (lf 548883) (lf 900805693421453340) (lf 548883) (lf 548883)) (node (lf 125355869642914) (lf 138004279656456) (lf 125355869642914) (lf 125355869642914)) (node (lf 16644833497) (lf 999917874599149590) (lf 16644833497) (lf 16644833497)) (lf 3473723)) (node (node (lf 614411) (lf 15301640282) (lf 614411) (lf 614411)) (node (lf 105564995944592) (lf 137999044558874) (lf 105564995944592) (lf 105564995944592)) (lf 56631493189671) (lf 3539321)) (node (node (lf 14161207443) (lf 9371864826031473524794) (lf 14161207443) (lf 14161207443)) (node (lf 1153027620096901280) (lf 138001863180350) (lf 1153027620096901280) (lf 1153027620096901280)) (lf 991349) (lf 17046683659)) (node (node (lf 8117414157133615939732) (lf 125351439925334) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 128106595131529) (lf 1044943974328483848) (lf 128106595131529) (lf 128106595131529)) (lf 17248821441) (lf 1144037459110920203))) (node (node (node (lf 1597603) (lf 1144000075715657756) (lf 1597603) (lf 1597603)) (node (lf 90067113590792198824411146) (lf 1130485979774369812) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 53332690034775) (lf 891813892429758502) (lf 53332690034775) (lf 53332690034775)) (lf 3260743)) (node (node (lf 112711552966797) (lf 900814489514475564) (lf 112711552966797) (lf 112711552966797)) (node (lf 16577257623) (lf 1130525562998865952) (lf 16577257623) (lf 16577257623)) (lf 136904835915977) (lf 85763786211339)) (node (node (lf 10470203524) (lf 9150503904843137646664) (lf 10470203524) (lf 10470203524)) (node (lf 14161600707) (lf 7305541231908302716936) (lf 14161600707) (lf 14161600707)) (lf 2023655) (lf 125351036878859)) (node (node (lf 10805829783) (lf 1144050653250650202) (lf 10805829783) (lf 10805829783)) (node (lf 113263389532298) (lf 7453151215494289850380) (lf 113263389532298) (lf 113263389532298)) (lf 3195149) (lf 13422362648))) (node (node (node (lf 13221568645) (lf 109963645616186) (lf 13221568645) (lf 13221568645)) (node (lf 1351104630041640972) (lf 1130512368053829652) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 193520556818464) (lf 1044943978355015748) (lf 193520556818464) (lf 193520556818464)) (lf 3473749)) (node (node (lf 1302663) (lf 112155823800372) (lf 1302663) (lf 1302663)) (node (lf 11585104751532957843482) (lf 101166210834470) (lf 11585104751532957843482) (lf 11585104751532957843482)) (lf 1040487) (lf 139647037456408)) (node (node (lf 50029725442067) (lf 1144026463994544204) (lf 50029725442067) (lf 50029725442067)) (node (lf 1026932878649893058) (lf 7231799291609604079624) (lf 1026932878649893058) (lf 1026932878649893058)) (lf 1007675) (lf 1117002667811340360)) (node (node (lf 123708011454623) (lf 16845766773) (lf 123708011454623) (lf 123708011454623)) (node (lf 8707854107422429315212) (lf 972859992816402452) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 3293463) (lf 139646432870424))) (node (node (node (lf 1630343) (lf 13690945612) (lf 1630343) (lf 1630343)) (node (lf 1433647) (lf 134702523662358) (lf 1433647) (lf 1433647)) (lf 1876069) (lf 3375461)) (node (node (lf 11879456909) (lf 123151745499188) (lf 11879456909) (lf 11879456909)) (node (lf 69823350956091) (lf 16443113534) (lf 69823350956091) (lf 69823350956091)) (lf 111830139851395718072385586) (lf 13422878792)) (node (node (lf 1286173) (lf 136347495612500) (lf 1286173) (lf 1286173)) (node (lf 1035937878814244998) (lf 7231889363602151653384) (lf 1035937878814244998) (lf 1035937878814244998)) (lf 1941693) (lf 123151745466379)) (node (node (lf 3422904355) (lf 134701986676744) (lf 3422904355) (lf 3422904355)) (node (lf 14161559698) (lf 972886381095862292) (lf 14161559698) (lf 14161559698)) (lf 3260711) (lf 10469408796)))) (node (node (node (node (lf 1138821) (lf 9150503880653881835548) (lf 1138821) (lf 1138821)) (node (lf 1324083581831888902) (lf 1130488178260787212) (lf 1324083581831888902) (lf 1324083581831888902)) (node (lf 52232909905947) (lf 1044942876427452448) (lf 52232909905947) (lf 52232909905947)) (lf 3309887)) (node (node (lf 1663115) (lf 17046683738) (lf 1663115) (lf 1663115)) (node (lf 1532083) (lf 1130514567479771162) (lf 1532083) (lf 1532083)) (lf 128108608643271) (lf 3391869)) (node (node (lf 1220629) (lf 1144016568389894202) (lf 1220629) (lf 1220629)) (node (lf 4765294659) (lf 16846225470) (lf 4765294659) (lf 4765294659)) (lf 2040053) (lf 94564040146955)) (node (node (lf 1302559) (lf 139646433312854) (lf 1302559) (lf 1302559)) (node (lf 1044953874296258696) (lf 1044957168468213768) (lf 1044953874296258696) (lf 1044953874296258696)) (lf 3195139) (lf 1144040757645852683))) (node (node (node (lf 1409359877) (lf 139649520484396) (lf 1409359877) (lf 1409359877)) (node (lf 102816082665643) (lf 1103472078591655956) (lf 102816082665643) (lf 102816082665643)) (node (lf 12913288357932669026334) (lf 127555698212902) (lf 12913288357932669026334) (lf 12913288357932669026334)) (lf 3195211)) (node (node (lf 7527046286980976582794) (lf 1116987273641639980) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 1107986675349635222) (lf 134701986906148) (lf 1107986675349635222) (lf 1107986675349635222)) (lf 136355080093896) (lf 9060122648)) (node (node (lf 84023517438318590189256710) (lf 1144024264971288648) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 1613893) (lf 6051198663690790535176) (lf 1613893) (lf 1613893)) (lf 206716307161204) (lf 139646432870411)) (node (node (lf 14966579351) (lf 9372063005305799114848) (lf 14966579351) (lf 14966579351)) (node (lf 5167996997) (lf 6272586616372495335436) (lf 5167996997) (lf 5167996997)) (lf 3211535) (lf 737304))) (node (node (node (lf 11074183301) (lf 12483117114) (lf 11074183301) (lf 11074183301)) (node (lf 95119232770189) (lf 1130525562193559572) (lf 95119232770189) (lf 95119232770189)) (lf 123709890961569) (lf 3391835)) (node (node (lf 1695903) (lf 1144026463994478644) (lf 1695903) (lf 1695903)) (node (lf 1126003273486450858) (lf 1130514568285077542) (lf 1126003273486450858) (lf 1126003273486450858)) (lf 958563) (lf 837755296490422283)) (node (node (lf 85231410240267290920763402) (lf 1144026463994593356) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 1026932878448541828) (lf 7305604282303086018568) (lf 1026932878448541828) (lf 1026932878448541828)) (lf 2105595) (lf 1144026463994478603)) (node (node (lf 1008894837821505680) (lf 1130480481410842632) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 14966972615) (lf 7305631310497920057364) (lf 14966972615) (lf 14966972615)) (lf 3375389) (lf 7114227736))) (node (node (node (lf 9740205138888510980100) (lf 737364) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 4228243495) (lf 1103490770423824406) (lf 4228243495) (lf 4228243495)) (lf 128108474425541) (lf 3506533)) (node (node (lf 792721505079361672) (lf 1026943867054456884) (lf 792721505079361672) (lf 792721505079361672)) (node (lf 11732696719070832476190) (lf 138001998282822) (lf 11732696719070832476190) (lf 11732696719070832476190)) (lf 2007219) (lf 1106006)) (node (node (lf 18143888187405) (lf 123152416637012) (lf 18143888187405) (lf 18143888187405)) (node (lf 4899528773) (lf 118759068073992) (lf 4899528773) (lf 4899528773)) (lf 8523800671) (lf 139647037456470)) (node (node (lf 11476983971) (lf 137997836599304) (lf 11476983971) (lf 11476983971)) (node (lf 12544308434414017740820) (lf 828750302432985110) (lf 12544308434414017740820) (lf 12544308434414017740820)) (lf 3260715) (lf 10469670940))))) (node (node (node (node (node (lf 155653) (lf 85767947190300) (lf 155653) (lf 155653)) (node (lf 29140078338083) (lf 134704671031304) (lf 29140078338083) (lf 29140078338083)) (node (lf 65427317907527) (lf 891809493309505558) (lf 65427317907527) (lf 65427317907527)) (lf 3375413)) (node (node (lf 900799099506311300) (lf 17046683732) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 11745452199) (lf 134705744887830) (lf 11745452199) (lf 11745452199)) (lf 9003074085041039229124) (lf 3359091)) (node (node (lf 3422740499) (lf 1117019159478976564) (lf 3422740499) (lf 3422740499)) (node (lf 106115557171377) (lf 16443572400) (lf 106115557171377) (lf 106115557171377)) (lf 2056419) (lf 15435874315)) (node (node (lf 103914386186381) (lf 139646433312852) (lf 103914386186381) (lf 103914386186381)) (node (lf 128106595147973) (lf 118756383113224) (lf 128106595147973) (lf 128106595147973)) (lf 1153061709118619870) (lf 136347495645195))) (node (node (node (lf 1335431) (lf 1026906483659030556) (lf 1335431) (lf 1335431)) (node (lf 11745419427) (lf 134701986709516) (lf 11745419427) (lf 11745419427)) (node (lf 12765696389844702937114) (lf 127555161325604) (lf 12765696389844702937114) (lf 12765696389844702937114)) (lf 3178821)) (node (node (lf 81000834017446539126980612) (lf 15435907174) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 1387172460461703204) (lf 1130496975696117792) (lf 1387172460461703204) (lf 1387172460461703204)) (lf 1108013067185963174) (lf 3539325)) (node (node (lf 83417800140907063963435012) (lf 1116994970223067194) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 5570650179) (lf 1130525565549002822) (lf 5570650179) (lf 5570650179)) (lf 8523800663) (lf 109955995041803)) (node (node (lf 2080595991) (lf 1144037459110920282) (lf 2080595991) (lf 2080595991)) (node (lf 58829979607107) (lf 6124985642184786214924) (lf 58829979607107) (lf 58829979607107)) (lf 3178761) (lf 85769020735512))) (node (node (node (lf 4630618117) (lf 737332) (lf 4630618117) (lf 4630618117)) (node (lf 837765199746654346) (lf 138000521658388) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 123160269275294) (lf 15570763952) (lf 123160269275294) (lf 123160269275294)) (lf 3178833)) (node (node (lf 1187975) (lf 94565114265644) (lf 1187975) (lf 1187975)) (node (lf 1531963) (lf 1130525563267301412) (lf 1531963) (lf 1531963)) (lf 13355992207350703931434) (lf 9060384792)) (node (node (lf 86871553228934) (lf 1035937872572366920) (lf 86871553228934) (lf 86871553228934)) (node (lf 97926090784102505085681668) (lf 7305577260705321746440) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (lf 9445854497302812360920) (lf 102261695397895)) (node (node (lf 53330676293661) (lf 9372063008604333998182) (lf 53330676293661) (lf 53330676293661)) (node (lf 112713566560397) (lf 828753600296828940) (lf 112713566560397) (lf 112713566560397)) (lf 3178773) (lf 16643981336))) (node (node (node (lf 73735) (lf 13422461000) (lf 73735) (lf 73735)) (node (lf 130304007577741) (lf 1130491477466808342) (lf 130304007577741) (lf 130304007577741)) (lf 6913040483) (lf 3277151)) (node (node (lf 2214731789) (lf 139646433132596) (lf 2214731789) (lf 2214731789)) (node (lf 12953559227) (lf 1130511270018580522) (lf 12953559227) (lf 12953559227)) (lf 974899) (lf 1116978477548142603)) (node (node (lf 102814874558611) (lf 1144026463994724428) (lf 102814874558611) (lf 102814874558611)) (node (lf 12027664485213765386246) (lf 1044923083607244808) (lf 12027664485213765386246) (lf 12027664485213765386246)) (lf 2105581) (lf 136348502523988)) (node (node (lf 1335331) (lf 1130485978969063432) (lf 1335331) (lf 1335331)) (node (lf 794697) (lf 7305658332095684329492) (lf 794697) (lf 794697)) (lf 3244321) (lf 139646433148952)))) (node (node (node (node (lf 286731) (lf 7527109337371195686940) (lf 286731) (lf 286731)) (node (lf 125905692565667) (lf 127552476585992) (lf 125905692565667) (lf 125905692565667)) (node (lf 136904298930377) (lf 1044942875756363798) (lf 136904298930377) (lf 136904298930377)) (lf 3359035)) (node (node (lf 106507) (lf 868438) (lf 106507) (lf 106507)) (node (lf 105564995961004) (lf 1130496975293464602) (lf 105564995961004) (lf 105564995961004)) (lf 9003074085041038983332) (lf 3424633)) (node (node (lf 14161191059) (lf 918836584605384762) (lf 14161191059) (lf 14161191059)) (node (lf 141300197695665) (lf 14497022075) (lf 141300197695665) (lf 141300197695665)) (lf 1859763) (lf 16644104312)) (node (node (lf 103914654638221) (lf 136347495645270) (lf 103914654638221) (lf 103914654638221)) (node (lf 128106595147913) (lf 1044942874816839688) (lf 128106595147913) (lf 128106595147913)) (lf 17249067201) (lf 123152416636939))) (node (node (node (lf 1597579) (lf 1026906484061798428) (lf 1597579) (lf 1597579)) (node (lf 58827026571307) (lf 1130514566540247052) (lf 58827026571307) (lf 58827026571307)) (node (lf 15101304989) (lf 101166882275366) (lf 15101304989) (lf 15101304989)) (lf 3162439)) (node (node (lf 112711552868493) (lf 17046683754) (lf 112711552868493) (lf 112711552868493)) (node (lf 12416508055) (lf 1130512368859136032) (lf 12416508055) (lf 12416508055)) (lf 1108012517094375590) (lf 9059893259)) (node (node (lf 10470203538) (lf 9371981919621785370682) (lf 10470203538) (lf 10470203538)) (node (lf 14161584323) (lf 5460866824533992112136) (lf 14161584323) (lf 14161584323)) (lf 2040055) (lf 9060401204)) (node (node (lf 6375596055) (lf 1144040757645852762) (lf 6375596055) (lf 6375596055)) (node (lf 12175328519691862294538) (lf 666609714825691148) (lf 12175328519691862294538) (lf 12175328519691862294538)) (lf 3293449) (lf 426008))) (node (node (node (lf 9463472261) (lf 868404) (lf 9463472261) (lf 9463472261)) (node (lf 24741897609229) (lf 137998641905684) (lf 24741897609229) (lf 24741897609229)) (node (lf 139652943691934) (lf 127556637884486) (lf 139652943691934) (lf 139652943691934)) (lf 3375445)) (node (node (lf 1302667) (lf 1116987273641803820) (lf 1302667) (lf 1302667)) (node (lf 32439015923739) (lf 138000521805862) (lf 32439015923739) (lf 32439015923739)) (lf 130307430383788) (lf 123154362794008)) (node (node (lf 18143619751945) (lf 1008918473160163404) (lf 18143619751945) (lf 18143619751945)) (node (lf 125907840344261) (lf 1044916486537379848) (lf 125907840344261) (lf 125907840344261)) (lf 1040507) (lf 105558888153099)) (node (node (lf 87046200935750735069642768) (lf 137999716098084) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 990904631520952460) (lf 8191264172823892541452) (lf 990904631520952460) (lf 990904631520952460)) (lf 3211543) (lf 6040223768))) (node (node (node (lf 1122439) (lf 136352864600136) (lf 1122439) (lf 1122439)) (node (lf 8707709976289488486540) (lf 1130496975025029142) (lf 8707709976289488486540) (lf 8707709976289488486540)) (lf 15369789635) (lf 3440993)) (node (node (lf 270353) (lf 126450683002932) (lf 270353) (lf 270353)) (node (lf 12953559197) (lf 1130525563669954602) (lf 12953559197) (lf 12953559197)) (lf 811091) (lf 425995)) (node (node (lf 837756402579759242) (lf 125351037157460) (lf 837756402579759242) (lf 837756402579759242)) (node (lf 127007486189767) (lf 7305658325498614562824) (lf 127007486189767) (lf 127007486189767)) (lf 2007261) (lf 9060434006)) (node (node (lf 2886000675) (lf 1130493675550572552) (lf 2886000675) (lf 2886000675)) (node (lf 5839167571) (lf 118759605043220) (lf 5839167571) (lf 5839167571)) (lf 3162407) (lf 139646433181720)))) (node (node (node (node (lf 548899) (lf 918820091662532636) (lf 548899) (lf 548899)) (node (lf 125355399856260) (lf 1103463281961631756) (lf 125355399856260) (lf 125355399856260)) (node (lf 16644776136) (lf 828753601236353050) (lf 16644776136) (lf 16644776136)) (lf 3522875)) (node (node (lf 1155211) (lf 15435874394) (lf 1155211) (lf 1155211)) (node (lf 1466419) (lf 1130511268944838682) (lf 1466419) (lf 1466419)) (lf 7986798663) (lf 3187075)) (node (node (lf 12013756563) (lf 102260353433658) (lf 12013756563) (lf 12013756563)) (node (lf 1153027620096835744) (lf 138001997414462) (lf 1153027620096835744) (lf 1153027620096835744)) (lf 958565) (lf 94561490010123)) (node (node (lf 8117414157133615939724) (lf 1117018059967332438) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 128107668906121) (lf 1044946173351772168) (lf 128107668906121) (lf 128107668906121)) (lf 1157564758855778496) (lf 125351439925259))) (node (node (node (lf 7158066364012550996100) (lf 11543412780) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 90068884478223274941366282) (lf 1130488178797658132) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 69825498701915) (lf 909828290939273254) (lf 69825498701915) (lf 69825498701915)) (lf 3293511)) (node (node (lf 6346382602072256233604) (lf 918828888023990316) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 101167016493206) (lf 134705744969760) (lf 101167016493206) (lf 101167016493206)) (lf 136904835899593) (lf 1105944)) (node (node (lf 1237015) (lf 109957203263560) (lf 1237015) (lf 1237015)) (node (lf 15235342531) (lf 1044912088490803208) (lf 15235342531) (lf 15235342531)) (lf 2039929) (lf 136348502523956)) (node (node (lf 14966595743) (lf 1026943867457142880) (lf 14966595743) (lf 14966595743)) (node (lf 112163810721930) (lf 972858892767887372) (lf 112163810721930) (lf 112163810721930)) (lf 3244301) (lf 13690830872))) (node (node (node (lf 10000375941) (lf 12482936890) (lf 10000375941) (lf 10000375941)) (node (lf 164929764360204) (lf 1130514567077117972) (lf 164929764360204) (lf 164929764360204)) (node (lf 123710025212121) (lf 999917877820375110) (lf 123710025212121) (lf 123710025212121)) (lf 3490133)) (node (node (lf 1433735) (lf 112155958018100) (lf 1433735) (lf 1433735)) (node (lf 11585104749883086422042) (lf 138001058676774) (lf 11585104749883086422042) (lf 11585104749883086422042)) (lf 843823) (lf 774704900767711243)) (node (node (lf 50031738724379) (lf 1117004865827684428) (lf 50031738724379) (lf 50031738724379)) (node (lf 918844288368394372) (lf 7305586267904576503816) (lf 918844288368394372) (lf 918844288368394372)) (lf 2089211) (lf 112159246434380)) (node (node (lf 123705863938193) (lf 16845283390) (lf 123705863938193) (lf 123705863938193)) (node (lf 1062970472097415308) (lf 1044917586854330388) (lf 1062970472097415308) (lf 1062970472097415308)) (lf 3326231) (lf 1144016568389681176))) (node (node (node (lf 1122313) (lf 123158993305676) (lf 1122313) (lf 1122313)) (node (lf 3154468903) (lf 138001058545686) (lf 3154468903) (lf 3154468903)) (lf 1603345245797105732) (lf 3391845)) (node (node (lf 10805715081) (lf 7114276916) (lf 10805715081) (lf 10805715081)) (node (lf 11732417495893935505438) (lf 16845766718) (lf 11732417495893935505438) (lf 11732417495893935505438)) (lf 2023669) (lf 13690830859)) (node (node (lf 18143888236565) (lf 123151745499220) (lf 18143888236565) (lf 18143888236565)) (node (lf 1035941177416278150) (lf 7305676339897124077576) (lf 1035941177416278150) (lf 1035941177416278150)) (lf 1810621) (lf 125353386082390)) (node (node (lf 6644129827) (lf 138000521560072) (lf 6644129827) (lf 6644129827)) (node (lf 46734814781461) (lf 8191246162823429537812) (lf 46734814781461) (lf 46734814781461)) (lf 3309863) (lf 105563585773596)))) (node (node (node (node (lf 1204357) (lf 85767947452444) (lf 1204357) (lf 1204357)) (node (lf 10847144907794593103878) (lf 1130491476795719692) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 52232909840411) (lf 972886381901168672) (lf 52232909840411) (lf 52232909840411)) (lf 3350935)) (node (node (lf 1155085) (lf 15033253984) (lf 1155085) (lf 1155085)) (node (lf 1466531) (lf 1130525562596212762) (lf 1466531) (lf 1466531)) (lf 128108608643239) (lf 3416479)) (node (node (lf 29139004497941) (lf 1116994970223034426) (lf 29139004497941) (lf 29139004497941)) (node (lf 5033730115) (lf 1130512371275055172) (lf 5033730115) (lf 5033730115)) (lf 2007269) (lf 1144008871808172043)) (node (node (lf 2214846491) (lf 1144050653250650198) (lf 2214846491) (lf 2214846491)) (node (lf 1044953874296242312) (lf 5534689831825006821388) (lf 1044953874296242312) (lf 1044953874296242312)) (lf 3252619) (lf 1144050653854679160))) (node (node (node (lf 2483101701) (lf 12885426228) (lf 2483101701) (lf 2483101701)) (node (lf 102815948431523) (lf 1130494775867523092) (lf 102815948431523) (lf 102815948431523)) (node (lf 12913288357932668993566) (lf 999917875672891430) (lf 12913288357932668993566) (lf 12913288357932668993566)) (lf 3244363)) (node (node (lf 7527046286980775231620) (lf 1144008871808516140) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 135252279607446) (lf 138000521789476) (lf 135252279607446) (lf 135252279607446)) (lf 136355080077512) (lf 102258473893899)) (node (node (lf 10256777027746147745798) (lf 1117002666804428872) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 46734412161093) (lf 6124985639985762959368) (lf 46734412161093) (lf 46734412161093)) (lf 25233924212) (lf 864793387331960843)) (node (node (lf 999887088878043286) (lf 1117018059967381604) (lf 999887088878043286) (lf 999887088878043286)) (node (lf 5167996941) (lf 693631312589963276) (lf 5167996941) (lf 5167996941)) (lf 3244303) (lf 15033171992))) (node (node (node (lf 13221666949) (lf 139650460008506) (lf 13221666949) (lf 13221666949)) (node (lf 103915728511141) (lf 134705744871444) (lf 103915728511141) (lf 103915728511141)) (lf 141302345441441) (lf 3440987)) (node (node (lf 1695919) (lf 5772050484) (lf 1695919) (lf 1695919)) (node (lf 1126003273486450842) (lf 1130525563401519142) (lf 1126003273486450842) (lf 1126003273486450842)) (lf 958547) (lf 918820090991050763)) (node (node (lf 85232590831888008332066826) (lf 1008918473831350348) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 1026932878649892996) (lf 828750301493461000) (lf 1026932878649892996) (lf 1026932878649892996)) (lf 2056429) (lf 9060401236)) (node (node (lf 1008911880453079196) (lf 666607519493423112) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 122059683872966) (lf 972865490374623252) (lf 122059683872966) (lf 122059683872966)) (lf 3440925) (lf 136347495596056))) (node (node (node (lf 9740205143286557491204) (lf 15033172052) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 385063) (lf 1130512368188047382) (lf 385063) (lf 385063)) (lf 125909316706469) (lf 3441003)) (node (node (lf 1204243) (lf 1117015860944044084) (lf 1204243) (lf 1204243)) (node (lf 1581121) (lf 134703731834954) (lf 1581121) (lf 1581121)) (lf 2056439) (lf 15033491552)) (node (node (lf 1279038238836817932) (lf 1117015860944044116) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 40136939708425) (lf 127555161096200) (lf 40136939708425) (lf 40136939708425)) (lf 8523800639) (lf 139646433148939)) (node (node (lf 12013854883) (lf 1130511267736879112) (lf 12013854883) (lf 12013854883)) (node (lf 1531287650685190164) (lf 7305631311597431685142) (lf 1531287650685190164) (lf 1531287650685190164)) (lf 3391789) (lf 10469720092))))) (node (node (node (node (node (lf 286725) (lf 85769020932124) (lf 286725) (lf 286725)) (node (lf 55528894275619) (lf 118756383612936) (lf 55528894275619) (lf 55528894275619)) (node (lf 52232641372183) (lf 891813891356016662) (lf 52232641372183) (lf 52232641372183)) (lf 3391797)) (node (node (lf 109960357789828) (lf 737366) (lf 109960357789828) (lf 109960357789828)) (node (lf 106114751783085) (lf 1130491477735243802) (lf 106114751783085) (lf 106114751783085)) (lf 9003074085041039229092) (lf 3252619)) (node (node (lf 5570224147) (lf 136347495776308) (lf 5570224147) (lf 5570224147)) (node (lf 106115557171361) (lf 16845832254) (lf 106115557171361) (lf 106115557171361)) (lf 2056403) (lf 1106026)) (node (node (lf 121506572230797) (lf 1144050653250650196) (lf 121506572230797) (lf 121506572230797)) (node (lf 110514274869385) (lf 7305793433487435923464) (lf 110514274869385) (lf 110514274869385)) (lf 140204511772894) (lf 139647037456474))) (node (node (node (lf 1597575) (lf 1035913683047989276) (lf 1597575) (lf 1597575)) (node (lf 15503515811) (lf 138000521592844) (lf 15503515811) (lf 15503515811)) (node (lf 12765696388194831515674) (lf 891813892295540772) (lf 12765696388194831515674) (lf 12765696388194831515674)) (lf 3195205)) (node (node (lf 81000834017453136398098442) (lf 136354877866086) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 1387172460461703188) (lf 138000521756704) (lf 1387172460461703188) (lf 1387172460461703188)) (lf 1044962122311188646) (lf 3359103)) (node (node (lf 83418980732527781374738436) (lf 1144016568389943354) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 6644392003) (lf 1130525565817438282) (lf 6644392003) (lf 6644392003)) (lf 7986798679) (lf 112155286732811)) (node (node (lf 4228112411) (lf 125351439925338) (lf 4228112411) (lf 4228112411)) (node (lf 12175256454401242972170) (lf 6272559594774731063308) (lf 12175256454401242972170) (lf 12175256454401242972170)) (lf 3211529) (lf 1116978477548142616))) (node (node (node (lf 2483200005) (lf 15033172020) (lf 2483200005) (lf 2483200005)) (node (lf 837764100167843978) (lf 134702523645972) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 139653010940062) (lf 891820490707484740) (lf 139653010940062) (lf 139653010940062)) (lf 3211601)) (node (node (lf 1302673) (lf 1116987273641672748) (lf 1302673) (lf 1302673)) (node (lf 34638576115755) (lf 134705745002532) (lf 34638576115755) (lf 34638576115755)) (lf 15906676941) (lf 5637341195)) (node (node (lf 18143619768341) (lf 9371981927318366765128) (lf 18143619768341) (lf 18143619768341)) (node (lf 97926681079912863791333380) (lf 7453151213295266594824) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 9445854497302812360888) (lf 102263910383674)) (node (node (lf 35736342700049) (lf 1144050653250650218) (lf 35736342700049) (lf 35736342700049)) (node (lf 121509793849485) (lf 765688906628022284) (lf 121509793849485) (lf 121509793849485)) (lf 3195157) (lf 17046683672))) (node (node (node (lf 188423) (lf 13422477384) (lf 188423) (lf 188423)) (node (lf 103915460010125) (lf 1103472078725873686) (lf 103915460010125) (lf 103915460010125)) (lf 7181475939) (lf 3318163)) (node (node (lf 139277) (lf 6040502324) (lf 139277) (lf 139277)) (node (lf 12685107373) (lf 1130512369530224682) (lf 12685107373) (lf 12685107373)) (lf 1007715) (lf 1144000075715018763)) (node (node (lf 102815008776339) (lf 9372062994310682837068) (lf 102815008776339) (lf 102815008776339)) (node (lf 12027736542807803314182) (lf 7231862342004387381256) (lf 12027736542807803314182) (lf 12027736542807803314182)) (lf 2105565) (lf 136347495596043)) (node (node (lf 2617548835) (lf 1130488177992351752) (lf 2617548835) (lf 2617548835)) (node (lf 598033) (lf 7305676346494193844244) (lf 598033) (lf 598033)) (lf 3277089) (lf 123151745499160)))) (node (node (node (node (lf 548875) (lf 837755298638151708) (lf 548875) (lf 548875)) (node (lf 125905692565637) (lf 134705744773128) (lf 125905692565637) (lf 125905692565637)) (node (lf 136354476007624) (lf 972886381230080022) (lf 136354476007624) (lf 136354476007624)) (lf 3391803)) (node (node (lf 221195) (lf 16643981398) (lf 221195) (lf 221195)) (node (lf 97318457409680) (lf 138000521707546) (lf 97318457409680) (lf 97318457409680)) (lf 1892455) (lf 3449251)) (node (node (lf 10403111059) (lf 8486421110491804434490) (lf 10403111059) (lf 10403111059)) (node (lf 141300197695649) (lf 138003608961118) (lf 141300197695649) (lf 141300197695649)) (lf 1728691) (lf 16643981323)) (node (node (lf 121506840682637) (lf 139646433181782) (lf 121506840682637) (lf 121506840682637)) (node (lf 128107668906181) (lf 972886380290555912) (lf 128107668906181) (lf 128107668906181)) (lf 17249018081) (lf 1117015860944044043))) (node (node (node (lf 1335443) (lf 1035913683316555804) (lf 1335443) (lf 1335443)) (node (lf 58826892337187) (lf 1130525561656688652) (lf 58826892337187) (lf 58826892337187)) (node (lf 14832738461) (lf 101166210334758) (lf 14832738461) (lf 14832738461)) (lf 3211591)) (node (node (lf 112710479093893) (lf 139654620758136) (lf 112710479093893) (lf 112710479093893)) (node (lf 16577405095) (lf 1130514567882424352) (lf 16577405095) (lf 16577405095)) (lf 136904835916005) (lf 9060401163)) (node (node (lf 10000416900) (lf 1144016568390074426) (lf 10000416900) (lf 10000416900)) (node (lf 15235326147) (lf 792710509358055432) (lf 15235326147) (lf 15235326147)) (lf 17114783975) (lf 5771788299)) (node (node (lf 6375858207) (lf 136347495776346) (lf 6375858207) (lf 6375858207)) (node (lf 927853687049044106) (lf 7231790286609372577804) (lf 927853687049044106) (lf 927853687049044106)) (lf 3326217) (lf 12482723864))) (node (node (node (lf 10000343173) (lf 16643981364) (lf 10000343173) (lf 10000343173)) (node (lf 164929764409380) (lf 1130511268542185492) (lf 164929764409380) (lf 164929764409380)) (node (lf 1843297) (lf 122060287705182) (lf 1843297) (lf 1843297)) (lf 3391829)) (node (node (lf 1433739) (lf 9372062976718496792620) (lf 1433739) (lf 1433739)) (node (lf 11585104751532957909034) (lf 101166210785318) (lf 11585104751532957909034) (lf 11585104751532957909034)) (lf 876647) (lf 136348502523928)) (node (node (lf 1269787) (lf 1026932871938080844) (lf 1269787) (lf 1269787)) (node (lf 112713432342661) (lf 792716006916276232) (lf 112713432342661) (lf 112713432342661)) (lf 1007723) (lf 109960223178824)) (node (node (lf 87046201075363972919787536) (lf 137999850315814) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 1062962225558880396) (lf 828744804740546580) (lf 1062962225558880396) (lf 1062962225558880396)) (lf 3227927) (lf 7113965592))) (node (node (node (lf 1237127) (lf 139651399532616) (lf 1237127) (lf 1237127)) (node (lf 8707709974640019669132) (lf 134701986791446) (lf 8707709974640019669132) (lf 8707709974640019669132)) (lf 15369789603) (lf 3490145)) (node (node (lf 9731940489) (lf 136347495612468) (lf 9731940489) (lf 9731940489)) (node (lf 12684992669) (lf 138004279935018) (lf 12684992669) (lf 12684992669)) (lf 811059) (lf 12482723851)) (node (node (lf 837755303000948874) (lf 126450683002964) (lf 837755303000948874) (lf 837755303000948874)) (node (lf 927851487757353094) (lf 972868788104249352) (lf 927851487757353094) (lf 927851487757353094)) (lf 2007229) (lf 6040502283)) (node (node (lf 3422871587) (lf 1130494775062216712) (lf 3422871587) (lf 3422871587)) (node (lf 6107603027) (lf 7305793440084505690132) (lf 6107603027) (lf 6107603027)) (lf 3211559) (lf 1144037459110920216)))) (node (node (node (node (lf 77978150488493595035746308) (lf 8412634117704157593628) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 125355869642884) (lf 1130484879725854732) (lf 125355869642884) (lf 125355869642884)) (node (lf 136354476007624) (lf 7453250302382673575962) (lf 136354476007624) (lf 136354476007624)) (lf 3211583)) (node (node (lf 1269899) (lf 868442) (lf 1269899) (lf 1269899)) (node (lf 3959857203) (lf 1130512368456482842) (lf 3959857203) (lf 3959857203)) (lf 6912794663) (lf 3219847)) (node (node (lf 14161240211) (lf 102261695610938) (lf 14161240211) (lf 14161240211)) (node (lf 9445602263833815416992) (lf 138002265882686) (lf 9445602263833815416992) (lf 9445602263833815416992)) (lf 958549) (lf 94567060389932)) (node (node (lf 8117414155484147122316) (lf 1144039658134208598) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 972888033719779464) (lf 999917873659625480) (lf 972888033719779464) (lf 972888033719779464)) (lf 3162371) (lf 1117018060974129252))) (node (node (node (lf 1089541) (lf 11543429164) (lf 1089541) (lf 1089541)) (node (lf 90068884532267570048622602) (lf 1103469879568367636) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 69825498701911) (lf 118759605190694) (lf 69825498701911) (lf 69825498701911)) (lf 3342663)) (node (node (lf 7526974222789667537028) (lf 1116987273641623596) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 135252279705766) (lf 1130494776941264932) (lf 135252279705766) (lf 135252279705766)) (lf 136355080093924) (lf 196619)) (node (node (lf 47830836387863) (lf 1026930672914825288) (lf 47830836387863) (lf 47830836387863)) (node (lf 14161633475) (lf 5534689829625983565832) (lf 14161633475) (lf 14161633475)) (lf 206716307161204) (lf 136347495333899)) (node (node (lf 10671579287) (lf 9150612004428334268512) (lf 10671579287) (lf 10671579287)) (node (lf 113263322349706) (lf 8191020978444014092300) (lf 113263322349706) (lf 113263322349706)) (lf 3326221) (lf 688152))) (node (node (node (lf 11074117765) (lf 12482986042) (lf 11074117765) (lf 11074117765)) (node (lf 97318390292645) (lf 134704671129620) (lf 97318390292645) (lf 97318390292645)) (node (lf 141302345490649) (lf 127557845958726) (lf 141302345490649) (lf 141302345490649)) (lf 3539285)) (node (node (lf 1695879) (lf 1026932871938015284) (lf 1695879) (lf 1695879)) (node (lf 103916399583387) (lf 137999849865254) (lf 103916399583387) (lf 103916399583387)) (lf 8523702375) (lf 85770967089180)) (node (node (lf 50031738740763) (lf 1144026463994560588) (lf 50031738740763) (lf 50031738740763)) (node (lf 8412634141899923931268) (lf 972859992011096072) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 2056379) (lf 112155958018059)) (node (node (lf 123708011454621) (lf 138002266234954) (lf 123708011454621) (lf 123708011454621)) (node (lf 13893198023) (lf 7305604288900155785236) (lf 13893198023) (lf 13893198023)) (lf 3195163) (lf 1008918473160097816))) (node (node (node (lf 9739988966106397196292) (lf 136353133035596) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 4228243499) (lf 137998776123414) (lf 4228243499) (lf 4228243499)) (lf 1603345245797105700) (lf 3424613)) (node (node (lf 11879456905) (lf 136347495645236) (lf 11879456905) (lf 11879456905)) (node (lf 96114251527134608856825886) (lf 134703329181764) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (lf 2056437) (lf 1106004)) (node (node (lf 18143888236557) (lf 7114276948) (lf 18143888236557) (lf 18143888236557)) (node (lf 1035941177349128326) (lf 101166882029576) (lf 1035941177349128326) (lf 1035941177349128326)) (lf 9445858999802391134396) (lf 7114244107)) (node (node (lf 11208532131) (lf 134702523547656) (lf 11208532131) (lf 11208532131)) (node (lf 1531287650685304900) (lf 1044943975133790228) (lf 1531287650685304900) (lf 1531287650685304900)) (lf 3195179) (lf 109961632350236)))) (node (node (node (node (lf 1335429) (lf 85769021194268) (lf 1335429) (lf 1335429)) (node (lf 1324114368157466630) (lf 1130493675819008012) (lf 1324114368157466630) (lf 1324114368157466630)) (node (lf 50033349713947) (lf 1044943975939096608) (lf 50033349713947) (lf 50033349713947)) (lf 3408193)) (node (node (lf 42334217805837) (lf 136354475212896) (lf 42334217805837) (lf 42334217805837)) (node (lf 1466515) (lf 1103472079396962336) (lf 1466515) (lf 1466515)) (lf 135805324288199) (lf 3441021)) (node (node (lf 46731190542357) (lf 1144016568389910586) (lf 46731190542357) (lf 46731190542357)) (node (lf 5033746499) (lf 1130525565414785092) (lf 5033746499) (lf 5033746499)) (lf 8523817079) (lf 102258474123275)) (node (node (lf 2214846487) (lf 1035951066443415642) (lf 2214846487) (lf 2214846487)) (node (lf 1663051) (lf 5682263784414951669772) (lf 1663051) (lf 1663051)) (lf 3260675) (lf 10469212184))) (node (node (node (lf 4630585349) (lf 13422362676) (lf 4630585349) (lf 4630585349)) (node (lf 102816082649251) (lf 1130496974890811412) (lf 102816082649251) (lf 102816082649251)) (node (lf 12913288357382577635358) (lf 107764488994884) (lf 12913288357382577635358) (lf 12913288357382577635358)) (lf 3293515)) (node (node (lf 385041) (lf 1008900880974168108) (lf 385041) (lf 385041)) (node (lf 135251876954262) (lf 137999715647524) (lf 135251876954262) (lf 135251876954262)) (lf 7181459531) (lf 105562176487448)) (node (node (lf 10256777031044749778950) (lf 1144024264971337800) (lf 10256777031044749778950) (lf 10256777031044749778950)) (node (lf 55530505183301) (lf 828743704423596040) (lf 55530505183301) (lf 55530505183301)) (lf 141303956300009) (lf 102260219002891)) (node (node (lf 1318945) (lf 1144039658134257764) (lf 1318945) (lf 1318945)) (node (lf 42336231399437) (lf 7453178237092054122508) (lf 42336231399437) (lf 42336231399437)) (lf 3260687) (lf 15301640216))) (node (node (node (lf 13221798021) (lf 12885590080) (lf 13221798021) (lf 13221798021)) (node (lf 97318390243469) (lf 138004279754772) (lf 97318390243469) (lf 97318390243469)) (lf 1153045214564942040) (lf 3473755)) (node (node (lf 7600842271574581133446) (lf 6040485940) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 1126003273486385306) (lf 134701986955306) (lf 1126003273486385306) (lf 1126003273486385306)) (lf 1007735) (lf 85770967351324)) (node (node (lf 85232590957989897477251082) (lf 9150593979034708475980) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 1630279) (lf 7231844327605877866504) (lf 1630279) (lf 1630279)) (lf 2056413) (lf 5772050443)) (node (node (lf 8265006124671624773776) (lf 1103463281693196296) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 6510190665) (lf 1044923084412551188) (lf 6510190665) (lf 6510190665)) (lf 3522845) (lf 139646433132568))) (node (node (node (lf 9740205143287027277830) (lf 15301640276) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 516143) (lf 1130514567211335702) (lf 516143) (lf 516143)) (lf 130307766132933) (lf 3457387)) (node (node (lf 1543675923) (lf 1144037459110920244) (lf 1543675923) (lf 1543675923)) (node (lf 21475369022) (lf 138002266718282) (lf 21475369022) (lf 21475369022)) (lf 2023651) (lf 15033171979)) (node (node (lf 88521223397525) (lf 125351439925332) (lf 88521223397525) (lf 88521223397525)) (node (lf 4899528713) (lf 882806691161735176) (lf 4899528713) (lf 4899528713)) (lf 8523604031) (lf 123151745499147)) (node (node (lf 15235080355) (lf 1103490769484300296) (lf 15235080355) (lf 15235080355)) (node (lf 52232641470535) (lf 972865490508840982) (lf 52232641470535) (lf 52232641470535)) (lf 3440941) (lf 123155772080156))))) (node (node (node (node (node (lf 548869) (lf 1116978477548339228) (lf 548869) (lf 548869)) (node (lf 55528894341157) (lf 138003205914632) (lf 55528894341157) (lf 55528894341157)) (node (lf 65427317907479) (lf 118759605059606) (lf 65427317907479) (lf 65427317907479)) (lf 3424565)) (node (node (lf 109960827576454) (lf 15301640278) (lf 109960827576454) (lf 109960827576454)) (node (lf 106114751766673) (lf 1130493676758532122) (lf 106114751766673) (lf 106114751766673)) (lf 9003056068993060733092) (lf 3375481)) (node (node (lf 10134659219) (lf 139646433312820) (lf 10134659219) (lf 10134659219)) (node (lf 106115557105825) (lf 134703463465030) (lf 106115557105825) (lf 106115557105825)) (lf 2056371) (lf 868363)) (node (node (lf 88521223348365) (lf 126450683035734) (lf 88521223348365) (lf 88521223348365)) (node (lf 128107668906183) (lf 7453367386077380771848) (lf 128107668906183) (lf 128107668906183)) (lf 17249067257) (lf 139646433181707))) (node (node (node (lf 1204363) (lf 1035913683048022044) (lf 1204363) (lf 1204363)) (node (lf 1035923583015338118) (lf 137998105034764) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 104576584825607806998102042) (lf 118759605174308) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (lf 3227973)) (node (node (lf 81000834017453136196747268) (lf 139653412798566) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 1387172460461588500) (lf 134702523744288) (lf 1387172460461588500) (lf 1387172460461588500)) (lf 9076843046387410583718) (lf 3383707)) (node (node (lf 85771907383428) (lf 9371954898024021098554) (lf 85771907383428) (lf 85771907383428)) (node (lf 13356277955) (lf 138004280197194) (lf 13356277955) (lf 13356277955)) (lf 17114800375) (lf 9060384820)) (node (node (lf 6375596059) (lf 1117018059967332442) (lf 6375596059) (lf 6375596059)) (node (lf 12175328511995280900106) (lf 792714907673067532) (lf 12175328511995280900106) (lf 12175328511995280900106)) (lf 3227913) (lf 1144000075715018776))) (node (node (node (lf 4630683653) (lf 15301640244) (lf 4630683653) (lf 4630683653)) (node (lf 837765199679471754) (lf 101165002874900) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 1144037465621381278) (lf 118760544862278) (lf 1144037465621381278) (lf 1144037465621381278)) (lf 3244369)) (node (node (lf 1433745) (lf 1008900881645305900) (lf 1433745) (lf 1433745)) (node (lf 34638576115739) (lf 1130496976098770982) (lf 34638576115739) (lf 34638576115739)) (lf 15906676909) (lf 9060401176)) (node (node (lf 13745439023113) (lf 1144024264971468872) (lf 13745439023113) (lf 13745439023113)) (node (lf 125907571876035) (lf 972858892499451912) (lf 125907571876035) (lf 125907571876035)) (lf 9445854497302812229816) (lf 1144016569262653498)) (node (node (lf 53330676293657) (lf 137998105485324) (lf 53330676293657) (lf 53330676293657)) (node (lf 130305886871693) (lf 8191120057635816423436) (lf 130305886871693) (lf 130305886871693)) (lf 3227925) (lf 94561490010136))) (node (node (node (lf 319495) (lf 13422510152) (lf 319495) (lf 319495)) (node (lf 130303739076749) (lf 1130493676490096662) (lf 130303739076749) (lf 130303739076749)) (lf 7181492323) (lf 3342687)) (node (node (lf 2214731785) (lf 123151745466420) (lf 2214731785) (lf 2214731785)) (node (lf 12685107357) (lf 1130514568553513002) (lf 12685107357) (lf 12685107357)) (lf 1007699) (lf 11543085067)) (node (node (lf 6862900449933387776138) (lf 6040502356) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 12027736550504451858438) (lf 1044925282630533128) (lf 12027736550504451858438) (lf 12027736550504451858438)) (lf 2105533) (lf 139647037456468)) (node (node (lf 2885984291) (lf 1130491476527284232) (lf 2885984291) (lf 2885984291)) (node (lf 1513262256455483408) (lf 882806691967041556) (lf 1513262256455483408) (lf 1513262256455483408)) (lf 3195173) (lf 7114276888)))) (node (node (node (node (lf 286739) (lf 837755299711893532) (lf 286739) (lf 286739)) (node (lf 94569074278532) (lf 127552476635144) (lf 94569074278532) (lf 94569074278532)) (node (lf 15034163400) (lf 1044943975268007958) (lf 15034163400) (lf 15034163400)) (lf 3440955)) (node (node (lf 352267) (lf 17046683734) (lf 352267) (lf 352267)) (node (lf 105564995960976) (lf 138001058578458) (lf 105564995960976) (lf 105564995960976)) (lf 6913024071) (lf 3506553)) (node (node (lf 12013723795) (lf 918836585679126586) (lf 12013723795) (lf 12013723795)) (node (lf 141300197630113) (lf 16443572408) (lf 141300197630113) (lf 141300197630113)) (lf 9224480056518695862450) (lf 17046757502)) (node (node (lf 103914386137229) (lf 1026943867054456918) (lf 103914386137229) (lf 103914386137229)) (node (lf 119310502109321) (lf 8191246156226359771144) (lf 119310502109321) (lf 119310502109321)) (lf 17249018049) (lf 1144037459715145824))) (node (node (node (lf 1597587) (lf 9371981903129110954012) (lf 1597587) (lf 1597587)) (node (lf 58827831877675) (lf 1103464382010146836) (lf 58827831877675) (lf 58827831877675)) (node (lf 1826911) (lf 882806693175001126) (lf 1826911) (lf 1826911)) (lf 3227975)) (node (node (lf 112711552835717) (lf 94563637559340) (lf 112711552835717) (lf 112711552835717)) (node (lf 12013854871) (lf 134704671227936) (lf 12013854871) (lf 12013854871)) (lf 128108608659657) (lf 85770966892568)) (node (node (lf 85771907383428) (lf 1144019866924826688) (lf 85771907383428) (lf 85771907383428)) (node (lf 13624729795) (lf 7231754255613330292744) (lf 13624729795) (lf 13624729795)) (lf 2089207) (lf 6040223755)) (node (node (lf 10805829787) (lf 139646433312858) (lf 10805829787) (lf 10805829787)) (node (lf 927853687049044106) (lf 7305577262904345001996) (lf 927853687049044106) (lf 927853687049044106)) (lf 3178765) (lf 12885426200))) (node (node (node (lf 11074084997) (lf 17046683700) (lf 11074084997) (lf 11074084997)) (node (lf 164929764409356) (lf 1103490770289606676) (lf 164929764409356) (lf 164929764409356)) (node (lf 6510338081) (lf 15571026104) (lf 6510338081) (lf 6510338081)) (lf 3424597)) (node (node (lf 1695883) (lf 109957203165236) (lf 1695883) (lf 1695883)) (node (lf 11585104751532957909018) (lf 134702523793446) (lf 11585104751532957909018) (lf 11585104751532957909018)) (lf 1040491) (lf 136347495104523)) (node (node (lf 32437539397651) (lf 1117004865827668044) (lf 32437539397651) (lf 32437539397651)) (node (lf 125907840311429) (lf 828744803935240200) (lf 125907840311429) (lf 125907840311429)) (lf 1007707) (lf 109960223342664)) (node (node (lf 123705863954589) (lf 138000118751274) (lf 123705863954589) (lf 123705863954589)) (node (lf 1062970472097464460) (lf 7305586274501646270484) (lf 1062970472097464460) (lf 1062970472097464460)) (lf 3277079) (lf 136347495333912))) (node (node (node (lf 1368199) (lf 13690896460) (lf 1368199) (lf 1368199)) (node (lf 8707709976289488437388) (lf 138000521674774) (lf 8707709976289488437388) (lf 8707709976289488437388)) (lf 15504007331) (lf 3514795)) (node (node (lf 10805715085) (lf 139646433148980) (lf 10805715085) (lf 10805715085)) (node (lf 864795044787617948) (lf 16443179184) (lf 864795044787617948) (lf 864795044787617948)) (lf 679987) (lf 12886007872)) (node (node (lf 837756402512576650) (lf 7114244180) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 8486430125394151096454) (lf 1044926382142177288) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 1941725) (lf 123154362794070)) (node (node (lf 6644097059) (lf 1130496974085505032) (lf 6644097059) (lf 6644097059)) (node (lf 6107619411) (lf 1044942875622146068) (lf 6107619411) (lf 6107619411)) (lf 3227943) (lf 139646433312792)))) (node (node (node (node (lf 1106053) (lf 918820093004709916) (lf 1106053) (lf 1106053)) (node (lf 1368103) (lf 1130485979237498892) (lf 1368103) (lf 1368103)) (node (lf 136354476007624) (lf 828753601639006240) (lf 136354476007624) (lf 136354476007624)) (lf 3277119)) (node (node (lf 1400971) (lf 16643981402) (lf 1400971) (lf 1400971)) (node (lf 3557187619) (lf 909811795379175450) (lf 3557187619) (lf 3557187619)) (lf 65427854647335) (lf 3375485)) (node (node (lf 7748434236364146507923) (lf 1116994970223018042) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1597507) (lf 138003608223806) (lf 1597507) (lf 1597507)) (lf 958517) (lf 94563771711499)) (node (node (lf 8117414157133615890572) (lf 136347495776342) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 1044945627757707400) (lf 127557845450760) (lf 1044945627757707400) (lf 1044945627757707400)) (lf 3187075) (lf 1144039658134208523))) (node (node (node (lf 872488965) (lf 136350985551916) (lf 872488965) (lf 872488965)) (node (lf 90068884532267569981440010) (lf 1130491477332590612) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 69825364451415) (lf 999900283486847014) (lf 69825364451415) (lf 69825364451415)) (lf 3162443)) (node (node (lf 7527046280383705464964) (lf 1144008871808499756) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 135252279705750) (lf 1130496975964553252) (lf 135252279705750) (lf 135252279705750)) (lf 128108541542600) (lf 94560952975371)) (node (node (lf 10256524826167014998022) (lf 1117002666804412488) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 15235375299) (lf 5903624711100845686792) (lf 15235375299) (lf 15235375299)) (lf 206716307161204) (lf 139647037456436)) (node (node (lf 14966579355) (lf 1117015860944126048) (lf 14966579355) (lf 14966579355)) (node (lf 1679437) (lf 1044916486805815308) (lf 1679437) (lf 1679437)) (lf 3162383) (lf 704536))) (node (node (node (lf 13221601413) (lf 123157785346106) (lf 13221601413) (lf 13221601413)) (node (lf 97318390292621) (lf 118757188919316) (lf 97318390292621) (lf 97318390292621)) (node (lf 123710025179297) (lf 1044957172628963398) (lf 123710025179297) (lf 123710025179297)) (lf 3359067)) (node (node (lf 1433759) (lf 1117004865827602484) (lf 1433759) (lf 1433759)) (node (lf 102816351084699) (lf 1130512369261789222) (lf 102816351084699) (lf 102816351084699)) (lf 7181492271) (lf 85765396856843)) (node (node (lf 50031738707987) (lf 1117004865827717196) (lf 50031738707987) (lf 50031738707987)) (node (lf 1026930679425286276) (lf 1044917586049024008) (lf 1026930679425286276) (lf 1026930679425286276)) (lf 25502367860) (lf 112157300195339)) (node (node (lf 864779649745649808) (lf 138003608412254) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 14966972619) (lf 828750302298767380) (lf 14966972619) (lf 14966972619)) (lf 3293467) (lf 6040485912))) (node (node (node (lf 79791760533807327459983364) (lf 139651667968076) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 385067) (lf 1130511268676403222) (lf 385067) (lf 385067)) (lf 13134604253569890156580) (lf 3457381)) (node (node (lf 11879587985) (lf 139646433181748) (lf 11879587985) (lf 11879587985)) (node (lf 11732696719620923834398) (lf 134703463399494) (lf 11732696719620923834398) (lf 11732696719620923834398)) (lf 2007267) (lf 688139)) (node (node (lf 15944730714125) (lf 136347495645268) (lf 15944730714125) (lf 15944730714125)) (node (lf 1646665) (lf 891809492369981448) (lf 1646665) (lf 1646665)) (lf 2089087) (lf 136348502523990)) (node (node (lf 11476967587) (lf 138001058430984) (lf 11476967587) (lf 11476967587)) (node (lf 1531287650685304852) (lf 999917874464931860) (lf 1531287650685304852) (lf 1531287650685304852)) (lf 3244331) (lf 112160655638556)))) (node (node (node (node (lf 1597573) (lf 1116978477548601372) (lf 1597573) (lf 1597573)) (node (lf 1324114368627269638) (lf 1130494775330652172) (lf 1324114368627269638) (lf 1324114368627269638)) (node (lf 12765696389844703002698) (lf 828753601907441700) (lf 12765696389844703002698) (lf 12765696389844703002698)) (lf 3522881)) (node (node (lf 80999653353768227677749252) (lf 136354743648356) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 12550824099) (lf 1130493677161185312) (lf 12550824099) (lf 12550824099)) (lf 128108608413863) (lf 3473789)) (node (node (lf 46732801155093) (lf 1035930175722438714) (lf 46732801155093) (lf 46732801155093)) (node (lf 5570617411) (lf 1130514570432561222) (lf 5570617411) (lf 5570617411)) (lf 8121147495) (lf 105557411659787)) (node (node (lf 4228128799) (lf 123152416637018) (lf 4228128799) (lf 4228128799)) (node (lf 50032947060803) (lf 5903624713299868942348) (lf 50032947060803) (lf 50032947060803)) (lf 3318163) (lf 774704900767711256))) (node (node (node (lf 1409392645) (lf 688180) (lf 1409392645) (lf 1409392645)) (node (lf 6862972516324592599178) (lf 134701986775060) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 140202833862863) (lf 108864000622662) (lf 140202833862863) (lf 140202833862863)) (lf 3342667)) (node (node (lf 9961448981879765155846) (lf 1026915279752085548) (lf 9961448981879765155846) (lf 9961448981879765155846)) (node (lf 16711688377) (lf 1130512369127571492) (lf 16711688377) (lf 16711688377)) (lf 7181459499) (lf 112159246352408)) (node (node (lf 10256777031044682629126) (lf 9150593976835685220424) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 55531042054213) (lf 666607515802435592) (lf 55531042054213) (lf 55531042054213)) (lf 136905775456473) (lf 102260353220619)) (node (node (lf 35736342732825) (lf 9372063007504822370404) (lf 35736342732825) (lf 35736342732825)) (node (lf 5167947789) (lf 8191048000041778364428) (lf 5167947789) (lf 5167947789)) (lf 3293455) (lf 15435874328))) (node (node (node (lf 7231862348606289805445) (lf 123158187999296) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 130304007577765) (lf 1130488178931875862) (lf 130304007577765) (lf 130304007577765)) (lf 1153045214564941984) (lf 3490139)) (node (node (lf 1187857) (lf 7114227764) (lf 1187857) (lf 1187857)) (node (lf 9224218816401005428890) (lf 138000521838634) (lf 9224218816401005428890) (lf 9224218816401005428890)) (lf 974947) (lf 85767544340491)) (node (node (lf 85232590957989897410068490) (lf 9150611993433217990732) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 56630687899719) (lf 7305631303900850290696) (lf 56630687899719) (lf 56630687899719)) (lf 2056381) (lf 6040485899)) (node (node (lf 1008911880453079184) (lf 666607519896076296) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 630857) (lf 7305649324896429572116) (lf 630857) (lf 630857)) (lf 3178785) (lf 6040502296))) (node (node (node (lf 79174032212100) (lf 868436) (lf 79174032212100) (lf 79174032212100)) (node (lf 11879702699) (lf 134704671146006) (lf 11879702699) (lf 11879702699)) (lf 130307766132901) (lf 3285391)) (node (node (lf 1812111379) (lf 1117018059967332404) (lf 1812111379) (lf 1812111379)) (node (lf 175926223028256) (lf 16443441328) (lf 175926223028256) (lf 175926223028256)) (lf 2023635) (lf 15301927012)) (node (node (lf 88521223397517) (lf 1117018059967332436) (lf 88521223397517) (lf 88521223397517)) (node (lf 4899512329) (lf 891813890416492552) (lf 4899512329) (lf 4899512329)) (lf 14093884496544902398014) (lf 125351037190155)) (node (node (lf 15235113123) (lf 1130512367248523272) (lf 15235113123) (lf 15235113123)) (node (lf 52232641470487) (lf 1044923084546768918) (lf 52232641470487) (lf 52232641470487)) (lf 3457325) (lf 774704901304713244))))))
set_option maxRecDepth 524288 in
private def p22897 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x18326cec06301ce06740e481371a3e178a6bbc55f012a15540b5855d199604240cb809b042a35dc5188d9b8296298a6ccc0c5051d365e035804d19993656035804d194d32ee0788cba9b2703dc1474d918c92186c2da4d8f864e0db26c5c0590259353e078825d0511207607b880585020a3a3ecc09301e209746a747cd83f20a0c12347a38f461f3446f811d10091e8e3d1811b023e20723d1c7d902421e8a669c44d088133162be8a809977097414645378a6e29ce2ab86890d361a6244dc0bf19a601da384c01b0096065c0b6466b8cfe16f232cc0c501a2348a305c0950aaa05bc0b5855f0aba00b400d8109041e09740cb457f8d36196229cc5550afe216429c88610aa622ac17881bd05fe362c30e45398c1604cc2bf81bd0aaa22542a988ab0e12141c27d82b7057e0c2445485110a3a2a340d7816b03aa226c21984510cd614e2345c68d0d1516fe2df80be8c17182c42546a99522085453a460b8aaa216414a85170c1629cc152460b8d52154c455855510b20a542a486030d4e182c16782f110c2182431086910a2e0afc4548a8f8a3a14e22bfc55510b2154c455855f0ab215fc178886106220afc454884b0a22147414a8a73198a0a92539c7c1023e21fa354ca73042a2a3a2bfc55510b222542a988ab0a92222c29184370afe1aa434d860d1975193634d864c9b171a6c3068d8a9b1b145c14a82a49b17155442c8549197536261da8b149b0f091c5704d858a0e13ec15e4d838a4610d42bf4d81852a0a8a6bfc0950aaa0914121802d01ae332a6bec1af1a0508560da82149af302542aa8d789af702542aa80370072289c5258d79821206040b64d0f81de343a6bbc149028e28dc6818a1499770b3c14a884a8d4b1a9c3528cba9aeb2a2c2608a98888b11144f24d73820235826a2c0ed1a89334606280cb19a128ce6b98a33142a05cc50c4a3382f205d45194d73946e2a140bb8a1a9ae32b9c6528ae49adf07ac24a82209adb1a142f74d6b94d628f44f78d69828e04da6b3c5e30b4f1a142d34d65940232944ff4d6380ca04da6b0c065017e346c09f4d5f8d4e182a662ccc50a6d35762258aea9ab705c40ad4d5995b2125458f4d578d2a16c26aaca89153212546528a9498cf13c42ab8c670d05338623a84f119c219c26a9c4d11aa313344d74d4f80aa02ca6a6c6950be9346668c85ee862b075418a4d4b80ce34e26a4c3d91a69351e2db86930b5d3516049804b016534562aa85531256133c494462b80da02042f5c55f0aba012c02681948b2f00dc2cf80790436168c00985970c560d922d0c635017e16842e0459f8bd617cc2cb859f0b4618cc68a4d438b7602fa2cdc0bf0b6e16ec2cb859b0b4618bc68acd1500f1350605f83650b7634fe342862e9a7b019c0348ad69a77078c1234d3983d6086a69bc31d080a0da269ac553089534ce24a83649a6300b41234d2f9a062a92696cafd194a2be2695c4c1063a106c1d54215812a0852694cca51645349e2e681369a4b01d400181369a47013403f4d219a3602fa68bcd17017d347e34285cc9a3b133c3e24d1b8b9a346634285ba9a2f16f464d81369a2b001c1b24d13898229f2688c08d011e2a2a687c093030e33422e4c6930b913436037807e9a1701d4684c0bf19a7334c2d14d0785f6072266fccdf017d338e67185ea9a0b068c09b4d0382fe33ba680c6930bd533fe34a85d499fb09bc67dc1f7048d33e61eb844a99ef1a4c3154cf580d2069c05f85b70b76165c2cd86430c5e0f9c218836299e71a542dc4cf18bbe072a66fccdf0b7d33be2aa8ced812a05aa675c0ed00fd33a62e7867f0be1339e09b807519cb1724671c6930b45171634a85c499c31a9c3414c8d8132323266fc21919bb167c2f94cdb809601fa66ac5f3017e167c2df42158aaa3352108c211003a085266cc38f0109335e0f5821899ab04340b74cd38d2616da668c053016502160358084999f01c419383708d2f1a5c2ab4ccd81e601fa665c555199302540b74cc787b2112a0fec1fb03fa143a65dc51d1975331634486058d361812661c51507d60fda2a3c52b0a32163c15f8546998332f42284cbf838e0bfa65ec64d0d3619a265dc54b0afd324e15286078aae324c3034cb98bb6193e346864e996f154c2938580996b192c32bc6a70cad32ce346860699630bac2ba4caf85060902335c68b0d1a19aa656c5870a8932ae00d802f06a532a60358ca781ea01fa1d6c32f0759329604c83d5065e0ed216fc55505bd328e06280c9088532861748574993f01c41b64c9d8c62326e33f85ce99330dbc24cc499093a143a64bc0cf01aa00ca64ac5570cea324e346869c992301c41ea836c991f02645048c8d87ae0ed2645c541082d322607981b103ad042e08583f0990f10a41e74c858366110a641c0f303620762640c0f318ff01ac03f4c7d81e601ac1c7808098f7041c09441e188520f4a0edc1e1018a076a63cc06b0722020a63bc0f706120a3a63ac3e70c561a4c32143ad81320f541d644459402106c5044441888a03642204c738aae0bf434c869b0c3931c621682ed0ae931be216857498db153c1d08c6b883e31a62ab865718cf1a9c34b46738d3619ca632c5570bfe1a0434f4c638a9e0e842124c618d4e1a9262fc5110a4214e262ec11502d1316e2a7843107de107a29ac5110a6931661ef83e312b9) (ReplayFast.packedGroup 6 0x7ac09e8a9b011a066406c80cb00c602fc2dc85bb0d2a1a142fa862f046e13045928ca5076a2c8c18b8329092a377458e4ce7827a2a6c046819901b2035c06880cb00c61554123803103c607dc561803b19aa02fc24684950b6e2c8c3498a5e842f03a410b8ce71a662b2c6cd80d703ca2aea6cdc19900c6023466f4d33827a2a32673c217027a34cc546421781d204f40cc80d90196018c10b85391512339c6888a8b1aea02fc2608ca5076a16ec6aa8a95062e0ca43428a930c5e3772673c13d0332036406b80d10196018c2aa82471b8a00c40f18a19011600dc05f8cd50b6e123424a8693152a297e2d18d9a842f03a452f81b10332018c04680bf0b761a142f7821719ce2a8210bc0e90332018c04680bf0b761a143178d331bd616f433f86630b6e1a4c2d780d7019615546f9857d1be2106c57382431b8a092410b8a2a9be7023406b80cb0aaa2b841218dc50492085c5134df1833237be227843887fb100c1fe8c669bdb154c5708ae70afa106c4d54deb81b2035c06580630aaa0e741da8031062e0ca41238ae3158e37ac6b84d3381d234ca6f5c4951bb934ce06580d914be06c40cc8063011a02fc2dc86950c7216f433f86171bd60ed418b8ca50b761a143178ded15422aac1be8d329bdb379c52f81b10ab2157422f80cb01b20664031808d017e16e434a86390b7a19fc30b8deb07620edc65285b70d26190c2a985551bda15f41648927889e249a6f6cb13089e0df41f34deb811a06642a485530aaa373c4e98b150836130449089af075637861658a778af229da6e7c57d05920be2531c55514c62aa2693c4c11241298e55682c90982106c4904a5f9a4e04f40cc80d70196018c2aa8a5f14d202346f08a6314d6091c018827b1bd633540708dcf14dd37ae06c80d1091a12541ba8a7a99ab335410d4a639a4e29a41398de7150204f452f855314c629f420d84c1135e15f453a4a7786460c946334a639bc204f452f808d033203640658063194a0ed453d802f003e0c5c194849514ee00f41bd83650c5a18bc34a86850b3216ec00a80bf01fe039c0708a3114c6285c0c381289bcf141c27d8de583720af26f0c0d7019615540f181eb048e29aa6eac1b31551366e1b7837700f1363e0f582c91b0f09241184a3780c628da693c1331b09349616482f299f704040468cfb02b1348606b80cb0aaa078c0f58d869a0f0ddc06c80d106fa0dfc5898d8f162133ee2a985d50d2a178454fccd3039528de01d8074842f00dc0ba809e827b141c27d8215057a085c0d781b71b6e378409e822b8aba15640478091154635c4202845f089e1dc209ecdb7042e06bc0cc8063027a2b8455180e7029209f405f85bb04561a140018d268457085c0d78db7154605240738de10332031406b80cb00c615542db85bb0d261a142d785df0b9a04dc68380fb05f605b456f817105123754124809e827b085c0d782150332032c031855501d204f46cd8149155233ec51b8275006e042405f816d0b6e05c434985af013e09241258de7153d04f607482170332018c09e80031af604dc13a8d20827b03a410b81990196018c2aa813d02da03ec09b85cf0cfe16f46f1413d835e08ac692822b1bd205c46f08217029a14e40d7819900c602fc2db85bb0b7a375434986850cfe37942ef85cd0c2e08bc09e8aa515e6072c21a82f89bd309d4579422b82e237840cc8063045603a46f18dd5842e06bc0cc80630aa616dc2dd85bd0d261a1433f85df0b9a04dc09e80fd19f637540e584350fd533ee50d8d79146d08ae0b88db7029a14e40d7819900c6026c0708de5049208ac12580bf0b6e1a4c2ef8cfb1bcf07d46d2820e9bcb03840cc8063013e16c434a85b91bc709dc05f4de19b6e085c0d781b70332031406b80cb00c6155458b8ab115d6039c0a4808f04ea02fc2db85bb0d261a142d785df0b9a341c09b82fb01f6000c07e8b0102da296414481711af2092404f8a2c9bbf13045924ddd86f60d9210bc215036e2a0453a821714d236dc5358275035e298c073819900c6023c05f85bd0cfe185c6ec8a6e9bb712341134dd98332031406b857d1baf0bdc69dc2fb051d085e10a850709f6085c15e4d2581ce2a92673c0d70196155466b82191a762a8a2f9c0631a4a19942f98219001e00146734d2580c616ac2e88d249a33346410f4dd58bca173c0cc80cb00c615540a48137027a03ec218816d02e2072a683c1990196018c2aa8149026e072407d8d069ba7035c1474dd185f609241444dcf9b8a285a683c17102d933ee0cc80c501ae157c2ad826d153e341c1444cf3802a02fc67985989577155455d8adf012e33ea6e6c1071b9536d60fb8db49b9701b40dc81429b8f01b40838dc68c4f1a143134dc980da371e0d881428c6b186c31a4dc58126155412b82429b87041c0964dc19a8e02fa6dfc05504b207dc1074dbd8d2a36ee2dc80be9b732b7c1648af29b6f025c3e64db58aaa025c12a82449b37051c6cd4db3859205626d8c06301c2027c03b8daf8b4e16ca6d6c101026d36ae1f78431084136a607b82150a0e13ec40282bc9b33035c6cc4a8f8a222a3a0b5c0950abe15742aa828105120314078816b1b4f332c08481969b4b02542af855d0aaa006c02c805502da05bc0d781969b470bc417e4da18abe156c2aa826f04da367e13f82468f9b15543e6460d8d36)) (q (ReplayFast.packedGroup 6 0xea41db80b4953f154c2aa82c914c624944908ca50afa377a518c55315c22a8c575857d087207043f545c18b8202fa05cc14f027a085c6db8d110332018c05c81b305e61f4c0dd80bf0b7216f434a867f0bea185c5188ca50592275c6f38b2493af0b242a485530aaa130420d841d125a08dc4eb857b1bd528c66db81bb0592379c59140b9842e02e43e9c2771b6e09f457040b981721f4c0dc814f027a085c6db8d110332018c05f85b90d2a17542fa8a31194a299c54f8159001e04046898236953f1f4c05c8a670b6e1a4c2ef842f0332154c1648a9f1551299e2dd86850b9a085c6db8df7154528c653d8ae5162604046d94a1b86ee0db205cc2171b6e02e450bc27d1be502e63e981b902a605c40a789d1027a085c6db8d11033203140658063017e16e42dd86950d0a17542fa86390b9a29345318ca5142e375455683a309820e9c11a83b7013a092405c8a1a942f054c0b881b913a204f410b8db71a220664031817302ea366c5188a170fb2299a531c171155605cc0ba8a5114521f646688d87157d293609e82171b6e34440cc8063017e16ec34285cd1bea2a8a3e9c217029e36dc0dd813d1a22066403182f3059209d405f87d30b721a542ea85f502b2003c1188237049229345918ca51bbd293609e82171b6e34440cc8063017e16f433f861713a2031406b857d1bfe0bd23e9c171042e36dc0a781bb05e609d4164813d1a22066403180bf0b7216f434a867f0bea185c3e98b23156232940b98175164a296451684c119a2092411a47d385e609d4164857d05ea1f4c5558ca514c51f4e2a98555037e1f4a179cb13162e329420d8b14837735c420d8aea829f04f410b8db71a220664031814f151629346f1414f85e6085c6db85551bde053c0dd892115c236b42608b14837737bc0a78d2b05e606646c481bb1baa33ec53a41bb9bde06ea6c4cdef02a236226f7cd2b05e6085c6db81bd1be22b846d68a75080a2c54260841b1311053e0a782f3027a085c6db8d110332018c6f780bf1be709dc5704def85e606642a985b70d26177c0dd842f1baa2a7e6998149153d06ee695813d037534ae179813d042e36dc688819900c604cc6998ae104ee02fc2dc86950c7236b46958b149b5b04f410b8db71a22066403182f315c209dc05f80d901ae03440658b11876a37cc1948b10829f0bcc09e82171b6e34440a9814f1b1206f40d88df114ea2b842028277131213046d64d8982e20bcc4e8813d042e36dc688819900c62b84554827702e605d405f8a4b144e16e43ec8cd10d2a2af412485990bea3622662cd110aa615546f7892502be04046624def859229ac575857d080a10f2179c0d7042e274409e8db71a220664031827d017e293417981b10a0e13ec63b82b6949b085c09e80d901ae03440658dfd076a37cc1948a9285e704f410b8db71a220664031827d017e16f433f86630b761a142e682f3154629346fb8ab795d615f46f742f385e604f410b8db71a220664031827d017e16e434a85f50baa274406280d705920564007823104920a32526c13d042e36dc688819900c609f405f85bb0d0a17342db86930c8603640658aa306fa37dc575841b089e2b9c1f383b707610bce09e82171b6e34440cc806304fa02fc2dc86950bea17544e880c501ae0344065817105e62adc5198e03059238040af800f01fe08c4526824900ae02ca701caa302e628f255bc2f3027a085c6db8d110332018c13e80bf0b721a542fa85d5156e0b240af800f046209247014ab782e204f410b8db71a220664031827d017e16dc34986430b46274406280cb15460df40ba8a210fb2014c05a8ab7076e00ec1f381c100ed0bce10b8db7027a344413e819900c602fc0a989d10b7a19fc30b82f29c170edc1f34a6794d6285c5338cd11b0f079c6c34e0980c6052409c42f384fa066406280d705e5100e2018c6685e734ec1794e07818a381606b828c9c0704f410b8db71a220664031827d017e16f433f861713a2031406b828905f60bca700c063017e16f433f86170b761a1431785b90d2a17d41bd831906ca123411381e31ba308c46e882f29bff0bec1444dfd842e36dc09e8dfb9aea14e26fcc4c1075537de09e82171b6e2a2c0cc8063037237d66cd8a6a9be716ec342862f062e00c4031837b1bb60d9267dc14919f537c66ea8b169bbb169c3234c9d80c6052464e49d193a22bca64ec405027232741b349d1842e36dc56f8275027a2a3416489d11a22066403185490aa6155405f85b90d2a17d46ee8af9194a2bf4260892d124208dc2bd841d1bd707cc0f88c66874709d416480110026057c1d182369bbb04f410b8db71a222b7c13a819900c602fc2de867f0c2e16ec34285cd027a2a3410b8db715be0b240cc80631bba2a946f58b010372366c5374deb9b6e2b7c6e7c2751b9d379e2be82f89bbb154c2aa81b1036629bc580891d880a15f448e459b80c6166a203c0bf0b7a19fc30b82f887ff15f4080841b097a057c21e82c7080e0ffc63348598aaa21626d6c199162a329458984051ac1362610b8db715c204f468880d90196018c01d81e7002a08cc18b84c11b1136760a48d9c9b3705246d64d33962e06e453a4ce78b6e02fa582c2ab1609085e10b8b1d84f609f456a421781d2379c09e821715b62c5c54d8ce715d60b2458e4d299a522c9258ecce715d6) (q (ReplayFast.packedGroup 6 0x5446a48b1f0b721a542cc85b70d2616bc0468063157e28a401d81ba82a3023403180bf0b721a542cc85b70d2616bc4eb803b0b362b6450f831d02a1166e031859a93af16e434a85990b6e1a4c2d7808d00c62b0450e831d006e05460a8809e864309f404681a500c602fc2dd86850c5e02e42a98ae7158e0c842fbccc715c90c8624a8ab6817b09e456540a5814a02f419082f9162d166e24a8cd485f303a404681a505922c046528b2304ee018c05f85bb0d0a18bc2f7859b00de16f433f86170b721a542fa82810bee2b0c246822703c608dc26a82f88bef0a0413b8099062e004c1da82370192133c683459b84ee2c8c0318d6f15b50c8605280bd194a2c8c04c808d15d61f3456d827b092a03a458b81a5064232942cd8b22864332941be8b22817b02940468b250642039c0708ab1160228b458b839f15d6130416480bd050231dc58640bd8aa615544968b0101c228b41cf8aeb017a2b6c0f582370bee1a142f784d1017a018c69c485b95b6140c27d8555164612ac3a3c49512510e7e13f8dc4864302945928b17014a023403181a504fa02fc2dc86950bea0c846db89d715d50c86052808d034a018c13e80bf0b721a542fa8adb06422bac26082c903d608da190c0a5011a0694031827d017e2c0404b85b90d2a16642db86930b5e029404680630aaa09fc6e28243048e28b412481e3006e06ee67d809f073e05460a88014814b03a404681a7014a1d1c42d827700c602fc2dd86850c5e16dc3498643064232942a98555037624b45898cf5899a10661be809900c633d2190c08d034e09dc20c82cb194a2c4c03180bf0b6e1a4c32185bb0d0a18bc0dd83210926123c689c5490aa61334633851513050c8603180bf0b761a14317854913a60c8242dc2c90afa154c2aa885a99eb2b0c1b383170862337e70583b294c7018c05f85bb0d0a18bc04c8ac3062e33441da41bb994a06ec58949d1865203c41e941bb80c60df404c843708660d8c1f38317076e0eca052c0a5037624ae6db8ae0837702940dd892b04fe2bca495c1bb0e8e03a458e80990aaa091c01883b3076e090c12484fb194a140c25581a7011a018c05f85b70d2616bc67d8cdf078602c449584cf09a234540a9882c83772b84052c7470132029406d827107620ed41db831713a236dc0dd49d18e8e026405280db076a00c42aa89d1048a13ec3a38ca50a0612ac04c83b506520ec42be892b8aba154c2ad855507a602c4495855319e927463a38099014a036c1da831707620edc13881bb93a206ea052c74701d202946db81bb04fa026416380c914c5341e13e8d3b05e90b1e6db808d034e018c13e80bf0b7a19fc30b857d1bae2b7a052cb1d09f61d1c6528503095602640d3808d0aa615542be82c70486091c01883b3014a24ae0a9892d099a24aa67dc037014502961db824900c602fc2db86930b5e13ec28184ab0aa6029466f80b119eb20c4266882e99bf287c514837d080712542cd42c78afa02340d38b1d00c602fc2dd86850c5e13ec3a38ca50a0612ac20c85490aa615540dd89cf158e125449582c70643018c1be8ac306ce0c842014cd79a3202fa668c0c9051d327628184fb0aa6155466b47478836069c046806301d21d1c13880bf0b7a19fc30b8c9d15ce334458a4cd7895635644954c9d84fe2bf23a3c41b01d2069c04680b900c6327452f8ae704ee02fc2dd86850bde335c0378b150aa61554164857d0e8e037449380f715f9249e2ae85530ab2155422f89271559335e13b8cd715b1297e0318555012e1f341238ad9004600c40f181f704f62b0405f803b0b6e3354349848d14be356264ec41b01d2069c046806301920f6c1ae8c9d15ce09dc05f85bd0cfe185c66f82f299af018c66b4cdf883609dc0d382c90afa0bd417d828f15f933460d38dce993b033c20d81a7011a018c2aa87cd048e2b640f1827b19bd2ade031831d156d2b0e0318ab786fa0d9248ec0630aaa1f341238adb03ee09e448e8ac294ef03845124a6387620ed41db831713a1085e10b80be949b018c0f1801303d60d946ed8ad894632a8c6b88a6b06fa32724e8c08d01d20df467a491d817e00ec10bc5bb0b4e01e205cc0e90171053e2a98ae114d62bac202857d131904f62a98555123902e609e814f01722a546528dfc8173053c09e82171b6e34440cc8063017227440d881b30fa602fc2dc85bd0d2a19fc2ea85f50c72198c5188ca50a92154c5268ab70202057c16482cb13a62c5c58a84c11bf229dc4d745798af2319a526c5490aa6273c5708d7114d62bac2be83ff135d28c653d8ae516260404164815e93a302e409e82171b6e34440cc8063146206e43e989d1149a298c533cdbd0ba9298e0ad815d02020b2453a4a4d842e1f4c09e8db71a2206640318a67017d27465268217029e28c43e981b90172274409e8db71a22066403180bf0b6e16e434986950b4617542fa863914c6329455b810102be0b245548b151a0e05246fc800700ed2ade53a8a7d074637e2531cb130592298a526c21714621f4c0dc8a4c9463085c3e9821713a2053c05c813d1b6e34440cc8063017e16f433f86630b721a5431c85f50baa34440cc8a3102ba056c0088a9f05922c4c6528df916292a7e2de867f0cc62b8455b8aa29463066406280cb02e228c454f8b13155232940b98175162a292c51384c100a6) (ReplayFast.packedGroup 6 0xc94652808d034a018c05f85b90d2a18e405285530aaa15e41b689590b7a19fc33185b90d2a18e40d280a5011a0f721b6c37700e20c5c1b64579994a16e434a8639014a02342a98555133a256465285bd0cfe198c2dc86950c720694052808d0aa6271c2be8439127a15e413f8a5f07c20e922bccd7115d20e941c083b915c50c9628184fb0aa62c8c255857d1aa226aa191c063017e16dc34985a300f2001466a42cb82a2029404680630a92154c06780db0bde2c5c4e98b13034e329458a8b1d017e16dc2dc86930d2a16bc2ea8639121e001c0088323064a057c48e8ae1059613042bc89ae923b15541cf8243144e09241dd80a2921f37e41d28ae107760e7c51345ef82a2029404680630aa615540d28b1d017e16e42de86950cfe18e4331890f194a24742f783dd12b30b246fc89250afa2c921eec55d0aa6156c4e3857d08720f741d289591ae20e7c1e749c7964a2bac1d2839f077628b22f7c15100c6029404681a5163a02fc48780b90b7a19fc33189c7123a0ddc2dd86850bde035418b801306e2123411049c7834a2b6c2be8439089a113c2478aa0923b32942dc86950c7202942a9899d123a15f44d7893d06d613344d5491d834a036c06780a5011a24745928df915d510f62be843c933b16dc34985a306c1243e0528553164615f444c485995ca0e7c1218a290492028a1d5c2790192033c04683b707720eec58d8a29073e015c5728d8f016d0d86031800700f10546052850309f6154c1ae84ab02a2216456a415182a22c741be80a5011a053405c8063034a02fc2dc85bb0b7a1a54342867f0baa18bc331890f075603dc1b08099076a009401780dd04fe050c66243618b761a1431785b90d2a18e427d835d0a0612ac052808d06c22b0c6ac8495074a24ae6fc83bb158e0e7c50f43618aa60c741b08b25122315f44d543ab80c60df41ae85bb0d0a18bc48785b90d2a18e42ea85b70d26168c0d284fb0a0612ac0528553075602641da83171aa62b0a1d5c5590aba117c1be835d014a02344888ac31ab213341d54911814a0234031800700220c741b0807702b62ab40e0899c921f0d741b18367062e0c740ac8d5882a30d74052850309f6154c0a88ad5121b12ac42cc4951356133c4d445b1938e289a0a8c37d06ba023405c8063034a2c741ed80bf0b6e16e434986950c8617542d8885902a203540678143091e00bc2268cde82a3035405280b902a1216604681a500c602fc2de867f0cc616e434a85d501b6033c052814d0aaa331448e8247080a078c2cd8a688b6316ec342862f0b721a542ea85b70d26190c2d181a50192033c1be80a5011a02e4031836306ce0c5c0038011076601dc0ad83b702e20f9c22681c1092a0764550448f8192141c27d81df06120ad211ac0d502a3050c0d280db019e02342aa802d01f6041c123815f02b60b2470140a581d202942a980b902a2112a0acc099076905460ac80a507b22c4c0ac815115e506ee2dd86850c5e16c455b415182b202941eb8b150376054413b80c901b602342a98555098224b411a84d1125108d62468ab70c5a0a3434a82490bea08d20ddc0a507ae056458a808d02a209dc0318155017e16ec342862f0596107455b848f09261344689415182b224ac052815107ae0f6428184fb09562b7c0dd81551a2a16c624a8aca837716c40dd8afc8b6309ec565415182b224ac0ac80a507ae0f6428184fb0956054455a85b1138e056451345b18aba156c04d83bb079e154c2aa890f12221354486415182b20294046815502a621642d88151138f0e7c5704151814a0f5c5108151143d216605283d715ce2b640a8c27b02a116c601b83bb014216c434a86450bed056607481588af701bc14080dc863f0b242608858813b17542fa8639013905660528553017233e40ac423186fe0f9a10fc099076a0ca401283b10ab60a0406e80f103c1056610f8275034a029404680b900c6154c05f85b90d2a17542fa863902b2027451d41f3834a02346b94159814a02e42a98159089507c618f8c6a82b3087c13a808d034a018c05f85b90d2a17542fa8639013a273403785bb0d0a18bc16480db06fa2934118824915fa032406d828c813b0b2413a81a5011a15242a98555083a0e8c26083a7046e1d1411a892d076e003c0f381f303e209242bd815902e2027463389c71396015405d49cd86ba087c13a808d034a018c05f85b90d2a17d4164850309f612ac4e68ab59ab234524e6c4fb06ba140c25582c904ea02342a48555083a130411b892903d607cc0f88493139a319a2fbc55306fa334c1f3421f814a087c2a980b919f1087e13e81a5014a023405c80630aa602fc2dd85bd0d0a19fc3178617043e36dc57385f7064336dc4eb832115bd275e05c8d3486430a0413e80c9156e13446eb421f814a0c8410f89d69477331c58f49d7814a069404689d70172154c6638ad693af09f403180bf0172154c50e80970aaa091c0f185bb0d0a17bc13e80630431087e13e808d034a018c05f85bb0d0a17bc1ae81bb15b2356410f41bb811a018c05f80b90aa60c740dd89d7143b036c22549d7812e16e434a8599011a018c2aa8247003a00b40f181f7156a00ec00a80ff025a28ea0ddc09700c602e42a98555092a112c06d824703c633520a8c097011a018c05f80a50172155413f8db5073e090c123824903c6)))) (q (q (ReplayFast.packedGroup 6 0xb160078dfa829f085415e40cf81b60354067800f0172018c2aa80e9029e100c17c83dd1b6e09f4162821502de00b407d8109044e165c6db800f0a720f6c24f8aed09822c9a1eec00f029e100c17c8b1d07b9100e06d80cf001e14e405c8d4907ae100c2608b1e87bb03a406d80cf0172018c2aa82c5042a05bc01680fb0212091c1ee8597873a32946b88a7b14a2106604781471a2d0f76007853900c60f7404780bf0b761a142e684c114fa35a452943dd81b6033c031807307ba024405f8d1b1ad50b1607480db019e003c29c80630aaa2a546528d75153236d41cf824301222a1c50c8249017e00ec1dd8d470145053e06d80d5019e003c29c80b90aaa0b1410a816f005a0424123827d097e089c246814f07ae10f41be80e901b6033c03181bb07ba29f4529808f0072051c44d414f8a0e13ec1628215097e03542aa80cf017205bc01680db044e0adc246824704fa0df4074800f00c60be420c814f011e02fc2db85bb0d261a142d1862f06ca001c63b8d7700ed10661ae83db001e0be42aa80cf01720b140b7827d021203ec10a80e900c6165c04780bf0b6e16ec34986850c8618bc2e68419150235a452c45978aaa036c06780b9058a05bc016824704fa03a400782f9037608541ae83db01f6154c5758a3114d615f418484050ef6298a25fc2151b0910f60d48a7d098229aa1fec495158d0b1607480c901b6003c29c80630a92272413e85971b6e34445458d75097e0f5c17c8a9b017e15f42db85bb0b7a1a4c342867f0c8618bc30b866319ea341c21e82c507f9165e007827d06fa0d7407485390a0613ec2a984ab151212542cb8d7507ae2a6c2f789108b2f003c031839f0b2e28622f7c00f151212541ae84fb0a0612ac13e80e900c6154c17c83db153615f43cc80bf0b6e16ec34986850c8618bc20c45a184f22b1a2cdc09519de05bc010810901ba03c407b81968af333dc2d14325801e02e42aa8a9115c202541924403801e02e42aa8a95064a2b921eec00f0172155454c8ae7064b34c40b742f9835206b45408215153506ee03180910b422ada052cad50a0613ec2558b13092a26a2007c0e9001e06ec0528af315f20be46528afd07ba275c58081a5011a018c13e80bf0b7a19fc33185b90d2a18e42db86930b4602942be843907c60f8419243dd801e025c3e68acb04fa0694052808d00c6154c2aa80db07b2091c58081e30afa354466a41bb837636dc052800f05f106ee00781bb014a02e42a9844b06ba13ec28184ab0aa62bcc5658b01064315f424a89aa8377003c05281bb1b6e0be62a985551b720c8210fcb01080a29ba0ddc00f0376069457941bb801e2c7410f808d00c602fc1ae84fb0a0612ac1be83dd05f22b6c56a83d7059206ec55a43dd963a029417c815115a90be60468402843f003c06d808d15962aec0f2859a82a3154c2aa83dc801f02e42a9800f02a2112c1d54151801e054405c821f05f215e458b8d49162515e66db80a50172154c22583ff8aaa2c8c5758ca50592349c59242f9811a018c0a8821f0fa602fc2dc86950c7236dc05285490aa615542bc89d315c22c4c65283ff1629087e00781511b6e029404680b900c6154c2f78a17017e16e434a863905f22b8458b815f088e087c58a42f98b721a5431c81511b6e02e42a9844b014a023457582f902be2c922f7c00f02a20a046db806f014a02340318a17017e16e434a86390af22b840af8b1501322c422bcc00f02a20a0403780a50172154c2bc80f701ba15f43c445798b7a19fc33181511b6e02942a985550afa249421c82c9089e2a8a0afc31d1bf1003e007815f034a0eac1ec8b1282bf003c0a88db7142e029404680630a92154c2aa80bf0b721a5431c815f13a62b845898ca507b22c5458b83ff8982243c4908de1135d057e0a88db7142e023403180bf0b7a19fc33185b90d2a175400780c9014a02e42a9855502be0b1c16483219242133c49242c795d60f64572415f9b6e01bc04685490aa615542be8925135e10e4164844d089e35c44e783ff154629ac0a181d901f6356a007c151001e06940d18b0514e9003e0a88db7142e02940468063017e0b1c2dc86950c72003c58b83d7162a0c74487400f82a236dc50b808d00c602fc2de867f0c2e16e434a85f50baa0b1c0648281014a0c84164815f001e3742190cdb715d60f5c2de867f0c2e16ec342862f1b6e0c8457342c786fa0544052808d00c602fc2dd86850c5e0b1c582855314ea10144c4836709aa2632163c0c9014a154c2aa82c707bb0b242be8924858f054414082c6875706940d38b1685972b5428184fb0aa60d74486415185962b540a880b90aa6112c052808d07b20f5c5898b15092a0c7455b890f0c5a0ea634a86388597054405c85530596112a1b6c09704fe03721b0c09907610b2e0d28151014a023403183d907ae2c7405f85b70b721a4c34a86430c720b2c56b8ad9063a24ac2fb42cb811a069403180bf0b721a5431c85f50b6e1a4c2d783d707b2036c06780a50aaa0b2c1be8b1f07560ea41d284c1000e2162165c08d034a018c05f85b90d2a18e42fa85b70d26168c1ec83d7014a0b2c58f83ab064b0d841d242cb811a06942014151814a0234031815105960c9458b8b13034e01c46528b15163a02fc2db85b90d261a542d18639121e0c5c50d8360864b0b2c0a880a5163a) (q (ReplayFast.packedGroup 6 0x2fc0758aa48103141c27d85550102032c06b8199014a2a4454c8a890122019c13c8dfb1b6a0e7c1218a871432092402083bb027a038c54280cf83620af2052c08101ae032c0078555014a04cc4fc80cf15c2091c1908b18819f04cc0408b15014a141c27d84c1057a06c40dc80ce8267141c27d82bd010206e40d880a5026607c20a8c41b02a104ce06c80c501a204ca0f8c5590aba117c0078553088a28244f3857d089e268a099c50309f601fc043801f0716128c1ba40a5811a02040cc8d3d163a07c458a8ad51626348418e8495026629d408080a509822b842d88db5157a010400a85990d2a16e431680bf1a6e038c6f840a589f62b545898495001e27e428184ab0abe15742aa80a51252106c0a98b17105a06cc32c819082672b54589849509f6140c255855f0aba04cc0d88d331552106c05284c115c216c41cf81750326209a0f8c4fb0102141c0f882bd1ab213ec28184ab0abe15742a981b103722c942be8c9d13560b240a98ae7105e0e7c0c941f189f6141c15e808101ae032c2aa81b9059607c411a822115d50206040800f05e62792040c081001e0bcc4fc4081811a1554040809704fe090c124839f1b6a0694179821e864303d4011801d0716020a10fc00f043e2802179c081012e155413f8235846a091a10fc00f13da019c10f423581ea08d2165c4fb0a0612ac007855313da27fc2228321141108d6011801d00fd087e00789ed13d6276413c80410776039409ecdc10145020628184fb0aaa02046fd81a507562c5456a8ae11a9213042558b13014a12540aa8928819f0d7417982ca8103141c27d82bd010237ec17c82c5010237ec09e82351a920d74067821f162a0bcc26082cb962e2aa42ae855908be113c4cf421f9a920d746fd8d110592087c1da8d28843f0b246a4855509821d0c490841b013a2ac434a85b9043d0b1e1638c88846b13ec28184ab05f203d40368555046a2c5456a8b1305961254260892902a620b42f5807e846b154c1648235193a15f420142358aa6112c0f8c2c90aa61554260892d0afa216a09ec08105f20b1404082f9019201b40678d110a0613ec2a48555064a10bc6a48d3d095604f458a89d515b22c7c11a82c9092a02fc48f85bb0d0a07c4317836506ee021a09ec4fb0a06344404082f9064a35242558d3d0192033c2aa83db15aa2c4c09e831d092a02fc26085bb014a24a434281530c5e20b41b283770c550f6e2aa82c91a4e0b2427d8503095634f42aa84c1013a24a434a85b9017e03ac550849515550c961ed835d064a2c5459282c9076b15f449343258ab2157422f80cf064a2c5c56d8ab107fe019c0758dbd01390c9620d81511552113c260899e85f3003c28184fb0aaa27b44fc8a010592130449084451a9212ac3a389fe858f17ac66642c580da050c00d8ccc846b03ac556413d81d62aa205cc00f01d6279a040c06d019e344400789ef15162b1c07a80670172020409e85530b7a19fc3318d5d001e27bc5738a8b15c215f420d8221087211346418ae9071218aa040c00f13de2b9c563806700da033c040813c8443140c27d8ae509560ff46f64081801e27bc563806701ea2b8403685bb0b7a1a1433f862f0cc60884163831d07fa0d941bb80810036050a110c57d083610e4226848e81732b9c5638067001e27bc07a8a8b00da033c6888aa30172088405f80e319b62882110c55308962bac20d8a9e81732a8c5738ac700ce033c05c821f81d602fa05ccac700ce003c4f780f50b761a1431780b9058e0c741fe836506ee0de4571808980a2022205cc5b90d2a175405c8ae0827b02fc0728a21009633aa067c0cf04ea09cc56a40cf8b422b8205cc41b0469003e0678af3019e08841928db7073a34b404c80b90aaa0b1417c8cef02de00bc08483b507660f5c0b8800f0a72154c5808a6f043e290c56f857d027a00e40a3808f06fa08bc6d888bb01622892162c21505f108860078539064a36dc1628215087a0c946db82c50aaa025405c816f021203ec0678221042a09f403183dd14fa294c20c8ae68807112c59243dd864a36dc1628555012a02e40b7810901f6033c110821504fa018c04880bf001e14e46db806300e616ec34285cd098235aa1d8cafd09822b7a192c0cf097e0be60078a8c844302e40738d2f14ed053e6f48ade819f003c29c80b900c615540678a910d5202540b78d7b005e04245258147029e023c13b84c1162a32941da8b1307ae03a458b837d0356226a0a7c0cf064a09fc57040cf817215742ad80cf029e36dc14083dd058a02641d883b513a215ea0a7c0cf001e02e42aa814f0442026465283b5152a00bc0b74221829e2c7406780b90aa6100c1ee844b04fe155404a80b902de042407d8215001e14e403182f90b2e35c456c8a7d14a607ac0a381370b9e19fc2f884cd0441165e2aa8095017205bc08480fb042a003c29c80630122130451e8a6b028e04dc2e7867f0b7a02fc07380e11546340c5104403801e14e405c8063152a2a2454c82c5012236d41cf8d49150e286417c81e501c2133466a414f819e02e42a9844b09f6140c1ae84ab163a033c00780b900c6154c17c814f073a02641da802f062e0ca46658a93153635541bd857d06ca1e6431786850b7603a405f414f801e0be458e850709f6053c074800f15122a6424a81ba87bb157c2ae85550b35) (ReplayFast.packedGroup 6 0x31fa31cc31906c918de193838306ad18be32183e68c5712041ab462985f63672312c5c90b050cb6196832b0a1d18860268c7e8c3f041c0a1461b870e0dca15dc0531b850ace1598501057504f6045813c8c33019c66a461780ce335a30ac0711931167e034859e846303a4118422b885e08aa0afc09102bd07ce13c81f2826f067409b4613833a3822222c00f0889182e02c820e80f3018c03c407580c601d203dc06300f501de031807680fb018c03e44c38a9a130a213c54f084d108e2a78422883f153c20f44778a2611da10cc0670431028e04580a2814f022c053415b811a056a1b2c06906c9027e045809e874f02441d3436380d20d8a1b4c06906d10d9e034836682bb02340ae421d80ce087210dc067043504fe032813e8273019409c413b80ca04ea1d2c0910749028604580a0854b145c15242a78a2e0a9a1fdc51507f50fe628a83f887ef14541fb42a38a2e0a8a11bc08f046d0b362a882cc884b153c21244218a9e1082169c55105a50b462a882d0859f1544167453b8a2214ea1fac51507e911ce289847288eb144c23a460980da348a300c68d0ce9166e34d859a8bf71a6c2fd45c78d0a171a2ffc69319cd161634985848bf31a4c31b45f78c42187a2fac6210c2517c631086088bdf188430045dd8c4217722f4c66f0cd9179e337865e8bcb19bc32945d78cde19022eac6810cf9173e340867689e31a9c27845cd8c36199a2dec61b0c9116ee30d86288b7319942f445b78cfe17922cac6950b2916c634a86248b431a542f345578d46155a2cec6a10aad166e34c85568b331a7c2ab45978d3a155a278c68309e100562ce80148b2b166400a45858b2a00522c1c10100ca34122c0c5171b0115262a78daa8a8b152c6c14543812e32ba29cc519195902ee04980ba816f024c05b44858a3612121d7c099075d0ece04c83b2844f01bc1134247812e091a11fc097047d090604b8240897f154c2c2448f8aa6160216dc55505b5122e2a98582891314642a1436f80e20dba043c06b010d02d604980b48167024c059414380da050a241c51b0905121e28d848a8897146c243443d8a361222041c06b010510e628c854485c3155417042dd8aaa0b7216cc55505b1107604a8c5c82d302540b44167812a059a0b6c09502d90dc6038837086e701c41b94419873a01fa163c097058d101e0078d6488070cbc64843ff80a231f21fec00f14110f760078a0687b7003c50043b5801e27fa1d8c00f13f50eae00789ee8747003c4f6439f801e27aa1c5c00f13cd0dd600789e286bb003c4f04325801e2762190c00f13c90c7e0078a1085ef16242ba42cb898a15d2119c6810bfd05be21b8406829f061c0298130826706cc22b81d8817f01c41ba409d8cca1862040c61b0c7d01fe05f8081012a155403f81af02de008400d8ccd03e101fe05f808103e2053c099806b0abe157403f8ceb018a02720a7c1090cb2332a09bc0fd028a04da05fc081042a141c27d80bf056e0c246d440bf829e020405f800f13f204cc0378ca682d709b4078828e817f053c0378081017e03d4099807e817f053c040800f1402003c6db89ef098209d410a89e300ca279c0cf8091050202e405f85b90d2a17d431c82cb02d60924119801303ce0e9c4f583bb1a9e2762165c5bd0cfe185c2dc86950b3209d4007821513c601944f3819f012202542aa82fb05ee15f450481b71a9205bc30589ff01f604244f5831d13c2079c0228014858f15546cf4151801e27da0a7c4bf010104ce02680950abe15742aa8708813b065c6774081810236dc6fd82cb02a20204037850709f60c8404e8133058e0ada099c0f30aba1564043807f0bd6076c0eb82c1081606cc22e409d863e02046db8133029e069468882fb1a4a186430b86150cca19fc34a85d70c7a17e457e81a5074602746fc4321826607c218fc0811b6e04cc56f42f983620372179c00f061227da0a8c151059704cc57941518266054457e422183ea084a0a8c081026607c46db8adf059208840a88d0d0aa60314064844a82a32b7c0a88b00844315742ad8555009a012c2f5805114660f44406880f0742202a099c081001e088409989f884430204007822102662802110c0810266003c6db831f13dd04ce2af80a501ea0a046db806f0ab60a3466d826c814b013c6544081814a020454640a58102029457940bd80d6013c04140a581022bf404080a50266020405280bd03660882122c41d18cd02f60408afd0102029409980bc846b02fc2de867f0c2e0bda099c097001e15544f980f30196033c00e804b1b420912067c00f18fe27ca05ec0bd014a141c27d80ce817b020405e813305f102f6007813313dd02960408afd014a141c27d8de50ab2157c040831315962a945808067059502960408afd010208d42ac855f062602f40d2808d001e154c4f98acb154a019c1658b0105e6012c076844b00ce003c4f9806b07b22be4052831d092a16ec342862f01060ddc1b242f38aa62874121c0970abe156c2aa8cfd04850b2e05e81a5011a154c20d857d125e1fac0e381c5087202fc3358662846b0204110c0bd0aa615541d88acb15be36e43a1892d124215f404e8b010d2a17b46a48d6f15f1087e2de80be83e3003c4f94133826606e6025806b19d504ce2ae855b079e2b7c1648a250aaa0eec485841b1601032e0278c80814b))) (q (ReplayFast.packedGroup 6 0x7bc0828b390ce21a1c24084770a6a1e52082c1ef03da13c2081c06b13be01bc59d806d166a276c03086ad0eee2ba413c8d431ac234fc0088103020a0da424b849115c52ba60358b3e95cb125413d8d431a7e0da40088d6095c714d4278868695c3115c5a34adb88d2121256ac4bb097211a421e4ac381a6030c25d84c7051917ce17582c0895309e42f944a5895213f42524abf81a2030c0ef462b804a005c3154ab58b92358a556c07100da2fec0a38bd89437132405883d28edf0c741d246ef8d121814151457995962dfa009c6b31436004c2a08ad501a2030c010801703be04b455644a780d62d2a009c6ef0d66004c55a81470292286c038806b081e0e5c19c86fb0dea0fac66083f880272ad435986ef028e0524253807100d61d343b783970eb60ce42288cbd07f5001600980050af11bbe0688ad501861acc0ef806d0dde2ffa55ac0d115aa030c0ef8ad915aa2afa253cad50d6601c4037806d15862ad456d84a70a160af256fc06d00d62d5a56dc0d10186077c03886f90e021bbc1af8c1c95b301ac5b145398a4e14e256bc07115ae0df41bf8bec95af01c40358b4306f22d02556c06d00d62ab256ac06d143610e42a0806f05652b2e1be837f18892b1e012801708fa0d5a21cc52b057e10e2561c07100d6315c1be8b989583131c2ba4a1b8a8e286a55ec11f07f5286e55e80d10186077c038806d0d661bbc5fe8a1b18352afe37786b2957b151c06880c303be2b0455f80d10186077c55e4ac1957e01c4036837d181a052460d4abf87c61b2a50dc07100d61be4378840107320e5425984b106721bfc380846308e619e450d86f486f70c641bd4abd80d61bbc5b04ab581aa034455a4abb80d62e5255ac52708912ab65558aad167a01b40358ab1828a2d3a556c06d155601ac5ad4aab955605240a58bcc95572f5c0a38bf8827f086c674813e9553008400b812c954b0afc0ef4aa381a2030c0ef82eb03b11bbe37d81c70ddd2436176890c954315d454fc42d06a51b5606980c3051d1ae636a86b89537047c5438a9393de3632548c06f00da0a6415e4a8d80de01b41594a87823e330a4f5c56d13d52a161c98086800f16a4318837d06c6001c03b459f8b3e086a540c247048229f614c8a7b85ca0b6a53bc1b5028529360258a4c94eb014466c463b8c4e18ea537c49f139929a606c80c903bd298e1e18a5f86520eba52cc52f091d294e1738c6e94a30cdc2874a4d81da020a0e7c1cf14611c9e2ea865c8dbb0b8c48746b98d5e1b0c09086b88dab1c9c36a811f0db91c9e08e811b0e4d292e296848a948716446504a3d809a021251dc46508e528ce27084e313ed28c6215845e945b14bc4f64a1f88d2287a20fc433083d28a617684c9016209aa503c517140d289e29484398b1e10e2512c11d1985287e2578482943b09cc2ff45e98bd2114250dc5e507e9286621683ce942f18146c64a11854a17c4348853494030bac0498095140128266598580940f181c2c04a01885607540c949ff823e0a944f789f893f70e8420f49f987da0fda4fbc3f713e70a944f7c5f10ca927b62c5848a93d71a7c13649e78b32173c23940cd84d60334060828e93cb00640148212859b154416649e3852a324a4f0c4330841276606680c105192036406859693af21641fa49d58a2214d434486730b36139423a49d3850607e411349d199ca358a4e7c28113990b3611786971abe0b324e6c1f5044d19f6193867c85130c2414449cb812217fa4e4c0f7138f06cc06e49ab86fe2f9a352c6a50d0d26a61f684209347119423b469b8d360d8a4cfc037077602824cec41b074926361f68c6c8bd317a42ce410181fa04045ce4989822633224acc32700ae0f2405b84c706b124be2ca85a492570174494c4810425249e02e8032923f03cc041491d8a62143a05dc43d098a131c05d435b87aa0d6a488c22905b10a4613180f1016d0a2e14880c70515243e14c82d8921b10b405881969217118c23a48bb88c63382098c58f0ae904ae098801b0255226e295848886b70cbc1b7435186a2007c1ad485b80ae0f0c194835290b317942ce482f88661142213c437084d0b4617882d0905b16642ea84c28c1f183c6598d8c8d1f1a3c1fb482788da00ca211c43308451a3e2f2868f0a69203e04680910d520fb432d880d8c9e0fda405c46d08d600ca3e9c2e50ae9073e0e981cf01b91f36090817a8f3317542cc42d38d2e0a546af82d28f130a5416947478122023c3844743837a0c42384c46509851aa61f684248d4f0c9c1c08c9e8d47015c05a46a186c2056419481e08af30d942bc80788d3f146c109469d8856065a1bdc03d06f60d9434dc57900ed1a6602580b48d2b13241e8469381ea014463c468d8352358a342c0e500860efc051468380a604b2340c45b0ae919fe01d80788667374c0eb433186660cc4287430f865a0d4a183c30f060e15d210cc1e5043228da33ec38306dd0c0e18185748cef00dc1bf83bf00ee19d66d780a08cdf006c63f42f980da0be2336c31906c519ae0a1802f193d17860e580a11aae1782333c3d9017d19961ec83728cc7359c0e5465f87b2327a09bc1cb0bc6347c09b4659877e028231bc4810c6d099e674821a84cb099c13285748ca715042094649880a04fa320c5ff19e118fe19380be8c7b123405f42198b46340410c404f809e) (q (ReplayFast.packedGroup 6 0x1ac05181ef16c21aac0ce80fd00c20c0c0758d16860701bc0358b6d04f22e0a0f7ca8d00d6034c63b8b7882cf01ac093816706f22e220b3c06b014605145b08a0307ba2a341bb80d10186009400b816703b2077c551830d15420ddc16a416786ee114c16a806b14060f74546830316f104d60d584050271049e038812703de2b2c03881ef1896028c036807103de30140938147002e008c07481350b4628dc4948c24826b07bc09380a300da01c4602814701fa04d41da816708ae31240d58ab4876b01c462381ef8146049c09a81ef00e201b4359814718050d5606880c3002e075c0ec80b3016a11641e48a4285130dfc62841ef86121b520c4c0d101862afc0eb845908b6062c2ba41358146049c09a8119155a1aca09ac07100da04d40c481ef033a300a0f7c1270146052c073803907c6198a0c4c135024e039c051803900e201b41f181ef031230120f7c3770146049c09a837f03de0a24038806b076a01b4012801714f230246068c0f0a822a7c1f2428981fa18a436a41ef826a049c051814b0d5d06260ce8a4e82cf0f8c37d4135814605c435c412780e201ac0518b7f024e04d45af81ef089a01ac038806d16a6067407e81450272347c2f180d1004203ac0e5817102e605a45ac413782f2038c0504135826e2afc0358071026904de038806b171a01b45a98457171e06ac09b816703aa0b020b3c07100d6034406181d7026b0c245bb412780d601c45c6806b00e207bc051806d16a62dfc4fe83b506ee009400b8127028a04d45af845908b604dc0b3857505121324263835509760622144c0d3018601c4035828916ed04de035807108b611640378b6b13fa0ed41bb80d301a2030c0308025002e008c2a0818905aa0d4c2ba83b7060a075c0b8818b05ce0bb4598823f011600fc07280a116e628742d74127824e04da0b3c3050581049e035807116fe034c093413780d601c40f7844d16fe028c5af80eb026e059a185c3df0d7d059e035807113fa0ed41bb8413061615042c6842903120b542ba413780d601c40368b53033a018409b807100d605e459880d1018601c40358021002e05c40b98167016510560bc85e086171b0c1bb807100d6009400b86bf06a60cec5c241ef80d601c40518b7f00d601c40368b5306ee03440618b8d082a004c0f78aa516bd07be0a2844f0d95028e23b81ef00e201ac2f981ef08ee028c0c4c07100d604be5c8810386f22e2a051c5a1061611dc0f785a10206034c038806b14c604bc33880a316be049e63b8b768147049c2b9837700da01ac2e6837916822d445ae81ab080a1a040c4814f08322e2c59780e5014601045b2847f097504be23b81ef00e201ac09785f396fe125e1bc8b7c825f11dc038806b025e2aa45a1412f820610bc0de81ef024e125c09741278042005c215812715ad04be08181ef08ee0714202812e838b01b4035837916a104be0f784770b4215cc08185cd14c604bc2ba859103421d2435680610d8e071457245cd885e0354068806d00d60094010837502b2332c20284450ed515ce0358021002e04b44ee44978ac615bc22f441980d6008400b85190a8216345a58b8b063e1d6c094833f067610ac3b982cb0ea504be036806b08322cd45ab812f0a8217ca20cc06b004610642b98b4b092e2dea2b9c5730ada157c2b88017004615041078a4305811066202857106ee17342b8806b16962d9c24384190e2a1cac103877294c711dc037806b15522cea23bc37f08ed1a060c48680949f0524331c66300e917362a08ad488ef0df40f785a106ee01c4622865318a110ee234848283df0ddc012801706a6008400b812d03dd0f96561830286170ddc64543038daa086e185830283df040c52786710b420ddc036806b06fa2cd45a5840503de086c2268c8a843701ac21d848116720f9410d443b8116024459583c31689086e035806f1676079423b806d166a06ac0308d430b8235b42e6843b09a2086a0f7ca4f06fa19c40358b4b0b4215040f74a4f8ce21684554807117ea277e2a089db86ee104a3cac2e702d119c6338801700d600841be812d167919c60388aa917d118ae06a80250c17056403f45a1955201c42d0837d17e116860358b4689e307ac30c44198042005c20c44a784e6352a24bc25b0c1504be0108017025d12466d780748313008400b8189024d114e012801708520d4a0b3cb5905ca059a20cc2ed025d02de01280170a360d5a051c06b00c210645b8808f04e617fc2d784bb01aa030c0358025002e1314263847f016e0ebc5b28b2f170e092c1dd80a28833034c0118241098e12ea204c41907b50d7e14c82da85df14bc54841039552040a16ac025002e0d5c262835283df0ddc25d41cd89c60a92081c3e30df6040c038806b16862fd45f880e915ae293c5f9806d179e01bc5f1835d07c60ddc0618025002e115c229845517b206740a4862b158e0d5c5ef857508e200ec0f28a370b4a16a42d085b70412072c0e6824902e20bec17780b3175e05d41258bd505aa2f920f6c377004a005c1a9410386fa01ac5a483770206004c20a8b46820701ac0378b3b00da2cd459e80d500c22b8459b819d168e2b5c253837901d61504081835f080210240f6847703de022c0488b2b14c62d1223bc06b00de2cec13c8b3e83df067466a41ed80d62d1c59e854113be01bc59d89db03ca) (ReplayFast.packedGroup 6 0xb6a150c2e706be058c173835f15be05840a1429f853e0a840194aed812a024c0ca4ae98a2e324a572c54f0a9a26b2571c27f04812b862c5848e95bf0a642978a9905792b6634b865718c52b5e1d0841e95ab146c2aa829f08da143a544c29915111dce26287728847146c2628a4a883f153434b86570b321754211841f029a13ac261822905b92b1e2958299155b0b9c5564ac38a96153c4d74abf829a0d7a4eac2070dde2752519c54f14652ad62cd83018c3a0c02556c2db05b205840b181ed1511086e296821a954707042f44aa186520eca54fc52113f928460e684dd09d2284241bc207106d2a660f682d8839b14440e64a958a2214da377c4e30ddd2a460a682da951714642aa82990a56143a365c6cb04812a260a182bc94f3316c4b84a7787de25c246dcc5b11b529ce1a086e694c714542cd4a59992a28ea529c11f07ed1b2e23686ca943b17c450e4a5186821962527c33f07e9292e2aa8a52946f01741ab4a3387da196250ec4e30545286e08f875293e7081c4f549d781de02ca3e8c11d0fa1128627984f709411c261148708904f121c242834f104d196628a89d68bcb14542ce85e5150d175e4f98a86878306f418043038a3a152c4fe424b868214542ce85970cb2175c30083c104960c0a507c33514a10b8e171835e941704843a9ca330ea527f628b853693df10d42f449eb8a9a11944f1cc9508e9277e090880e8fa715543e949db861231fc0a849ab805e05624b3c2e90261198e2c386628e9f00543a7494784fe091a4a2c02d005e091c06d81588f2f035c06c87968f1305343c44943805e007c096482d8696150a3d3c5190b1a15d23ccc52113291c9e19b81588cf314bc25f44db8aa2145c4f144d98bca19e2237c46f09b2136c2618727084911be34b86ab0cae11ba0ffc1ff03ee12123cbc247006205623b9c34b143d1d6e0da810d02d11d4e29a86890c0a1934152474989de0fda377c6ef0a751bce4e289ad0a961bca395c68b0a7507362cd85970d1232cc0e685348e43118c4f3443b895a10ea379cc690de51c6e4d58b3c8e3310cc21a89668e2b048408f87a68de70fb420f46e787da1aa465a83f48d870fac36146d5850e09ba098c51902611a9635285348d9707dc21e445d88161172361c1210a421a3a35fc05d07a50d361a683d28d7b0d3c106843c8d73144428a88e08d5f06bc06e46ad869e0f4a355c54d10591a6600a87208d0309fc14743fb82420fec4f782a68cef144c32c428383f20a0c1234671895612d2331c527091519662a68658854b0fdc27782a485a71544169465988ca20b2315c54b0c53147429b45f394e614ea2f0c5210a6d17362b489ea800f03a400341bb81d206ea2d0c0e50cb1109e1f784268b3f039433b4573836e05a2093c0f1024d04de01f81368a8710b450d4509821a29da007c00f191d106604680911532329454a808f151636dc544850309f610620b6c55502da00bc676847f81b2182a23ec58b14b1059e24d8166883b06dc20e44778b0e32da182c495060911be275842488a702340478788883312542558702882f0f6435344158a96153c3c342518dd6094438343e583aa28c2128c25107ca145c2b18091011e10543a384cf099a130c38184eb082e292c20c842f18da1dfa20cc563149610bc2638c6d0e31105e38d84c70f2d10562a685170f310f962a6851707bb022c04783e484a3158c12884c50eae133c26683dd0eb10f96632824e84a309442b18793099e13343cb83dd8e060ed6296848e84a3094437384c90de50946047808b040e09441d2c5fd196617bc28b82a309d2155a1aac29905690c36016801b04250c2e6728076860b00142cf43038682268a144c37d05110b5616a8945099a251a16ac4d1099e250a157cb9706fa3152076c0ed0d3104f6072813c8437143c196846f006507f618d83b9074907b60fc8542838b03cc5424189813201b415882af03fa143c19b803282cf13f427b85030a1207f41408226824f095c02b80b28207076452181d6816f03d45424061892a087200ac127002a01841be806d00d62d52030c015151a049c1bb806106fa322c56f406180da0054035810306ee2a341ba812700c202dc2298adf0a820f945a6410386fa049a030c37d03890056093837d002a059c546812700c2276a051c17f016901860358541020500961f683f4802b028c012814506160ddc0518025028a0f8c365845301d60674093837d016e2a34069806b076e07b40c4831f16660f0c1e48b9316f6005410d80451a9e2d9a00ac127063a01ac1be8a0f141601bc5b780a3028a067407583e303da2ccc18f86ab01fa2a34069806116f6086c6a786bd16ce079400a8c9b0d1a31ca0f6c03f082906260b389df15190096093837d06ee059c54682d5031200946458ad8804b03440618025002e2afc0ec8aa3061a0d4c184862b016e01ac216857507922cb20c4c2d5024e0df41bb80b702ce2a340358453076a18ac22d81ed06062ccc1aa83c903aa0622181c0b70a820c0c23e84ba86071504315806b0aea0c0c182818916590ed61be83770ca62b6216ac12702ce0b54546430d861a2afa181c21b05810b561be802501aa026c0ac837705aa009400b835301a2030c1818c87085a105c0ec854115b10c0e012801706a60b541e741ef841e10f20b3c1670146051c359416782ce))))) (q (q (q (ReplayFast.packedGroup 6 0x1fa619480328fcb0ecc235832908791f8e3f18bdb168e05245e847e38fc62d540a58bfc8fc705140a38b6088ff00c4016847f19911f8617882fe8f4f14c43d3850e8fbf00e403b42b985720446088850e8f4f0a6c14e80328f1f0054378474d8e321d323c2c78f0f0a10c43bc479981622862286c50d05690b4e28b82d28e9b25a421b89728d731f7c3f284370fc11a963f584310fc518ae02d812c8bcf10ac3d3459d853a0ad2265c42d0d2910861ec8398854308a41ce84c2804b0a84012823d0c05107e2a5854d13050fc61a0859c804b0a64012421b840e20ca012c41f0bce108435c82e70c560fc412586b90a26086c01284ca8437259410d89528c571ae428982e712e2261410d89768bcf107c56385e68c531d3434b45e78d72144c17385e7132e271410d89ac8bcf133c4cd898507d6233435c851301a610ac4d888d90bce2c040a6842511ee081c48445ef87521912294c5290b1a102c25884888bc3163420584608b3b0cfc49844cb930229444b043f193160fc44ab442185ce034c215855509961e9a20fc52f083e2b1c2a785130d2e195c12580d30b12108220fc41f158e12f65728977131617943f4441f883e149c2968905099a240a210cb01029a1ab4210441f81a60c0e2c4848e84970fb453b421b886e107a069c24b01a6086c4d9854d158e25244da421b81a62b1c125821b13760a844de851d12fa0b9c4c883eb086a0a6425e89a484370a8410d854d0496034c2ce89fd06061e622cec5110c5224022bfc5110bc115262a68ad8883f0fbc2ce85e7083d12f629a86890afe107e548842085bf1474352424b8436144c315824a852714bc2a4424b84361444150824b047a0a4c4d789070b2e193c36587ee852720e428889f3109d092e15088828437086c56380d305421ae44df89b512fe14544dd82e7134e107c25e82931325086e14c8ac70436232447d8207136e0a844a585130d720b9c4d0824b0aae1a5c21685ef0cae256c114895505bd086e563851305421ae4173821b119a232c4628465083e0a4c45c421b85320b9c563894b054222b428986b90d2e195c2ab85ef1602053410d88f51222256e103824c92ab053447b86a892972b1c4c0846512f60a844c285130d720b9c4bb841f052625c24a4c5110bc2263a48ecd9107cd242e2fc85ae8c07144c2f9424b936e2684464824b12b918063a6860284971534125454985322a641aa45238c02242a149c6970cae148c2a48245029a0a4c16d424b8742092a3a4c11f0b2e2ba4327874891ef0e7428985570bde094c04d85990b9e268c19c83ca8fbf10cc21a87de91cb153452c48df8a9e15344d2470981e6065a328c3d708850fe61fc84d9147500961d08341004a1b9c328814d0baa1c2416f43f186820fc246dc51313d506460c88683032523662a6859c91a310bc33148c78a2218aa439c3d706c11d3632b84208de70cec32c40d3958e034a2ebc11f0bad1ae62a5854d1389164e1eb83ae81a7164c35c80d311ea23cc2f088e481a7164c37988e101a6235c47d86b907da241447b8c6c8de7034c2c986b90e9a1bcc479887311b223441d0859d0bce236a439c8d911bd1d362c986b90de621cc14c82e701a6164c35c88c711e616742f3874c918f234456b88e290e718ac48346f391e6178447346cb823e27e22c9c0d30b26225c36588730a2e2362365c8730a2e2b942ce85e70de6231c365814d05322c02463c4cf13711bce51989b712c20ee4379487395ca145c2ce85e712f626044a783a114f1164e2c98517112a15342f9459381a6164c439851711b2231a225c469089523662a782e706be05342ce85e7135210bc33c48c7918e0a641f6854f0a2e16742f38b01029a086c2a48c631331231e14c854f0a2e16742f38b01029a086c2a4895490e7231c1f6854f0a2e0b9c2ce85e710e62afc63148c78a9e145c4ad859d0b32179c11988c705ce0d7c487814d04521aa41dd824e8b27164c46c46ad885e122a2c9c6ad0a9e145c173835f121e0534114859d0bce15242c9896e91b31ab42a785170b3a179c173835f029a15244a446ad85ce0d7c487814d04521ab23a8c42f13d91d3e63489a88e9b0b9c548821b0d5223641d089068d97086c354896507422712356c1ed129625cc4bc8593874211ba14fc51b08d2247211ec54d1585086e1f689e083db153c2a68974821710b426280ad0d59034e21684c50a361554069834906960d3c0f6823d02161a642c9829f15e60bbc01681ff043612e234cc09301320f3a11ec0d3069608f42c9c74f0d3200542a6874d153e1d4211ec2e7085a2bb40f680d3069e0d24579852f04790fc61f5865885df0b9c0f7423d805a0fc456a41ef853e0b620f6c4c5047a034c1a5834f06920b9c14c82e30dba07bc0b0816303da2a2429882ef097207fa177cb0515e508f62c9842283df025416d40d3898a08f40f782ef085a131417383d30d96024c056850101a60b62365c42d098a0f4c56f8093015a2b54579423d898a07bc2118593085a13141e98093015a1b74069c6cb01a608f45794adf85ce143456f83f083df00c400f846b03dd2c361b083d70cc523ce2a7854d11e523de21888ec91df2c3447b843111dd2c3621a843311c92c16069824096030b9c16d4afd8a2217ca16ec2db05ba025c14f4af9812a025c16e4af385ce0a7c0198adf82c6) (q (ReplayFast.packedGroup 6 0x6bc5958b9d1756023413c832286e703a4075841c85f312340808baf05f22cac1b9838917650dce0808baf01b20dca17cc48d02022ebc0cc80d9113e0be41b7835b064e2ec45d68091007a085a44fc0751746160e13c8baa85f312345d98101175e06641c08bad007a085c0488582820301d45d1810117362eac13c81b1173e03ac17c87ff165507ce1bc866c820301d45d18199176607cc5cf80eb124210145da81b717562e740808279011a0f340a4889f165524860f98b9f01d6184c488c2f91655227e0628a85176d07ce03a8ba3027e06bc0d98b2b173a2ed45d580e9080a07ca30dc6a71759160e1978bb0883b2e7c09f8b2a80eb20dc03a82f9818a186c5db42b1893e089a03acb9b16560be403a8b9f175606cc5da81af173a160c2e8809d083901d6595814900ea00ec1588ba080eb05240738199113e01d400489d0913f0be4031819901ce07ec685461b810e0e4c5d942f997660be40a48b9b1752248406c8bb702922e6c5d4854112222ebc073819900c62eac13e81b5173a02346a18d3f0c36104c1bb838d113e0d92488c3870825186e24684950c362eba20ec911174d0be65cf82f917510d9e202836685f3035c63b8ba6801b00345d28369091a274a158cbb71656039c06b81f514de27345d7848d06f624ac5d6425584aa0a320fdc27d1755059e0b3828101d20df40fd82f9006a00ec01e8ba1175a07d449441fb80d2285450985a30b4e33dc1b2848d13a6089c5d2802d03f60ac42878bab124e06640d681a5176a2e7420e802319910be61be885e838b03dc17c413f838a2eda005c009001604fa088c10f022116d667180788433037c07a8b2b01ee2e7c10c8ba3018e16d45d7894b044d16d607b8b9f01ea2cac0a4819d00c6037c1be85b50b4e249c5d5494b8062032405f4219829209cc10c494980d603d406e4927811e09d46a1492185562e8a481c32d124d23ee05b8bb290b314245ce40f381e62cac42c803b10bd07160e28bb291a3364c457c3091751227e18c8bac858b06c4162485f81d201e242cc37d06f22cac5d983ff175920de1558ba8870b0e1404444f1811e13c23ffc37d06091f762a688368f93220c17888528f8f1c543ee479f8f3e1f1c400811f0ffd1f1e08d811d115d1e7e3e4879f02421f1a41bc54f0aa22482413c3bf07722ec2110c51b04410d662088b088653015c28d832906b1202628c82c11489201e3d587b502421e723f6c9d3139e09b23f1c519058227d23e8c32906ad1e6e00883628f0b06dc67647158e2a1f4440441c383861e140e381c10fe51e1642f81bf0ff9070e3dd87af03861e723bcc0f501111dde02d8dc287ef0fb408e83f68ed710ac17b476799861d8e28a88588e6f132463847339a7e0d92387c4c5104d1bee262848285ef154c17b46f98a9a2a52368c51b0da104ee07e813a843b079410e46d184ba0842276c4ed05451b3628d851909750d661e183588d8f03a434d46b9903e047c40346a58d721a943f6456f866a0562242c4c709090bbe2b785710325008e0188029004600741774687885605a231dc31b074e18ec1a2460b8c160ca403f464987de27ea243c4c5090d143627f850c8bd3067c07585c08b77227c41b884c8b6b00ec03b459385d6064a2a2c16d0641147618e8364891300dc03b44498b7616d2221c469095a1212219c04d02590cbe1ea832f017d10061948592844b089410742df80ba1fa2167c58d08161222133c8d10bd1085e031821682b7127c33e413982b623ec03b4105863a0d8a06ac10d0ae503460d58648802f0b3c30e40138026034406a84428027004c35980170026198c2084017945a0344061806d00d6008400b81df025a1f8a009c105002614cc20840138df21bec09c87330e6e10d400941398ec61bec00984350e1d041606a80d108921bec554810500da01ac481894b1899041655480d501a2112437d807100de01b4368854b0d8e144428e8a8f0d0e318409c84350a8a2aec6298c3b18222fdc13c8401092a03f40d481471ac6041413341398d8e1b4455480d501a21124219801500e201bc036806b18a630ec6088b9517ee0b7c24a836701fa06a40a38631193604e2363c6d115520354068844900da01ac36687770d8e1f8c06880c315491b3637d806d086a004c55d8c1117ee051c36646d195521cdc3bc80d1018601b403586d10fc6077c15f87670f350b3e3068295059d1d9e62f86890c9a2a1c3b341c981ce07246b380768ec71bec4a480d501a211243b18021002e1b340968411023e2fda219c6fb0f0a10d4219876a92971b4421a86c692931e6c21a8776925f051c0a28b62924b24bc03c445d88521172265c0b10995178621485e087cb16441f246bd89921af2236c4c708d923262a588c888ff155423f491184fa37621e6c0651a2d0f2e1e6856f07951a6e1bf803d00ed184e0a4800706fa326c309801100061a6a484c287050a0372483c04d0105241602d835292072fac5c08147180d1b56137826d050a091a054c0a90da924060288084822f13fc280811691f733fc2d2469d85d6075434e446d88da082c24241ff83fe091a47bc1af199123660cb81930212362a466c0d906c201fa117c22f0499232e5558b5b15622cf241cc295107123262a78551124922e62b381968fd302643f4483985e20b3a3f5c5751b4e064a2d0c0430b41) (ReplayFast.packedGroup 6 0xd0423941898f2a0b620b3c4dd15f9057e290851f130d056e2908884827f04744064117822e206c08d88dc822f047408f8802822702641eb89c6820306dc32840f985322622079c52b0a120ada068c4c70879030e1f5834107e902fe26480d28103153c28a874e80eb13243cc406d835a17fa02fc3c31541002e17583128013159445c400381d617fa000cbab04fa2eac0368ba3010200045d6800b011e2e940fc80911762000c06182df1742002402f8b9b019204fc03a80f9176602fc2d185c90d4e2ebc0688bb5001b115c00640bf8006032405f400181020024000805f173606a400180df027e2cac5d380f7173e0dfc0a489d100ed020602f8b9b0352000c06f813f1656018c2ff85a3010200ac5d6408180be2e6c0d4813f1656018c00180df0bfe168c06480c30182002c50a8a1300ea03e45d482a9055a02045d080bf81e6044c5d7408183ea240a03ac003027e0204595406d80be2e6c5d581a90006037c09f8b2b0952017c5cd8003027e2cac0a48b9f01ee2e9a015c03d06fe217a001cba7176e000c0158ba30502127c05f402b86e62e9c0018071005601d4080836d00da0f641ea8ba1176a2ec40f2809104f60be430c4101974e00ac5d284a71ada2e940478373027e2cac0318bab02ce0622036c15b174d000e0018baf005601d40808bb102be2e9404b836d0af62e8c0368b9b027e2cac08b85830375057e5d7802b027e2cac0808bb1156e18cc66e815f094e2e8a0afc19f04522ebc015813f165604045d88ab70c5a0ea400180750af61b7404a82770982057c5ce81bb02aa1d120cfc10117622ebc0cf88051745067e015813f165609cc0b381ba8203000c03a80990af62e8c0808bae80072ebc0018ba3020309ec09f8b2b06e61ffa001c0db027e2cac4688002805700ac3408bb702022e8c24a8baf091a08641ad8bb1027e2cac5d2819f199e2eb20cfc4c1007a0dfc413863b08e212da015c101174612345db802b051a036c24a8baf0cfa2eb410c84b908ee04fc595837f05a900ae5db802b046a067c5d74235820212545d1402b82022e8c142802b092a2eba104c1e50076217c10485b90b5500ae2468101174601d41ad802b07b22ed45d8809106e60bec09f8b2b00c609ec5d5857d035a08d210ec4cd115500ae03880dd00560dba080c48d176e08740808bae843b0a0405f41fb843a00ec2da41eb8c6a16b442f405180a231fa0adc27f04a904fe5db88fb174d04561bc8638817f2edc18582b0810303dc001cb9f17520aac15682a91736000c5d5406189920a3202fc00b027d00860d089ca80170dcc0308b9b022e00845d18081175e07ec24a861700162ed40178091191a2ec2010c0bf00be2e7408a802f00360084013802d142a284c11387a709362eda08bc1a9175500361eb8c8480172eac0408baf01f601845cd80d10ba618d468f800b174606ac202806503f60dcc6b089270019002e0408baf092a01845cd81ab080a07ec07d83730016358202fc081175e017c5d1849500c22e6c0d1808d03f60dcc30b405f80be02fe1408ba680bf0c8c1b9848d176e02045d78061029a045c5cd81a3011a01940fd80fb0b82358431a8405176a2ecc5d380b7053a0adc5958541156e104c5d8838d00bd02060178bb3010202fc1b8408181022ecc1b58ba90ca62eda089c15b176d02060408ba6817f0e1c5db408180c22e6c03281fb005e02fc140827f17462eac5d281a9011e02041b98d42817f01845cd81fb01f600bc010802700ea285450980dd1292037c07b8b2b173e05240ce8d63079a326c04680010b522e7403b8113022a0ddc30a8bb6810335b431e84a680c302045d3827f05022e945d182370bda018424684a680c308dc2f68081174e0a045d1827f174a07ac05f8061175d02fe04080db005e02fa11bc10d173a02045d38bab04fe2e941648281174607ac06d81fb005e353411b84c1048102060408baa848305645d8408186e60e5c0868b9d011a07ec0d288371746019c2e080810b7e3374017841d176a090424a8baf176e0cbc1b88bb10706106c0fe8bac848320dc5d1810f021a00b412084a7174910760178667175e20dc5d1849500ce04345ce808d03f606942df8cdd005a129c5408ba4872f12340868b9d034a20dc5d1810f03f600b412084f1174909061238a7b04810c8e0168226861700c41b88219976e067e1c38bb2800706a403283730292000c0cf85a30b4e17246b180090311067e1b98a1514261a6c5d6832d00ee0ddc1be8baf176e127c1b84003835201941b980010006358c68f818984fa350a0b3cbab03522e6c0d28858827f01d40a1405f975a2ebc18c806901320ddc1b9807507ae04fc5cf805f00d603d42bd836d17462e945d58495033e1ccc493405f81320f5c09f8b9f175e2eb41bb8075142a284c595839702ce123424a8ba3139e0a042bd8ba100be274c1138ba5005a08642b781891735059e18c806906e60dec1b281490c6a2e6c0b3850917462e7413d8bab011a17a209fc075027e03dc1ca8457115e077a17cc1ad17550406246849517460a04147828d05d21fb426384b5057e2ea203ac91100ea04045d780d906fe186c5d941998712100a03ac911083a2e7c1b98075011a00040048b9d036a2e6c5d5814906161a3203ac37305f201d45d181990b060c8a20ec37305f201d45d18199027e))) (q (ReplayFast.packedGroup 6 0x5ae0e6835482cf14ec344864d095e088a02cc16706b60bb426386950a6608f4297816b01a2016428582c1056905ae2998695057a059c1ad82ed0a3e05ac1c84355894a2bf211ec61906b61a54299823d05820d521c8c2c10b250d6e15e835b02cd0af6181823c84130a6415e416b898e09241bb8471071a0e441608c271702082461a805982d6016228fc6950a66104c25c82c1189d0d5629782e506aa243a252c5510a9a24520e6c53b0d1219342524117822e1e820b3c167039a1534425888b0a461b0c43f416782ce0c0e2978302839b2a54290851f11d620940e6896c883f2bf426e85350d122a54347863d083d0d6e069861a82cf059c57e88c706b51a6e02f807e8d2b11f411ec23d15f91a4e3f2807e8b3b16746e582b2895f139c57e41cd82420732225c4af08951a3e288859b118e15344b1427b88e628141be8b20827b09ec09e468d894a194a111c3f5118e1a320b5c9d3044605aa2e7c5cf14f51a364a883df12711a2e3e084cd0f7d19264c989a7137619244af467d87c21eca291c7f707c21ff2210ccb914490f4650783d086e7148c2cb433d88420dca0cfc33d033d0e861d082b88937126c4b0427984f219f45a5433d867a25fc19d833f12bd0cf619e833f129d15be62c856e8c17144c4f1449d8aba156c03f860b09391a1e25d831e84f309e40a5814917a51a0660c8b8b0292302a33ec92f16ad19ce1f183df0fa9199e5b4837d186112761e98360846f127411b4653918e220a328ce0503b1000601c8037000115e64c989a7086e26fa24bc4970af118fe2648102892f2b2c24b43f990720fe46c642358a6a1a2434586730469033604b8093019918f619d84728c7729345b44639949a1a4c13746378902150a309c90d0bd7159408881568b6b09b44a3826e8b57021c5268a3d0e1115ee2a185b500e905962a68afc804f009c0b2446b885a15ea1cac0e70c250b1e2d5826988d609a20c4c08d0311012e02585ea809b157c2ad826f058e09b2025c01b02da157c2ae8555009601341ca46338a2e2ad2079c2bf01e508d628982348c5f018c49240038342000a182c27b060918a62a88a0683df2be40f742a182ae0a8426540af815e016c1e9461b8fba2bf21adc4e70a9a107c418835b0fdd18664648afc8b271044627436d83aa10ac34e81090b250b761f7843706d90596172802f003607bc16e823902ca037230bc97d141620aa252c4a509ce0fd2134c3490df501664e9826880ab015402c819680e3035c0384615885616446584601898e290a23ac86310ce11d44284269844e0a04134445f860e117a15ec35f0a120af22f9c0750a8601743e845ed85da17a6058842d0325002e2c881d50015173e3ad82bc8acf144c4f344ed8ace123a1cac39503290f061e0890c82af0bb40ab416b82d609a20e7c0d7039d004e00984ec8227004c08945c180261e9a2dfc013101507be00981ee8b73004c48445b580261fa216ec01305b916ae009870e8b07004c4e440dd80260372019c01300650be623b82f88adf24c41f0893e85f30be42b7886b0a4211cc54a456f88e615ba2bdc337004915be2f9893a839f004c06c81ce89b311cc57e44a58cb2138454a43f18992259a0abc4c9016209b20aac15502ae33ca0cfc93707e22502061c19f09b2030a239c54d10d10cae11d842d01620e6419583350d290e660098af2872b23dc0cb4343805a08ec47b411181ee1a02038c1110285004e0388013057e2a3218ac319068501c638586e90d66286c37a406f8b220bac18a40079936001a035c40b0a8d005626c84728027005437880130ade01ac205870a80d701bc00a806b0e0215bc38584b10de101be038806f094a1c04035c78f07321bfc382851300e201ac2a6839506721c821ccc56f002a0e6437884b30e150e663c7807100d60e622b7ca8d0a660b022b2c2ed016214b6264826e89e30bb426385e6851306840e5412f851204ba1aac9d306a913b604a86ae864723bc19188f089830d5c1a984c515b506260458091177903e607c8189199100862278020896f0b9416c44a9874229ca24dc4cf12c9125618c8494843b134410e449580d235021dac5890769122e40c857f10250b8602a821283130624170402181d60084317432391fa10dc473430b86460c2a244c1b707ae26ac6654017829a005a243c51311c911d608f843e85ff12bc56d4017802e0bfa237c7150f8e208408d88e288bb285c30e415382a618046c6444980ba18da08bc1170fae04843e5443f952627e220ec41d0d72047408d88e0883b1f6c3d281210f9d04fe08d813f09de2ba213ccbdd125e2ffa13ac27904ea30a21fcc1730fc102a617580a8804b11c401243cf81c212221e6c58d08b909562c482548573153c237429d853a0ae21e1c2e90da90e6e20183ce81df144428b88f4814703bc051439781a61324525438388e212d21b9c39b0c7e0e621b7c4b1144d0bde21482f686db054c314413f8a2a04fa1adc11d0d1d0cde26487d28663146c5604323899e13444e0430b938613344e242f98a26145449a42df982e30040a48b6885631454406404380860d0c22480a0855b145c2cc85570b9e17c427684748553145c3a442738a96179212ac52d087e122a120c34b090d08de1988c9e846b165c272847284330d041fc41f9821205a20f2c68705ed06b619b83b2833f) (q (ReplayFast.packedGroup 6 0x1d9c18a41ff982e07fc5b441d395a62b3c064800318720e1c11b86648007000c61b844f182e056607b8c2a800730dc0ac8c310506000c5e1419d9b8e300209ec073037a09a4062819c804318ac617400380d209a406f8c2b01ee03d460b8b69000630cc18e83bb07ce00843238645027a0ea428f4003985603d407b806903a6000a0cec5a70339074e61580f7182e03d45b4826901be032426984a5185e04f432383e7076e297a09ec269018a34fc2d38367079e04f46004003982e022c13480c50006168c0e9415982b23294619415984d2031416386470c8a169c6ab8c2b01e203dc07a8bc3182e2da41dd813702b20f3a163c26901be0f9c1dd82af97860a0e0788c2a84db14246094269986a09a4064826d0d4e30ba136c37f16d209ae07a8c2a84d30ddc3338c3106f224046174243821636ea117c0c9076e0eec52f8c3283ff0b7c0a58dcd17c1074e5b48c17033b0f3c0b3c2df027b052c09e415985be04f630f8be08217066c0ce8109982603462848c00819f144c34b40bb94ba296c2ba40ab8a360b2a04cc22f141217f204ac11300e9019e0ca82290f1100ce108828b184500c63fc883f02361ed2016cd1d0f81003e28186bd003e131c007848509060d2c01687d9149a07c2016c55f063e020c3bc80c7048609aa007c55d098e00b4007848104b20f4a007c555005a0a0c00f855f0a0e140c27d8505076e131c124816706960d2431c8545073e0e8c033869b064a1024020800f034e04f2016c5030d7a157c00f84c7005a09b434d80ba805b1574263848107a602ac00f87d90a061af4067401f8a360bb4058801f005a1cdc1aa80d9093900b600f890d05da17a4084802d02ae0834018402d8132156400f890d05da17a408480950a3600b427083490996283c16b8797131100b600f890d05da17a40848095005a159408585bf01a20d24019823b02b102662ac801f121a0bb42f48109012a146c27f84fd0d7a026416380d10a7a0d2c1a485c1097105666cc8cc88133026400f890d05da17a4084809509c20d2426581590f2e33220acc01f121a0bb42f481090982026627e86bd003e243417685e90212055c018c20b0af5007e04c8031005e007c2bd40998162131c50c8099021610b434c815907aa036c41681d30106150c28d82ed0ed600b40ff8269090211ec2258a290486251416581e508b6170415782d484d300b42f541ff8162131c50c8099021610b434c815905da138464b823d02ae0d0c0ca4159898e1a8204cc075013209a40168a6902b1026601686370bd500b604c8637005901362aa8797199500b621680b10aca00b448682ed0bd20424058842d098e08f2016c2ed098e146c183850509f6140c283804d08fe059c016862b0329026604c80b1098e11b4134840d03fe006c1cc83c28133026403a41ff84d20bb420681ff121a04242f441ff885a146c26380cb03fe28a418f830683ff09a4106846d098e07fc06d815900e907fe1cc81fe86b7139c27489f685fb06fc3194017802e04646c686050c3a0bf200bc42d01620bb44868195037a005a13dc4c904f615ea0b3c51b087a156c2874055861a01540b3835b0425059e0b38210877b24cc467812110210c6e18d83bd133a242c050433d88160cf41e6451f89ae0e9a276c2110b762b12107c055041d13ae175851b0aa6162c16544c18476042c2bd434f8aae287454a42258a6211a413486fb069e128c11284c089cb13b448743f98bee17c42fa83f889c308341058032895f152c2378a468003000403b443381ce01f21c1c3bf06f216cc3138d3f063204541a2848d0705065e0cb8193021210ca243c4ad09090a86289848711b6166419c82010baa0a82255c3eb0de507f624585ef03f912961df8c750229122e1dc823088bf172467b84050f3604d2225c0db19a1107e297859d14590446136811104dd10362368033041a0b1a1fac4b308710fa64178cbd13f10e4628c85530b0e1cda1adc47f03210d5621684c50fd50b2e21682ca869b196427585668657152c3a189ee85c71ecc1a087b4857b0af43d441c18fb625ec0e0881e81e70a6407982e2861f081c305401589ca139c2398015149d0af610387aa8527144c45d40238476008a056c42d015a1afa13dc42d015a0d32132c4ab070e128a11ec62b07a5073e1c68542836f041c0c8416784ca23620b2c1b7039d056e0ad805902ca20540b388d482b7059402c815b04f608f42908a950a9a185a13dc3e111f108f602c8165104623a4505896a82b708f42bf815a847b059402c88de82b7231c0b28059132a26442a6815b152905960b28533047a09ec40b854d091509ee508812110dd08f6425854d0afe234a0b2c2350682059443f415b89c214bc288858902b61ab463642358a2208d426f84dd13cd055604681548447164422f41e5812e0caa0b5c47d02d6231c43b888311560d04243416b918e016445041679416253202cc05908d2059c068833902d60164234816701a2131c17f8cab090a14c434a851b0aaa0a64172829f061e0cb431c805704da09bc11c828f018a0324111835f03ca14cc64f840d04f62bf2111c3e9067214ec344864d07ea194a0b3c5330d2a0b0402c822305fe059c2b8829308960ce40b542238a661a54160841316162bf20b3c05902ce112c19c853b0d1219343464167883e059a0e6c2e7121d) (ReplayFast.packedGroup 6 0x30e40298449064e01b42018c3300e2333c64f825507b2036c0018acf15a630ac03e806106a20164256849a80c310a4030839a80fb0c9c02b895906a610a4111828e80e30edc1dd835300ae2f0a029cc35185e1134001805316d20e240434053800a1b1c01085ad186616f411883b7075900de0b3840280431b1c6ee848a800f04ac003844d000a05c40108bc300a6061c0c08c171826066c01b8c2f01d6072c2f185a70d8e01c45b4403780422f0c0c38c170302304c0cd8171000e113400280eb0396178c2d38037018e2da43338432806f000c01b838516d100de0108bc3030e305c0c08c130336001c226800502e203ac0e585e30b4e10cc19380211786061c60b81811826066c003844d000a05c407581cb0b6e063c1bb89050bd203e2010c007085605c4226809b004230bc03e8b6901c6305c01b837701da199c2b183270736241201bc0e1000a0f3c01b85a9186e16dc14440ed8856118451884170ccd038e03e817102fa304c0ce80a116d2038400285af0b46267c1e78c3306ee100c33340a1800a189203ec021018e30ba010c07d01c2038c0108b6880fb05c4003844d000601f44838377027901f60b880050b3e2da203dc3cf01c219d2039cb69000a01ea003c007186900de0758005006e0f3c2d28d570142267c1db82ca807b2da400285a700f9001e001800701da04ac002810f185e01cc60b810306ee05c42cf8bc30302304c046819b0079043e60b810f0eee3002087c103070230c41c78b69071a0e542028411186e14e4220400782060ddc0028003021e30bc02d838f07022da4618814f026604a463d8c3701f6300420280070269053e5b480e9186200140b88187178600dc1e785a30b4a355c050899f076e30cc3bb8c0108be100461b410f821e365c5b4410f825600140b881870b3e2f0a01ec0eb000a000c5b48063007a1b1c0e485a305f617fc138828f1855040e2078c3481f3039c031808d000630ac1468271043d03b63108b688083001422086a5186d00866cb8c16800b010400281b916d1001607680050042305c00180f903b2116461a40f98082008460b81b101f23002076c003000a008460b810301da075a081c041037200840878c1681db053c00280410042305c0018acf15a607440768b690206343c4eb8be10036051c0a18c0082072b4c56780030042305c0208005029e07440818263185503b6076863f1a89053e02081b90042305c001800503b2043e0d88c0100822da407cc147021d00160208021182e000c0c38be1029e2da40a38c01036200140ef80f9186e107c191811f0e9a220a07cc41f088100160208021182e30d40c5818d159e2b4c22d8575000a30bc02b83c9052230aa002c0410042305c0bf8c13030e2f840a78b69186a115c61b81a7007203e433380ff011a30c418c80e9042e18bc2698004829f06e402040f9808206e40208021182e03e4087c14f17c103e65b480f9185e008460b8147180230d40d8810f1b9200bc0ae8167870e30e20aec50918262b4c286837f080619ac1b8886518660f6414f8c3705f2106c49e843503f903e60208021182e2b3c569814f17c2051c6008c35021e0e042868ccf093230e2020c2b3008230bc0108c17159e2b4c07c8c351872104c0d88143005e006c29f829d08f20d5a07cc041185e30d406ac38d187101b61c08c3480832f0c0208c2b16d2018c03682490d0a16bc616827d185a039404585ff03520694084406d985a2da403180e50116000c03681710b4216bc1468e0704e209fc2ff81a9034a3004609810d01f101b60108c17185a2da403183bf01ca022c001815d0c860a3413885ff00da06a40d28c3718020354609415d846211343284041808230e20acc3891869037e6e48c008083000c043839318690086001802116d2010460081450c422f82038c00318fd010e1df8042808314240108b69000601040388c348183000c038c66f14ea30bc6098be102e6372c61b807106ee03ac227813d013f06e45e140718006021a020c02116d2000c3044021804201cc0de8c3503fe052c5f082df008201c4095817101b2304c61b810701ce06f43158c2f007a0ad429589430d0610445e182ef03c20c6c1d78c3280e301cc0de8166808301cc0de850905bd008603981bd186a07fc61b814b17c20b7c08380e7159e2b4c280850b01822f0c01b8299053618ac61780df02b230c4038826d186e06840738175185a00dc61b80630042027c61482750081027e045823f0492027c13e8dc082b314246098175063630cc19782650805037e083862b06fe30ba010c021006e000c336862d1aae027c124828d1855030603981bd02962f8415d82de80830b24046816f05920234533815c80070abc0018c3702b2305c227826901be08bc1f386451aae03040508041006e307c5b480a5185503060fc8be102b2305c062817102ea0302117c3bf045e30ba0fcc003186e056460b844f04d2037c01f8179027a30bc117891d0141074e6d78684821f043c6e440c7818e30d209ec3bf123a1682001c0030a021672063c38f1479000e0018c34818307e4609400384d60a0c0e98c310006032406380c1027a305c2c18c2a827b2f0c5b4826901be2b440de813d03fe16cc3238237185e0b1c1f383b707760b2e2008c32858f11346514237879e16942d885a319ee00dc1df81f3026e)))) (q (q (ReplayFast.packedGroup 6 0x4e28b8aa2802329340cb400d8a361802003c42d05da02c40338156800b0014145800d000e0ddc14582c1188612d41c9838d070e12345ba8c3d187e00ec18c81eb06c9001e14584bb000d00361608c40800f0b04621400584220a2c1608c208007134426788a2800330d400181670001000e0818053000330d4009800d182e00440008c33000e2f84002800300f604cc6098c370836045a009c00d182e00440d880011866001c5f0800502e2006c5b48039186a004c03d8c130042115c61b8667034e106c0748138804300340208c168037003460b82c5002330c40068c1700063004013801b080a30dc61a813302e206e40088bc28037009c010800717c2300407e8001186630c418e8069001a305c0488037020a00f42e583a91aae1dbc1d38043186e106c609801b02e205fc5e1803f014e1654615824903c608b45718c288037003460b81af06ee05a400d891e808730c40008c33063a3004010803706d200f42e583a9074e119c3b785d1013a04141bb8027000e2f8407e80690122000c5668ad109ae124c26a80bd183e01142ca81e900860914609404380d200046198091000e2f8407e831d008a16540068c1703660ddc0018c2d0352010c02381dd08ae30d2023c00717c201142e28d57001a305c002817102fe048c5e18203014d010e17d82f5058623dc00d8082807b30040038be1000a04ea01bc00717c200143188c9b0275009e5b480210cce001c5f08039000230cc618831d000a03a403b85a319ee17e401b851c804330041db80011866003460b83bb07722f0c61780570146304c01080e916d20ffc61a4021800e2f840068c17000a30d41ff8b690cce00e403b80a10b4500360138bc3007a0034031863a801b003422780eb000230cc0d08091000e2f84002806d1a8619040b881731826010c0138bc3004230bc001805701660c9c61a86a701b230ac676812704c207ba021c03d004e2f0c6188043149a199a021c00118660c742d38d3f01d6001c5f0800506c6010c3ef8b68804300f40138bc3001a113c0008c33000a008431d403d801a113c0008c33000a011c618803d185e00840ac8b68808f0ddc0238c2f007b00f461a4047800230cc18e800d089e03ac00283b900420f9c5b48647008634fc1b1403d86ee009c5e1800d089e03ac0d0800500060e3c01e85e30c8e011c0e54043801a001c0308405008630d2023c1711c161a8a006cc35001a0194023802700e6199a023cc37001a30c4002800717c2011c5b4803901ce01dc2d1810b000230cc18e8cf706ca01a404884d30bfd011e023806500060222013c007004e2f82023c00118660034618831d00ca30bc03e804700e20d94034809101d6134c121407d985e01940008c33000e2f84002844d01d60ee401083e716d219146ab813700e729345e1407180ca0004619800d18620c743168d3f0c8e011c22680eb07720f9a023c00717c2011c0008c330b620ee41a2847105f21102032c0d5185e0004619800d18620c7400280eb077230e41c98b690d8e0dec2d185f9006f13341d3400d82ce021a000c00717c2003460b80011786009e0bc8010800300046528c308003001c5f0800d182e009c6098173033603fc0468065076e00046178005159a2b4401b806d84fa30b201bc379063201a407580470bfe350c67985c30c4634fc0918345022a08141b94027806e01941e383c5186a2b3c5698027030615d422a8100804f01b400180370ae61e1400d8027016500de0328001185e0de40068c1701d60edc0038be1000a30dc01b81a1089e072c1f381730c8e304c69f806103e501b60328001185e0de40068c1701d60edc0038be1000a0f5c61b80370342113c0e583e702e205cc3218c1308be1d6c6004065801a305c0038be1000a000c075836101b20f5c61b80370342113c0e5817102e602d4609801b02d100de0008c2f186a00142f185a70d8e2da401b8199186100de2ef8037000a000461785e30b4e1b1c5b48d3f186e003460b8c35000e07cc030845f008703046004037800230bc1bb8379080630c2006cc35001a00dc618400d800a0004617800d16d21b1c2d18cf70b4e03a403181150086300403d8c13011a01b42698d42808730d40098005000230bc0068b690d8e168c2e485a701d2018c0018135186e115c0808113182609c404681a31a85004e0038be101f603f406f400d813e001c5f0800d182605dc008400d986a01ec600800d186e06ac0038be101fa01940458001185e011c002800301ca010c61883d50806004c1bb838904e23424039404386f204d420285d30c6a19b2000cc35000e2f840028043178601c4618801101ca05e40bb8c1718260ffc5b486670002168c03d8c0108be003461b407b821a3722021cc3501aa216a008cc3501ca001c5f0803f000a010c5b48011186612444cf401180862da4008800717c200fc00280710cce01ec1db8aa0808729d4008c09b000a30bc008837706f230c420183cb00a619ca008cc2f0b4216cc2e380050b3e2da40038be1007e2b4461a801107e6010c091807d18620e24043c053081d01f62d085b30c4e34fc2d783bf011601a418c81f3022a0d142c28525040a0a5c1494043800e2f8407e80ff021100462d085b30b8e039401f804300220492038c381080501b60d28c2c8083000c0ef841f0081018620280d080a7) (q (ReplayFast.packedGroup 6 0x8e058869c80231c1c00880230e5619ea011c54d00221444048808f0986137c29b4011806e11dc008808d0122022c01187870dca1da435486610bba016a011c4150046133c04680910f02109c3ba40238cae133c011876080b71f3439c40378f061d9400886e3011a022c050808d0122176432b809e8047145434b40118e1a004401b8022809b047c43d4023809a008c069404d809a11dc046808f0dda1c4416882f10c1a187437e8cbf0d69013639d808d011e0b4c38f402380b6198c0268073011602445e4809100e6022c026802300b601b45e54073804601cc045804d011e016c3318bc7004601b45e240738112016c3318023009a02340458bbf177601b62be806d0f2210c43c3405b88ee1102011c04d013a0bb4051842d017e0234045808f00462ee42f68195015e07945458a690e4d008e0118163009a02741768519072e02fc2a1857b015a016c03940a3817e286204ec09d035a0ecc19a8a8a813b0134045809108ee02745348bc1014611045e540a3811a0244047844f0efa0ae43c5409d809a022c0488189179205840458091088e2f2c2be80a280db1d2c3bd82f10e7d013604e804d01620234048808f161a305412c80a700da1c0c266875707c21e2a053c04d013a0234048808f014e1dfc15c8792814f02c4289808d0122023c5868a970d2e19dc32b87610d521e02051c79107c21d62026c04d0b0e027604e878b099e1e4204ec0b107c21d642678756809b06141768519009a09442ba4037806e013417680bc81131e5c4a28cc8809b0244045808f0aaa10640448a21009a28aa044c41908fe15540588d7d0112091c03f80db06c1022620c82150122023c5358ae70456122457540378b1a0244045808f006e10646bf8a2115ce35f42448a30806f02f417386f7006e1c4c38e85510a2a0f7201bc037023e203c0518740806f022c04786b70d76114c3088233049d004604e870d0a8e102c01b82eb03aa10ac0088091011e02f42aa841907560f6c026c945009900de04e870d014e1bac06380890a8e102c05980c1006e02d2059c08d01161b4c35b80b30e2d031e0b68418806f00dc35889df0d9100de046808b023e203c01b86e10caa17743e640c188520fc205ac08d01161b6c3608755016710843e640a78e1a1ca405986c48113022439486c5014e02ce36f811b014602ca053c5470816092405a40898dd6151c20580a70492022405a86b08113151c20580a70492047c0518089016b0bac0ea842b002202d405ec2510bcd02d604784191afe0eaa053c0a70bb632cc32780b502420a9205ac7ab144a1cb2053c08d01161f340bd811d0f5502863e68734813f1aa43b2409d813a027c367809d013e1e0c39a8765023e203a04fc0a1014e1ca404f86610bea114c059c0f30e79029e128808d01221aa4373880f0cba0ce42ea80a70f56047436b82eb01661c9421681311096154c3a387390e62135421d87028167024404686e7067629cc39183f50e61029e048808d0d5219842fa865b0c9e203c2c785190d96048422986bb0d620e5c1f086c0814302843b640a38c1e114a050c6c90e5e1d7c54d80f30e81027e04680910d52316c3ae409d8f1a1df43b883ef011a024421288450cc217d422980f310ad022607986d8810f11c40024083948a29242ba407d87061a1203bc1f505c1015e1a8835700ae14b2032c30d1b15018e13c80168087118c1874031857e0542016c031023a047c3f84017807a1ef400b87b505c628cc3dc40178f56005c3e1802d02322842016c0650f5e005c3e1803d0f7a14ec34885f70f5627543d483c1002e01f43e1401780ca1ebc3d5803d0f7a144c28c802d0f7610a42c680430f8a152c03183370f5a0bc400b879d07f2155a031c0430f8a152c01687bb0b1a14643d5803d0f7a144c00d86290b2e1eb4659846b100e0a9a021c02d0f76163428c87ab007a1ef402180830f39010e01687bb0f7210a4293858d0a321eac02183370f5a018c3da40438f72153c03287af0f5600f402187bc805b01dc016404380861ea203bc5190f5600f43de858700ee020e23583910f5a006c314407780ca11340e180770a9a1f0203bc03d0f7a144c133406580ca11f43e2406581061f0c03b879d007a1ef428987b901e61eb403287b6810701dc03ec7ab100e284203bc7ab007a1ef403b801b004a18a43d64077807a1ef43e084650a9a0a8201ec7b7007a1f0c29086f90f8101c61ef8060807b00f423b87c4807b01f43d987b5007a12b4043403d898a020c1008087098a10ec19c807700e21eac01e822507f613c43ce408789a21efa041c443000501c625985e10482032c038407d80ee152c2c687b70f6a12ac03084b30816226a03bc0770f761a2c3b9807b87c6018203bc67d0f7501ce2b18111001101c6294833c80db11a424340678a5e1392010c4f502da156c2af855d0ab211fc107825d0fd636941098021119901962a782dc80c704841f686ad02a5018641e87b108ea011c14c80611602219c0a6806308ee21b2031c865086e020443140618fea11cc43387b110c61d8c1fb40538a220d3a023c4d910d501161a38a1e8087010c10382530a2e181c15381791569010e10383a480830dfc5f7403f8bae13a42f2403d895a003c112403b88520cda01bccc3157a0cec43240278532173a010c25b001e0cc200dc2bd0f79) (ReplayFast.packedGroup 6 0x53412f806b003605ac01d8881115212a443a402f88560bac2d5802f006e0afc005802f08560bac2d582630d0e00c201bc42b00de05441318026805f006c21581d505d600dc2a385ab00c20d44017403780360bac21581d50b2200dc0b583511402064c0b2836d0b56005c25d819f02861a0201dc993002e23fc01f897e805f00f42a0858d005e28c423b803a807b16340178a31007900ee095804f0e3500be1bb802f008a04bc32f894300c500be1bb8dcb005e00ea022c54106ee011432f8943008d00f6095803d005b00b4403404185da236201ec041169500ee32f80448073153402940018002016a01bc00100a900d6000876a8063000430a402b80020bda014c0010e6d009e0008a428047150c069401b800210ac0ea859105d2132400280230e6e02c42f680af08fe084c2da40158062012c04240119086006c44c801500222264448803d110a09cc43c40118aee009c008401b899e225200cc33f00c100460338896800b00ec000c011000a00045814005800a0e4c366401180022bfa002c0050002146c28c8011091a00644f88add159203a42538d010b46006c1bb84bb1605006e000851b0cfe01e455c803500720c340968a3e803300646df81f70d3e017428d8211049200044f88a2315ea074c01540198032000455c8005159227c407485190022123428d84bb06ee07ea00cc011000a13dc27984a28023000428d851900210016000851b0a320014008c4b5160500162468001160627c424f80e915ee0df40028a2315de0aac5788a6d04fa06a400881bb00362bd2002c0011606006455c837d00c215ac28d856d0a3215a404d826f000a16ec0b583d3071a2bfa00cc0010a36146400c822100ee084457a80351446092403e401b86522bea00cc05d0441000600086cd000214642098b288003000400c80970052024c2e689d8800315ac279856d0ac215a401b80010256006c1848ae10106013e23784cf0f45006e07b8332800300dc00d804f00a20ddc28c82c10fc62c241c38b0701d20c1440e8000809f1464184804e80a302dc02883091611014628c82c1161100de2b5856d00a200dc0dc8196806f0144036803713d2005c54e8065013900de00d80510a3200dc28d80670b76005c03985190582021c04488e111da235c06184651095022628c8881111a21d408f83eb043222a2043c51b0a32264c4bf88ff150e192c32b847d0af21922039c1cf121a2abc5018073029229fa01bc037002d01b62b5856d0da2236201bc037010d014600d806d02561464028841d13ba03d45428a5480a304ac2b58569002e00b44ee80f5014a06e402883d302b501b60448017025615ac2b685610ad201b451a808302920aac517406d828e052c0368aa68113005c095851901121044557814b14a9022600d856b0ac211841c3851b09ee13cc28c867080e715ac2b68509036d00de4fa8aa70ad615b42b0856900e6052c0da8083020e00da043caa70ad615b42b0856913ea01cc0a5861f0105013e0ea83588037019c27984f90036035c06c8d99009e0c240e282b680cb2a742b5856d0296019451c81b5028200da027c01b0a32005c2b5856d0ac215a4559808f150606d40a081910256107405d401b8a32006c28d804f0b76022c06e828f08fa021c1b584a0809f006c044808b051e013c1848b0e809f0224027808b8a320a0414282c10115013e28c8017003615ac28d856d158a32ec186804f1b1623640a18a83083a023200dc5190a36031406480f501ee03c404c82870122006c00b85bb153a27a404ec0650296187c51c401b8ad6146c2b4816b07a62b1400d856b0ada15842b48a0d1566052c0a480bb0eee2a0a04cc0f701ea031400b851905822a9c3f1814b00e6187c40440918a3627942dc821080cb146c0a58149145e0194532407380e629c2047c56b0ada15842b48149028a28346ca80ba811b27740a48a34811713cc27c82b48113146c28c84ec810f1464185407393ea0524553406d85562982033c53b0d12193457e854f09ce15340f688f314a61f9a022c045025d015e51b805680b70cb41e84059840e0ab2029cae909de0ac2008c0110929011e4658016801f131c0078692802b15dc00a40458a82125a013c4771131005643c8027067e0ddc00a834c804f226423b884300a6019c23e806d010e009c02384c705ca0164066820d0416016c297890f073208e402282270411009e04382e5003e01cc3b9852f121e274c01340739086007c03940879086022400f808700e50226421847701de011c02c8201011214d434486050b022152044c4c709ba181c0444087898e14ec3448605010e0226271815f0546080417f40878df220a4505897480db2264029806700da237c57e406d85f2210c03687dd0c0501b6036823510e20d0443c406d85ca243c11d8a7d00da016a039c933077a1d4a033c067113101b60b1827a80cf11dc44b40539132210c23b84bd113201b4039884300a611dc02380050112016410086ef00b2080429a86890bf60934114806680e722644588073117e021c3b9808a810f22cc1f08303117901ce44c806d08ee021a029c477108601cc0028053112e0164044c7730111022e46184cd1181022644a84cd1125014e1008053118a248c04c89ac80a708043ee805280e711dc023406d88fa226202dc7fb141621e201bc1910255))) (q (ReplayFast.packedGroup 5 0x4c0088919023e00e4496401180020084175858f003a00441fa801501560f8443b401d8aa2004c012801d00250046009829510fa27fc00840218036075442b801b03aa005c0108010804f004c08f83e90021009602c83e1116e002c4a840238026007403d887a8043004c006843f10f5006e000858f05d60c42009c84b0002133c009400b8002163c005802880331344424401388ee213a007c4770001003602688448007000c10e88a6800f00641a64001801e00ac01280230002001c00b8049001a16242a980290036009a000c007002e004c0108001004f007402340138092001e00b8517001a0c0c003801310f6008c00084eb005e21742a881c71569008e181802180261044297804f025601545ed81db0b1600c45164013802e047c01c800e800f005c01d803f0606104400b852f10f6001c027812b00aa008452b8bdb00261d440ed4007801a0004017855109b618a406781190402008c6af8007006d003601383e1001a0102018c48f088100ae267803c8047081c012400d801e13341da805a80130b9c16d82d9029a004411483a08003034c01882e700020734114835f002205340078679085e0032000c031039a08ec11c82e706be058c14c852f006a155426480b1085a00ac011827b0002002402b400d81020e840224009806214bc25f85550052012c2f6800d0011012e07b809480630a6425b8229006a00ec53e80110096003c0a685130a92119428986ab073a01d40184035801e133c01e80110cf20b9c2638051067210bc01a80250a2e003c00f805f1466011202fc98d07c221ea028c01f05ce131c01a800f098e133402d8a1f00a100c6267803080bb04ac2574043911220d44438043108100ae264802a8077019c01d405b80ce229202ac06703810146033856e809f019c20e404b80ce092a024c06712e1011e033891a808b019c4a7404180ce227201ec067115900de03388b48063019c4b2402f80ce245a013c06710e90096033884c8043019c40f401d823e136a00dc067004a108c01d400f80ce22a2006c42d02c608f2005c00d0ab60bac005826f037207c4005c55b001a02a41758555001616d4007801d13b5002e006800b016206e412b83ab05e606e401783fd073e154c1c5801b1af208541ae8375028a1a9200dc38b07fa079c00885550642111420d805f0766101c05c83b1062e01a4227804904ee055442b400f8aba156c2aa85b508fe064a006c00d014a156417580cb062500360a881f10aba0bac184825d0042064a005c01b08560034007842b03aa010412e800a8037002c00d802707ca00be439807e804f00bc21581d505d6009c13181930022) (q (ReplayFast.packedGroup 4 0x8401f401d803e00cc01d400d800a004c08f8035001a071c00e854b0a2e00ba00ec013000a047c0134015803a1e7a002c005107e003c00d854b000a1d9c4204005800a008c01a4005806200b4002885308ba368a002c03910f6008400a8037000a00fe000807110dd0026437800910fd005614c8021155a007400a400b90fa086c0054039805a00e401ec02d0a960aa201cc5170a96071c2cd86690e321142018c35b00a5005600a8800805f2ad401a402d801e006a003c54b000d009e0078882804700e4017401d825600b400e80170492009c52080250046014c3f84023837e298c180401d802e00d4011800f006200742a5813e806717cc108400b801600ca01dc00b0c2500061678000806f1634000403580162172018c00b0fe500be0058860805712b4000402989620002013c00b0515009600a87f88047002c41d40218a56000200ec88f109e00fc00b401b909e005c441811f007222aa00ac0170016000423b883f10ba220c2a582fc8023133c43f400b80020afc005802d001e002c02e800101e6004c02984db10a5002e0008477000203cc000801b037a0bac00985170b1e00840088017004e002c19589128017000400d81bd03aa00440108017004e152c21c82eb0026145c2c783e110de002c195802306de12cc0214011802e) (ReplayFast.packedGroup 2 0x2d0002001441f8003108e00640148006800b001401e8016800b003c008801a800715dc000802b0005000600b8005001e004c08f800d0002005400580371066007414c84230011007601a851710a61f2414a82cd10fd0006010800d00020014009811f0232007c00e8024803f))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok22897 : (runProg 6 (evenMask 217) (s22897,get4 s22897 0) p22897).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1.H2 := by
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
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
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
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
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
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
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
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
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
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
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
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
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
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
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
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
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
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2881 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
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
  have Z2950 := (m.upC 56 1 [57, 60] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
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
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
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
  have Z3102 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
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
  have Z3211 := (m.sepC 62 (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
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
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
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
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3979 := (m.poolC true [11, 19] [4] 0 0 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4007 := (m.poolC true [11, 37] [4] 0 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4135 := (m.poolC true [19, 28] [4] 0 0 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4147 := (m.poolC true [19, 37] [4] 0 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4174 := (m.poolC true [19, 52] [2] 1 0 (by decide))
  have Z4175 := (m.poolC true [19, 52] [4] 0 0 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4186 := (m.poolC true [19, 62] [2] 1 0 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4519 := (m.poolC true [37, 42] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5878 := (m.poolC false [5] [57, 60] 0 1 (by decide))
  have Z5890 := (m.poolC false [12] [57, 60] 0 1 (by decide))
  have Z5898 := (m.poolC false [17] [57, 60] 0 1 (by decide))
  have Z5902 := (m.poolC false [18] [57, 60] 0 1 (by decide))
  have Z5906 := (m.poolC false [20] [57, 60] 0 1 (by decide))
  have Z5910 := (m.poolC false [23] [57, 60] 0 1 (by decide))
  have Z5918 := (m.poolC false [30] [57, 60] 0 1 (by decide))
  have Z5930 := (m.poolC false [36] [57, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [46] [57, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5957 := (m.poolC false [3, 9] [57] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [60] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6015 := (m.poolC false [3, 43] [60] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6021 := (m.poolC false [3, 51] [57] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 51] [60] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6127 := (m.poolC false [9, 23] [60] 0 0 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 27] [60] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6155 := (m.poolC false [9, 43] [60] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6271 := (m.poolC false [12, 36] [60] 0 0 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6555 := (m.poolC false [27, 43] [60] 0 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6639 := (m.poolC false [34, 43] [60] 0 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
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
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  intro h20 h28 h30 h40 h44 h46 h55 h56 h64 h76 h84 h90 h91 h95 h104 h106 h107 h109 h117 h120
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := posOk (f:=f) (i:=55) ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mpr h55)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u27 := (R u91 Z1341 91)
  have u39 := (R u55 (R u40 (R u7 Z1987 7) 40) 55)
  have u119 := (R u55 Z2825 55)
  have u54 := (R u56 (R u55 (R u40 Z2881 40) 55) 56)
  have u52 := (R u56 (R u55 (R u40 Z2884 40) 55) 56)
  have u24 := (R u56 (R u55 (R u40 Z2888 40) 55) 56)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have good : Claims4 f s22897 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4927 u106 106),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z864,Z6008,Z864,Z864⟩,⟨Z2204,(R Z7217 u28 28),Z2204,Z2204⟩,Z3534⟩,⟨⟨(R Z189 u76 76),(R (R (R Z5155 u20 20) u84 84) u106 106),(R Z189 u76 76),(R Z189 u76 76)⟩,⟨(R u71 Z1161 71),Z6224,(R u71 Z1161 71),(R u71 Z1161 71)⟩,Z2602,Z3830⟩,⟨⟨(R u1 Z398 1),(R Z5407 u90 90),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R (R (R (R Z1632 u24 24) u28 28) u30 30) u64 64),(R Z6524 u24 24),(R (R (R (R Z1632 u24 24) u28 28) u30 30) u64 64),(R (R (R (R Z1632 u24 24) u28 28) u30 30) u64 64)⟩,(R u121 Z2957 121),(R (R Z4170 u20 20) u84 84)⟩,⟨⟨Z683,(R (R Z5784 u106 106) u117 117),Z683,Z683⟩,⟨Z1846,(R (R Z6844 u28 28) u44 44),Z1846,Z1846⟩,(R (R Z3259 u95 95) u119 119),(R (R Z4635 u109 109) u117 117)⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z5020 u106 106),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z943 u27 27),Z6056,(R Z943 u27 27),(R Z943 u27 27)⟩,⟨(R Z2318 u46 46),(R (R Z7512 u24 24) u28 28),(R Z2318 u46 46),(R Z2318 u46 46)⟩,Z3620⟩,⟨⟨Z269,(R (R Z5182 u20 20) u84 84),Z269,Z269⟩,⟨(R u121 Z1280 121),Z6300,(R u121 Z1280 121),(R u121 Z1280 121)⟩,(R Z2660 u119 119),Z3878⟩,⟨⟨Z459,(R (R Z5562 u109 109) u117 117),Z459,Z459⟩,⟨(R u1 Z1675 1),(R Z6639 u44 44),(R u1 Z1675 1),(R u1 Z1675 1)⟩,(R u57 Z3021 57),(R Z4266 u90 90)⟩,⟨⟨(R u7 Z714 7),(R Z5821 u109 109),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1879,Z6887,Z1879,Z1879⟩,Z3328,(R (R Z4743 u76 76) u109 109)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R (R (R Z5079 u20 20) u84 84) u90 90) u107 107),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z1072 u117 117),(R Z6127 u24 24),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R (R Z2448 u107 107) u109 109),(R (R (R Z7693 u24 24) u28 28) u44 44),(R (R Z2448 u107 107) u109 109),(R (R Z2448 u107 107) u109 109)⟩,Z3677⟩,⟨⟨(R u71 Z318 71),(R Z5287 u109 109),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),Z6380,(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,(R u55 Z2735 55),(R Z4007 u76 76)⟩,⟨⟨(R u91 Z531 91),Z5696,(R u91 Z531 91),(R u91 Z531 91)⟩,⟨Z1729,Z6740,Z1729,Z1729⟩,Z3117,(R Z4391 u109 109)⟩,⟨⟨Z771,(R Z5864 u117 117),Z771,Z771⟩,⟨(R (R Z1949 u46 46) u54 54),Z6940,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,Z3390,(R (R (R (R Z4764 u20 20) u76 76) u84 84) u117 117)⟩⟩,⟨⟨⟨Z88,(R (R (R Z5123 u20 20) u84 84) u117 117),Z88,Z88⟩,⟨Z1116,Z6174,Z1116,Z1116⟩,(R Z2506 u104 104),Z3741⟩,⟨⟨(R u7 Z335 7),(R (R Z5380 u90 90) u106 106),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R Z1499 u95 95),(R Z6460 u95 95),(R Z1499 u95 95),(R Z1499 u95 95)⟩,(R u57 Z2940 57),(R Z4091 u109 109)⟩,⟨⟨Z628,(R Z5748 u117 117),Z628,Z628⟩,⟨Z1779,(R Z6789 u44 44),Z1779,Z1779⟩,(R u126 Z3200 126),(R (R Z4575 u106 106) u117 117)⟩,⟨⟨(R Z810 u76 76),Z5960,(R Z810 u76 76),(R Z810 u76 76)⟩,⟨(R u56 (R u40 Z2044 40) 56),(R Z7097 u28 28),(R u56 (R u40 Z2044 40) 56),(R u56 (R u40 Z2044 40) 56)⟩,Z3470,(R (R Z4869 u76 76) u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4951 u90 90),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R Z887 u20 20),Z6020,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z2209,Z7265,Z2209,Z2209⟩,Z3570⟩,⟨⟨(R (R Z193 u76 76) u84 84),(R (R (R Z5160 u20 20) u84 84) u107 107),(R (R Z193 u76 76) u84 84),(R (R Z193 u76 76) u84 84)⟩,⟨(R Z1229 u84 84),Z6244,(R Z1229 u84 84),(R Z1229 u84 84)⟩,Z2611,Z3859⟩,⟨⟨(R u65 Z418 65),(R Z5417 u90 90),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1649,(R (R Z6554 u28 28) u44 44),Z1649,Z1649⟩,(R u121 Z2961 121),(R (R (R Z4176 u20 20) u84 84) u117 117)⟩,⟨⟨Z690,(R (R (R Z5792 u107 107) u109 109) u117 117),Z690,Z690⟩,⟨Z1853,(R Z6859 u44 44),Z1853,Z1853⟩,(R u126 Z3293 126),(R Z4648 u109 109)⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z5032 u109 109) u117 117),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1023,Z6076,Z1023,Z1023⟩,⟨(R u126 Z2388 126),(R Z7568 u28 28),(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z3641⟩,⟨⟨Z287,(R (R (R Z5188 u20 20) u84 84) u117 117),Z287,Z287⟩,⟨(R u91 Z1369 91),(R Z6316 u95 95),(R u91 Z1369 91),(R u91 Z1369 91)⟩,(R Z2664 u119 119),Z3882⟩,⟨⟨(R (R Z488 u76 76) u106 106),(R Z5577 u117 117),(R (R Z488 u76 76) u106 106),(R (R Z488 u76 76) u106 106)⟩,⟨(R u65 Z1692 65),(R (R Z6694 u44 44) u52 52),(R u65 Z1692 65),(R u65 Z1692 65)⟩,(R u121 Z3046 121),(R (R Z4275 u90 90) u106 106)⟩,⟨⟨(R u7 Z722 7),(R (R Z5828 u109 109) u117 117),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R Z1895 u39 39),(R Z6891 u28 28),(R Z1895 u39 39),(R Z1895 u39 39)⟩,Z3355,(R (R (R Z4751 u20 20) u76 76) u84 84)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R (R Z5083 u20 20) u84 84) u90 90),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1076,(R Z6132 u28 28),Z1076,Z1076⟩,⟨(R Z2452 u107 107),(R Z7751 u28 28),(R Z2452 u107 107),(R Z2452 u107 107)⟩,Z3696⟩,⟨⟨(R u71 Z322 71),Z5296,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1461,(R Z6406 u24 24),Z1461,Z1461⟩,(R u126 Z2818 126),(R (R Z4019 u76 76) u109 109)⟩,⟨⟨Z551,(R (R Z5708 u106 106) u107 107),Z551,Z551⟩,⟨Z1744,Z6745,Z1744,Z1744⟩,Z3124,(R Z4434 u107 107)⟩,⟨⟨Z779,Z5890,Z779,Z779⟩,⟨Z1969,(R Z7003 u95 95),Z1969,Z1969⟩,Z3422,(R (R Z4774 u76 76) u106 106)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R (R Z5134 u20 20) u84 84) u117 117),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1124,Z6184,Z1124,Z1124⟩,(R u121 Z2535 121),Z3759⟩,⟨⟨(R u40 (R u7 Z341 7) 40),(R (R Z5384 u90 90) u107 107),(R u40 (R u7 Z341 7) 40),(R u40 (R u7 Z341 7) 40)⟩,⟨(R u126 Z1541 126),(R Z6480 u44 44),(R u126 Z1541 126),(R u126 Z1541 126)⟩,(R u57 Z2944 57),(R (R (R Z4126 u20 20) u84 84) u90 90)⟩,⟨⟨(R Z647 u109 109),(R (R Z5754 u106 106) u107 107),(R Z647 u109 109),(R Z647 u109 109)⟩,⟨(R Z1791 u39 39),(R Z6808 u28 28),(R Z1791 u39 39),(R Z1791 u39 39)⟩,(R u126 Z3204 126),(R Z4587 u106 106)⟩,⟨⟨(R u1 Z819 1),Z5974,(R u1 Z819 1),(R u1 Z819 1)⟩,⟨Z2083,(R Z7130 u28 28),Z2083,Z2083⟩,Z3495,(R (R Z4881 u76 76) u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4994 u109 109),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R (R Z912 u84 84) u90 90),(R Z6024 u52 52),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R (R (R Z2291 u76 76) u106 106) u107 107),(R Z7287 u44 44),(R (R (R Z2291 u76 76) u106 106) u107 107),(R (R (R Z2291 u76 76) u106 106) u107 107)⟩,Z3594⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R (R (R Z5166 u20 20) u84 84) u109 109),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R (R Z1234 u84 84) u120 120),(R Z6260 u95 95),(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,Z2629,Z3864⟩,⟨⟨(R u65 Z428 65),Z5541,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R Z1655 u95 95),(R Z6572 u95 95),(R Z1655 u95 95),(R Z1655 u95 95)⟩,(R u62 (R u57 Z2966 57) 62),(R (R Z4187 u20 20) u84 84)⟩,⟨⟨Z701,(R (R Z5803 u107 107) u117 117),Z701,Z701⟩,⟨Z1860,(R Z6867 u52 52),Z1860,Z1860⟩,(R u126 Z3306 126),Z4671⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z5053 u117 117),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1044,Z6104,Z1044,Z1044⟩,⟨Z2402,(R Z7590 u28 28),Z2402,Z2402⟩,Z3647⟩,⟨⟨Z293,(R Z5250 u109 109),Z293,Z293⟩,⟨(R u91 Z1387 91),Z6340,(R u91 Z1387 91),(R u91 Z1387 91)⟩,Z2700,(R Z3975 u76 76)⟩,⟨⟨(R (R (R Z492 u76 76) u90 90) u106 106),Z5661,(R (R (R Z492 u76 76) u90 90) u106 106),(R (R (R Z492 u76 76) u90 90) u106 106)⟩,⟨(R u65 Z1700 65),Z6724,(R u65 Z1700 65),(R u65 Z1700 65)⟩,(R u121 (R u91 Z3059 91) 121),(R Z4291 u90 90)⟩,⟨⟨(R u71 Z736 71),(R Z5837 u109 109),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R (R Z1921 u109 109) u117 117),Z6895,(R (R Z1921 u109 109) u117 117),(R (R Z1921 u109 109) u117 117)⟩,Z3373,(R (R (R Z4756 u20 20) u76 76) u84 84)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z5103 u20 20) u84 84),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R (R Z1101 u30 30) u54 54),Z6144,(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R (R (R Z2477 u44 44) u46 46) u64 64),(R Z7801 u52 52),(R (R (R Z2477 u44 44) u46 46) u64 64),(R (R (R Z2477 u44 44) u46 46) u64 64)⟩,Z3712⟩,⟨⟨(R u71 Z327 71),(R (R Z5363 u90 90) u106 106),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R Z1471 u30 30),(R Z6411 u28 28),(R Z1471 u30 30),(R Z1471 u30 30)⟩,(R u56 (R u55 Z2830 55) 56),(R Z4046 u76 76)⟩,⟨⟨Z606,(R Z5716 u106 106),Z606,Z606⟩,⟨(R Z1759 u106 106),Z6756,(R Z1759 u106 106),(R Z1759 u106 106)⟩,(R u62 (R u57 Z3131 57) 62),Z4506⟩,⟨⟨Z794,(R Z5910 u24 24),Z794,Z794⟩,⟨Z1975,(R Z7049 u44 44),Z1975,Z1975⟩,Z3428,(R (R Z4798 u76 76) u90 90)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R (R Z5140 u20 20) u84 84) u109 109),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1129,(R Z6194 u28 28),Z1129,Z1129⟩,Z2560,Z3775⟩,⟨⟨(R u71 Z363 71),(R (R Z5390 u90 90) u109 109),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1557,(R (R Z6498 u24 24) u95 95),Z1557,Z1557⟩,(R u57 Z2948 57),(R (R Z4142 u20 20) u84 84)⟩,⟨⟨Z652,(R (R Z5759 u106 106) u107 107),Z652,Z652⟩,⟨(R Z1815 u107 107),Z6821,(R Z1815 u107 107),(R Z1815 u107 107)⟩,(R u126 Z3208 126),(R Z4595 u107 107)⟩,⟨⟨(R u1 Z828 1),(R Z5986 u24 24),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨(R (R (R Z2131 u106 106) u107 107) u109 109),(R Z7154 u44 44),(R (R (R Z2131 u106 106) u107 107) u109 109),(R (R (R Z2131 u106 106) u107 107) u109 109)⟩,Z3503,(R (R (R Z4905 u20 20) u84 84) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z5010,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R (R Z938 u20 20) u27 27),Z6040,(R (R Z938 u20 20) u27 27),(R (R Z938 u20 20) u27 27)⟩,⟨Z2308,(R Z7466 u52 52),Z2308,Z2308⟩,Z3611⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R (R (R Z5171 u20 20) u84 84) u109 109),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u121 (R u91 Z1274 91) 121),Z6272,(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,Z2642,Z3874⟩,⟨⟨Z440,(R Z5550 u106 106),Z440,Z440⟩,⟨(R u1 Z1663 1),(R (R Z6596 u52 52) u95 95),(R u1 Z1663 1),(R u1 Z1663 1)⟩,(R u126 (R u121 Z2992 121) 126),(R Z4223 u109 109)⟩,⟨⟨Z705,(R (R Z5813 u107 107) u117 117),Z705,Z705⟩,⟨(R Z1869 u104 104),(R Z6881 u52 52),(R Z1869 u104 104),(R Z1869 u104 104)⟩,Z3319,Z4707⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z5072 u20 20) u84 84),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1051,Z6114,Z1051,Z1051⟩,⟨(R Z2425 u39 39),(R (R Z7595 u28 28) u52 52),(R Z2425 u39 39),(R Z2425 u39 39)⟩,Z3663⟩,⟨⟨Z297,(R Z5283 u107 107),Z297,Z297⟩,⟨(R u91 Z1391 91),(R Z6358 u24 24),(R u91 Z1391 91),(R u91 Z1391 91)⟩,(R (R Z2717 u84 84) u120 120),(R (R Z3986 u76 76) u90 90)⟩,⟨⟨Z515,(R Z5671 u106 106),Z515,Z515⟩,⟨Z1712,Z6734,Z1712,Z1712⟩,(R (R (R Z3094 u28 28) u44 44) u64 64),(R Z4311 u90 90)⟩,⟨⟨(R u71 Z749 71),Z5852,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u40 Z1925 40),Z6920,(R u40 Z1925 40),(R u40 Z1925 40)⟩,Z3384,(R (R (R (R Z4760 u20 20) u76 76) u84 84) u109 109)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R (R Z5111 u20 20) u84 84) u117 117),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1108,Z6160,Z1108,Z1108⟩,Z2493,Z3735⟩,⟨⟨(R u71 Z331 71),(R Z5372 u90 90),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R Z1495 u95 95),Z6428,(R Z1495 u95 95),(R Z1495 u95 95)⟩,(R u57 Z2935 57),Z4067⟩,⟨⟨Z620,(R Z5731 u109 109),Z620,Z620⟩,⟨(R Z1763 u106 106),Z6772,(R Z1763 u106 106),(R Z1763 u106 106)⟩,(R u126 Z3195 126),Z4551⟩,⟨⟨(R Z806 u76 76),Z5956,(R Z806 u76 76),(R Z806 u76 76)⟩,⟨(R u71 Z2021 71),Z7075,(R u71 Z2021 71),(R u71 Z2021 71)⟩,Z3451,(R (R (R Z4864 u76 76) u106 106) u117 117)⟩⟩,⟨⟨⟨(R Z164 u20 20),(R (R (R (R Z5149 u20 20) u84 84) u106 106) u109 109),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R u7 Z1146 7),Z6206,(R u7 Z1146 7),(R u7 Z1146 7)⟩,Z2589,Z3782⟩,⟨⟨(R Z386 u104 104),(R Z5397 u90 90),(R Z386 u104 104),(R Z386 u104 104)⟩,⟨(R Z1579 u27 27),(R Z6508 u24 24),(R Z1579 u27 27),(R Z1579 u27 27)⟩,(R u121 Z2953 121),(R (R (R Z4154 u20 20) u84 84) u107 107)⟩,⟨⟨Z663,(R (R Z5770 u106 106) u117 117),Z663,Z663⟩,⟨(R u40 Z1819 40),(R (R Z6835 u24 24) u44 44),(R u40 Z1819 40),(R u40 Z1819 40)⟩,(R u55 Z3228 55),(R Z4618 u107 107)⟩,⟨⟨(R u65 Z849 65),(R Z5996 u95 95),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R Z2161 u46 46),(R Z7192 u28 28),(R Z2161 u46 46),(R Z2161 u46 46)⟩,Z3522,(R (R (R Z4911 u20 20) u84 84) u106 106)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z4944 u90 90) u109 109),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z869,(R Z6014 u44 44),Z869,Z869⟩,⟨Z2206,(R Z7241 u24 24),Z2206,Z2206⟩,Z3563⟩,⟨⟨(R Z190 u84 84),(R (R (R Z5156 u20 20) u84 84) u106 106),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R u71 Z1167 71),(R Z6226 u52 52),(R u71 Z1167 71),(R u71 Z1167 71)⟩,Z2607,Z3833⟩,⟨⟨(R u1 Z401 1),(R Z5410 u90 90),(R u1 Z401 1),(R u1 Z401 1)⟩,⟨Z1643,(R (R Z6526 u24 24) u52 52),Z1643,Z1643⟩,(R u121 Z2958 121),(R (R Z4171 u20 20) u84 84)⟩,⟨⟨Z686,(R (R Z5785 u106 106) u117 117),Z686,Z686⟩,⟨Z1847,(R (R Z6852 u44 44) u95 95),Z1847,Z1847⟩,(R Z3260 u95 95),(R Z4643 u109 109)⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z5023 u107 107),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u91 Z954 91),(R Z6058 u24 24),(R u91 Z954 91),(R u91 Z954 91)⟩,⟨(R Z2319 u46 46),(R (R Z7520 u24 24) u52 52),(R Z2319 u46 46),(R Z2319 u46 46)⟩,Z3632⟩,⟨⟨Z270,(R (R (R Z5183 u20 20) u84 84) u117 117),Z270,Z270⟩,⟨(R (R Z1310 u28 28) u30 30),Z6304,(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,(R Z2661 u119 119),Z3879⟩,⟨⟨Z461,(R Z5564 u109 109),Z461,Z461⟩,⟨(R u1 Z1677 1),Z6644,(R u1 Z1677 1),(R u1 Z1677 1)⟩,(R u57 Z3030 57),(R Z4267 u90 90)⟩,⟨⟨(R u7 Z716 7),(R Z5822 u109 109),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1888,Z6888,Z1888,Z1888⟩,Z3351,(R (R Z4747 u76 76) u117 117)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R (R (R Z5080 u20 20) u84 84) u90 90) u109 109),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z1073 u117 117),(R Z6128 u24 24),(R Z1073 u117 117),(R Z1073 u117 117)⟩,⟨(R (R Z2449 u107 107) u109 109),(R (R (R Z7695 u24 24) u28 28) u52 52),(R (R Z2449 u107 107) u109 109),(R (R Z2449 u107 107) u109 109)⟩,Z3689⟩,⟨⟨(R u71 Z319 71),(R (R Z5288 u109 109) u117 117),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1447,Z6392,Z1447,Z1447⟩,(R Z2744 u54 54),(R (R Z4010 u76 76) u106 106)⟩,⟨⟨(R (R Z541 u76 76) u107 107),(R Z5698 u117 117),(R (R Z541 u76 76) u107 107),(R (R Z541 u76 76) u107 107)⟩,⟨Z1734,Z6741,Z1734,Z1734⟩,Z3118,(R Z4405 u117 117)⟩,⟨⟨Z774,Z5868,Z774,Z774⟩,⟨Z1957,(R Z6961 u28 28),Z1957,Z1957⟩,Z3412,(R (R (R Z4766 u20 20) u76 76) u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R (R Z5128 u20 20) u84 84) u106 106),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1118,Z6176,Z1118,Z1118⟩,(R u57 Z2509 57),Z3754⟩,⟨⟨(R u7 Z336 7),(R (R Z5381 u90 90) u106 106),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u126 Z1530 126),Z6464,(R u126 Z1530 126),(R u126 Z1530 126)⟩,(R u57 Z2941 57),Z4115⟩,⟨⟨Z631,(R Z5749 u117 117),Z631,Z631⟩,⟨(R Z1787 u39 39),(R Z6791 u52 52),(R Z1787 u39 39),(R Z1787 u39 39)⟩,(R u126 Z3201 126),(R Z4582 u106 106)⟩,⟨⟨Z811,Z5964,Z811,Z811⟩,⟨(R u56 (R u40 Z2047 40) 56),Z7100,(R u56 (R u40 Z2047 40) 56),(R u56 (R u40 Z2047 40) 56)⟩,Z3471,(R (R Z4875 u76 76) u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z4968,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z897,(R Z6021 u52 52),Z897,Z897⟩,⟨Z2285,(R Z7270 u52 52),Z2285,Z2285⟩,Z3589⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R (R (R (R Z5161 u20 20) u84 84) u107 107) u117 117),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R (R Z1230 u84 84) u120 120),Z6248,(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,Z2612,Z3860⟩,⟨⟨(R u65 Z422 65),(R Z5534 u109 109),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1650,(R (R Z6555 u28 28) u44 44),Z1650,Z1650⟩,(R u121 Z2962 121),(R (R Z4182 u20 20) u84 84)⟩,⟨⟨Z692,(R (R Z5794 u107 107) u109 109),Z692,Z692⟩,⟨Z1854,(R Z6861 u52 52),Z1854,Z1854⟩,(R u126 Z3294 126),(R Z4659 u117 117)⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z5043 u117 117),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1027,Z6080,Z1027,Z1027⟩,⟨(R u126 Z2390 126),(R (R Z7578 u24 24) u28 28),(R u126 Z2390 126),(R u126 Z2390 126)⟩,Z3642⟩,⟨⟨Z289,(R (R (R Z5189 u20 20) u84 84) u117 117),Z289,Z289⟩,⟨(R u91 Z1375 91),Z6324,(R u91 Z1375 91),(R u91 Z1375 91)⟩,(R Z2665 u119 119),(R Z3895 u76 76)⟩,⟨⟨(R (R (R Z489 u76 76) u90 90) u106 106),Z5580,(R (R (R Z489 u76 76) u90 90) u106 106),(R (R (R Z489 u76 76) u90 90) u106 106)⟩,⟨(R u65 Z1694 65),Z6713,(R u65 Z1694 65),(R u65 Z1694 65)⟩,(R u121 (R u91 Z3048 91) 121),(R (R Z4278 u90 90) u107 107)⟩,⟨⟨(R u7 Z723 7),(R Z5831 u109 109),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R Z1897 u39 39),(R Z6892 u95 95),(R Z1897 u39 39),(R Z1897 u39 39)⟩,Z3357,(R (R (R (R Z4752 u20 20) u76 76) u84 84) u90 90)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R (R (R Z5084 u20 20) u84 84) u90 90) u117 117),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1082,(R Z6136 u95 95),Z1082,Z1082⟩,⟨(R (R Z2453 u107 107) u109 109),(R (R Z7752 u28 28) u52 52),(R (R Z2453 u107 107) u109 109),(R (R Z2453 u107 107) u109 109)⟩,Z3707⟩,⟨⟨(R u71 Z324 71),(R Z5308 u117 117),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1464,(R Z6408 u24 24),Z1464,Z1464⟩,(R (R Z2821 u117 117) u120 120),(R Z4022 u76 76)⟩,⟨⟨Z557,(R Z5710 u106 106),Z557,Z557⟩,⟨Z1750,(R Z6746 u52 52),Z1750,Z1750⟩,(R u62 (R u57 Z3125 57) 62),(R Z4435 u107 107)⟩,⟨⟨Z780,Z5898,Z780,Z780⟩,⟨(R Z1972 u104 104),Z7024,(R Z1972 u104 104),(R Z1972 u104 104)⟩,Z3424,(R (R (R Z4791 u76 76) u90 90) u109 109)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z5136 u20 20) u84 84),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1126,Z6188,Z1126,Z1126⟩,(R u121 Z2541 121),Z3760⟩,⟨⟨(R u40 (R u7 Z343 7) 40),(R (R Z5385 u90 90) u107 107),(R u40 (R u7 Z343 7) 40),(R u40 (R u7 Z343 7) 40)⟩,⟨(R u126 Z1542 126),Z6484,(R u126 Z1542 126),(R u126 Z1542 126)⟩,(R u57 Z2945 57),(R (R (R Z4127 u20 20) u84 84) u90 90)⟩,⟨⟨(R Z649 u109 109),(R (R Z5755 u106 106) u107 107),(R Z649 u109 109),(R Z649 u109 109)⟩,⟨Z1797,Z6811,Z1797,Z1797⟩,(R u126 Z3205 126),(R (R Z4590 u107 107) u109 109)⟩,⟨⟨(R u1 Z823 1),Z5976,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u57 Z2086 57),(R (R Z7133 u28 28) u44 44),(R u57 Z2086 57),(R u57 Z2086 57)⟩,Z3498,(R (R Z4882 u76 76) u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z5003 u107 107),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R (R Z914 u84 84) u90 90),Z6030,(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R (R (R Z2292 u76 76) u106 106) u107 107),(R Z7322 u28 28),(R (R (R Z2292 u76 76) u106 106) u107 107),(R (R (R Z2292 u76 76) u106 106) u107 107)⟩,Z3596⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R (R (R Z5167 u20 20) u84 84) u109 109),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1235,Z6264,Z1235,Z1235⟩,(R u55 Z2630 55),Z3866⟩,⟨⟨(R u65 Z430 65),(R (R Z5542 u106 106) u107 107),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R Z1656 u95 95),(R Z6576 u95 95),(R Z1656 u95 95),(R Z1656 u95 95)⟩,(R u62 (R u57 Z2970 57) 62),(R Z4191 u90 90)⟩,⟨⟨Z702,(R Z5805 u107 107),Z702,Z702⟩,⟨Z1864,(R Z6872 u52 52),Z1864,Z1864⟩,(R Z3315 u120 120),(R Z4679 u117 117)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R (R Z5063 u20 20) u84 84) u106 106),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1046,Z6108,Z1046,Z1046⟩,⟨Z2404,(R Z7591 u28 28),Z2404,Z2404⟩,Z3649⟩,⟨⟨Z294,(R Z5260 u109 109),Z294,Z294⟩,⟨(R (R u91 Z1388 91) u95 95),(R Z6342 u52 52),(R (R u91 Z1388 91) u95 95),(R (R u91 Z1388 91) u95 95)⟩,Z2706,(R (R (R Z3978 u20 20) u76 76) u84 84)⟩,⟨⟨Z493,(R (R Z5664 u106 106) u109 109),Z493,Z493⟩,⟨(R u65 Z1701 65),(R Z6729 u52 52),(R u65 Z1701 65),(R u65 Z1701 65)⟩,Z3071,(R Z4306 u90 90)⟩,⟨⟨(R u71 Z740 71),(R Z5839 u117 117),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R (R Z1922 u109 109) u117 117),(R Z6897 u44 44),(R (R Z1922 u109 109) u117 117),(R (R Z1922 u109 109) u117 117)⟩,Z3375,(R (R (R Z4757 u20 20) u76 76) u84 84)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R (R Z5105 u20 20) u84 84) u106 106),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R (R (R Z1102 u24 24) u30 30) u54 54),Z6148,(R (R (R Z1102 u24 24) u30 30) u54 54),(R (R (R Z1102 u24 24) u30 30) u54 54)⟩,⟨Z2481,(R Z7827 u44 44),Z2481,Z2481⟩,Z3713⟩,⟨⟨(R u71 Z328 71),(R (R Z5364 u90 90) u107 107),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R Z1472 u30 30),(R Z6412 u28 28),(R Z1472 u30 30),(R Z1472 u30 30)⟩,(R u56 (R u55 Z2832 55) 56),Z4055⟩,⟨⟨Z609,(R Z5723 u107 107),Z609,Z609⟩,⟨(R Z1760 u106 106),Z6757,(R Z1760 u106 106),(R Z1760 u106 106)⟩,(R u126 (R u121 Z3151 121) 126),(R Z4518 u107 107)⟩,⟨⟨Z799,(R Z5918 u95 95),Z799,Z799⟩,⟨(R Z1976 u104 104),(R Z7051 u52 52),(R Z1976 u104 104),(R Z1976 u104 104)⟩,Z3430,(R Z4825 u76 76)⟩⟩,⟨⟨⟨Z141,(R (R Z5141 u20 20) u84 84),Z141,Z141⟩,⟨(R u7 Z1141 7),(R Z6196 u28 28),(R u7 Z1141 7),(R u7 Z1141 7)⟩,(R (R Z2581 u52 52) u54 54),Z3776⟩,⟨⟨(R u71 Z365 71),(R (R (R Z5393 u90 90) u109 109) u117 117),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R Z1574 u27 27),(R (R Z6500 u24 24) u95 95),(R Z1574 u27 27),(R Z1574 u27 27)⟩,(R u121 Z2949 121),(R (R Z4147 u20 20) u84 84)⟩,⟨⟨Z653,(R (R Z5761 u106 106) u109 109),Z653,Z653⟩,⟨(R Z1816 u107 107),Z6822,(R Z1816 u107 107),(R Z1816 u107 107)⟩,(R u126 Z3209 126),(R Z4598 u107 107)⟩,⟨⟨(R u1 Z830 1),(R Z5988 u24 24),(R u1 Z830 1),(R u1 Z830 1)⟩,⟨Z2145,Z7155,Z2145,Z2145⟩,Z3505,(R (R Z4908 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z5013 u106 106) u109 109),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z940 u20 20),Z6044,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z2310,(R Z7470 u44 44),Z2310,Z2310⟩,Z3613⟩,⟨⟨Z247,(R (R (R Z5174 u20 20) u84 84) u117 117),Z247,Z247⟩,⟨(R u121 (R u91 Z1276 91) 121),Z6284,(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,Z2643,Z3875⟩,⟨⟨Z452,(R Z5557 u107 107),Z452,Z452⟩,⟨(R u1 Z1666 1),Z6604,(R u1 Z1666 1),(R u1 Z1666 1)⟩,(R u126 (R u121 Z2996 121) 126),Z4251⟩,⟨⟨(R u7 Z707 7),(R Z5816 u107 107),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R Z1870 u104 104),Z6884,(R Z1870 u104 104),(R Z1870 u104 104)⟩,Z3322,Z4730⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R (R Z5075 u20 20) u84 84) u90 90),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1054,Z6120,Z1054,Z1054⟩,⟨(R Z2426 u39 39),(R Z7627 u44 44),(R Z2426 u39 39),(R Z2426 u39 39)⟩,Z3665⟩,⟨⟨Z298,(R Z5284 u107 107),Z298,Z298⟩,⟨(R (R u91 Z1392 91) u95 95),(R Z6360 u24 24),(R (R u91 Z1392 91) u95 95),(R (R u91 Z1392 91) u95 95)⟩,(R (R Z2718 u84 84) u120 120),(R Z3995 u76 76)⟩,⟨⟨(R Z517 u27 27),(R Z5678 u107 107),(R Z517 u27 27),(R Z517 u27 27)⟩,⟨Z1723,Z6735,Z1723,Z1723⟩,(R (R (R (R Z3097 u28 28) u44 44) u52 52) u64 64),Z4371⟩,⟨⟨(R Z754 u95 95),(R Z5858 u117 117),(R Z754 u95 95),(R Z754 u95 95)⟩,⟨(R u40 Z1928 40),(R Z6923 u95 95),(R u40 Z1928 40),(R u40 Z1928 40)⟩,Z3385,(R (R (R Z4761 u20 20) u76 76) u84 84)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z5114 u20 20) u84 84),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1113,(R Z6162 u52 52),Z1113,Z1113⟩,Z2499,Z3737⟩,⟨⟨(R u71 Z332 71),(R (R (R Z5373 u90 90) u106 106) u107 107),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R Z1496 u95 95),Z6440,(R Z1496 u95 95),(R Z1496 u95 95)⟩,(R u57 Z2936 57),Z4079⟩,⟨⟨Z621,(R Z5734 u117 117),Z621,Z621⟩,⟨(R Z1764 u106 106),(R Z6783 u28 28),(R Z1764 u106 106),(R Z1764 u106 106)⟩,(R u126 Z3197 126),(R (R Z4554 u106 106) u107 107)⟩,⟨⟨(R Z807 u76 76),Z5957,(R Z807 u76 76),(R Z807 u76 76)⟩,⟨(R (R Z2024 u104 104) u119 119),(R Z7078 u44 44),(R (R Z2024 u104 104) u119 119),(R (R Z2024 u104 104) u119 119)⟩,Z3454,(R (R Z4866 u76 76) u106 106)⟩⟩,⟨⟨⟨(R Z165 u20 20),(R (R (R Z5150 u20 20) u84 84) u106 106),(R Z165 u20 20),(R Z165 u20 20)⟩,⟨(R u55 (R u7 Z1148 7) 55),Z6208,(R u55 (R u7 Z1148 7) 55),(R u55 (R u7 Z1148 7) 55)⟩,Z2596,Z3805⟩,⟨⟨Z387,(R Z5401 u90 90),Z387,Z387⟩,⟨Z1606,(R Z6510 u24 24),Z1606,Z1606⟩,(R u121 Z2954 121),(R (R Z4162 u20 20) u84 84)⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R Z5772 u106 106),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨Z1822,(R (R Z6837 u24 24) u52 52),Z1822,Z1822⟩,(R u55 Z3229 55),(R Z4619 u107 107)⟩,⟨⟨(R u65 Z851 65),Z6000,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R (R Z2162 u44 44) u46 46),Z7195,(R (R Z2162 u44 44) u46 46),(R (R Z2162 u44 44) u46 46)⟩,Z3528,(R (R (R Z4913 u20 20) u84 84) u109 109)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z4948 u90 90) u117 117),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z873,(R Z6015 u44 44),Z873,Z873⟩,⟨Z2207,(R Z7250 u28 28),Z2207,Z2207⟩,Z3564⟩,⟨⟨(R (R Z191 u76 76) u84 84),(R (R (R (R Z5157 u20 20) u84 84) u107 107) u109 109),(R (R Z191 u76 76) u84 84),(R (R Z191 u76 76) u84 84)⟩,⟨Z1210,Z6236,Z1210,Z1210⟩,Z2608,Z3854⟩,⟨⟨(R u1 Z402 1),(R (R Z5413 u90 90) u117 117),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨Z1644,(R (R Z6536 u28 28) u95 95),Z1644,Z1644⟩,(R u121 Z2959 121),(R (R (R Z4174 u20 20) u84 84) u117 117)⟩,⟨⟨Z687,(R Z5788 u106 106),Z687,Z687⟩,⟨Z1848,Z6856,Z1848,Z1848⟩,(R (R Z3263 u95 95) u119 119),(R Z4646 u109 109)⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z5024 u107 107),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u91 Z958 91),(R Z6060 u24 24),(R u91 Z958 91),(R u91 Z958 91)⟩,⟨(R Z2320 u46 46),(R Z7524 u28 28),(R Z2320 u46 46),(R Z2320 u46 46)⟩,Z3633⟩,⟨⟨Z271,(R (R Z5185 u20 20) u84 84),Z271,Z271⟩,⟨(R (R Z1311 u28 28) u30 30),(R Z6308 u24 24),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,(R Z2662 u119 119),Z3880⟩,⟨⟨Z462,(R Z5565 u109 109),Z462,Z462⟩,⟨(R u1 Z1678 1),Z6664,(R u1 Z1678 1),(R u1 Z1678 1)⟩,(R u57 Z3032 57),(R Z4271 u90 90)⟩,⟨⟨(R u7 Z719 7),(R (R Z5824 u109 109) u117 117),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R Z1893 u39 39),Z6889,(R Z1893 u39 39),(R Z1893 u39 39)⟩,Z3352,(R Z4749 u76 76)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R (R Z5081 u20 20) u84 84) u90 90),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z1074 u117 117),(R Z6130 u28 28),(R Z1074 u117 117),(R Z1074 u117 117)⟩,⟨(R (R Z2450 u107 107) u109 109),(R Z7741 u28 28),(R (R Z2450 u107 107) u109 109),(R (R Z2450 u107 107) u109 109)⟩,Z3690⟩,⟨⟨(R u71 Z320 71),(R Z5290 u109 109),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1458,(R Z6394 u52 52),Z1458,Z1458⟩,(R u126 Z2815 126),(R (R Z4011 u76 76) u106 106)⟩,⟨⟨Z547,Z5701,Z547,Z547⟩,⟨Z1735,Z6742,Z1735,Z1735⟩,Z3119,(R Z4408 u117 117)⟩,⟨⟨Z775,(R Z5871 u117 117),Z775,Z775⟩,⟨Z1959,(R Z6973 u95 95),Z1959,Z1959⟩,Z3413,(R (R (R Z4767 u20 20) u76 76) u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R (R Z5129 u20 20) u84 84) u107 107),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1119,Z6178,Z1119,Z1119⟩,(R u57 Z2512 57),Z3756⟩,⟨⟨(R u40 (R u7 Z338 7) 40),(R (R (R Z5382 u90 90) u107 107) u109 109),(R u40 (R u7 Z338 7) 40),(R u40 (R u7 Z338 7) 40)⟩,⟨(R u126 Z1535 126),Z6468,(R u126 Z1535 126),(R u126 Z1535 126)⟩,(R u57 Z2942 57),Z4119⟩,⟨⟨Z637,Z5752,Z637,Z637⟩,⟨(R Z1788 u39 39),Z6798,(R Z1788 u39 39),(R Z1788 u39 39)⟩,(R u126 Z3202 126),(R Z4583 u106 106)⟩,⟨⟨(R u1 Z814 1),Z5968,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u56 (R u40 Z2049 40) 56),Z7111,(R u56 (R u40 Z2049 40) 56),(R u56 (R u40 Z2049 40) 56)⟩,Z3472,(R (R Z4876 u76 76) u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4971 u109 109),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z909,(R Z6022 u52 52),Z909,Z909⟩,⟨(R (R Z2289 u106 106) u107 107),(R Z7274 u44 44),(R (R Z2289 u106 106) u107 107),(R (R Z2289 u106 106) u107 107)⟩,Z3591⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R (R (R Z5163 u20 20) u84 84) u107 107),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R (R Z1231 u84 84) u120 120),(R Z6252 u24 24),(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,Z2613,Z3861⟩,⟨⟨(R u65 Z424 65),Z5537,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1651,(R Z6560 u28 28),Z1651,Z1651⟩,(R u121 Z2963 121),(R (R Z4183 u20 20) u84 84)⟩,⟨⟨Z693,(R (R Z5795 u107 107) u109 109),Z693,Z693⟩,⟨Z1858,(R Z6865 u44 44),Z1858,Z1858⟩,(R u126 Z3302 126),Z4667⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z5047 u117 117),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1030,Z6092,Z1030,Z1030⟩,⟨(R u126 Z2394 126),(R (R Z7588 u28 28) u95 95),(R u126 Z2394 126),(R u126 Z2394 126)⟩,Z3644⟩,⟨⟨Z291,(R (R Z5192 u20 20) u84 84),Z291,Z291⟩,⟨(R u91 Z1376 91),Z6328,(R u91 Z1376 91),(R u91 Z1376 91)⟩,Z2694,(R Z3939 u107 107)⟩,⟨⟨(R (R (R Z490 u76 76) u90 90) u106 106),(R Z5583 u117 117),(R (R (R Z490 u76 76) u90 90) u106 106),(R (R (R Z490 u76 76) u90 90) u106 106)⟩,⟨(R u65 Z1695 65),(R Z6720 u24 24),(R u65 Z1695 65),(R u65 Z1695 65)⟩,(R u121 Z3055 121),(R (R Z4279 u90 90) u107 107)⟩,⟨⟨(R u7 Z725 7),(R (R Z5833 u109 109) u117 117),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R Z1919 u109 109),Z6893,(R Z1919 u109 109),(R Z1919 u109 109)⟩,Z3359,(R (R (R Z4754 u20 20) u76 76) u84 84)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R (R Z5086 u20 20) u84 84) u90 90),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R (R (R Z1098 u24 24) u30 30) u54 54),Z6140,(R (R (R Z1098 u24 24) u30 30) u54 54),(R (R (R Z1098 u24 24) u30 30) u54 54)⟩,⟨Z2454,(R (R Z7763 u28 28) u44 44),Z2454,Z2454⟩,Z3708⟩,⟨⟨(R u71 Z325 71),Z5312,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R Z1469 u30 30),(R Z6409 u28 28),(R Z1469 u30 30),(R Z1469 u30 30)⟩,(R u56 (R u55 Z2826 55) 56),(R Z4042 u76 76)⟩,⟨⟨Z599,(R Z5711 u106 106),Z599,Z599⟩,⟨Z1751,(R Z6753 u24 24),Z1751,Z1751⟩,(R u62 (R u57 Z3129 57) 62),(R Z4478 u107 107)⟩,⟨⟨Z783,Z5902,Z783,Z783⟩,⟨(R Z1973 u104 104),(R Z7043 u28 28),(R Z1973 u104 104),(R Z1973 u104 104)⟩,Z3425,(R (R (R Z4795 u76 76) u90 90) u117 117)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z5137 u20 20) u84 84),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1127,(R Z6190 u24 24),Z1127,Z1127⟩,(R u121 Z2542 121),Z3762⟩,⟨⟨(R u71 Z361 71),(R (R Z5388 u90 90) u107 107),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u126 Z1546 126),(R Z6488 u52 52),(R u126 Z1546 126),(R u126 Z1546 126)⟩,(R u57 Z2946 57),(R (R Z4135 u20 20) u84 84)⟩,⟨⟨(R Z650 u109 109),(R (R Z5756 u106 106) u107 107),(R Z650 u109 109),(R Z650 u109 109)⟩,⟨(R Z1813 u107 107),(R Z6814 u44 44),(R Z1813 u107 107),(R Z1813 u107 107)⟩,(R u126 Z3206 126),(R (R Z4591 u107 107) u109 109)⟩,⟨⟨(R u1 Z825 1),Z5980,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u57 Z2089 57),Z7145,(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3500,(R Z4888 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z5006,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R (R Z916 u84 84) u90 90),Z6032,(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R (R Z2293 u76 76) u107 107),Z7337,(R (R Z2293 u76 76) u107 107),(R (R Z2293 u76 76) u107 107)⟩,Z3608⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R (R (R (R Z5168 u20 20) u84 84) u109 109) u117 117),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u57 Z1242 57),Z6268,(R u57 Z1242 57),(R u57 Z1242 57)⟩,(R u55 Z2632 55),Z3868⟩,⟨⟨(R u65 Z431 65),(R (R Z5547 u106 106) u117 117),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1658,(R Z6580 u95 95),Z1658,Z1658⟩,(R u62 (R u57 Z2971 57) 62),(R Z4218 u107 107)⟩,⟨⟨Z703,(R Z5806 u107 107),Z703,Z703⟩,⟨(R Z1866 u104 104),(R Z6878 u44 44),(R Z1866 u104 104),(R Z1866 u104 104)⟩,Z3317,Z4686⟩⟩,⟨⟨⟨Z35,(R (R (R Z5064 u20 20) u84 84) u107 107),Z35,Z35⟩,⟨Z1047,Z6110,Z1047,Z1047⟩,⟨Z2407,(R (R Z7593 u28 28) u44 44),Z2407,Z2407⟩,Z3651⟩,⟨⟨Z295,(R Z5275 u106 106),Z295,Z295⟩,⟨(R (R u91 Z1389 91) u95 95),Z6352,(R (R u91 Z1389 91) u95 95),(R (R u91 Z1389 91) u95 95)⟩,(R (R Z2714 u84 84) u120 120),(R (R (R Z3979 u20 20) u76 76) u84 84)⟩,⟨⟨Z500,(R Z5666 u106 106),Z500,Z500⟩,⟨(R u65 Z1703 65),Z6731,(R u65 Z1703 65),(R u65 Z1703 65)⟩,(R (R (R Z3092 u44 44) u52 52) u64 64),(R Z4307 u90 90)⟩,⟨⟨(R u71 Z742 71),Z5841,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R (R Z1923 u109 109) u117 117),Z6898,(R (R Z1923 u109 109) u117 117),(R (R Z1923 u109 109) u117 117)⟩,Z3380,(R (R (R (R Z4758 u20 20) u76 76) u84 84) u106 106)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R (R Z5107 u20 20) u84 84) u109 109),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1103,(R Z6154 u44 44),Z1103,Z1103⟩,⟨Z2486,(R (R Z7828 u44 44) u52 52),Z2486,Z2486⟩,Z3715⟩,⟨⟨(R u71 Z329 71),(R Z5367 u90 90),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1481,(R Z6416 u95 95),Z1481,Z1481⟩,(R u55 Z2836 55),(R Z4058 u90 90)⟩,⟨⟨Z615,(R Z5724 u107 107),Z615,Z615⟩,⟨Z1761,(R Z6760 u44 44),Z1761,Z1761⟩,(R u126 (R u121 Z3157 121) 126),(R Z4519 u107 107)⟩,⟨⟨Z800,Z5930,Z800,Z800⟩,⟨(R u71 Z2016 71),Z7061,(R u71 Z2016 71),(R u71 Z2016 71)⟩,Z3443,(R Z4852 u76 76)⟩⟩,⟨⟨⟨(R Z162 u20 20),(R (R Z5146 u20 20) u84 84),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R u7 Z1143 7),(R Z6200 u95 95),(R u7 Z1143 7),(R u7 Z1143 7)⟩,(R (R Z2582 u52 52) u54 54),Z3778⟩,⟨⟨(R u71 Z366 71),(R (R Z5395 u90 90) u109 109),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1577,(R Z6502 u24 24),Z1577,Z1577⟩,(R u121 Z2950 121),(R (R (R Z4150 u20 20) u84 84) u106 106)⟩,⟨⟨Z654,(R (R (R Z5764 u106 106) u109 109) u117 117),Z654,Z654⟩,⟨(R Z1817 u107 107),(R (R Z6829 u24 24) u28 28),(R Z1817 u107 107),(R Z1817 u107 107)⟩,(R u126 Z3210 126),(R (R Z4607 u107 107) u117 117)⟩,⟨⟨(R u65 Z840 65),(R Z5990 u28 28),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R (R Z2157 u44 44) u46 46),(R Z7156 u52 52),(R (R Z2157 u44 44) u46 46),(R (R Z2157 u44 44) u46 46)⟩,Z3519,(R (R Z4909 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z5017 u106 106) u117 117),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R (R Z941 u20 20) u27 27),Z6048,(R (R Z941 u20 20) u27 27),(R (R Z941 u20 20) u27 27)⟩,⟨Z2313,(R Z7472 u52 52),Z2313,Z2313⟩,Z3615⟩,⟨⟨Z267,(R (R Z5176 u20 20) u84 84),Z267,Z267⟩,⟨(R u121 (R u91 Z1277 91) 121),Z6294,(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,Z2647,Z3876⟩,⟨⟨Z453,(R Z5558 u107 107),Z453,Z453⟩,⟨(R u1 Z1672 1),Z6620,(R u1 Z1672 1),(R u1 Z1672 1)⟩,(R u57 Z3019 57),(R Z4259 u90 90)⟩,⟨⟨(R u7 Z710 7),(R Z5818 u109 109),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1871,Z6885,Z1871,Z1871⟩,Z3323,(R (R (R Z4733 u20 20) u76 76) u84 84)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R (R Z5076 u20 20) u84 84) u90 90),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1060,Z6124,Z1060,Z1060⟩,⟨(R Z2427 u39 39),(R (R Z7689 u24 24) u28 28),(R Z2427 u39 39),(R Z2427 u39 39)⟩,Z3668⟩,⟨⟨(R u7 Z305 7),(R Z5285 u109 109),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R (R u91 Z1393 91) u95 95),(R Z6368 u95 95),(R (R u91 Z1393 91) u95 95),(R (R u91 Z1393 91) u95 95)⟩,(R u55 Z2731 55),(R Z3998 u76 76)⟩,⟨⟨(R Z518 u27 27),(R Z5686 u109 109),(R Z518 u27 27),(R Z518 u27 27)⟩,⟨Z1724,(R Z6738 u28 28),Z1724,Z1724⟩,Z3102,(R Z4383 u106 106)⟩,⟨⟨Z758,(R Z5859 u117 117),Z758,Z758⟩,⟨Z1931,Z6926,Z1931,Z1931⟩,Z3386,(R (R (R Z4762 u20 20) u76 76) u84 84)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R (R Z5117 u20 20) u84 84) u106 106),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1114,(R Z6164 u52 52),Z1114,Z1114⟩,(R Z2501 u104 104),Z3738⟩,⟨⟨(R u71 Z333 71),(R (R (R Z5374 u90 90) u106 106) u109 109),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R Z1497 u95 95),(R Z6450 u24 24),(R Z1497 u95 95),(R Z1497 u95 95)⟩,(R u57 Z2938 57),(R Z4082 u106 106)⟩,⟨⟨Z623,Z5736,Z623,Z623⟩,⟨Z1765,Z6785,Z1765,Z1765⟩,(R u126 Z3198 126),(R (R Z4555 u106 106) u107 107)⟩,⟨⟨Z808,Z5958,Z808,Z808⟩,⟨(R u40 Z2041 40),(R Z7080 u52 52),(R u40 Z2041 40),(R u40 Z2041 40)⟩,Z3458,(R (R Z4867 u76 76) u106 106)⟩⟩,⟨⟨⟨(R Z166 u20 20),(R (R (R Z5151 u20 20) u84 84) u106 106),(R Z166 u20 20),(R Z166 u20 20)⟩,⟨(R u55 (R u7 Z1149 7) 55),Z6212,(R u55 (R u7 Z1149 7) 55),(R u55 (R u7 Z1149 7) 55)⟩,Z2598,Z3806⟩,⟨⟨(R u1 Z389 1),(R Z5402 u90 90),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R (R (R (R Z1628 u24 24) u28 28) u30 30) u64 64),(R Z6512 u24 24),(R (R (R (R Z1628 u24 24) u28 28) u30 30) u64 64),(R (R (R (R Z1628 u24 24) u28 28) u30 30) u64 64)⟩,(R u121 Z2955 121),(R (R Z4163 u20 20) u84 84)⟩,⟨⟨Z679,(R (R Z5775 u106 106) u117 117),Z679,Z679⟩,⟨(R u40 Z1825 40),(R Z6840 u28 28),(R u40 Z1825 40),(R u40 Z1825 40)⟩,(R u55 Z3231 55),(R Z4623 u109 109)⟩,⟨⟨(R u65 Z853 65),Z6002,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z2200,(R Z7198 u44 44),Z2200,Z2200⟩,Z3530,(R (R Z4914 u20 20) u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4950 u90 90),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z882,(R Z6016 u44 44),Z882,Z882⟩,⟨Z2208,(R (R Z7253 u28 28) u44 44),Z2208,Z2208⟩,Z3566⟩,⟨⟨(R (R Z192 u76 76) u84 84),(R (R (R Z5159 u20 20) u84 84) u107 107),(R (R Z192 u76 76) u84 84),(R (R Z192 u76 76) u84 84)⟩,⟨Z1222,Z6240,Z1222,Z1222⟩,Z2610,Z3858⟩,⟨⟨(R u65 Z415 65),(R (R Z5414 u90 90) u117 117),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1646,(R Z6542 u28 28),Z1646,Z1646⟩,(R u121 Z2960 121),(R (R (R Z4175 u20 20) u84 84) u117 117)⟩,⟨⟨Z689,(R (R Z5791 u107 107) u109 109),Z689,Z689⟩,⟨Z1852,Z6857,Z1852,Z1852⟩,(R u126 Z3291 126),(R Z4647 u109 109)⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z5031 u109 109),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z966 u84 84),(R Z6068 u95 95),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z2321,(R (R Z7527 u28 28) u44 44),Z2321,Z2321⟩,Z3635⟩,⟨⟨Z272,(R (R Z5186 u20 20) u84 84),Z272,Z272⟩,⟨(R (R Z1314 u28 28) u30 30),(R Z6310 u28 28),(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,Z2663,Z3881⟩,⟨⟨(R (R Z487 u76 76) u90 90),Z5571,(R (R Z487 u76 76) u90 90),(R (R Z487 u76 76) u90 90)⟩,⟨(R u65 Z1689 65),(R Z6668 u52 52),(R u65 Z1689 65),(R u65 Z1689 65)⟩,(R u121 Z3045 121),(R (R Z4274 u90 90) u106 106)⟩,⟨⟨(R u7 Z720 7),(R Z5826 u109 109),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R Z1894 u39 39),(R Z6890 u24 24),(R Z1894 u39 39),(R Z1894 u39 39)⟩,Z3353,(R Z4750 u76 76)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R (R Z5082 u20 20) u84 84) u90 90),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z1075 u117 117),(R Z6131 u28 28),(R Z1075 u117 117),(R Z1075 u117 117)⟩,⟨(R Z2451 u109 109),(R (R Z7750 u28 28) u44 44),(R Z2451 u109 109),(R Z2451 u109 109)⟩,Z3691⟩,⟨⟨(R u71 Z321 71),(R Z5294 u117 117),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1459,Z6404,Z1459,Z1459⟩,(R u126 Z2816 126),(R (R Z4014 u76 76) u107 107)⟩,⟨⟨Z548,(R Z5704 u117 117),Z548,Z548⟩,⟨Z1741,(R Z6744 u44 44),Z1741,Z1741⟩,Z3120,Z4420⟩,⟨⟨Z777,Z5878,Z777,Z777⟩,⟨Z1960,Z6979,Z1960,Z1960⟩,Z3415,(R (R Z4768 u76 76) u90 90)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R (R Z5130 u20 20) u84 84) u109 109),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1121,Z6180,Z1121,Z1121⟩,(R u57 Z2518 57),Z3757⟩,⟨⟨(R u7 Z339 7),(R (R Z5383 u90 90) u107 107),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u126 Z1536 126),Z6472,(R u126 Z1536 126),(R u126 Z1536 126)⟩,(R u57 Z2943 57),(R (R Z4123 u20 20) u84 84)⟩,⟨⟨Z646,(R (R (R Z5753 u106 106) u107 107) u109 109),Z646,Z646⟩,⟨(R Z1790 u39 39),(R Z6804 u52 52),(R Z1790 u39 39),(R Z1790 u39 39)⟩,(R u126 Z3203 126),(R Z4586 u106 106)⟩,⟨⟨(R u1 Z817 1),Z5972,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u40 (R Z2052 u39 39) 40),(R Z7129 u28 28),(R u40 (R Z2052 u39 39) 40),(R u40 (R Z2052 u39 39) 40)⟩,Z3489,(R (R (R Z4879 u76 76) u109 109) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4975 u117 117),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R (R Z911 u84 84) u90 90),(R Z6023 u52 52),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R (R (R Z2290 u76 76) u106 106) u107 107),(R Z7276 u52 52),(R (R (R Z2290 u76 76) u106 106) u107 107),(R (R (R Z2290 u76 76) u106 106) u107 107)⟩,Z3593⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R (R (R Z5164 u20 20) u84 84) u107 107),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R (R Z1233 u84 84) u120 120),(R Z6256 u28 28),(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,(R u55 Z2625 55),Z3863⟩,⟨⟨(R u65 Z427 65),(R Z5538 u117 117),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1652,(R (R Z6562 u28 28) u52 52),Z1652,Z1652⟩,(R u121 Z2964 121),(R (R Z4186 u20 20) u84 84)⟩,⟨⟨Z695,(R Z5796 u107 107),Z695,Z695⟩,⟨Z1859,Z6866,Z1859,Z1859⟩,(R u126 Z3303 126),Z4670⟩⟩,⟨⟨⟨(R u65 Z32 65),Z5050,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1032,Z6102,Z1032,Z1032⟩,⟨Z2401,(R Z7589 u28 28),Z2401,Z2401⟩,Z3645⟩,⟨⟨Z292,(R (R Z5198 u90 90) u106 106),Z292,Z292⟩,⟨(R u91 Z1381 91),(R Z6334 u44 44),(R u91 Z1381 91),(R u91 Z1381 91)⟩,Z2695,(R Z3974 u76 76)⟩,⟨⟨(R (R Z491 u90 90) u106 106),(R Z5631 u109 109),(R (R Z491 u90 90) u106 106),(R (R Z491 u90 90) u106 106)⟩,⟨(R u65 Z1698 65),Z6723,(R u65 Z1698 65),(R u65 Z1698 65)⟩,(R u121 (R u91 Z3057 91) 121),(R (R Z4283 u90 90) u109 109)⟩,⟨⟨(R u71 Z733 71),(R (R Z5834 u109 109) u117 117),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R Z1920 u117 117),Z6894,(R Z1920 u117 117),(R Z1920 u117 117)⟩,Z3372,(R (R (R Z4755 u20 20) u76 76) u84 84)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R (R Z5087 u20 20) u84 84) u90 90),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R (R (R Z1100 u24 24) u30 30) u54 54),Z6142,(R (R (R Z1100 u24 24) u30 30) u54 54),(R (R (R Z1100 u24 24) u30 30) u54 54)⟩,⟨(R u40 Z2463 40),(R (R (R Z7764 u28 28) u44 44) u52 52),(R u40 Z2463 40),(R u40 Z2463 40)⟩,Z3710⟩,⟨⟨(R u71 Z326 71),(R (R Z5355 u90 90) u109 109),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R Z1470 u30 30),(R Z6410 u28 28),(R Z1470 u30 30),(R Z1470 u30 30)⟩,(R u56 (R u55 Z2827 55) 56),(R Z4043 u76 76)⟩,⟨⟨Z605,(R Z5715 u106 106),Z605,Z605⟩,⟨Z1757,(R Z6754 u28 28),Z1757,Z1757⟩,(R u62 (R u57 Z3130 57) 62),(R Z4498 u117 117)⟩,⟨⟨Z788,Z5906,Z788,Z788⟩,⟨(R Z1974 u104 104),Z7046,(R Z1974 u104 104),(R Z1974 u104 104)⟩,Z3427,(R (R Z4797 u76 76) u90 90)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R (R Z5138 u20 20) u84 84) u106 106),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1128,(R Z6192 u24 24),Z1128,Z1128⟩,(R u121 Z2548 121),Z3763⟩,⟨⟨(R u71 Z362 71),(R (R Z5389 u90 90) u107 107),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R Z1547 u90 90),(R (R Z6494 u24 24) u28 28),(R Z1547 u90 90),(R Z1547 u90 90)⟩,(R u57 Z2947 57),(R (R Z4138 u20 20) u84 84)⟩,⟨⟨(R Z651 u109 109),(R (R (R Z5757 u106 106) u107 107) u117 117),(R Z651 u109 109),(R Z651 u109 109)⟩,⟨Z1814,(R Z6816 u52 52),Z1814,Z1814⟩,(R u126 Z3207 126),(R Z4594 u107 107)⟩,⟨⟨(R u1 Z827 1),Z5984,(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R u57 Z2095 57),(R Z7150 u52 52),(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z3501,(R (R Z4900 u76 76) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z5008 u117 117),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z917,Z6036,Z917,Z917⟩,⟨(R (R Z2294 u76 76) u106 106),(R Z7413 u28 28),(R (R Z2294 u76 76) u106 106),(R (R Z2294 u76 76) u106 106)⟩,Z3610⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R (R (R Z5170 u20 20) u84 84) u109 109),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u57 Z1244 57),Z6271,(R u57 Z1244 57),(R u57 Z1244 57)⟩,Z2633,Z3873⟩,⟨⟨Z436,(R Z5549 u106 106),Z436,Z436⟩,⟨Z1659,(R Z6592 u95 95),Z1659,Z1659⟩,(R u62 (R u57 Z2972 57) 62),(R Z4219 u107 107)⟩,⟨⟨Z704,(R (R Z5812 u107 107) u117 117),Z704,Z704⟩,⟨(R Z1867 u104 104),(R (R Z6879 u44 44) u52 52),(R Z1867 u104 104),(R Z1867 u104 104)⟩,Z3318,Z4691⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z5071 u20 20) u84 84),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1049,Z6112,Z1049,Z1049⟩,⟨Z2413,(R Z7594 u28 28),Z2413,Z2413⟩,Z3661⟩,⟨⟨Z296,(R Z5276 u106 106),Z296,Z296⟩,⟨(R (R u91 Z1390 91) u95 95),Z6356,(R (R u91 Z1390 91) u95 95),(R (R u91 Z1390 91) u95 95)⟩,(R (R Z2715 u84 84) u120 120),(R Z3983 u76 76)⟩,⟨⟨(R Z514 u27 27),(R Z5670 u106 106),(R Z514 u27 27),(R Z514 u27 27)⟩,⟨(R u65 Z1704 65),Z6733,(R u65 Z1704 65),(R u65 Z1704 65)⟩,(R (R (R Z3093 u28 28) u52 52) u64 64),(R Z4310 u90 90)⟩,⟨⟨(R u71 Z746 71),(R Z5848 u117 117),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1924,(R Z6899 u52 52),Z1924,Z1924⟩,Z3382,(R (R (R (R Z4759 u20 20) u76 76) u84 84) u107 107)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z5108 u20 20) u84 84),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1105,(R Z6155 u44 44),Z1105,Z1105⟩,⟨Z2487,(R Z7830 u52 52),Z2487,Z2487⟩,Z3733⟩,⟨⟨(R u71 Z330 71),(R Z5371 u90 90),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1490,Z6424,Z1490,Z1490⟩,(R u55 Z2838 55),(R Z4059 u90 90)⟩,⟨⟨Z618,(R Z5730 u109 109),Z618,Z618⟩,⟨(R Z1762 u106 106),(R Z6762 u52 52),(R Z1762 u106 106),(R Z1762 u106 106)⟩,(R (R u62 (R (R (R Z3194 u30 30) u46 46) u54 54) 62) u64 64),(R Z4539 u117 117)⟩,⟨⟨(R Z805 u76 76),Z5942,(R Z805 u76 76),(R Z805 u76 76)⟩,⟨(R u71 Z2018 71),(R Z7072 u28 28),(R u71 Z2018 71),(R u71 Z2018 71)⟩,Z3447,(R (R (R Z4860 u76 76) u106 106) u109 109)⟩⟩,⟨⟨⟨Z163,(R (R Z5147 u20 20) u84 84),Z163,Z163⟩,⟨(R u55 (R u7 Z1145 7) 55),Z6204,(R u55 (R u7 Z1145 7) 55),(R u55 (R u7 Z1145 7) 55)⟩,(R Z2585 u54 54),Z3780⟩,⟨⟨(R u71 Z368 71),(R (R Z5396 u90 90) u109 109),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R Z1578 u27 27),(R Z6506 u24 24),(R Z1578 u27 27),(R Z1578 u27 27)⟩,(R u121 Z2951 121),(R (R (R Z4151 u20 20) u84 84) u106 106)⟩,⟨⟨Z657,(R (R Z5766 u106 106) u109 109),Z657,Z657⟩,⟨Z1818,(R Z6832 u24 24),Z1818,Z1818⟩,Z3211,(R Z4614 u107 107)⟩,⟨⟨(R u65 Z843 65),(R Z5992 u28 28),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R (R Z2159 u44 44) u46 46),(R Z7167 u44 44),(R (R Z2159 u44 44) u46 46),(R (R Z2159 u44 44) u46 46)⟩,Z3521,(R (R Z4910 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z5019 u106 106),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R (R Z942 u20 20) u27 27),Z6052,(R (R Z942 u20 20) u27 27),(R (R Z942 u20 20) u27 27)⟩,⟨(R Z2316 u46 46),(R Z7491 u28 28),(R Z2316 u46 46),(R Z2316 u46 46)⟩,Z3619⟩,⟨⟨Z268,(R (R Z5181 u20 20) u84 84),Z268,Z268⟩,⟨(R u121 Z1279 121),Z6296,(R u121 Z1279 121),(R u121 Z1279 121)⟩,Z2649,Z3877⟩,⟨⟨Z456,(R Z5561 u109 109),Z456,Z456⟩,⟨(R u1 Z1674 1),Z6632,(R u1 Z1674 1),(R u1 Z1674 1)⟩,(R u57 Z3020 57),(R Z4263 u90 90)⟩,⟨⟨(R u7 Z713 7),(R (R Z5819 u109 109) u117 117),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1876,Z6886,Z1876,Z1876⟩,Z3326,(R Z4734 u76 76)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R (R (R Z5078 u20 20) u84 84) u90 90) u106 106),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1070,(R Z6126 u24 24),Z1070,Z1070⟩,⟨Z2435,(R (R Z7690 u24 24) u28 28),Z2435,Z2435⟩,Z3670⟩,⟨⟨(R (R u7 Z317 7) u39 39),(R Z5286 u109 109),(R (R u7 Z317 7) u39 39),(R (R u7 Z317 7) u39 39)⟩,⟨(R u91 Z1427 91),Z6376,(R u91 Z1427 91),(R u91 Z1427 91)⟩,(R u55 Z2732 55),(R Z4006 u76 76)⟩,⟨⟨(R Z519 u27 27),Z5691,(R Z519 u27 27),(R Z519 u27 27)⟩,⟨Z1726,(R Z6739 u95 95),Z1726,Z1726⟩,Z3105,(R Z4387 u107 107)⟩,⟨⟨Z770,Z5862,Z770,Z770⟩,⟨(R u40 Z1937 40),Z6929,(R u40 Z1937 40),(R u40 Z1937 40)⟩,Z3388,(R (R (R Z4763 u20 20) u76 76) u84 84)⟩⟩,⟨⟨⟨Z87,(R (R Z5120 u20 20) u84 84),Z87,Z87⟩,⟨Z1115,Z6172,Z1115,Z1115⟩,(R Z2504 u104 104),Z3739⟩,⟨⟨Z334,(R (R (R Z5378 u90 90) u106 106) u117 117),Z334,Z334⟩,⟨Z1498,(R Z6452 u24 24),Z1498,Z1498⟩,(R u57 Z2939 57),(R Z4083 u106 106)⟩,⟨⟨Z625,Z5741,Z625,Z625⟩,⟨Z1773,Z6786,Z1773,Z1773⟩,(R u126 Z3199 126),(R (R Z4559 u106 106) u109 109)⟩,⟨⟨(R Z809 u76 76),Z5959,(R Z809 u76 76),(R Z809 u76 76)⟩,⟨(R u56 (R u40 Z2042 40) 56),Z7088,(R u56 (R u40 Z2042 40) 56),(R u56 (R u40 Z2042 40) 56)⟩,Z3469,(R (R (R Z4868 u76 76) u107 107) u109 109)⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),(R (R (R (R Z5153 u20 20) u84 84) u106 106) u117 117),(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨(R u71 Z1158 71),(R Z6218 u44 44),(R u71 Z1158 71),(R u71 Z1158 71)⟩,Z2599,Z3823⟩,⟨⟨(R u1 Z392 1),(R Z5406 u90 90),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R Z6518 u24 24) u44 44),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,(R u121 Z2956 121),(R (R Z4166 u20 20) u84 84)⟩,⟨⟨Z680,(R Z5777 u106 106),Z680,Z680⟩,⟨(R u40 Z1831 40),(R Z6841 u28 28),(R u40 Z1831 40),(R u40 Z1831 40)⟩,(R Z3234 u64 64),(R Z4627 u109 109)⟩,⟨⟨(R u65 Z856 65),Z6004,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z2202,(R Z7200 u52 52),Z2202,Z2202⟩,Z3531,(R Z4921 u90 90)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p22897 ok22897)
