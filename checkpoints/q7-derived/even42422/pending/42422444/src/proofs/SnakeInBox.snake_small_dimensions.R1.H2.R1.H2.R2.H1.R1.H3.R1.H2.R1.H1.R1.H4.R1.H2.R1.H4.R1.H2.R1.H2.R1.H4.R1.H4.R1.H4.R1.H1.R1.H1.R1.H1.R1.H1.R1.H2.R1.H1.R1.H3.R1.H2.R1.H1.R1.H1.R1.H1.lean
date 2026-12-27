import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1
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
private def s33077 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3539307) (lf 1044942877501489220) (lf 155653)) (node (lf 106113677893777) (lf 119852807929908) (lf 106113677893777) (lf 106113677893777)) (node (lf 98531217821735768226848774) (lf 1103489671985922086) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 136904835916005) (lf 891813890684928012) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 352267) (lf 94565113888779) (lf 352267) (lf 352267)) (node (lf 90068884532267570048622602) (lf 123158993305676) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 121510062301387) (lf 138002669486142) (lf 121510062301387) (lf 121510062301387)) (node (lf 958565) (lf 972886381095862292) (lf 958565) (lf 958565))) (node (node (lf 5570256915) (lf 1117018060974129252) (lf 5570256915) (lf 5570256915)) (node (lf 3959857203) (lf 1130507969201946632) (lf 3959857203) (lf 3959857203)) (node (lf 65427317907479) (lf 7453151213295266594824) (lf 65427317907479) (lf 65427317907479)) (node (lf 3449251) (lf 7453232287984164061210) (lf 3449251) (lf 3449251))) (node (node (lf 8043492070650799079562) (lf 1026930672914726952) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 12819325087) (lf 1130511268676403222) (lf 12819325087) (lf 12819325087)) (node (lf 7181475939) (lf 972885280778911752) (lf 7181475939) (lf 7181475939)) (node (lf 3440955) (lf 882802294994272292) (lf 3440955) (lf 3440955)))) (node (node (node (lf 1204363) (lf 3473785) (lf 891820490707484740) (lf 1204363)) (node (lf 11476983971) (lf 16643981364) (lf 11476983971) (lf 11476983971)) (node (lf 1477237857281687620) (lf 1130512369530224682) (lf 1477237857281687620) (lf 1477237857281687620)) (node (lf 15906480301) (lf 1044949472155336716) (lf 15906480301) (lf 15906480301))) (node (node (lf 95118293049477) (lf 12483354682) (lf 95118293049477) (lf 95118293049477)) (node (lf 164929764360204) (lf 868436) (lf 164929764360204) (lf 164929764360204)) (node (lf 8707800064226900869260) (lf 138002669551686) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 206716307144808) (lf 7010456384819777716246) (lf 206716307144808) (lf 206716307144808))) (node (node (lf 1252017190627065862) (lf 774704900767809564) (lf 1252017190627065862) (lf 1252017190627065862)) (node (lf 12819259543) (lf 1130488178260787212) (lf 12819259543) (lf 12819259543)) (node (lf 122610245001371) (lf 5903651732698609958920) (lf 122610245001371) (lf 122610245001371)) (node (lf 3244303) (lf 936857584479551514) (lf 3244303) (lf 3244303))) (node (node (lf 103914386186381) (lf 1026943867054456872) (lf 103914386186381) (lf 103914386186381)) (node (lf 141300197630113) (lf 1130512368456482842) (lf 141300197630113) (lf 141300197630113)) (node (lf 128108474179749) (lf 8781695088973470040072) (lf 128108474179749) (lf 128108474179749)) (node (lf 3162439) (lf 1044949473765949476) (lf 3162439) (lf 3162439)))) (node (node (node (lf 9463472261) (lf 9060401163) (lf 122059750834270) (lf 9463472261)) (node (lf 94569074278532) (lf 12483117114) (lf 94569074278532) (lf 94569074278532)) (node (lf 128106595131529) (lf 16443375792) (lf 128106595131529) (lf 128106595131529)) (node (lf 3014760) (lf 8560009907512451268628) (lf 3014760) (lf 3014760))) (node (node (lf 1302673) (lf 13422362635) (lf 1302673) (lf 1302673)) (node (lf 130303739076749) (lf 136354072559706) (lf 130303739076749) (lf 130303739076749)) (node (lf 14966972619) (lf 138003609157726) (lf 14966972619) (lf 14966972619)) (node (lf 2056379) (lf 114361021677590) (lf 2056379) (lf 2056379))) (node (node (lf 10805747849) (lf 8265042150715703230492) (lf 10805747849) (lf 10805747849)) (node (lf 34638576050203) (lf 138002669076492) (lf 34638576050203) (lf 34638576050203)) (node (lf 12913153249393756454942) (lf 828752500516749320) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3293467) (lf 101166882226208) (lf 3293467) (lf 3293467))) (node (node (lf 2080595991) (lf 109962706092076) (lf 2080595991) (lf 2080595991)) (node (lf 15235342531) (lf 1103490771094913056) (lf 15235342531) (lf 15235342531)) (node (lf 131407277777095) (lf 792721504742932492) (lf 131407277777095) (lf 131407277777095)) (node (lf 3391829) (lf 1044936279760633894) (lf 3391829) (lf 3391829)))) (node (node (node (lf 1122439) (lf 112155286634507) (lf 999913480042299466) (lf 1122439)) (node (lf 1035923583015338118) (lf 13422477384) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 99740291233317385855918090) (lf 13960151157) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 2007267) (lf 882802293920530452) (lf 2007267) (lf 2007267))) (node (node (lf 2214731785) (lf 136348770959446) (lf 2214731785) (lf 2214731785)) (node (lf 12819243183) (lf 1130480481410842632) (lf 12819243183) (lf 12819243183)) (node (lf 1008921229187940496) (lf 792710509358055432) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 9445858999802391134396) (lf 8191246163922941165590) (lf 9445858999802391134396) (lf 9445858999802391134396))) (node (node (lf 1269787) (lf 1116987273641295912) (lf 1269787) (lf 1269787)) (node (lf 12685107357) (lf 1130514567077117972) (lf 12685107357) (lf 12685107357)) (node (lf 123710025179345) (lf 891809492369981448) (lf 123710025179345) (lf 123710025179345)) (node (lf 3195179) (lf 936856485370560544) (lf 3195179) (lf 3195179))) (node (node (lf 8191210140627843104918) (lf 1026926274868150324) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 125907840344261) (lf 1130511269615927332) (lf 125907840344261) (lf 125907840344261)) (node (lf 1908841) (lf 8560036924712169029644) (lf 1908841) (lf 1908841)) (node (lf 3408225) (lf 1044936280029069354) (lf 3408225) (lf 3408225))))) (node (node (node (node (lf 548883) (lf 3441009) (lf 114362766721098) (lf 548883)) (node (lf 8265006124671624773776) (lf 119853881704500) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 127007486189767) (lf 1130514568285077542) (lf 127007486189767) (lf 127007486189767)) (node (lf 1117020816129425608) (lf 999900281742016524) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 1400971) (lf 105557411659787) (lf 1400971) (lf 1400971)) (node (lf 102816082649251) (lf 136353133035596) (lf 102816082649251) (lf 102816082649251)) (node (lf 130305886871749) (lf 1130534361105285182) (lf 130305886871749) (lf 130305886871749)) (node (lf 2007269) (lf 8191264177221939052564) (lf 2007269) (lf 2007269))) (node (node (lf 10403111059) (lf 15301959780) (lf 10403111059) (lf 10403111059)) (node (lf 12550824099) (lf 1130512367248523272) (lf 12550824099) (lf 12550824099)) (node (lf 136904298930377) (lf 8559955857719852957704) (lf 136904298930377) (lf 136904298930377)) (node (lf 3227913) (lf 936842191316533274) (lf 3227913) (lf 3227913))) (node (node (lf 1286173) (lf 1026932871938015272) (lf 1286173) (lf 1286173)) (node (lf 175926223028256) (lf 1130525562327777302) (lf 175926223028256) (lf 175926223028256)) (node (lf 15369789603) (lf 972886380290555912) (lf 15369789603) (lf 15369789603)) (node (lf 3244351) (lf 118759068303396) (lf 3244351) (lf 3244351)))) (node (node (node (lf 1597587) (lf 3219847) (lf 999906881764573252) (lf 1597587)) (node (lf 15235113123) (lf 918836585679126586) (lf 15235113123) (lf 15235113123)) (node (lf 128106595147973) (lf 138003206193194) (lf 128106595147973) (lf 128106595147973)) (node (lf 7449960527) (lf 7305586274501646270484) (lf 7449960527) (lf 7449960527))) (node (node (lf 6346382602072256233604) (lf 105562176667712) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 130304007577771) (lf 14630469718) (lf 130304007577771) (lf 130304007577771)) (node (lf 1695823) (lf 1103509465343000646) (lf 1695823) (lf 1695823)) (node (lf 141303956185305) (lf 7010483406417541988374) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 1237139) (lf 1116978477548240924) (lf 1237139) (lf 1237139)) (node (lf 855785096216887446) (lf 747674512212148236) (lf 855785096216887446) (lf 855785096216887446)) (node (lf 9224371956933029609626) (lf 7453178234893030866952) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3195157) (lf 792723705108398112) (lf 3195157) (lf 3195157))) (node (node (lf 121506572181645) (lf 15301640232) (lf 121506572181645) (lf 121506572181645)) (node (lf 9445602264933327044768) (lf 1130525562596212762) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 9003056068993060733092) (lf 936830095748923404) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3342663) (lf 891809494383247398) (lf 3342663) (lf 3342663)))) (node (node (node (lf 10000375941) (lf 918820094950866972) (lf 127557845844072) (lf 10000375941)) (node (lf 1026915284114751620) (lf 12885590080) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 128107668906121) (lf 16846094512) (lf 128107668906121) (lf 128107668906121)) (node (lf 974947) (lf 6272640663966070390804) (lf 974947) (lf 974947))) (node (node (lf 1433739) (lf 1117004867103031372) (lf 1433739) (lf 1433739)) (node (lf 8707709976289488486540) (lf 136354475212896) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 16040845519) (lf 134705745428584) (lf 16040845519) (lf 16040845519)) (node (lf 2056413) (lf 882806692101259286) (lf 2056413) (lf 2056413))) (node (node (lf 14563844233) (lf 10469670940) (lf 14563844233) (lf 14563844233)) (node (lf 103916399583387) (lf 1130534357749841932) (lf 103916399583387) (lf 103916399583387)) (node (lf 123160269373646) (lf 792724803009429512) (lf 123160269373646) (lf 123160269373646)) (node (lf 3522845) (lf 114361021759520) (lf 3522845) (lf 3522845))) (node (node (lf 6375596055) (lf 11543412780) (lf 6375596055) (lf 6375596055)) (node (lf 1613893) (lf 1130525562998865952) (lf 1613893) (lf 1613893)) (node (lf 128108608413863) (lf 6125057699778824273932) (lf 128108608413863) (lf 128108608413863)) (node (lf 3539285) (lf 936857585284857894) (lf 3539285) (lf 3539285)))) (node (node (node (lf 1122313) (lf 119855827861544) (lf 130856380924014) (lf 1122313)) (node (lf 57727112224777) (lf 8486529204579442917448) (lf 57727112224777) (lf 57727112224777)) (node (lf 120410416439491) (lf 16443441336) (lf 120410416439491) (lf 120410416439491)) (node (lf 2023651) (lf 1044931880506163220) (lf 2023651) (lf 2023651))) (node (node (lf 14026940557) (lf 119853881704455) (lf 14026940557) (lf 14026940557)) (node (lf 16040452267) (lf 1130485978969063432) (lf 16040452267) (lf 16040452267)) (node (lf 6107619411) (lf 7453115184498247565320) (lf 6107619411) (lf 6107619411)) (node (lf 141303889002688) (lf 8560289131788860375062) (lf 141303889002688) (lf 141303889002688))) (node (node (lf 50031738724379) (lf 125351036878888) (lf 50031738724379) (lf 50031738724379)) (node (lf 864795044787617948) (lf 1130534358286712852) (lf 864795044787617948) (lf 864795044787617948)) (node (lf 123710025113761) (lf 1044931879700856840) (lf 123710025113761) (lf 123710025113761)) (node (lf 3440941) (lf 8560181050895361425440) (lf 3440941) (lf 3440941))) (node (node (lf 10625756950164884652048) (lf 1026930672914726964) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 1026932878649893058) (lf 134704134389796) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 8121032807) (lf 972870987395973132) (lf 8121032807) (lf 8121032807)) (node (lf 3375461) (lf 107764488994884) (lf 3375461) (lf 3375461))))) (node (node (node (node (lf 1138821) (lf 3391859) (lf 130855843790958) (lf 1138821)) (node (lf 3422855203) (lf 123152416636980) (lf 3422855203) (lf 3422855203)) (node (lf 1035937878814244998) (lf 138003206160422) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 136355080093896) (lf 936856484028383244) (lf 136355080093896) (lf 136355080093896))) (node (node (lf 80999653353768227677749252) (lf 136348770959412) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 837764100167843978) (lf 1008926169741606996) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 130306155323589) (lf 134704671522884) (lf 130306155323589) (lf 130306155323589)) (node (lf 7986798679) (lf 1044949472692207636) (lf 7986798679) (lf 7986798679))) (node (node (lf 1220629) (lf 15436177510) (lf 1220629) (lf 1220629)) (node (lf 11363716796102272647188) (lf 138002669043720) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 136354476007624) (lf 792716006916276232) (lf 136354476007624) (lf 136354476007624)) (node (lf 3178765) (lf 118759068221466) (lf 3178765) (lf 3178765))) (node (node (lf 18143888187405) (lf 136347495596072) (lf 18143888187405) (lf 18143888187405)) (node (lf 106115691389105) (lf 1130493676758532122) (lf 106115691389105) (lf 106115691389105)) (node (lf 13134604255219359170628) (lf 8191264170624869285896) (lf 13134604255219359170628) (lf 13134604255219359170628)) (node (lf 3408193) (lf 891813892295540772) (lf 3408193) (lf 3408193)))) (node (node (node (lf 1409359877) (lf 3441021) (lf 114362498351174) (lf 1409359877)) (node (lf 29140078338083) (lf 12482953274) (lf 29140078338083) (lf 29140078338083)) (node (lf 114912455614601) (lf 1130534359763107882) (lf 114912455614601) (lf 114912455614601)) (node (lf 16040902830) (lf 7305604288900155785236) (lf 16040902830) (lf 16040902830))) (node (node (lf 7527046286980775231620) (lf 12885426187) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 103915460059277) (lf 16643981398) (lf 103915460059277) (lf 103915460059277)) (node (lf 6375989319) (lf 138002669584458) (lf 6375989319) (lf 6375989319)) (node (lf 9445854497302812360888) (lf 792723704437309462) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 12416376981) (lf 85767544537116) (lf 12416376981) (lf 12416376981)) (node (lf 1107989974287171734) (lf 138001058463756) (lf 1107989974287171734) (lf 1107989974287171734)) (node (lf 14832853197) (lf 828750301493461000) (lf 14832853197) (lf 14832853197)) (node (lf 3227927) (lf 792724804620042272) (lf 3227927) (lf 3227927))) (node (node (lf 8117414157133615939724) (lf 16643981352) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 5033730115) (lf 1130494776672829472) (lf 5033730115) (lf 5033730115)) (node (lf 57731273482311) (lf 936831195260567564) (lf 57731273482311) (lf 57731273482311)) (node (lf 3195211) (lf 1071953479478394918) (lf 3195211) (lf 3195211)))) (node (node (node (lf 13221666949) (lf 1035913685531148316) (lf 972886384317087812) (lf 13221666949)) (node (lf 10846892702916925472774) (lf 9150611986836148224064) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 1663051) (lf 138004682637422) (lf 1663051) (lf 1663051)) (node (lf 1007699) (lf 7453232284685629177876) (lf 1007699) (lf 1007699))) (node (node (lf 1695879) (lf 136348770959444) (lf 1695879) (lf 1695879)) (node (lf 3154468903) (lf 136354743648356) (lf 3154468903) (lf 3154468903)) (node (lf 123709085556937) (lf 1103512766159634536) (lf 123709085556937) (lf 123709085556937)) (node (lf 2105565) (lf 118759605059606) (lf 2105565) (lf 2105565))) (node (node (lf 14564139169) (lf 1026906484061798428) (lf 14564139169) (lf 14564139169)) (node (lf 102816351084699) (lf 1103472078591655956) (lf 102816351084699) (lf 102816351084699)) (node (lf 123160269275294) (lf 792727002032717832) (lf 123160269275294) (lf 123160269275294)) (node (lf 3277089) (lf 882806692772347936) (lf 3277089) (lf 3277089))) (node (node (lf 12819112095) (lf 119858310889516) (lf 12819112095) (lf 12819112095)) (node (lf 55530505183301) (lf 1130496975964553252) (lf 55530505183301) (lf 55530505183301)) (node (lf 135805726941383) (lf 792724803277864972) (lf 135805726941383) (lf 135805726941383)) (node (lf 3391835) (lf 8560289140584953397286) (lf 3391835) (lf 3391835)))) (node (node (node (lf 9740205138888510980100) (lf 9329000488) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 1400875) (lf 126457259802696) (lf 1400875) (lf 1400875)) (node (lf 981896882577490058) (lf 138003608961118) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 2056403) (lf 114361558532116) (lf 2056403) (lf 2056403))) (node (node (lf 11879587985) (lf 14630469643) (lf 11879587985) (lf 11879587985)) (node (lf 106114751783085) (lf 1130493675550572552) (lf 106114751783085) (lf 106114751783085)) (node (lf 1531287650685304900) (lf 5534689829625983565832) (lf 1531287650685304900) (lf 1531287650685304900)) (node (lf 3219847) (lf 6125057707475405668378) (lf 3219847) (lf 3219847))) (node (node (lf 85232590831888008332066826) (lf 981886979388424232) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 11732417495893935505438) (lf 1130493676490096662) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 141302345441489) (lf 891813890416492552) (lf 141302345441489) (lf 141302345441489)) (node (lf 3375413) (lf 1044949473497514016) (lf 3375413) (lf 3375413))) (node (node (lf 10805829789) (lf 981896874993221684) (lf 10805829789) (lf 10805829789)) (node (lf 1026932878448541828) (lf 1130534359360454692) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 7047258185) (lf 882802293383659532) (lf 7047258185) (lf 7047258185)) (node (lf 3506533) (lf 14497022128) (lf 3506533) (lf 3506533))))) (node (node (node (node (lf 1138823) (lf 3375481) (lf 882809992917844030) (lf 1138823)) (node (lf 6644097059) (lf 15301640244) (lf 6644097059) (lf 6644097059)) (node (lf 57729259987013) (lf 138000521838634) (lf 57729259987013) (lf 57729259987013)) (node (lf 13355992209000575549482) (lf 8560181039900245147660) (lf 13355992209000575549482) (lf 13355992209000575549482))) (node (node (lf 112709673787525) (lf 981886982408585274) (lf 112709673787525) (lf 112709673787525)) (node (lf 1351104630041640972) (lf 1117018059967332436) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 121509793800333) (lf 1130531062973005892) (lf 121509793800333) (lf 121509793800333)) (node (lf 2039929) (lf 8560289130689348747284) (lf 2039929) (lf 2039929))) (node (node (lf 10537312403) (lf 868363) (lf 10537312403) (lf 10537312403)) (node (lf 12819308695) (lf 1103509461182251016) (lf 12819308695) (lf 12819308695)) (node (lf 12765696389844703002698) (lf 936831194992132104) (lf 12765696389844703002698) (lf 12765696389844703002698)) (node (lf 3293453) (lf 999900282681540634) (lf 3293453) (lf 3293453))) (node (node (lf 88521223397517) (lf 704552) (lf 88521223397517) (lf 88521223397517)) (node (lf 106115557171377) (lf 138001058578458) (lf 106115557171377) (lf 106115557171377)) (node (lf 128108474425509) (lf 999917873659625480) (lf 128108474425509) (lf 128108474425509)) (node (lf 3522881) (lf 8560172045895129923620) (lf 3522881) (lf 3522881)))) (node (node (node (lf 2483134469) (lf 3383707) (lf 1071965575314260038) (lf 2483134469)) (node (lf 55528894341157) (lf 123157785346106) (lf 55528894341157) (lf 55528894341157)) (node (lf 119311039013061) (lf 134703329181764) (lf 119311039013061) (lf 119311039013061)) (node (lf 131407076245678) (lf 828750302298767380) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 647215) (lf 1026930675263766600) (lf 647215) (lf 647215)) (node (lf 130304007577765) (lf 1035947768177016922) (lf 130304007577765) (lf 130304007577765)) (node (lf 14027448519) (lf 1130534361910591562) (lf 14027448519) (lf 14027448519)) (node (lf 1007723) (lf 936839992024809494) (lf 1007723) (lf 1007723))) (node (node (lf 14563942551) (lf 837755299711893532) (lf 14563942551) (lf 14563942551)) (node (lf 2039993) (lf 891789700288266252) (lf 2039993) (lf 2039993)) (node (lf 14832738461) (lf 8560009900915381501960) (lf 14832738461) (lf 14832738461)) (node (lf 3162395) (lf 7453232291282698944544) (lf 3162395) (lf 3162395))) (node (node (lf 2214846491) (lf 1116987273641361452) (lf 2214846491) (lf 2214846491)) (node (lf 14161584323) (lf 138001058627616) (lf 14161584323) (lf 14161584323)) (node (lf 61029808136231) (lf 828747003226963980) (lf 61029808136231) (lf 61029808136231)) (node (lf 3375437) (lf 909828290939273254) (lf 3375437) (lf 3375437)))) (node (node (node (lf 73735) (lf 10469212171) (lf 8781650085962545086532) (lf 73735)) (node (lf 10847144907794593103878) (lf 1026930672914825288) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 58829979639883) (lf 134703463465030) (lf 58829979639883) (lf 58829979639883)) (node (lf 679987) (lf 792727002838024212) (lf 679987) (lf 679987))) (node (node (lf 7600842271574581133446) (lf 123154362794070) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 7449468967) (lf 137999850315814) (lf 7449468967) (lf 7449468967)) (node (lf 8265082710607389065360) (lf 5682227753418909384712) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 2007229) (lf 972885281718435862) (lf 2007229) (lf 2007229))) (node (node (lf 972878685320429716) (lf 126454307012636) (lf 972878685320429716) (lf 972878685320429716)) (node (lf 9224218816401005428890) (lf 1130507970007253012) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 193520556818464) (lf 8191120055436793167880) (lf 193520556818464) (lf 193520556818464)) (node (lf 3260711) (lf 1044936279357980704) (lf 3260711) (lf 3260711))) (node (node (lf 14966579355) (lf 125355869110316) (lf 14966579355) (lf 14966579355)) (node (lf 97926681079912863791333380) (lf 101166076616740) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 9076870068535266394278) (lf 7305658327697637818380) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3277151) (lf 891809494651682858) (lf 3277151) (lf 3277151)))) (node (node (node (lf 900799099506311300) (lf 1138728) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 58827831894059) (lf 1117004865827668044) (lf 58827831894059) (lf 58827831894059)) (node (lf 182524098199620) (lf 138004682702958) (lf 182524098199620) (lf 182524098199620)) (node (lf 1728691) (lf 972885281584218132) (lf 1728691) (lf 1728691))) (node (node (lf 1543675923) (lf 15033171979) (lf 1543675923) (lf 1543675923)) (node (lf 97318457409680) (lf 134701986676744) (lf 97318457409680) (lf 97318457409680)) (node (lf 52232641470535) (lf 828743704423596040) (lf 52232641470535) (lf 52232641470535)) (node (lf 3285391) (lf 792724804217389082) (lf 3285391) (lf 3285391))) (node (node (lf 102814874558611) (lf 1116998268757737512) (lf 102814874558611) (lf 102814874558611)) (node (lf 12953575611) (lf 134702523662358) (lf 12953575611) (lf 12953575611)) (node (lf 9445746397716005191840) (lf 999900281473581064) (lf 9445746397716005191840) (lf 9445746397716005191840)) (node (lf 3506485) (lf 936839992964333604) (lf 3506485) (lf 3506485))) (node (node (lf 15100813471) (lf 13690830900) (lf 15100813471) (lf 15100813471)) (node (lf 56629748359235) (lf 134702523793446) (lf 56629748359235) (lf 56629748359235)) (node (lf 8121032745) (lf 999895883695505420) (lf 8121032745) (lf 8121032745)) (node (lf 3359083) (lf 118760007925822) (lf 3359083) (lf 3359083)))))) (node (node (node (node (node (lf 286725) (lf 3285391) (lf 114362498285638) (lf 286725)) (node (lf 123705863938193) (lf 123151745466420) (lf 123705863938193) (lf 123705863938193)) (node (lf 98531217821735768159698950) (lf 1130511269750145062) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 128108608659657) (lf 909828289194442764) (lf 128108608659657) (lf 128108608659657))) (node (node (lf 614411) (lf 1116987274916986924) (lf 614411) (lf 614411)) (node (lf 90068884532267569981440010) (lf 9150611993433217990732) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 130306155323595) (lf 138003206357054) (lf 130306155323595) (lf 130306155323595)) (node (lf 958549) (lf 8191246162823429537812) (lf 958549) (lf 958549))) (node (node (lf 10403094675) (lf 1117018061242564708) (lf 10403094675) (lf 10403094675)) (node (lf 1532083) (lf 1103489669972656136) (lf 1532083) (lf 1532083)) (node (lf 65426780905495) (lf 936830095480487944) (lf 65426780905495) (lf 65426780905495)) (node (lf 3482023) (lf 936839992293244954) (lf 3482023) (lf 3482023))) (node (node (lf 8043618172539944263818) (lf 1117002666804314152) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 864796144299262110) (lf 1130512368188047382) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 7181492323) (lf 8560172030501967134728) (lf 7181492323) (lf 7181492323)) (node (lf 3473723) (lf 891809494249029668) (lf 3473723) (lf 3473723)))) (node (node (node (lf 1335435) (lf 3506553) (lf 909834889216999492) (lf 1335435)) (node (lf 12013854883) (lf 8043681238323460374586) (lf 12013854883) (lf 12013854883)) (node (lf 1477237857281671176) (lf 1130514568553513002) (lf 1477237857281671176) (lf 1477237857281671176)) (node (lf 130307430383788) (lf 1071971069919608844) (lf 130307430383788) (lf 130307430383788))) (node (node (lf 112710479093893) (lf 12482723851) (lf 112710479093893) (lf 112710479093893)) (node (lf 97318390292645) (lf 16643981396) (lf 97318390292645) (lf 97318390292645)) (node (lf 8707854109071898132620) (lf 134704671539270) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 141303956300009) (lf 7305604289999667413014) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 10256777031044682629126) (lf 85767544438812) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 12013854871) (lf 1130491476795719692) (lf 12013854871) (lf 12013854871)) (node (lf 120410684874907) (lf 6051225685288554807304) (lf 120410684874907) (lf 120410684874907)) (node (lf 3260687) (lf 972886381498515482) (lf 3260687) (lf 3260687))) (node (node (lf 121506572230797) (lf 15033172008) (lf 121506572230797) (lf 121506572230797)) (node (lf 7121298999747529801888) (lf 1130514567479771162) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 130307497435301) (lf 792714907673067532) (lf 130307497435301) (lf 130307497435301)) (node (lf 3211591) (lf 792727004045983782) (lf 3211591) (lf 3211591)))) (node (node (node (lf 10000343173) (lf 774704907143184412) (lf 127557308973160) (lf 10000343173)) (node (lf 125355869642914) (lf 136351925076026) (lf 125355869642914) (lf 125355869642914)) (node (lf 128107668971721) (lf 16846028976) (lf 128107668971721) (lf 128107668971721)) (node (lf 958563) (lf 792723704303091732) (lf 958563) (lf 958563))) (node (node (lf 1433745) (lf 112159246417996) (lf 1433745) (lf 1433745)) (node (lf 6936768500368374268044) (lf 1026943867457142880) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 16040714443) (lf 134705745363048) (lf 16040714443) (lf 16040714443)) (node (lf 25502367860) (lf 118759068188694) (lf 25502367860) (lf 25502367860))) (node (node (lf 12416458901) (lf 109961632350236) (lf 12416458901) (lf 12416458901)) (node (lf 11585104751532957909018) (lf 134704671064076) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 12913148743045081579550) (lf 7305649318299359805448) (lf 12913148743045081579550) (lf 12913148743045081579550)) (node (lf 3326235) (lf 855780696961564704) (lf 3326235) (lf 3326235))) (node (node (lf 4228112411) (lf 8412634126500250615852) (lf 4228112411) (lf 4228112411)) (node (lf 14161633475) (lf 1130512368859136032) (lf 14161633475) (lf 14161633475)) (node (lf 131407277777063) (lf 828750301761896460) (lf 131407277777063) (lf 131407277777063)) (node (lf 3424597) (lf 1071957877524906022) (lf 3424597) (lf 3424597)))) (node (node (node (lf 1237127) (lf 9060384808) (lf 1044949476316086346) (lf 1237127)) (node (lf 22542605918217) (lf 981894677043822664) (lf 22542605918217) (lf 22542605918217)) (node (lf 99740291233317385788735498) (lf 16443375800) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 2007251) (lf 891809493175287828) (lf 2007251) (lf 2007251))) (node (node (lf 9731940489) (lf 1106006) (lf 9731940489) (lf 9731940489)) (node (lf 16040468655) (lf 1103463281693196296) (lf 16040468655) (lf 16040468655)) (node (lf 1728595) (lf 828739306377019400) (lf 1728595) (lf 1728595)) (node (lf 17249018081) (lf 936859783234404374) (lf 17249018081) (lf 17249018081))) (node (node (lf 32437673631771) (lf 11543085096) (lf 32437673631771) (lf 32437673631771)) (node (lf 12953559213) (lf 1130525562193559572) (lf 12953559213) (lf 12953559213)) (node (lf 141302345490649) (lf 909823890879496200) (lf 141302345490649) (lf 141302345490649)) (node (lf 3244331) (lf 8560172043696106668064) (lf 3244331) (lf 3244331))) (node (node (lf 1318945) (lf 1116998268757737524) (lf 1318945) (lf 1318945)) (node (lf 112713432342661) (lf 1103490771363348516) (lf 112713432342661) (lf 112713432342661)) (node (lf 7047274597) (lf 792727002301153292) (lf 7047274597) (lf 7047274597)) (node (lf 3440993) (lf 936857585553293354) (lf 3440993) (lf 3440993))))) (node (node (node (node (lf 548899) (lf 3457393) (lf 14497218736) (lf 548899)) (node (lf 1335331) (lf 1117012562409111604) (lf 1335331) (lf 1335331)) (node (lf 127007486173379) (lf 134704134406182) (lf 127007486173379) (lf 127007486173379)) (node (lf 136355080093924) (lf 1044936278015803404) (lf 136355080093924) (lf 136355080093924))) (node (node (lf 1663115) (lf 109960223064116) (lf 1663115) (lf 1663115)) (node (lf 6862972516324592599178) (lf 123151745466452) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 112713566560397) (lf 1103490773510832196) (lf 112713566560397) (lf 112713566560397)) (node (lf 2023543) (lf 8560199058696801173524) (lf 2023543) (lf 2023543))) (node (node (lf 14161207443) (lf 1117019160754192486) (lf 14161207443) (lf 14161207443)) (node (lf 12550824083) (lf 1103492968507588616) (lf 12550824083) (lf 12550824083)) (node (lf 15101272265) (lf 8781316786604770230280) (lf 15101272265) (lf 15101272265)) (node (lf 3260681) (lf 8781415875692177211418) (lf 3260681) (lf 3260681))) (node (node (lf 18143888236565) (lf 1117004865827602472) (lf 18143888236565) (lf 18143888236565)) (node (lf 175926223028256) (lf 1103509462121775126) (lf 175926223028256) (lf 175926223028256)) (node (lf 15504007363) (lf 8781541966586139164680) (lf 15504007363) (lf 15504007363)) (node (lf 3277119) (lf 1044931881579905060) (lf 3277119) (lf 3277119)))) (node (node (node (lf 1597603) (lf 3375485) (lf 1044942878038360132) (lf 1597603)) (node (lf 8338730055520019054755) (lf 102261695610938) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 110514274869385) (lf 1130525563669954602) (lf 110514274869385) (lf 110514274869385)) (node (lf 7449927727) (lf 936831195797438484) (lf 7449927727) (lf 7449927727))) (node (node (lf 7526974222789667537028) (lf 105558888153099) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 103915460059301) (lf 15301640278) (lf 103915460059301) (lf 103915460059301)) (node (lf 5302214727) (lf 1130531063107223622) (lf 5302214727) (lf 5302214727)) (node (lf 141303956054201) (lf 7305631311597431685142) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 1302679) (lf 10469310492) (lf 1302679) (lf 1302679)) (node (lf 1107989974287270054) (lf 1130494775330652172) (lf 1107989974287270054) (lf 1107989974287270054)) (node (lf 9224362949183415074970) (lf 972862191034384392) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3227925) (lf 7305649331493499338784) (lf 3227925) (lf 3227925))) (node (node (lf 6936696433977169445004) (lf 1117019159478976552) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 9445602263833815416992) (lf 1130534358689366042) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 9003074083391570215076) (lf 8191020978444014092300) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3408201) (lf 114361021808678) (lf 3408201) (lf 3408201)))) (node (node (node (lf 11074117765) (lf 85770967351324) (lf 130856380727406) (lf 11074117765)) (node (lf 125355869642884) (lf 119859653066816) (lf 125355869642884) (lf 125355869642884)) (node (lf 7969930299079227113608) (lf 138003608895582) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 974931) (lf 792724803814735892) (lf 974931) (lf 974931))) (node (node (lf 1695883) (lf 13690830859) (lf 1695883) (lf 1695883)) (node (lf 8707709974640019669132) (lf 9150621013826612281444) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 114912858317001) (lf 138004682965102) (lf 114912858317001) (lf 114912858317001)) (node (lf 2056381) (lf 891813891356016662) (lf 2056381) (lf 2056381))) (node (node (lf 14564139157) (lf 8486484144393913319452) (lf 14564139157) (lf 14564139157)) (node (lf 105015911276715) (lf 1130485979774369812) (lf 105015911276715) (lf 105015911276715)) (node (lf 1008928926708908190) (lf 828753600028393480) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3178785) (lf 118759068270624) (lf 3178785) (lf 3178785))) (node (node (lf 6375858207) (lf 1116987273641639980) (lf 6375858207) (lf 6375858207)) (node (lf 42336097181763) (lf 1103509462792863776) (lf 42336097181763) (lf 42336097181763)) (node (lf 131407143526599) (lf 792723703766220812) (lf 131407143526599) (lf 131407143526599)) (node (lf 3359063) (lf 972886382303821862) (lf 3359063) (lf 3359063)))) (node (node (node (lf 40134925950981) (lf 123154362794024) (lf 40134925950981) (lf 40134925950981)) (node (lf 1333122667058085924) (lf 9150611991234194735176) (lf 1333122667058085924) (lf 1333122667058085924)) (node (lf 8043708269824413548682) (lf 14497022075) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 2023635) (lf 1071953478270435348) (lf 2023635) (lf 2023635))) (node (node (lf 10805715081) (lf 119856096428122) (lf 10805715081) (lf 10805715081)) (node (lf 12819226791) (lf 1130488177992351752) (lf 12819226791) (lf 12819226791)) (node (lf 14698569923) (lf 936825697433911304) (lf 14698569923) (lf 14698569923)) (node (lf 3162371) (lf 828750302701420570) (lf 3162371) (lf 3162371))) (node (node (lf 50031738740763) (lf 126450682724392) (lf 50031738740763) (lf 50031738740763)) (node (lf 1564735) (lf 1130488178931875862) (lf 1564735) (lf 1564735)) (node (lf 141302345490593) (lf 1071953477465128968) (lf 141302345490593) (lf 141302345490593)) (node (lf 3457325) (lf 936859783905493024) (lf 3457325) (lf 3457325))) (node (node (lf 10625756967207516225564) (lf 109958276907060) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 918844288368394372) (lf 138002669273124) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 7047274569) (lf 8191120057635816423436) (lf 7047274569) (lf 7047274569)) (node (lf 3391845) (lf 108864000622662) (lf 3391845) (lf 3391845))))) (node (node (node (node (lf 1204357) (lf 3424627) (lf 122060287639646) (lf 1204357)) (node (lf 6644080675) (lf 1117015860944044084) (lf 6644080675) (lf 6644080675)) (node (lf 1035941177416278150) (lf 1130525563401519142) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 136355080077512) (lf 8560172032700990390284) (lf 136355080077512) (lf 136355080077512))) (node (node (lf 81000833945388945089052676) (lf 1105972) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 837765199679471754) (lf 14630469716) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 114912724033677) (lf 138003206406212) (lf 114912724033677) (lf 114912724033677)) (node (lf 16712130791) (lf 1071971070456479764) (lf 16712130791) (lf 16712130791))) (node (node (lf 46732801187861) (lf 136348502524010) (lf 46732801187861) (lf 46732801187861)) (node (lf 1387172460461588500) (lf 134704671031304) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 1794139) (lf 828744803935240200) (lf 1794139) (lf 1794139)) (node (lf 3195149) (lf 882806692369694746) (lf 3195149) (lf 3195149))) (node (node (lf 1279039888305635340) (lf 688168) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 106115691389089) (lf 1130494776270176282) (lf 106115691389089) (lf 106115691389089)) (node (lf 13134604255219359170596) (lf 118761215557640) (lf 13134604255219359170596) (lf 13134604255219359170596)) (node (lf 3440961) (lf 114361558663204) (lf 3440961) (lf 3440961)))) (node (node (node (lf 2483101701) (lf 3473789) (lf 118760544862278) (lf 2483101701)) (node (lf 29140078370853) (lf 8486484160886587736122) (lf 29140078370853) (lf 29140078370853)) (node (lf 128107668906183) (lf 12349472891) (lf 128107668906183) (lf 128107668906183)) (node (lf 131407076245678) (lf 936833394820726804) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 253969) (lf 918844284206678088) (lf 253969) (lf 253969)) (node (lf 130303739125901) (lf 1008926170412744794) (lf 130303739125901) (lf 130303739125901)) (node (lf 7449731143) (lf 138003206455370) (lf 7449731143) (lf 7449731143)) (node (lf 9445854497302812229816) (lf 828752501456273430) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 14563860629) (lf 1026906483658752028) (lf 14563860629) (lf 14563860629)) (node (lf 1107989973884518550) (lf 1130507969470382092) (lf 1107989973884518550) (lf 1107989973884518550)) (node (lf 14832853149) (lf 7231844327605877866504) (lf 14832853149) (lf 14832853149)) (node (lf 3277079) (lf 828753601639006240) (lf 3277079) (lf 3277079))) (node (node (lf 8117414155484147122316) (lf 94563637559340) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 5033746499) (lf 1130496975696117792) (lf 5033746499) (lf 5033746499)) (node (lf 61029942616135) (lf 8559964867118130970636) (lf 61029942616135) (lf 61029942616135)) (node (lf 3244363) (lf 855785095410728998) (lf 3244363) (lf 3244363)))) (node (node (node (lf 13221798021) (lf 1116978478555529244) (lf 118761216049220) (lf 13221798021)) (node (lf 88859811084653856798556166) (lf 136352327729216) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 50033081294923) (lf 138001461477438) (lf 50033081294923) (lf 50033081294923)) (node (lf 1007667) (lf 936839991890591764) (lf 1007667) (lf 1007667))) (node (node (lf 1433759) (lf 1106004) (lf 1433759) (lf 1433759)) (node (lf 4228243499) (lf 15435907174) (lf 4228243499) (lf 4228243499)) (node (lf 114912724066449) (lf 1130534363923857512) (lf 114912724066449) (lf 114912724066449)) (node (lf 2105533) (lf 999900282413105174) (lf 2105533) (lf 2105533))) (node (node (lf 14564139145) (lf 9150611967044938924060) (lf 14564139145) (lf 14564139145)) (node (lf 9224227824150620029098) (lf 1130496974890811412) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 122610177917086) (lf 828755799051681800) (lf 122610177917086) (lf 122610177917086)) (node (lf 3195173) (lf 891813892027105312) (lf 3195173) (lf 3195173))) (node (node (lf 14966595743) (lf 8412724198492798189612) (lf 14966595743) (lf 14966595743)) (node (lf 55531042054213) (lf 96768030105636) (lf 55531042054213) (lf 55531042054213)) (node (lf 131407143297191) (lf 828753600296828940) (lf 131407143297191) (lf 131407143297191)) (node (lf 3473755) (lf 8781650069469870669862) (lf 3473755) (lf 3473755)))) (node (node (node (lf 79791760605864921497911300) (lf 136348502523944) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 25841543503907) (lf 13422641224) (lf 25841543503907) (lf 25841543503907)) (node (lf 981897982089117834) (lf 134705745166440) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 2056371) (lf 8560145015501272629268) (lf 2056371) (lf 2056371))) (node (node (lf 14027071633) (lf 14630871130) (lf 14027071633) (lf 14027071633)) (node (lf 106114751766673) (lf 1103473177297993736) (lf 106114751766673) (lf 106114751766673)) (node (lf 1531287650685304852) (lf 5903624711100845686792) (lf 1531287650685304852) (lf 1531287650685304852)) (node (lf 3227907) (lf 792723704705744922) (lf 3227907) (lf 3227907))) (node (node (lf 85232590957989897477251082) (lf 102261695397928) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 11732417495893935505438) (lf 1130494776001740822) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 123709622460577) (lf 909828288926007304) (lf 123709622460577) (lf 123709622460577)) (node (lf 3391797) (lf 1071971071261786144) (lf 3391797) (lf 3391797))) (node (node (lf 106113677910173) (lf 1026932871938015284) (lf 106113677910173) (lf 106113677910173)) (node (lf 1026932878649892996) (lf 1130496976098770982) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 7047258153) (lf 891809492638416908) (lf 7047258153) (lf 7047258153)) (node (lf 3539301) (lf 122058140155998) (lf 3539301) (lf 3539301))))) (node (node (node (node (lf 1204359) (lf 3408249) (lf 891817192172601406) (lf 1204359)) (node (lf 11208532131) (lf 15435874356) (lf 11208532131) (lf 11208532131)) (node (lf 40136939708425) (lf 138001058709546) (lf 40136939708425) (lf 40136939708425)) (node (lf 13355992207350703931434) (lf 8191264172823892541452) (lf 13355992207350703931434) (lf 13355992207350703931434))) (node (node (lf 95118293082253) (lf 981886982677020730) (lf 95118293082253) (lf 95118293082253)) (node (lf 164929764409380) (lf 15301640276) (lf 164929764409380) (lf 164929764409380)) (node (lf 130305886822541) (lf 1130534361507938372) (lf 130305886822541) (lf 130305886822541)) (node (lf 1693419988264583272) (lf 8781650059574266019860) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 10537312389) (lf 16644104312) (lf 10537312389) (lf 10537312389)) (node (lf 12416508055) (lf 1130534357481406472) (lf 12416508055) (lf 12416508055)) (node (lf 12765696389844703002650) (lf 972859992011096072) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 3326221) (lf 1044936278955327514) (lf 3326221) (lf 3326221))) (node (node (lf 86322065875085) (lf 1035947767908483112) (lf 86322065875085) (lf 86322065875085)) (node (lf 106115557105825) (lf 1130507970409906202) (lf 106115557105825) (lf 106115557105825)) (node (lf 125909316706469) (lf 1044953869933412360) (lf 125909316706469) (lf 125909316706469)) (node (lf 3547567) (lf 936857585150640164) (lf 3547567) (lf 3547567)))) (node (node (node (lf 4630618117) (lf 85770966892555) (lf 114362766786634) (lf 4630618117)) (node (lf 88255274378863047984037892) (lf 9150611983537613340730) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 114912455598217) (lf 138001864065092) (lf 114912455598217) (lf 114912455598217)) (node (lf 24696963176) (lf 7305631310497920057364) (lf 24696963176) (lf 24696963176))) (node (node (lf 81605370723245044590002182) (lf 109960223342664) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 103915728511117) (lf 126458467762266) (lf 103915728511117) (lf 103915728511117)) (node (lf 14966989007) (lf 14497218683) (lf 14966989007) (lf 14966989007)) (node (lf 1007707) (lf 792727002972241942) (lf 1007707) (lf 1007707))) (node (node (lf 12416376969) (lf 9150422815860589019164) (lf 12416376969) (lf 12416376969)) (node (lf 16711688377) (lf 1130512367516958732) (lf 16711688377) (lf 16711688377)) (node (lf 1826911) (lf 6125057697579801018376) (lf 1826911) (lf 1826911)) (node (lf 3195163) (lf 936839992695898144) (lf 3195163) (lf 3195163))) (node (node (lf 2214846487) (lf 11543150636) (lf 2214846487) (lf 2214846487)) (node (lf 15235326147) (lf 1130507970812559392) (lf 15235326147) (lf 15235326147)) (node (lf 108203214782563847118798918) (lf 7305604284502109274124) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3457357) (lf 114361558679590) (lf 3457357) (lf 3457357)))) (node (node (node (lf 188423) (lf 94560953106443) (lf 118761216065606) (lf 188423)) (node (lf 11745419427) (lf 1117002666804412488) (lf 11745419427) (lf 11745419427)) (node (lf 58829979607107) (lf 108864000188486) (lf 58829979607107) (lf 58829979607107)) (node (lf 111830139851395718072385586) (lf 936842190913880084) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 1187857) (lf 125353386082390) (lf 1187857) (lf 1187857)) (node (lf 7449600047) (lf 138000118751274) (lf 7449600047) (lf 7449600047)) (node (lf 941365585509941392) (lf 5903588682303826657288) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 1941725) (lf 8560172038198548529174) (lf 1941725) (lf 1941725))) (node (node (lf 972878684649324680) (lf 10469851164) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 9224227823600260169882) (lf 1103489670777962516) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 23623114784) (lf 101166882029576) (lf 23623114784) (lf 23623114784)) (node (lf 3309863) (lf 7305766425083811184672) (lf 3309863) (lf 3309863))) (node (node (lf 12819095703) (lf 11543593004) (lf 12819095703) (lf 12819095703)) (node (lf 112713432342723) (lf 138001058660388) (lf 112713432342723) (lf 112713432342723)) (node (lf 9076843046387410583718) (lf 7453232280287582666764) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3318163) (lf 909823893161197610) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1138699) (lf 1008900880973791243) (lf 1138699) (lf 1138699)) (node (lf 58827831861283) (lf 13690896460) (lf 58827831861283) (lf 58827831861283)) (node (lf 182524098199564) (lf 1130511271360757822) (lf 182524098199564) (lf 182524098199564)) (node (lf 9224480056518695862450) (lf 8191237155624174780436) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 1812111379) (lf 15033524320) (lf 1812111379) (lf 1812111379)) (node (lf 864788446912544912) (lf 138000521560072) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 52232641470487) (lf 7010429355525432049672) (lf 52232641470487) (lf 52232641470487)) (node (lf 3293443) (lf 828753601236353050) (lf 3293443) (lf 3293443))) (node (node (lf 120407060603027) (lf 12885426216) (lf 120407060603027) (lf 120407060603027)) (node (lf 12953575599) (lf 138001058545686) (lf 12953575599) (lf 12953575599)) (node (lf 9445746397716005126304) (lf 1044936277747367944) (lf 9445746397716005126304) (lf 9445746397716005126304)) (node (lf 3522869) (lf 792727003911766052) (lf 3522869) (lf 3522869))) (node (node (lf 10805813393) (lf 125351037141044) (lf 10805813393) (lf 10805813393)) (node (lf 56630687899719) (lf 101166210834470) (lf 56630687899719) (lf 56630687899719)) (node (lf 7047028777) (lf 1044931879969292300) (lf 7047028777) (lf 7047028777)) (node (lf 3441003) (lf 114362364067908) (lf 3441003) (lf 3441003)))))) (node (node (node (node (node (lf 548869) (lf 3375473) (lf 118760544796742) (lf 548869)) (node (lf 123708011454621) (lf 704564) (lf 123708011454621) (lf 123708011454621)) (node (lf 113812943986883) (lf 1103490771497566246) (lf 113812943986883) (lf 113812943986883)) (node (lf 136904835915977) (lf 114361558466572) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 1155211) (lf 11543830572) (lf 1155211) (lf 1155211)) (node (lf 102816082665643) (lf 1117004865827848268) (lf 102816082665643) (lf 102816082665643)) (node (lf 114912724082829) (lf 1130525565012131902) (lf 114912724082829) (lf 114912724082829)) (node (lf 958517) (lf 8560181044298291658772) (lf 958517) (lf 958517))) (node (node (lf 12013707411) (lf 15301927012) (lf 12013707411) (lf 12013707411)) (node (lf 1466531) (lf 1130511267736879112) (lf 1466531) (lf 1466531)) (node (lf 12618104422856248672326) (lf 972858892499451912) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 3178761) (lf 8781397861293667696666) (lf 3178761) (lf 3178761))) (node (node (lf 8043618171440365453450) (lf 13422362664) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1581121) (lf 1130514567211335702) (lf 1581121) (lf 1581121)) (node (lf 15504023779) (lf 7453376393276635529224) (lf 15504023779) (lf 15504023779)) (node (lf 3506491) (lf 909823892758544420) (lf 3506491) (lf 3506491)))) (node (node (node (lf 1597579) (lf 3539321) (lf 114362364133444) (lf 1597579)) (node (lf 15235080355) (lf 8486403096093294919738) (lf 15235080355) (lf 15235080355)) (node (lf 114912455614661) (lf 134704134438954) (lf 114912455614661) (lf 114912455614661)) (node (lf 1957999) (lf 792716007721582612) (lf 1957999) (lf 1957999))) (node (node (lf 112711552835717) (lf 12483387450) (lf 112711552835717) (lf 112711552835717)) (node (lf 103915728511147) (lf 119853881704534) (lf 103915728511147) (lf 103915728511147)) (node (lf 8707854107422429315212) (lf 138003206422598) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 141303956299993) (lf 936833394954944534) (lf 141303956299993) (lf 141303956299993))) (node (node (lf 1252047977422446598) (lf 1008892084880736284) (lf 1252047977422446598) (lf 1252047977422446598)) (node (lf 12819161239) (lf 1130493675819008012) (lf 12819161239) (lf 12819161239)) (node (lf 9224371956933029675210) (lf 6272586614173472079880) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3293455) (lf 118761215705114) (lf 3293455) (lf 3293455))) (node (node (lf 121506840682645) (lf 1035953265466703912) (lf 121506840682645) (lf 121506840682645)) (node (lf 9445602264933595545760) (lf 138002669191194) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 9003074085041039229124) (lf 828743704692031500) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3227975) (lf 828755801064947750) (lf 3227975) (lf 3227975)))) (node (node (node (lf 11074084997) (lf 85765396856843) (lf 130855843856494) (lf 11074084997)) (node (lf 1026915284114751620) (lf 109964048269376) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 119311039013001) (lf 16443441328) (lf 119311039013001) (lf 119311039013001)) (node (lf 958547) (lf 936838892378947604) (lf 958547) (lf 958547))) (node (node (lf 1695889) (lf 1026932874287022156) (lf 1695889) (lf 1695889)) (node (lf 8707709976289488486564) (lf 126458870415456) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 14966972615) (lf 138004682899566) (lf 14966972615) (lf 14966972615)) (node (lf 2105595) (lf 999895884366594070) (lf 2105595) (lf 2105595))) (node (node (lf 14563942549) (lf 8486421093999130017820) (lf 14563942549) (lf 14563942549)) (node (lf 11585104749883086422042) (lf 1130525561656688652) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 123710025195727) (lf 936838891573641224) (lf 123710025195727) (lf 123710025195727)) (node (lf 3440925) (lf 882802294725836832) (lf 3440925) (lf 3440925))) (node (node (lf 6375596059) (lf 94563772039212) (lf 6375596059) (lf 6375596059)) (node (lf 15235375299) (lf 1130514567882424352) (lf 15235375299) (lf 15235375299)) (node (lf 135805324288199) (lf 7305631306099873546252) (lf 135805324288199) (lf 135805324288199)) (node (lf 3473749) (lf 8191237165519779430438) (lf 3473749) (lf 3473749)))) (node (node (node (lf 1368199) (lf 9060401192) (lf 122060287901790) (lf 1368199)) (node (lf 57727112241189) (lf 119860189937736) (lf 57727112241189) (lf 57727112241189)) (node (lf 120410416455883) (lf 13960151163) (lf 120410416455883) (lf 120410416455883)) (node (lf 2007219) (lf 909823891684802580) (lf 2007219) (lf 2007219))) (node (node (lf 10805715085) (lf 704523) (lf 10805715085) (lf 10805715085)) (node (lf 11745452199) (lf 1130484879457419272) (lf 11745452199) (lf 11745452199)) (node (lf 5839167571) (lf 7231754255613330292744) (lf 5839167571) (lf 5839167571)) (node (lf 17249018049) (lf 118761215672342) (lf 17249018049) (lf 17249018049))) (node (node (lf 32437539397651) (lf 109955995041832) (lf 32437539397651) (lf 32437539397651)) (node (lf 12953559197) (lf 1103509461987557396) (lf 12953559197) (lf 12953559197)) (node (lf 123710025179297) (lf 114361021562888) (lf 123710025179297) (lf 123710025179297)) (node (lf 3260715) (lf 936857584882204704) (lf 3260715) (lf 3260715))) (node (node (lf 53330676293661) (lf 918844280247222324) (lf 53330676293661) (lf 53330676293661)) (node (lf 125907571875973) (lf 1130512369127571492) (lf 125907571875973) (lf 125907571875973)) (node (lf 57731273498697) (lf 828755799320117260) (lf 57731273498697) (lf 57731273498697)) (node (lf 3490145) (lf 972886382572257322) (lf 3490145) (lf 3490145))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3482023) (lf 122059750768734) (lf 77978150488493595035746308)) (node (lf 2617548835) (lf 14630469684) (lf 2617548835) (lf 2617548835)) (node (lf 927851487757353094) (lf 138002669289510) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 128108541542600) (lf 8191210129628363997196) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 1155085) (lf 9060401204) (lf 1155085) (lf 1155085)) (node (lf 783720904639398026) (lf 136347495612500) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 130305886871693) (lf 134704134651972) (lf 130305886871693) (lf 130305886871693)) (node (lf 8121147495) (lf 118761215655956) (lf 8121147495) (lf 8121147495))) (node (node (lf 12013756563) (lf 15436144742) (lf 12013756563) (lf 12013756563)) (node (lf 1387172460461703204) (lf 1130514566271811592) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 16711950553) (lf 5682272789415183171592) (lf 16711950553) (lf 16711950553)) (node (lf 3293449) (lf 101166882177050) (lf 3293449) (lf 3293449))) (node (node (lf 18143888236557) (lf 13690830888) (lf 18143888236557) (lf 18143888236557)) (node (lf 21475368992) (lf 1130534358420930582) (lf 21475368992) (lf 21475368992)) (node (lf 15504007331) (lf 936859782294880264) (lf 15504007331) (lf 15504007331)) (node (lf 3309887) (lf 1071953479344177188) (lf 3309887) (lf 3309887)))) (node (node (node (lf 7158066364012550996100) (lf 3391869) (lf 1071964475802632260) (lf 7158066364012550996100)) (node (lf 1351717) (lf 1116994970223018042) (lf 1351717) (lf 1351717)) (node (lf 119311039013063) (lf 1103509463463952426) (lf 119311039013063) (lf 119311039013063)) (node (lf 61030076833839) (lf 8191029990041315360788) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 7527046280383705464964) (lf 1116998270033264704) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 95119232770189) (lf 15435874390) (lf 95119232770189) (lf 95119232770189)) (node (lf 6375989323) (lf 1130534361642156102) (lf 6375989323) (lf 6375989323)) (node (lf 136904835801273) (lf 936836693489877014) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 10805764245) (lf 9150359765465805717532) (lf 10805764245) (lf 10805764245)) (node (lf 1107989974287270038) (lf 1130496974353940492) (lf 1107989974287270038) (lf 1107989974287270038)) (node (lf 9224371956382669815962) (lf 8781343808202534502408) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3162391) (lf 936838893184253984) (lf 3162391) (lf 3162391))) (node (node (lf 8117288054694580748428) (lf 15435874344) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 1597507) (lf 1103472079396962336) (lf 1597507) (lf 1597507)) (node (lf 9003074085041038983332) (lf 8559955859918876213260) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3457353) (lf 118759068319782) (lf 3457353) (lf 3457353)))) (node (node (node (lf 13221601413) (lf 85770967367708) (lf 8191237178713918963774) (lf 13221601413)) (node (lf 1368103) (lf 8412724209487914467392) (lf 1368103) (lf 1368103)) (node (lf 8560226109437932765320) (lf 134705745100904) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 974899) (lf 828753600833699860) (lf 974899) (lf 974899))) (node (node (lf 1302663) (lf 9060401236) (lf 1302663) (lf 1302663)) (node (lf 8707709976289488437388) (lf 126459138850916) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 123709085573325) (lf 1103509466953613406) (lf 123709085573325) (lf 123709085573325)) (node (lf 2105589) (lf 909828289865531414) (lf 2105589) (lf 2105589))) (node (node (lf 12416458889) (lf 981870487788011548) (lf 12416458889) (lf 12416458889)) (node (lf 105015911276699) (lf 1130488178797658132) (lf 105015911276699) (lf 105015911276699)) (node (lf 123160269373598) (lf 936839991085285384) (lf 123160269373598) (lf 123160269373598)) (node (lf 3211553) (lf 1044931881311469600) (lf 3211553) (lf 3211553))) (node (node (lf 10805829787) (lf 11543429164) (lf 10805829787) (lf 10805829787)) (node (lf 46734143692867) (lf 1130534359092019232) (lf 46734143692867) (lf 46734143692867)) (node (lf 131407143526567) (lf 936838891842076684) (lf 131407143526567) (lf 131407143526567)) (node (lf 3424599) (lf 118761215803430) (lf 3424599) (lf 3424599)))) (node (node (node (lf 40134926016521) (lf 123151745089547) (lf 40134926016521) (lf 40134926016521)) (node (lf 10920940888539839889416) (lf 125357748158536) (lf 10920940888539839889416) (lf 10920940888539839889416)) (node (lf 927853687049044106) (lf 16846094520) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 2023603) (lf 882806691967041556) (lf 2023603) (lf 2023603))) (node (node (lf 11879456905) (lf 1117012563684425818) (lf 11879456905) (lf 11879456905)) (node (lf 16040452263) (lf 1130491476527284232) (lf 16040452263) (lf 16040452263)) (node (lf 14698569875) (lf 972854494452875272) (lf 14698569875) (lf 14698569875)) (node (lf 3187075) (lf 7010483408616565243930) (lf 3187075) (lf 3187075))) (node (node (lf 50031738707987) (lf 136347495333928) (lf 50031738707987) (lf 50031738707987)) (node (lf 35738356244527) (lf 1130491477466808342) (lf 35738356244527) (lf 35738356244527)) (node (lf 123709890961617) (lf 855785093397463048) (lf 123709890961617) (lf 123709890961617)) (node (lf 3506477) (lf 118761215754272) (lf 3506477) (lf 3506477))) (node (node (lf 10625756967207516225552) (lf 13422362676) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 8412634141899923931268) (lf 1130525563267301412) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7047274537) (lf 101166882062348) (lf 7047274537) (lf 7047274537)) (node (lf 3424613) (lf 111063023878218) (lf 3424613) (lf 3424613))))) (node (node (node (node (lf 1335429) (lf 3506547) (lf 127557845778536) (lf 1335429)) (node (lf 2886000675) (lf 15033172020) (lf 2886000675) (lf 2886000675)) (node (lf 1035941177349128326) (lf 1130531060959739942) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 61030076801099) (lf 936857583540027404) (lf 61030076801099) (lf 61030076801099))) (node (node (lf 81000834017446539126980612) (lf 425995) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 1417261) (lf 1117015860944044116) (lf 1417261) (lf 1417261)) (node (lf 121510062301325) (lf 1130525565414785092) (lf 121510062301325) (lf 121510062301325)) (node (lf 2040055) (lf 999917874464931860) (lf 2040055) (lf 2040055))) (node (node (lf 10182836931262867980292) (lf 136348770959466) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 12416606375) (lf 138003205914632) (lf 12416606375) (lf 12416606375)) (node (lf 52232909905995) (lf 7231799291609604079624) (lf 52232909905995) (lf 52232909905995)) (node (lf 3244301) (lf 891813891624452122) (lf 3244301) (lf 3244301))) (node (node (lf 1279038238836817932) (lf 123151745466408) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 106115691323553) (lf 1130496975293464602) (lf 106115691323553) (lf 106115691323553)) (node (lf 13134604255219358924836) (lf 999913475613114376) (lf 13134604255219358924836) (lf 13134604255219358924836)) (node (lf 3473729) (lf 118759605174308) (lf 3473729) (lf 3473729)))) (node (node (node (lf 4630585349) (lf 3506557) (lf 999907981276201030) (lf 4630585349)) (node (lf 55528357437477) (lf 981886980462428218) (lf 55528357437477) (lf 55528357437477)) (node (lf 119310502125705) (lf 16845832368) (lf 119310502125705) (lf 119310502125705)) (node (lf 16040706222) (lf 8191048004439824875540) (lf 16040706222) (lf 16040706222))) (node (node (lf 385041) (lf 109960223162440) (lf 385041) (lf 385041)) (node (lf 103915728511141) (lf 123159932829786) (lf 103915728511141) (lf 103915728511141)) (node (lf 7449862223) (lf 1130525565817438282) (lf 7449862223) (lf 7449862223)) (node (lf 9187586568371679461560) (lf 936838892513165334) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 10805764233) (lf 7379535384781250838556) (lf 10805764233) (lf 10805764233)) (node (lf 1581241) (lf 1130511268005314572) (lf 1581241) (lf 1581241)) (node (lf 15101305037) (lf 936836692550352904) (lf 15101305037) (lf 15101305037)) (node (lf 3293463) (lf 7231871362397781671968) (lf 3293463) (lf 3293463))) (node (node (lf 8117414157133615890572) (lf 1008900880973856812) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 13356277955) (lf 138000521756704) (lf 13356277955) (lf 13356277955)) (node (lf 61029942616103) (lf 6125012663782550487052) (lf 61029942616103) (lf 61029942616103)) (node (lf 3260747) (lf 882806693175001126) (lf 3260747) (lf 3260747)))) (node (node (node (lf 7231862348606289805445) (lf 1116978478823964700) (lf 1044949475913433156) (lf 7231862348606289805445)) (node (lf 10847144904496058220550) (lf 9150503904843137646664) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 50032947060803) (lf 134703329247300) (lf 50032947060803) (lf 50032947060803)) (node (lf 811091) (lf 8191102047635353419796) (lf 811091) (lf 811091))) (node (node (lf 1695903) (lf 688139) (lf 1695903) (lf 1695903)) (node (lf 7449468971) (lf 136354877866086) (lf 7449468971) (lf 7449468971)) (node (lf 123709085556881) (lf 5460866824533992112136) (lf 123709085556881) (lf 123709085556881)) (node (lf 2007277) (lf 1044936278686892054) (lf 2007277) (lf 2007277))) (node (node (lf 828750302433935496) (lf 125354795368476) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 9224227824150620029082) (lf 138000521658388) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1843297) (lf 7010528434717234380808) (lf 1843297) (lf 1843297)) (node (lf 3162407) (lf 114361558630432) (lf 3162407) (lf 3162407))) (node (node (lf 10671579287) (lf 123156845821996) (lf 10671579287) (lf 10671579287)) (node (lf 55531042086981) (lf 138000521789476) (lf 55531042086981) (lf 55531042086981)) (node (lf 135805189808295) (lf 7010510422517748121612) (lf 135805189808295) (lf 135805189808295)) (node (lf 3490139) (lf 101166882308138) (lf 3490139) (lf 3490139)))) (node (node (node (lf 9740205152082650513412) (lf 136348770959400) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 58827026571307) (lf 136352864600136) (lf 58827026571307) (lf 58827026571307)) (node (lf 1679437) (lf 130854232694894) (lf 1679437) (lf 1679437)) (node (lf 1859795) (lf 7305793440084505690132) (lf 1859795) (lf 1859795))) (node (node (lf 14027202705) (lf 1117015862219309152) (lf 14027202705) (lf 14027202705)) (node (lf 864788446912544912) (lf 1130494775062216712) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 12544308434414017740820) (lf 6124985639985762959368) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 3252619) (lf 7305649328194964455450) (lf 3252619) (lf 3252619))) (node (node (lf 85232590957989897410068490) (lf 1116994970222805032) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 1432179870104141854) (lf 1130496975025029142) (lf 1432179870104141854) (lf 1432179870104141854)) (node (lf 141302345375905) (lf 114361558433800) (lf 141302345375905) (lf 141302345375905)) (node (lf 3424565) (lf 792724804888477732) (lf 3424565) (lf 3424565))) (node (node (lf 123705863954589) (lf 112157300195380) (lf 123705863954589) (lf 123705863954589)) (node (lf 1630279) (lf 138000521805862) (lf 1630279) (lf 1630279)) (node (lf 66527500738601) (lf 114361021595660) (lf 66527500738601) (lf 66527500738601)) (node (lf 3359079) (lf 127555698294888) (lf 3359079) (lf 3359079))))) (node (node (node (node (lf 1335431) (lf 3424633) (lf 114361961480254) (lf 1335431)) (node (lf 11476967587) (lf 136347495776308) (lf 11476967587) (lf 11476967587)) (node (lf 57729259986953) (lf 1130507971483648042) (lf 57729259986953) (lf 57729259986953)) (node (lf 15906676941) (lf 118761215590412) (lf 15906676941) (lf 15906676941))) (node (node (lf 112710479126669) (lf 1026922978950807610) (lf 112710479126669) (lf 112710479126669)) (node (lf 164929764409356) (lf 15435874388) (lf 164929764409356) (lf 164929764409356)) (node (lf 8707854109071898132676) (lf 1130514570432561222) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 1693419988264583272) (lf 5903651740395191353366) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 85771907383428) (lf 16643981323) (lf 85771907383428) (lf 85771907383428)) (node (lf 16577405095) (lf 1130484879725854732) (lf 16577405095) (lf 16577405095)) (node (lf 12765696388194831515674) (lf 8191029983444245594120) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 3162383) (lf 7305793443383040573466) (lf 3162383) (lf 3162383))) (node (node (lf 103914386186389) (lf 119853881704488) (lf 103914386186389) (lf 103914386186389)) (node (lf 106115288670369) (lf 1130511268944838682) (lf 106115288670369) (lf 106115288670369)) (node (lf 130307766132933) (lf 8560289124092278980616) (lf 130307766132933) (lf 130307766132933)) (node (lf 3178821) (lf 972886382169604132) (lf 3178821) (lf 3178821)))) (node (node (node (lf 4630683653) (lf 112159246352395) (lf 1044946176573243466) (lf 4630683653)) (node (lf 125905692565667) (lf 1035930175990972474) (lf 125905692565667) (lf 125905692565667)) (node (lf 128107668906181) (lf 138001998282822) (lf 128107668906181) (lf 128107668906181)) (node (lf 24696963176) (lf 936836693355659284) (lf 24696963176) (lf 24696963176))) (node (node (lf 1187979) (lf 1117002667811340360) (lf 1187979) (lf 1187979)) (node (lf 130304007577741) (lf 1117012562409242714) (lf 130304007577741) (lf 130304007577741)) (node (lf 16040730831) (lf 16846094544) (lf 16040730831) (lf 16040730831)) (node (lf 1007675) (lf 101166882144278) (lf 1007675) (lf 1007675))) (node (node (lf 14563860617) (lf 105563585773596) (lf 14563860617) (lf 14563860617)) (node (lf 1531963) (lf 1130514566540247052) (lf 1531963) (lf 1531963)) (node (lf 53332690034775) (lf 6272631650169745866760) (lf 53332690034775) (lf 53332690034775)) (node (lf 3244315) (lf 792727003643330592) (lf 3244315) (lf 3244315))) (node (node (lf 4228128799) (lf 9150422824656682041388) (lf 4228128799) (lf 4228128799)) (node (lf 13624729795) (lf 1103489671583268896) (lf 13624729795) (lf 13624729795)) (node (lf 128108608643271) (lf 7453178237092054122508) (lf 128108608643271) (lf 128108608643271)) (node (lf 3490125) (lf 118759605190694) (lf 3490125) (lf 3490125)))) (node (node (node (lf 319495) (lf 94567328481320) (lf 999917877820375110) (lf 319495)) (node (lf 15503515811) (lf 13422461000) (lf 15503515811) (lf 15503515811)) (node (lf 99739700883462732043010058) (lf 138001998348358) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 2023669) (lf 101166882127892) (lf 2023669) (lf 2023669))) (node (node (lf 1140957193) (lf 125353654517846) (lf 1140957193) (lf 1140957193)) (node (lf 11879702699) (lf 16443375739) (lf 11879702699) (lf 11879702699)) (node (lf 1008921229322190992) (lf 6124949611188743929864) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 1941693) (lf 936857584211116054) (lf 1941693) (lf 1941693))) (node (node (lf 972878685320429704) (lf 136349911810076) (lf 972878685320429704) (lf 972878685320429704)) (node (lf 12953559227) (lf 1103490770289606676) (lf 12953559227) (lf 12953559227)) (node (lf 123710025212121) (lf 855780695350951944) (lf 123710025212121) (lf 123710025212121)) (node (lf 3457321) (lf 936853186835628064) (lf 3457321) (lf 3457321))) (node (node (lf 14966579351) (lf 136350985551916) (lf 14966579351) (lf 14966579351)) (node (lf 125907571876035) (lf 1130507971080994852) (lf 125907571876035) (lf 125907571876035)) (node (lf 9076870068535266164902) (lf 936839991353720844) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3342687) (lf 118759068352554) (lf 3342687) (lf 3342687)))) (node (node (node (lf 106507) (lf 1026915282369413164) (lf 106507) (lf 106507)) (node (lf 90067113590792198824411146) (lf 13690912844) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 1495237412451287052) (lf 1130512370872401982) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 2007157) (lf 8560172037099036901396) (lf 2007157) (lf 2007157))) (node (node (lf 1812127763) (lf 125353386131556) (lf 1812127763) (lf 1812127763)) (node (lf 105564995960976) (lf 134702523547656) (lf 105564995960976) (lf 105564995960976)) (node (lf 65427317907527) (lf 7231790284410349322248) (lf 65427317907527) (lf 65427317907527)) (node (lf 3318163) (lf 7231871359099246788634) (lf 3318163) (lf 3318163))) (node (node (lf 120409073885339) (lf 918844280247222312) (lf 120409073885339) (lf 120409073885339)) (node (lf 12953575583) (lf 1130507970141470742) (lf 12953575583) (lf 12953575583)) (node (lf 9445746396616225063072) (lf 1071957875511640072) (lf 9445746396616225063072) (lf 9445746396616225063072)) (node (lf 3359035) (lf 101166882258980) (lf 3359035) (lf 3359035))) (node (node (lf 12953329821) (lf 136347495596084) (lf 12953329821) (lf 12953329821)) (node (lf 98530627489893313900199942) (lf 138001058676774) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 66527500509225) (lf 1071953477733564428) (lf 66527500509225) (lf 66527500509225)) (node (lf 3457387) (lf 118760410579012) (lf 3457387) (lf 3457387)))))) (node (node (node (node (node (lf 286739) (lf 3408241) (lf 1044943977013116998) (lf 286739)) (node (lf 15101075617) (lf 1035947767908483124) (lf 15101075617) (lf 15101075617)) (node (lf 127007083520195) (lf 1130512369261789222) (lf 127007083520195) (lf 127007083520195)) (node (lf 136904835899593) (lf 118759604977676) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 1269899) (lf 11543085067) (lf 1269899) (lf 1269899)) (node (lf 102815948431523) (lf 13691076684) (lf 102815948431523) (lf 102815948431523)) (node (lf 121509793849541) (lf 1130531062570352702) (lf 121509793849541) (lf 121509793849541)) (node (lf 2040053) (lf 936859783100186644) (lf 2040053) (lf 2040053))) (node (node (lf 14161191059) (lf 15301640203) (lf 14161191059) (lf 14161191059)) (node (lf 1466515) (lf 1103490769484300296) (lf 1466515) (lf 1466515)) (node (lf 12618104419007622332438) (lf 8191020976244990836744) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 3211529) (lf 7305676349792728727578) (lf 3211529) (lf 3211529))) (node (node (lf 8043618172539877081226) (lf 112155823800360) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 21475369022) (lf 138002669158422) (lf 21475369022) (lf 21475369022)) (node (lf 15369789635) (lf 936857583271591944) (lf 15369789635) (lf 15369789635)) (node (lf 3522875) (lf 114361021792292) (lf 3522875) (lf 3522875)))) (node (node (node (lf 1335443) (lf 3187075) (lf 118760410644548) (lf 1335443)) (node (lf 12013887651) (lf 109963645616186) (lf 12013887651) (lf 12013887651)) (node (lf 119310502125765) (lf 138002669322282) (lf 119310502125765) (lf 119310502125765)) (node (lf 7449960551) (lf 7231799298206673846292) (lf 7449960551) (lf 7449960551))) (node (node (lf 112711552966797) (lf 105558753935371) (lf 112711552966797) (lf 112711552966797)) (node (lf 97318390292621) (lf 1117012562409111638) (lf 97318390292621) (lf 97318390292621)) (node (lf 8707854109071898083468) (lf 1130525565549002822) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 136905775456473) (lf 792721505414021142) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 10256777031044682629126) (lf 85769020833820) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 16577454231) (lf 747674511809495052) (lf 16577454231) (lf 16577454231)) (node (lf 9224371956933029675162) (lf 828747002958528520) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3326223) (lf 8781650062872800903194) (lf 3326223) (lf 3326223))) (node (node (lf 103914386137229) (lf 1117018059967332392) (lf 103914386137229) (lf 103914386137229)) (node (lf 9445602264933595480224) (lf 138003206062106) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 9003074085041039229092) (lf 7305577262904345001996) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3260743) (lf 101166882275366) (lf 3260743) (lf 3260743)))) (node (node (node (lf 13221568645) (lf 864776894657298443) (lf 122060287705182) (lf 13221568645)) (node (lf 125355399856260) (lf 9150503900445091135552) (lf 125355399856260) (lf 125355399856260)) (node (lf 128107132035209) (lf 14496956539) (lf 128107132035209) (lf 128107132035209)) (node (lf 1007735) (lf 8191093040436098662420) (lf 1007735) (lf 1007735))) (node (node (lf 1302667) (lf 112157300195339) (lf 1302667) (lf 1302667)) (node (lf 8707655931444491223180) (lf 15033253984) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 16040714439) (lf 138003609223262) (lf 16040714439) (lf 16040714439)) (node (lf 2056429) (lf 1071953478404653078) (lf 2056429) (lf 2056429))) (node (node (lf 12416360585) (lf 1026906483659014172) (lf 12416360585) (lf 12416360585)) (node (lf 105016045559963) (lf 1103509461450686476) (lf 105016045559963) (lf 105016045559963)) (node (lf 123710025195679) (lf 6272640657369000624136) (lf 123710025195679) (lf 123710025195679)) (node (lf 3490077) (lf 891809493980594208) (lf 3490077) (lf 3490077))) (node (node (lf 4228112407) (lf 1116987273641623596) (lf 4228112407) (lf 4228112407)) (node (lf 8338874188302428700867) (lf 138002669240352) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 135805324288167) (lf 936836692818788364) (lf 135805324288167) (lf 135805324288167)) (node (lf 3490133) (lf 8560172046994641551398) (lf 3490133) (lf 3490133)))) (node (node (node (lf 1630343) (lf 9328836648) (lf 127557846040680) (lf 1630343)) (node (lf 57727112241161) (lf 123158724870216) (lf 57727112241161) (lf 57727112241161)) (node (lf 120410282221763) (lf 16846028984) (lf 120410282221763) (lf 120410282221763)) (node (lf 2056439) (lf 114361021661204) (lf 2056439) (lf 2056439))) (node (node (lf 11879456909) (lf 1035947770391609434) (lf 11879456909) (lf 11879456909)) (node (lf 12819226795) (lf 1103464381204840456) (lf 12819226795) (lf 12819226795)) (node (lf 6107603027) (lf 7305541231908302716936) (lf 6107603027) (lf 6107603027)) (node (lf 17248821441) (lf 1044949472826425366) (lf 17248821441) (lf 17248821441))) (node (node (lf 50029725442067) (lf 123151745187880) (lf 50029725442067) (lf 50029725442067)) (node (lf 12684992669) (lf 1130531059751780372) (lf 12684992669) (lf 12684992669)) (node (lf 141302345490641) (lf 118759068073992) (lf 141302345490641) (lf 141302345490641)) (node (lf 3309867) (lf 972886381901168672) (lf 3309867) (lf 3309867))) (node (node (lf 10625612834976808796176) (lf 109956800512052) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 125907840311429) (lf 1130514568150859812) (lf 125907840311429) (lf 125907840311429)) (node (lf 57731273498665) (lf 7453250294686092181516) (lf 57731273498665) (lf 57731273498665)) (node (lf 3514795) (lf 8781650071668893925418) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 1106053) (lf 3359091) (lf 127557308907624) (lf 1106053)) (node (lf 2885984291) (lf 1026943867054456884) (lf 2885984291) (lf 2885984291)) (node (lf 8486430125394151096454) (lf 134704671277094) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1117020816129425608) (lf 7305793435686459179020) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 42334217805837) (lf 136348502523956) (lf 42334217805837) (lf 42334217805837)) (node (lf 837765199746654346) (lf 704596) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 121510062301381) (lf 138002669535300) (lf 121510062301381) (lf 121510062301381)) (node (lf 8121147479) (lf 999913476418420756) (lf 8121147479) (lf 8121147479))) (node (node (lf 14161240211) (lf 15435874315) (lf 14161240211) (lf 14161240211)) (node (lf 1387172460461703188) (lf 134704134160392) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 16711885001) (lf 5903633718300100444168) (lf 16711885001) (lf 16711885001)) (node (lf 3326217) (lf 114361021710362) (lf 3326217) (lf 3326217))) (node (node (lf 15944730714125) (lf 125351037141032) (lf 15944730714125) (lf 15944730714125)) (node (lf 106115691421857) (lf 1130491477735243802) (lf 106115691421857) (lf 106115691421857)) (node (lf 1876069) (lf 972888579313844232) (lf 1876069) (lf 1876069)) (node (lf 3350935) (lf 882806693040783396) (lf 3350935) (lf 3350935)))) (node (node (node (lf 872488965) (lf 3416479) (lf 909835988728627270) (lf 872488965)) (node (lf 55528088969251) (lf 981886979388653626) (lf 55528088969251) (lf 55528088969251)) (node (lf 128107132035271) (lf 1130531061228175402) (lf 128107132035271) (lf 128107132035271)) (node (lf 16040902862) (lf 828747003763834900) (lf 16040902862) (lf 16040902862))) (node (node (lf 7527046286980976582794) (lf 12886007872) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 130303739125925) (lf 868438) (lf 130303739125925) (lf 130303739125925)) (node (lf 7449731147) (lf 134704134701130) (lf 7449731147) (lf 7449731147)) (node (lf 9445854497302812360920) (lf 8560009908611962896406) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 10134659209) (lf 94568469331996) (lf 10134659209) (lf 10134659209)) (node (lf 1107986675349635222) (lf 138000521592844) (lf 1107986675349635222) (lf 1107986675349635222)) (node (lf 15101305051) (lf 792721504474497032) (lf 15101305051) (lf 15101305051)) (node (lf 3211543) (lf 6272640670563140157472) (lf 3211543) (lf 3211543))) (node (node (lf 8117414157133615939732) (lf 868392) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 4765294659) (lf 1130493677161185312) (lf 4765294659) (lf 4765294659)) (node (lf 1892455) (lf 792716007184711692) (lf 1892455) (lf 1892455)) (node (lf 3162443) (lf 1044931881714122790) (lf 3162443) (lf 3162443)))) (node (node (node (lf 11074183301) (lf 981870490002604060) (lf 118761216000062) (lf 11074183301)) (node (lf 25841275035683) (lf 123158187999296) (lf 25841275035683) (lf 25841275035683)) (node (lf 8560262142083443769480) (lf 138004279984232) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 1007715) (lf 7305658332095684329492) (lf 1007715) (lf 1007715))) (node (node (lf 1433735) (lf 125353386082388) (lf 1433735) (lf 1433735)) (node (lf 1433647) (lf 15301689444) (lf 1433647) (lf 1433647)) (node (lf 123709085573321) (lf 1130534363252768862) (lf 123709085573321) (lf 123709085573321)) (node (lf 2105581) (lf 114361558548502) (lf 2105581) (lf 2105581))) (node (node (lf 14563942537) (lf 119857237147676) (lf 14563942537) (lf 14563942537)) (node (lf 105015911211163) (lf 1130491477332590612) (lf 105015911211163) (lf 105015911211163)) (node (lf 1008928926708908190) (lf 8560036922513145774088) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3244321) (lf 1071953479075741728) (lf 3244321) (lf 3244321))) (node (node (lf 10805829783) (lf 8486484153190006341676) (lf 10805829783) (lf 10805829783)) (node (lf 46734412161093) (lf 1130494776941264932) (lf 46734412161093) (lf 46734412161093)) (node (lf 127008828350631) (lf 6272640659568023879692) (lf 127008828350631) (lf 127008828350631)) (node (lf 3359067) (lf 1044949473900167206) (lf 3359067) (lf 3359067)))) (node (node (node (lf 9740061023700435124228) (lf 125353386082344) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 1333122667058085896) (lf 9150620998433449492552) (lf 1333122667058085896) (lf 1333122667058085896)) (node (lf 981897982156300426) (lf 134705074077790) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 2056419) (lf 891813891221798932) (lf 2056419) (lf 2056419))) (node (node (lf 14026940553) (lf 14630838362) (lf 14026940553) (lf 14026940553)) (node (lf 16040583343) (lf 1103472077786349576) (lf 16040583343) (lf 16040583343)) (node (lf 119860928987282) (lf 8190984947447971807240) (lf 119860928987282) (lf 119860928987282)) (node (lf 3195139) (lf 7305631313796454940698) (lf 3195139) (lf 3195139))) (node (node (lf 85231410240267290920763402) (lf 426024) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 35738356244511) (lf 1103472078725873686) (lf 35738356244511) (lf 35738356244511)) (node (lf 123709890896033) (lf 882806691161735176) (lf 123709890896033) (lf 123709890896033)) (node (lf 3522861) (lf 999913477223727136) (lf 3522861) (lf 3522861))) (node (node (lf 10625756967207516209168) (lf 112155823800372) (lf 10625756967207516209168) (lf 10625756967207516209168)) (node (lf 1026930679425286276) (lf 1103509463061299236) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 8121032805) (lf 855780695619387404) (lf 8121032805) (lf 8121032805)) (node (lf 3457381) (lf 13960151216) (lf 3457381) (lf 3457381))))) (node (node (node (node (lf 1597573) (lf 3252619) (lf 130856380661870) (lf 1597573)) (node (lf 3422871587) (lf 1117018059967332404) (lf 3422871587) (lf 3422871587)) (node (lf 1646665) (lf 1130534359494672422) (lf 1646665) (lf 1646665)) (node (lf 61030076604459) (lf 972886380558991372) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 81000834017453136398098442) (lf 1138740) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 24741897609229) (lf 15033172052) (lf 24741897609229) (lf 24741897609229)) (node (lf 130306155323533) (lf 1103509465208782916) (lf 130306155323533) (lf 130306155323533)) (node (lf 2023655) (lf 1044953870738718740) (lf 2023655) (lf 2023655))) (node (node (lf 10182981046450943836164) (lf 1106026) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 12819308711) (lf 1130525561388253192) (lf 12819308711) (lf 12819308711)) (node (lf 52232909840411) (lf 7453160220494521352200) (lf 52232909840411) (lf 52232909840411)) (node (lf 3260685) (lf 114361558581274) (lf 3260685) (lf 3260685))) (node (node (lf 1279039888305586188) (lf 136347495612456) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 141300197744801) (lf 138000521707546) (lf 141300197744801) (lf 141300197744801)) (node (lf 128108474425541) (lf 1044949471886901256) (lf 128108474425541) (lf 128108474425541)) (node (lf 3506497) (lf 1044936279626416164) (lf 3506497) (lf 3506497)))) (node (node (node (lf 1409392645) (lf 3539325) (lf 1044943977549987910) (lf 1409392645)) (node (lf 55528894308389) (lf 119859250413626) (lf 55528894308389) (lf 55528894308389)) (node (lf 128106595147913) (lf 138001461411902) (lf 128106595147913) (lf 128106595147913)) (node (lf 131407076245678) (lf 8559982885914686996500) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 385055) (lf 109960223178824) (lf 385055) (lf 385055)) (node (lf 97318390243469) (lf 125358956118106) (lf 97318390243469) (lf 97318390243469)) (node (lf 14027448523) (lf 1103509465611436106) (lf 14027448523) (lf 14027448523)) (node (lf 2056315) (lf 828753600967917590) (lf 2056315) (lf 2056315))) (node (node (lf 12416458903) (lf 8043618171436002656284) (lf 12416458903) (lf 12416458903)) (node (lf 16711688377) (lf 1103490769752735756) (lf 16711688377) (lf 16711688377)) (node (lf 15101304989) (lf 8191075019440519381000) (lf 15101304989) (lf 15101304989)) (node (lf 3326231) (lf 7305658338692754096160) (lf 3326231) (lf 3326231))) (node (node (lf 1302559) (lf 94565113954348) (lf 1302559) (lf 1302559)) (node (lf 13624713411) (lf 134702523744288) (lf 13624713411) (lf 13624713411)) (node (lf 57731273252903) (lf 6272586616372495335436) (lf 57731273252903) (lf 57731273252903)) (node (lf 3342667) (lf 891813892429758502) (lf 3342667) (lf 3342667)))) (node (node (node (lf 1105927) (lf 10470088732) (lf 999917877686157380) (lf 1105927)) (node (lf 10847144907794660253702) (lf 112163608428616) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 58829979623499) (lf 138001864130628) (lf 58829979623499) (lf 58829979623499)) (node (lf 811059) (lf 8560036929110215540756) (lf 811059) (lf 811059))) (node (node (lf 1695919) (lf 119855827861590) (lf 1695919) (lf 1695919)) (node (lf 4228243495) (lf 16643981418) (lf 4228243495) (lf 4228243495)) (node (lf 1008921229322191048) (lf 5534653800828964536328) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 2007261) (lf 936856484699471894) (lf 2007261) (lf 2007261))) (node (node (lf 972865490509791368) (lf 1035913683316555804) (lf 972865490509791368) (lf 972865490509791368)) (node (lf 9224227824150619963546) (lf 138001058529300) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 23623114846) (lf 7305676339897124077576) (lf 23623114846) (lf 23623114846)) (node (lf 3227943) (lf 999900283084193824) (lf 3227943) (lf 3227943))) (node (node (lf 12819095707) (lf 9150611975841031946284) (lf 12819095707) (lf 12819095707)) (node (lf 97926090784102505085681668) (lf 134702523777060) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 9076870068535266394310) (lf 7231871351402665394188) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3539291) (lf 855780697632653354) (lf 3539291) (lf 3539291)))) (node (node (node (lf 13490069641) (lf 1105960) (lf 13490069641) (lf 13490069641)) (node (lf 58827831877675) (lf 1008918473160163404) (lf 58827831877675) (lf 58827831877675)) (node (lf 42336231399437) (lf 134706147819630) (lf 42336231399437) (lf 42336231399437)) (node (lf 1859763) (lf 936856484565254164) (lf 1859763) (lf 1859763))) (node (node (lf 1204243) (lf 15033491552) (lf 1204243) (lf 1204243)) (node (lf 105564995961004) (lf 1130496974085505032) (lf 105564995961004) (lf 105564995961004)) (node (lf 1531287650685190164) (lf 792714907404632072) (lf 1531287650685190164) (lf 1531287650685190164)) (node (lf 3260675) (lf 6272640667264605274138) (lf 3260675) (lf 3260675))) (node (node (lf 102815008792731) (lf 12482723880) (lf 102815008792731) (lf 102815008792731)) (node (lf 1432179320012783646) (lf 138000521674774) (lf 1432179320012783646) (lf 1432179320012783646)) (node (lf 9445746397716005191888) (lf 118759604944904) (lf 9445746397716005191888) (lf 9445746397716005191888)) (node (lf 3473717) (lf 828753601907441700) (lf 3473717) (lf 3473717))) (node (node (lf 12953329823) (lf 1117004865827602484) (lf 12953329823) (lf 12953329823)) (node (lf 47833655337027) (lf 101166210785318) (lf 47833655337027) (lf 47833655337027)) (node (lf 8121032777) (lf 118759068106764) (lf 8121032777) (lf 8121032777)) (node (lf 3228009) (lf 130854233178222) (lf 3228009) (lf 3228009))))) (node (node (node (node (lf 1597575) (lf 3449251) (lf 1044939579503476798) (lf 1597575)) (node (lf 12013838499) (lf 868404) (lf 12013838499) (lf 12013838499)) (node (lf 57729259970569) (lf 1130511270018580522) (lf 57729259970569) (lf 57729259970569)) (node (lf 15906676909) (lf 999913475881549836) (lf 15906676909) (lf 15906676909))) (node (node (lf 112711552868493) (lf 1116994971498381370) (lf 112711552868493) (lf 112711552868493)) (node (lf 1351104630041640972) (lf 136347495776340) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 8117504253868195217548) (lf 134704134668358) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 206716307161204) (lf 828747003898052630) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 1237015) (lf 16644137080) (lf 1237015) (lf 1237015)) (node (lf 12819259559) (lf 1130485979237498892) (lf 12819259559) (lf 12819259559)) (node (lf 121510733373595) (lf 8559964864919107715080) (lf 121510733373595) (lf 121510733373595)) (node (lf 3211535) (lf 7453376403172240179226) (lf 3211535) (lf 3211535))) (node (node (lf 121506572230805) (lf 14630469672) (lf 121506572230805) (lf 121506572230805)) (node (lf 141300197695665) (lf 1103490770692259866) (lf 141300197695665) (lf 141300197695665)) (node (lf 130307766132901) (lf 8781650052977196253192) (lf 130307766132901) (lf 130307766132901)) (node (lf 3227973) (lf 118761215787044) (lf 3227973) (lf 3227973)))) (node (node (node (lf 4630814725) (lf 9060384779) (lf 14497218744) (lf 4630814725)) (node (lf 125905692565637) (lf 126456320278586) (lf 125905692565637) (lf 125905692565637)) (node (lf 119310502109321) (lf 138002266718282) (lf 119310502109321) (lf 119310502109321)) (node (lf 3014766) (lf 8191075026037589147668) (lf 3014766) (lf 3014766))) (node (node (lf 1187975) (lf 13422878792) (lf 1187975) (lf 1187975)) (node (lf 103915460010125) (lf 14630600794) (lf 103915460010125) (lf 103915460010125)) (node (lf 13893198023) (lf 134705074274398) (lf 13893198023) (lf 13893198023)) (node (lf 2056411) (lf 882802294054748182) (lf 2056411) (lf 2056411))) (node (node (lf 14564139159) (lf 900805693153017884) (lf 14564139159) (lf 14564139159)) (node (lf 34638576115739) (lf 134704134193164) (lf 34638576115739) (lf 34638576115739)) (node (lf 105784551419033653416149022) (lf 792723703497785352) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3277083) (lf 7305676353091263610912) (lf 3277083) (lf 3277083))) (node (node (lf 6375612447) (lf 900814489111822380) (lf 6375612447) (lf 6375612447)) (node (lf 14161600707) (lf 1130511269347491872) (lf 14161600707) (lf 14161600707)) (node (lf 128108608643239) (lf 8191048000041778364428) (lf 128108608643239) (lf 128108608643239)) (node (lf 3375445) (lf 999900283486847014) (lf 3375445) (lf 3375445)))) (node (node (node (lf 581639) (lf 102263909990440) (lf 1044953874094161990) (lf 581639)) (node (lf 15503581351) (lf 981894675970048072) (lf 15503581351) (lf 15503581351)) (node (lf 99740291179273090748661770) (lf 138002266783818) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 2056437) (lf 855780696156258324) (lf 2056437) (lf 2056437))) (node (node (lf 2214731789) (lf 136348502523990) (lf 2214731789) (lf 2214731789)) (node (lf 11879702695) (lf 1103458883646619656) (lf 11879702695) (lf 11879702695)) (node (lf 1008921229322158224) (lf 6272523563778688778248) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 1810621) (lf 972886381230080022) (lf 1810621) (lf 1810621))) (node (node (lf 972878685320413320) (lf 1008900880973791272) (lf 972878685320413320) (lf 972878685320413320)) (node (lf 12685107373) (lf 1130512368053829652) (lf 12685107373) (lf 12685107373)) (node (lf 123710025212113) (lf 882802293115224072) (lf 123710025212113) (lf 123710025212113)) (node (lf 3162411) (lf 7305793446681575456800) (lf 3162411) (lf 3162411))) (node (node (lf 14966841503) (lf 102261695397940) (lf 14966841503) (lf 14966841503)) (node (lf 125907840311491) (lf 1103489671851704356) (lf 125907840311491) (lf 125907840311491)) (node (lf 9076870067985174806694) (lf 8191102043237306908684) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3375457) (lf 114361558712362) (lf 3375457) (lf 3375457)))) (node (node (node (lf 221195) (lf 1035922481624170540) (lf 221195) (lf 221195)) (node (lf 90068884478223274941366282) (lf 9150566957436944203852) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 114912724082885) (lf 1130514569895690302) (lf 114912724082885) (lf 114912724082885)) (node (lf 991349) (lf 936857584076898324) (lf 991349) (lf 991349))) (node (node (lf 3422740499) (lf 125353654567012) (lf 3422740499) (lf 3422740499)) (node (lf 105564995944592) (lf 138001058430984) (lf 105564995944592) (lf 105564995944592)) (node (lf 52232641372183) (lf 7305577260705321746440) (lf 52232641372183) (lf 52232641372183)) (node (lf 3350935) (lf 7305658335394219212826) (lf 3350935) (lf 3350935))) (node (node (lf 6862900449933387776138) (lf 109956800512040) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 12819325103) (lf 1103489670912180246) (lf 12819325103) (lf 12819325103)) (node (lf 6913040483) (lf 936856483759947784) (lf 6913040483) (lf 6913040483)) (node (lf 3391803) (lf 855780697230000164) (lf 3391803) (lf 3391803))) (node (node (lf 15100813469) (lf 688180) (lf 15100813469) (lf 15100813469)) (node (lf 98531217785703672605851654) (lf 1130507971215212582) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 108807751456828358694338600) (lf 882806691430170636) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3506539) (lf 999906881227702340) (lf 3506539) (lf 3506539)))))))
set_option maxRecDepth 524288 in
private def p33077 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x12dc88e5181895e12cc64e46ff8f5202ec37f87268deb1bd48bfc721017545f605d83ff0e4245ee40b87a4a2f3017402f8c06a2ef082c1495175842a094a88ec0850d7e44728b9c3b309fe100a8b8c6bf0aa545be87c82e722db009c149516b85ce0a4a8b4cc791769459e35f84af0966459661f90c51879458e30b83b30a2e118a887c087221d45868628ca6a2bf1cc4090515d81ee03f48948b94a2b701bc0008120a143011485051598116455e25b80d8a2ab453c05d51538df202ea8a8c8170e61453e398914d902e1c8237cc6f90e45450630b8b84a25b01fc0408b94a24f012c1205121904e1cb2888c3171869443602d912ca20b016c01980e100de02ec8868704a1eb13fc0934be1862e306a39fc8030e7d2bc65f08af108362f92847c6c104420a4a64dd0f50dd900fe10780810926121464d8cb9007e0ec40064cd3870a079a376d12117e21bb48a08c17211e098c1328b1b19a6018402080790892332a847d11122422fc460b820d00ba1bb40429141220a1b0462882e1054e30c404082d1211e449c1c1839104a21d5c40b91310e42036425480baa24f441437682a718620b44040805d03be333c88480bb0e421bd43ab9112a11f305c88286ed18a20a9c61882d1224219bc339822b22722f345f8820d010a45040708b1b198a010484781db03ae2e345d580fd00ba449a37cc6f90e660482847c06105c21b0433986710cde199c1c180d9072212dc25c908f065e0f1c09490b6a2971bf405d51218dda441415b8c508eab44843aa51178382048263cc19922651c9630182468de3209c3aa46ed8dda031c63c46ed969244148a39139179a037c03e86cb0d921bb46188c7903be076c0eb8ccf171a2eac0d8818d01fa016c88491170e4a02ec090872f0de21cec0b7827912b531e6882914705c21b0463c8382a29320a439d46ed969244148a39139179a037c88b82e100fa0a5436086bf05460a4c5f88027005600e48948bab031a024438886ed0e7245241c180d503be076c2398ccf171a32e407e851702e145268828c79228f1b2c36386c105920b3404482e72285450688286cb0d8e1b0405e80c101860e0c1799141059245161669143843a0a4a8a0c0e9198944fe2428cc4a27b13042a947a1904e1e8289dc8290e3d44e60e886c105c244de1ca83828f6b1cfc40187b4a2571d2c0f4472581fa016c89546fd8dfa1c92404c6cb0d8a1b0440451358d820e0c06c83850952079c05d910d0e9544ce36086bf0307021c0c14b6996d206340428b48a26319cc333806300ca0cba897c0c105e90e4e36081d107260e0a896c0fd017644ae38e871f0e421bb437886f50e961cec39881e902e214f4091512983ae43e2893c12104a21ccc4018758a24b048403791238e5a44864138704a23f1d34394c8290e5131e61c88c7884970224125511d890a11ba37ec2510dfa1d6a88dc2e101ce0be288cc75b01761bf4392510f8d821afc887424b85ce0a3a121c243002a092a888d117179a06dc360911107060e546285117836e1b0435f81b903762eac5c69115810e443a889c21504a144460db86bf0192035c8888553199d444636086bf039207145c68bab221f04240c3510d904e1c725b4c189031606345b48b492217012405451098d7e12c42569107995a431465c480b8c7a1c0e381880aa20b314417082f901ea3312404c0c301da0eac1c147018d3618ee40e8701101218ea881c067076a1042880c01721ff00ac12050fd808e423a415c82b0d8543ee07682f8a1f31b0435f90f7810e061a87ac31718f11dc606a8382844b1dc43be42238446089433d50d586ca14e486a50f3813a129a878c81b0ee720bc3b950ef903a1c043c98386a1db1af434fc69f0e0220c433f86c28d3f1a3c33f881d0d3d43ae34184e509e543a606b8550a1cf1a54872c6870dca0cdc35950e38ab21f0441787e08ee320e43b850b1861e1dd636190b10ee9438633f869e9027204c32d47c3903e1f0a86fc7bf0f9f20e43e750dd840a15f23e5c8390f95436e360835506ae0c2414650d9903e1dd286bc539013a080c0d850d5840202740d850d386ca1b82868c2e70515433e172828ca19b155c270c81d103e1f8a26bc4d7018a1382865c68309ca13c2864c01300520faa10fc21f043a430a863c3552186022410e82e70519431604584bf077a11ca1acc6c106be0d62861c6c106b143061b186e0a17f019c20650bd8f4e42ee4018732a17316f42e2867aa16f032c068802ca16b1a042ca90b38d861fb4858c81f106142be03384bf081942b626480d8a157074c2a550a98d261ad2853c0290239429629a84a6a14702fc0668208a14301842238078a13f1884370509d8ad2426e25d84dea1330bf40698208a12f01840768078a12b01842208078a12703c41ce82fc8aeb0b8c31b456f8aea15bc37050918ace157c370508b961a145c58b454d81160edc84545498a9a03542a450878972421a847c06101de10ec03c508d83a615a425d854ea11711fc25b846aa11312e4218840ca10f10c426f50858d860e1c416882f0f21420e31086710cc6420629c83670dc141fe29c86e0a0fb1b0c3e7907b907220aa3f5c82f0fd541e635d9077853641d6361876b101a20ca839c6bb08ae1472838c67f0d1e1a7a837c10f030141b633f85fd0d4141ae35d853d09d2146234dc67f0d35) (ReplayFast.packedGroup 6 0x494e02c8035083e01c28d7c6bf235d494625a86352211493e16d8c30a40b185c902524d81aa031c02c80690d7e2f9c862847317ca0eb41db84ff15e20ff28adc4ff146132ae2e9915b17ca09a4655524b88360ffa892c5af04c10dd68878b77221e07645c4923f03ae2df48928b73244e2dd416981cd16da03840db8059010202ec39188030f1606dc06080d306ea45de1c282fca2b7035406985c30c7144960eb910f0ce6199c1268332a22703845da475b81a6031c360911304a245dc5d9470d80b21c343ed875b04a2001c00191248e1b0164386873522b5453625a910884af453412b5249978a43145e152478ea21ccc0db80c700b21afc3608121024a03dc29e8185031207a2922cbb324422eba91ec1b7018e016435f86c10242079c07b923ca4870a5417a5241a4622c7a91fc6bf095a12c45c290c5170548f60c4818499a706dc06080d30d961b1c1658baf19a60bd291dc0fd038202041a0816f228748548a8873ca277003405d913b0ddd1d9e3ed876697ab1b045ea8c190112450a910c21d244148e606b84de8f3f205c3cf523785ba2fca3d4c78f0f5148d616780e724622fcc1698bff24670e4417e5231810a1b04153828ea36312a48d88c17245f0b8c31a47418f1a1f6c3a0518da31a02ea916c04b055a0874120522b8e3e02ea914cc19068230da913c0890eb948968fc838ca44706240c6919516614886360808905460a4290fd1b903cd487602791c8a4370d040b7521980b203740488071242f46dc38a521581fa0482909c4e90a7a146a908c6c103ae483e1708382a41b18d4628520b81a62e9a904c08104f947de8f88820a28f43e408181b484d7021c36586c90d7e1b04009804f009606140c381cd0369089650f876504d6073487c802718f21b045209209221e021c33986672416276c8fb8225228e0cb2112c6cb0ce6199c35b86c7044a0dac199875d059203c41ce908ea417073487c8013004e443c3398667052a09045ea913901e20cb4199833505be0bd2904c765010e26bc116826b039a43e463c802723ee287c11989daa3ef1b2c36386c1059a0b2c3bec2dd05251d7636091f684d726bc3b28069240e1b045208a1f06722b5c88786730cce4824199824d06021a1435f8abf0cbe19bc363877d061a1dec3bb879b101a1f243ae826b0bc217d456785a507922a8427384f08efb1adc4d7876500d2481c3608a41066a287c19c8ad7221e19cc333920906660c0436586c7045a09a411989db241620e43be834504e20b1416580e7211d482e34288190d41482635b836b062e075c11291c704c60b845fa5207a21e19cc333815523960cb2902c63517991dfe417877ea407016407081bb03ce04848a8874e974f030417e44cf8d921afc36285490aa6133c2be4b4d81e20bf23b2cba70eca2d340a58b98a403019c25c83b5081947fe5c891c581ce0adc17a476597321d940a88ba6a11f0b7c17e476597322e3c3b281bd234a0c645cd4765972e1b2c3648111035e2e6419a895b163a46545c880e7010a47fc5cd920106360b7c5b5908f05ea016c8e28b95225a0a5439982d3041e200c3b25201973226bc5c991e504c604ec57551ff972e1b2c3648111035e2e6419a895b163a46545c880e7062e0c641708b9316d60bd402e820d238a0a541538733172a44b440182d10ecb1d9413f5195810a039c15b9194a3fb44e45cb51fb840e15f28fcc81d0f2547de11082e5052547d62aa85488df71d9c00687db0df51a7634e91f38d86206c417882ca3e320343ae41318d961b14098812d074928ae31a8b8c89c313842ac49399272044c515514783a244e48948c79004e004c8a382408fa320bc3e851ef885e136a40ec81f103947b619a83a4a3d7443c5cc47c1905e1f028f4c68506020c3a8f3c47318fd479633986670665478e1c88b98a3c30c0418651df98fe12bc64451dd810e1b04148828f004e034c87c510f83aa443a8ecc0870d7e1b048ec51db810e1afc360802f00622ccc5ac91d98206066c0c251d7897a18d28eacb950c2e2e8a404c0c101d62022845d08b15d5474e2648634a3a312f406c515d80b630ac610915d039243d28d7c4b1095a46ba8e7c0e3231547361778634a397040c89451c984360902885c0c1018e442a58ed1c923962c740c58b20a39706440c68b4ca3932d3c5c7818f1645471e36091c6844b1a1411251c7866a0e0a112c301044946968d28b6b03722db28e2c12101fa03e45a651c384fe02ec89d87608ebf209c3af51c18d7e308c8628c20a37f1afc23791a708ea00bc04951bd842a16e412c51bb82422dd28dcc74f236f205c38451b58d7e2c348628b08a2df1b0403d807f01022e4c5f981d722dd46ce02d8120a3631afc25784b3235f30248628c06824f016c05d914f024d46a607b80fd235146b635f84ff0aa6304a112c30d044a0d0a8d5c8390ef946a68948b92a34f1afc04590c508de2cec2428ca0a34b06ec0e08b8ea34719cc3338393065d468660485b91939467e4148712a33b303488e8b2aa3371afc5c98ba30b7243145d0507b8cb61b0c83d880ea33332848c88cc0a32f189c55f5195809602a28a6d14d0ead464e02e9174a32313148b8518f8372063405d8093231b1c744138710a317021402080a8a3131b0451f51878d961b2409a9185825e06ba8c1c6cb0d92010402181b2a23b)) (q (ReplayFast.packedGroup 6 0x1afc3378667240a431423784730bbe11d41d6923b076e447491f8c0322ea2cec0c691be980701fc6018b2b006a0634049517580fe01642dc917507fe01ac20d918f166948fe02c8bb117862efc91ec5b9249548ee00181cf178e476c00181cf0d8a1b242bd80c701aa076c25a81b700b201fc05d872310061e2c902871d104e1c443608c8106820dcc51f8a3903ca46fc2dc8c0ca40b06dc35f9235240a31fa91ac34106ed28ae35f86c114562eea8fac617146946c600181cf03b6476c07f80d30d7e1b0407080dd171e2eec5e48bcd176a2c8c5e39231223a2ecc515cbc50682185c28b8a348007476c00180ff036e034c06380590d822dac5b98b8900fe46c491f8a2b16ea0a4c015821d16e2098c87f8b8d05b247d488c80dd24822dda8fac0d5019a16bc2dc84151705446688c82529457000c06a80d31456000c5b982d123b62e2491f80ff16d61afc8fa8b85240b145c8ffc617157d47d68d880ff16d601fc0db80d5018e016435f90c508e62e0c1d683b70b722e0401a841b07fe1e8c3d28829102e1bbc390800d017603ec0708b4b16da050c5bd51db8ce6199c0ef81dd066546c606980c70d82082c10a829316e9444e35f84af09664922001c003222546be30b8c1c8007034c08f8003234603040698bb924662ed28d4c1d303be2eea8b7c40f082e01ca408c82f1022196a598c29504f91cb62b98375885a137a001c72d06ea444c00181df182646bc8d4916f01fe2e4c07081b701aa034c02c921524061ccc0c6880316561c8c91880bb17e60b5492a472da2260dd40018bf48ba70ed41f5400381fe174c5cb8b990722000a2e9c1b701c2016403f80fd242a480c396873303120634413880300061c14391875922be174c1c88b30a2bf0164131803300dd2cc6598919517b5444e08f91e4a1ff03540698634a1e303f403f8bcf02dd323e08f80ff03c21afc6478c80a0db124c0554c8f8a9215846414bcf8d7e1cec414874d15e347d40f44375870a038407f81b70182034c02c837500062e4c03f92150e5a1ccc41388030e221c8c64780bb20da2f3c0198bf517fa0bd491a829515e22caa836c0ff172601fc1c280e10182034c5fa919505ea2cac14a8cd3805e2bc2647d1b117e9000e07f80c101a6000c17e8b96800706dc00180e100b201fc90a872d0e66209c40187050e461d649058b2f0ba600bc131806e95e306340484713986248845f8400381c206dc06080d300b21c4c03f92150e5a1ccc41388030e0a1c8c3ac800304c60bf42e9c1b701aa034c5ea821505a202ec12c91670b5e18e46284375870a078c07f86cb0d9206c41ba871300fe1b2c36481e301fe06c402c81b70e26485439688270e0a1ccc40187590006098c39888170e7a03f40c480d30ba605c40b7851715e22f54625827103be48a2578c0d3246247145f68bd103be48ec5ee400381c206dc06a80d300b21c3403782d105b2000c0198bd504aa48c42d7863918611c4e07080ff036e034c389870d05a22e5c9188b948e2703fc069826315e1174e0c480e101fe06dc02c86bf0ba6200c3998751242a04940f48ba30aaa43142a48ba109fe2ea22e9c1e301c21c2c38985d295e347fc5cb47138d961b240f180ff0362035406386bf006a1c4c237911d0916323a389c03301a61c4a2e9c6cb0d9203fc0d881af01a60164034806f00e2098c2e9871397ce471461f45d38092035406386bf218a11bc239848b15e2029c87f43758d961b240f180ff0362062408f81b700b22e4c03f80fd242a1cc440b873d02e20dd4604911d18190dd633986670a2e304c0ef833281ff19cc333910f03ae0ccc06a80d3244e496c13a925101fd09d6040807d01062cb4611911d184d03fe9138375039a075c0db805904ea30745d980e10ba602ec39080ff102e00048af45d3a44e035406982db0c6a30c207fc375039a489c5d980e124b606dc06080d3018e016435f86c10e3a1c8441388170e221d2c3988121247a03dc1c281851832062417a80ff052a024213ac71306ea075c0db805904ea00048ed812105a6455213ac71324b60dd40eb81b701aa034c06680c700b21afc3608275030a009c01480f708e6048439988030e461e9c05d82d305aa098463f8c890b5e174c8b98c7c8e2703746694275839a09d488981d704ea2d3c0c4925b02c208940db805901761c8c07f88030e261e2c13b8377186d2d3e1698c3684eb496c0eb81b701aa034c02c827519a603fc05d82d305aa18d464440ff86ea07340eb910f036e016435f86730cce1c743908723104e205c40187050e6201bc038812101f203fc5a79247065a0ce45068ac10d0a0c3c878906c969f2c8c8ec8b4e99a7058411281cd01aa034c0708bc7164644749028bc484eb06249138161044a07340db8059011a0374389829504ea0a5c05d871d104e1d2c669821b04d60902389c0dd24b60dd40eb81b701aa033402c809124321c543898417102e20a4398871f024a02ec27f82d305aa31f464485d30825496e9138375039a07640eb81b70182034c06380590d7e1b046428bc91856038404082d324b602ec38e8721104e205c388874b0e6248f4090838501ee000407c8c4b030a2d8c17a818923b20a540488b44a4b7076406a80d30d7e496465a90c5194e12cc31a8ccea4b3035406984ab095e329c66792578ba618e292ac635182d) (ReplayFast.packedGroup 6 0x41b6080800117a3489c613422f8002489c07f912d21fe2dac91f81b700b202ec0b491e70e46200c3c5822e96e32dd458f8b7122162cc61078b30966b0164091422f8002489c5b581b70182034c8bb410181fe0004913912d247e06dc02c90ff16d602ec39188030fb21c8440b87310e3e20a43d8873b0d7e1adc3608b3524a249846188adb18460ecc8928bb3248e08bc9228c2b0a2e118c51b81710a86185419f810109fa41ea117c3b30e3e20a43d886ef0e3a209c3ce8705247e479c07f8001244e44b406080c700b206240c5919516a62f44024803320da02ac60f8475083611741ec807302ce08bc0065261a1fe2cd4928834101fe0004913912d247e06dc02c8b6b01761c8c401878b23ce0304069922716d645de8bb8370a4bf030406982f8a4bb03fc0009227225a48fc0db805921fe2dac92dc0bb0e46200c3c591e70182034c17a838506e1495635f86c1146e28c428b84ff17094946000922701fe493e112924ba3aa2eaa924c61708c541b606080c720d9491607f8001244e2e540db80592489491e0009227176603fc5ca81b700b21b2c3648b2d036206348a58c2b248b0774920d21516e9452e35f8517129d44960db81cf03a62dd461584ff0a2e150a5b5c2d3249d2cd691f90ff01fe0004913912d036e035406980cd018e016435f845108de11cc23f911d08ea2cd46188c1f05b6325405d4b35805648fc07f8001244e44b40db80d3019a016416980bb16d632545ce8b35068200bc892918f039e2efa892c6c122b62e0264ac721102e1e941d6802b00b2106c89283fe96d703fc0009227225a48fc0db805905a602ec39088170f4a034c0668b6b03a644948a54b6b81fe0004913912d247e06dc02c82d301761c74413870516d649045df4b6b85a648fc07f8001244e44b402c8b6b03ba2ea464a924716892dae169923f01fe0004913912d00b249145c08b1f16d6491e01a918ea48b03fc0009227225a48fc0db805905a602ec39088170e621c744138705242a2e74920c035083601c291fd0ff07ea000491380ff036e12cc2589181175630c464d8ccf198a447464481d303ba2d241a08bcd171a0634878523ba35232140e88bc8a41b0c5c5bd51e78002479c902d111186d479e06a80d323ce459c9064935831a24d222dc6171481002e16983410012002c0ba845b0505479e07f8001244e44b460c82d3036e016405d872310061e2c07f8b97000206dc9138c1923b70b4c91a5113895e444a8a5c0d5018e016435f8cb5218a11cc65383ad076e452a889c6bf222612d48ed45018e46200c3c5837689f703f428b861502ea150c19f850109f641ea8edc4b303a645828dfd0c51969000e0db80030d7e31fc8628c7d09fe049a13fc001244e307407f912d01aa031c02c86bf0066083c006827f075a185c8f35181a30232b42558cb8a36332140ee8b7ca2eb1c7405d516fa23a31fa000c0d501a618d40005109989e170461e40038d7e12b42588c7f218a31f2000c00303b600043adc75b05b20b6c5ff475b982e0b5c6444001a362000c0e781db23b603fc0db80d3018e0164360875b182e2eac5e68c89199e442403f80bb0e42205c3ab800118620a4c105821d17e2098c128400181fe2eac03f81b700b2442405d871f10521d8439d80d50182031c35f8341042a09f414a8b6902de05cc0008517197211bc23a918f19a72d2488e8cc48eb746c400181db23b603fc35f875b182632145d48cd318560d048b784af096645868b08cb4a2df334c615821501fe2ea403f81b701aa031c02c86bf01761c7c3908829102e1d843d282830c2e32d48628473194e0eb41db85b92297492c64a4cd381fe2ea403f81b701aa034c06680c700b21afc36082930056082c10e847317da32d41318033095e446405d85af0b721c74653882715b11d6e8d8875b19a645bc5fa80d322ea452c1318bd4a2eb034c1068bd4a29712d40db805900fe452a8b7c0ff172d334e3ad80ff22ea2e5a3adc4b5236203fc0db80d5018e016435f875b044a2e4c669912d172a475405d8617218a11cc390919b17420eb41db8817173a1e949254cd381fe06dc06a80d3019a031c02c86c1052648c4910802b04162c845c8807d005e098c05d91190e3a16bc2dc882717422b66382916e8eb712d48d88003039e06dc02c807f01761c8440b875722ea2b645d8924504c61d6a56cc4b5236206dc02c807f01761c8440b87a522ea46fc39188030fb21c7441387050e22000c0e780ff01a6031c3608ad9240a48ec28b8c23051e48c414a8cd3167948ee8d88003039e06dc06a80c10a82155491d8c2118520dd4613523b81fe034c36586c90d7e48c491081b1129e06348af8b24a40b1b2c36486bf18122fcc28b923103622cac0c6894e95b312d48d881b700b201fc05d8721102e1e948ba91bf0e46200c3ec871f10521ec400181db0d7e19bc33386b70d820fd42ef920515b22ffc60485170766118c51b85431576160c19f84fd09f241ea902c4b5036e016403f80bb0e42205c3ab871d104e1c4406980c70d8216e49028293051e48c4910820b052a094c1318cd31649481635f8c230a2e2aea8dfc0d501a6031c02c86bf0d821144239802b075a0edc1498c1f17e648f48e05175896a46c40db805900fe02ec39188030f161c8440b87570f4a1c7441387110006073c0ed80d5018e))) (q (q (ReplayFast.packedGroup 6 0xc07f8001244e44b40db80d501a6016401f81d103a608bc31c8b6301761c8c401878b01712d861a087098d82116a22ccb890a2e2e121b9cccf0a2e09fa05cd227246a05b201fc003000206dc06a80d30d7e0dcc0ef81dd007e18e422c87090502431492b91df06822bc487880b895e32e342578b84850307740ef800301fe0004913912d036e2f0c5e782808e13489c6109257169518e631c82d305aa31f492b8c888c73489c60e8c2124ae2daa22cc03f06e607740ef800301fe0004913912d036e035406980590d7e02ec38f88290e761d8414090c524ae114c22c816f000e03f41419141171911661b9803f08a61c74413874b03be06dc35f834115e22eea229c721102e1cc492242819706308463e80fd243500fe31c90ff007e02e68898bcc807f00049138003169602e40b381690312479c07f912d01aa030406680590316063401f84af234e2d8459e8c9d232a442c5f382950066083c13e8763102e1bcc384800d00e20eb420b840c807f063405c816702d21b0413f8b69169211642298295056e3314514828117e200fc3b188170de52d2e8e084af186118e61b981dd03be0004913863916962d7e5b5926096970dcc0ef81dd0c7205a40c4800323ce03fc0009227225a06dc06080c700b21afc05d871f0e4220a440b873b0ec21ec43988b57166243145a58bcd23522f14005861708be0a0423a808f052a02bc5914b4b82d206240ee91e701fe0004913912d036e01640c5818d242a2d2c58f919516e12cc60c48bc3031606345af8b3b232a442c5988be496af03fc0009227225a06dc02c80bb0e42205c39892408c73062400191e701fe0004913912d036e0354069863924ae2f0c5c18c2118fa06341698b3b232a32ac8828be486e7000c07f8001244e44b40db805902da2d8c1b981e116f6326c16a80bb0e42205c3988b57242a2e225abcb570002489c001816d01fe0dcc0f08b7b19360b545b1912d036e1afc28b9107218a2f148868b84a20f000c07f8001244e44b40db8bc3221a2e0a5abc0ff0002489c896800316c606dc02c816d06e607845bd8c9b05aa02ec38f88290ec21afc0c48169220e2d5c653510782d2062407f8001244e44b48f3800316c606dc02c816d06e607845bd8c9b05aa02ec39088170f4a1c7c41487610d7e145c88390c5178a2e140c5818d16c22cf48ca910b052a4492883c51701aa2f0c64e8b81831a469a5bdc00101fe078418b800301aa034c92b8c5c86e700040018b63244e05b407f912d036e01640ed822f06820b4c05d83730e3e20a439d876102de001c13e829501fe0004913912d036e016492d4b6381aa034c35f8635229a329c92c91be86e706240009227000605b40ed822f05a60d0407f912d036e016435f80bb0e3e1c8c41488030ec21e2c87f8373194e333c5abcbc9218a062c0c68cb516c62d1430b910b052a0a021b9c22f05a60d0435f851704fe0dcc5ab8bc3218a28aa5abc6c90d8a1b040c581e5147215e409f813316ad09fe35f9106845f1afc63e8c85218a145c63f416da382145c615400381fe0004913912d036e016487f923f00062eac5ca822f05aa02ea080c61718fd000e35f816d00061b0451b816d0006458c08081b704fe2dec0ef91a921e22df25bdc16d22c648fc87f80ff0002489c89681b700b2078464d8b8101760b5492e80fd16e909fe0b69163247e43fc0b3827f03be49745bd416da2c6040487f8001244e1afc0f181d124763074644924d16fa13fc63f86170a2e2a92001c00322c6040491f90ff01fe0004913912d036e01640b691b10176498c35f81e1248e326a8d8d163020203fc0009227225a06dc38f88290e7605c407e920d16f905b60019163020248fc87f80ff0002489c89681b700b205b48d880bb24ba498e0ef9261983a0b54644525d8002489c07f81b701aa031c02c86bf03c2326c16a8b75185613fc28b8b3518461ccc2398803075a0edc3d383fd0836307a8d8c101036e1afc38e88270e962e0457891a897031c8440b8731036e016490a9163247e000406a80d3019a031c35f8b890a2e2e142398c95076e2e028b1c101247e43fc07f8001244e44b40db8059023e076c8d88c1d19120b5405d871f10521ec4926916318fd493607f8001244e44b491f81b700b2040487f8c89183a0b5405d80d501a6033406386bf08e632541db8c7a8007040487f80ff0002489c89686bf02d2059492681e3039e074491d8b7d183a322427f82d5154a185c001524d84fe077c87f827f1936076c00092270d7e2dec923c2d522ef2dd46158bdd89fe2aa25bdc27f03b6000418b923f01fe489c89681b700b202ec39088170e622dec59a84ff18e109fe0c48101247e43fc8f380ff0002489c89681b700b230746448bbb05aa062c0c680bb16b22ccc38f9195221620a45ee82950dde1d8413f512581fe0004913912d04fa0a041078bf117da185c9264101800243fc07f9227225a48fc0db805916d602ec080822fa47e43fc00080ff01aa034c06680c70d7e49442398c95076e2e72080c1010002489c613822f01fe0004913912d247e06dc02c90ff16d602ec38f88290ec21cec8f380c101a60d040b7800704fa0a5417c506d88ea11ba5a9cbb303162d4a117c22f01fe0004913912d247e06dc02c90ff16d602ec38f88290ec21cec836834102ea001c13e829524b9) (ReplayFast.packedGroup 6 0x2ec38e88270e221bf45be828f052600ac2398471096e2e045e7c169177f29043138a3e975f00bc04a4b8188ea0a5402c80bb0e3a209c38886670cde177c04b8b41014e25664ad862712b12df631c914d00fe07141b5875b00b202ec38e88270e22199c35f84fb218a19bc2ef808b0d8205b45f985b9147e05a46138131096e00bc83680928dfb022c03f86bf0d8230c41478293052a00ac10e847117e211d489f8033012a2d2227dc51709f61bf463f82e1187d1bf628b84fb0dfa0b7c61f46fd8c72145c37e8c2309f60b3c8a681c500fe01645b180bb01c22f141b586730cce2dee199813706552d8e1a08b59838a140237ec4fb0a2e0b7461f425784ae02ea27dc4fb0c72145c65c914d038a01fc00080590dfa308c16a8b6316f631fc37d8b5901751bee07086fb17892dee61186c10682229445080d901ea30fa5b1c6390a2e32e437e8c2305aa45340e2807f00b203145b180bb01c22f1461f82fd073a317a5b1c5170dfa308c5acc0010d822d8c3c5c72310061e2c5ac4b71818a0bf25b4ccb90cde199c3608b688dfb18e428b8cb9229a071403f8b710dfa2b625b8c0dd187e48c459e4b698bbe468451f4b6398fe2d8c1c14ad980b21b04044875d0526302400e802b0416087416c8be70176098c019871d2232209c2d78ad923412d8e62f8391187d2d660e291da8dfb032c31c8517197245340e2807f00b21b043ae82931812082c10e82d917ce02ec13186fc96af46dc3b146398c722d5c1718c4a96af475c31c8cc094570e44638472d8b5e18c231cc72d0c720b8c16780d70192145c0e2807f0d7e28ac862846f223a11fc23983ad163e18bc2d78c3d1697016425886f515e12c7e06e8b2e95e301643d283ff083630ea515c2e3187d1cb631c82e318851bee89c8c3e81ff1b040448293003a03fa31cd1d70c7103fe36586c70d820224147829301b2087407f4639881a13ee28b8cb088b3007c06c440d898618d207fc0e9059900fe360808905d20a4c01586bf098611ca003c4bd00070ba431a400181a6035407f800301ba00045908ba5223a18d4928400189f61afc3608a37000200fc0e88341190600fc0e880d5000e00041a08c8108b231f2000c0d50002001c27d9227019a1afc6108c27185210b4532840d08260ed42e48c1f083e30ba27dc00301ba035400391a709f632cc003803f01aa000c06e91a709f632c422c8c9c89f7001c01f81d30a2e329c66381d31982035422cc0c10e59114e2b984de800f00fc0e981d1039e000c06e8001244e1afc36090ff000e078439381018d7e32145be8c8919022ccc27f911d02022a920f0c6bf22ed001e01f81d3039e074400180dd0002489c09881e105020d0422c84530a2e001c625445988b211865a2911d19811166360915a88a7495465a40078002489c00180dd007e074c09881d105020d040e781e101fa43fc05a80ff225a034c1d98517199e2d1430b800717da46540f991c4850332146408b330a2e45ba0f0c459163e44745c3413198562cb46138517223a308a01fc00301c2000401f8317177100fe00180e101ba2c8c5e3911d178a00049138bb321fe2f3430b86bf0d822eec01f8341076228d45df8455092628a201fc00301c203745918bc7223a2f140009227176643fc5e68617176a02d407f912d177628ac1a08bc903ba2db407e8007175e086c15b9126800f0164019820f0df60a0a001c00101fe035406986bf0006001c5d090c524ae4942003c00301fe0004913912d036e03540698059007e001c0e781d103a618e45b180bb0e3e1c8c41488030e761d843d887d903c2495c35f81e1218a0a040988b5701fa05d41a091ff18fd04c65c6813119110a0635f86b715b630748e08b75185630c427d8abe83c32e0c6108c7d026303f41a08174800f00fc00180ff0002489c89681b701aa034c02c86bf0d8204c40ef81dd0c7243fc0038281218a0784229873b10521c7c05d872723bd114e0b8817301fa0d045be41e181a60354000800303be18e407f9227225a06dc02c8b4b08a602ea003d0ff026207740ef803f000603fc0009227225a06dc06a80590d7e07840038461218a2bc48ef80fd0682450c0ba446197862e048c0400783c243fc06980d50002000c09881df0c72077401f91e701fe489c89681b70182016435f80bb0e3e20a439d87610f62001c23090c516ae03f40ba8341191d0016002807096af2df45c28b3180164922230cc7d06822cc20f0d0ff01a6035400080030262077c31c81dd244e2d2c5ab41318002489c09890ff01a60354001863919360b545f04131a1fe00040018b63007e03fc913912d036e016405d8131062e326c23081e10d7e431407f8001244e44b40db805901761c7c41487b10e3a209c382803f16b2492462f4b5981aa033402c83ad000a103420b807088c3000c62e41e18002489c60d41318e46200c3ec871f10521ec43b0873b225a06dc06a80c10d7e0784098817302e20024230834118fa3224862924918fd118639188030fb21c7c41487b118424704615845d08ea15042aa8c27185210b426c4131836e030406386bf031204c40038b5318fa2eec862818b031a31fc5ac8b330c2e0124230847501552d4e35f86c10e4f0d0451b4007979a32245b48341052a05d4003827c82631afc5d98b53185615040f28131149502e639380ba807f)) (q (ReplayFast.packedGroup 6 0x2cbc846919117852cbe29d9198964712ec2628ca0944b025c0b380e101ba2c8c0428be1179e0d0406d800100d21afc33786670d820fd45be854f17ce48bc5d88cd30bbe44742378bc7181a122c2b285b9165e112c5124be780ca0b7c06c4b7d812e13045be4b238d7e2d048468b2297630fd435f866f0cce1b0491785df0a0242345e28bcd1762185c27d45019962331430b850097c31afc5da908d18852f3e35f8bbf211a2ecc22c8b22977f2d0422c8c26970330c422c8b4896fb059c06e80970d8212ec3c48cb118862d0422c8c270682116a280c3f50cde199c3608501181924d604586bf098211cc1db80010a9e11bc1a0922f1886447484684d112692cbe20d8c92926b1b2c364816103621b0461d8b2f176a106c49a41678d7e025c000913d02cd2d6604586bf08e60edc00f846f0d8e0b7c09880d901ce42923abc0590b5e4464133910882cf025c00086bf0aa6059c3ab8b61012e12ec6584b4b818a035c17c4b3b89922c96176863495e313249174789897613246624167812e1e240b34a3188a247042598c31081a0b8c60c47898d7e000489e4167812e000431c8789012e059c515d227145505b6000917082cf1d5c16d81c3012e28ac0b380010d7e154c25d8c4282cf022403f80590176025c00086c105ba488422c828f05260a5410581672322327438f88290dde1c74413871100fe01645f28b3b006605b20b3c07f00b202ec38f88290dde1c744138711146200cc51f8c0916560ecc0b34a3f80b216e4131911894631c7c41486ef0e3a209c388807f00b22f9c59283b3005e059e0b380909457000435f8c270976154a3abc0970c721d5a3c4d19123011d5e00086bf19963314389c4bb0ac2153a128c721102e1d5c61880890eba305c1b5875b00b21c4c131820d04a1118625584608dfb0b5c5fa46398d7e000414044619846001c65842818992154a04bc639012e0a0437e828308aa3212141c46100fe070c141446181ba1182141cc4b0d7e43146678ca709660b5402c80bb0e42205c3ab878900020b7c1414789999e0b546538059237a304a37ec097050230ac625800105ba0a0e0988cc0850318e404b8ccf196a0a0407080dd1792312c5a29139190a116414146159826333c33786670d82329c280c5df09f716e451e445985ba48c2140c097196a0a04642809708ab312c00086c105c228ac1c142818c72025c6678281244e0a0e5b08c2a850318e404b8ccf095e01fc0e1805905b602ec38f88290ec2304c1408c2b0c2e0d0410a82828503025c31c8ccf095e01fc0e1805905b602ec1408c4a86ef185483d428181121c7c41486ef0e3a209c388809700fe016436082dd24620a3c1498b45052a082c017816d975e024422a816782ce003204bc0970c7213ec0b68281240a18e404b84fb02da0a0400082df0262320418b8c668503071403f834106ee0b7c5e7828086ef0b4c03286bf218a022c000828101b6038406c84b7188632845e3850108b21e9440b878906ed140606e80010116019406d80d9096e2d040708bc70d7e431403486c10b5e09844bb802b00da11c4513848b08960544633445981b6453402c86c112ee01b4200853d05fa081c51c428185a6453402c8501017505b604b84fb0c7205b422c86fd01ba0a041708bce8dfb18e427d809702da116418c808b0d7e035c23983b7075a0b3c862914d038a01fc02c80bb0e42205c3d286fd05c230f45a585b917e91bf631c831900b208bc5ff923d18f5116635f80d7059e199c862866f0bbe45340e2807f00b21b041a08459017603748d38cd3147e16e48ce4459859e2d620b6c4fb000205b422c80e101ba0a045e786f5826244e45e34459812e18e40b6831905aa1afc27d90c5011645340e2807f0002016405d871d0e42209c40b87110eae1bd461e8459223a153425b846f08e611d400f83ad01b22bc407985b918062ec237ac639229a01fc0e2809702da0c6416a805901761c8440b87570d7e13ec862800102621164650413181161afc098445985aa01648de8c0c82db18e433386bf09f6431433785df012e1b041a08bbf18a21afc0458001198a04c625b80f508b211ca04bc0010d82025c098922702da3074175838322220c941c2913916ea2ecc07e84ff240605a45184131812e04c437a82e705ba30da37ac1310c72025c18c84fb00021b045c086f50eb60b641c18bf507222ff237ac6bf01161b04149802b08e211d423984b7051e0a5433390c50cde177c8a681c500fe016405d871d104e1c445d78b4109162df218ccc9b191104c604b86bf09f6431431c914d038a01fc02c8c3117e6307416c831917021bd40984319812e30741708c1882631cc48ae8b750632306a04bc6fd012e489c16f8c18812f13ec04586bf0dfa035c239802b059e1b0409882dd0522025c5e7cb1f223a310a04bc2950c72199c35f84fb218a19bc2ef808b08e60edc237914d038a1b046288b7d223a2efc03f805901761c74413871101161afc237847502d2025c5974b7d8d921b1c36084a7014e2f3c4ac41318c7230c45be80dd02611bf627d808b0c7245340e2807f00b21afc5c086fd00ca489c0b68b6b01762f442a684b7183e32542394b818116000436080db01ba04c4149801d01b212dc621923116811bf631c836b0eb6199c35f84fb218a19bc2ef808b229a071403f80590d82) (q (ReplayFast.packedGroup 6 0x3ec07e817295b71afc8b24aa5a322312a512c3f50cce19bc2ef86bf17ea322462848eb989613fc5bb48e796a630da27ec75b144a1bb2128c2d117e905ce5bb8c4902662d52002c09700021afc0028065244e0b7c12884a911d618d48a68173063212bc27e88e682e7453404b800117d646440b948eb89520b7c1fa84ab0962239c098922f2301239e35f8cc119622d642a74251800a09440e18c0322722fb412b4251800a0b7c9138065012e01fc0b0800100b21b2c36486bf0d820944473913907060e141928adb0c6a326c59182d501761c8440b8731154a03d409880d9010a23ac0d88617109e2f140c68b3c964700046138bb316ea03d407e80d9240602140c68b2c95b701fc02c833f05060b5405d8721102e1cc455284b916452a9602c9215170d239e128800505be489c03280970002115431a878b16a6150a3c5cc81063203d4098878b01b1150e35f8c2709fb03d447980d888ab0cfc5a98377990212e463e42838506331425c8cac867f309c25c8c20850712f42638ca084a3025c00086bf04a20a0c9178c9b09fa0cfc2a98454850709440028325244e025c03f80590506326c27e833f08aa12ec2608c2719620b541bb44fd84a2001400082df064a489c04b807f00b22e1c5ba813105aa2e141bbc0bb15b232cc38f433f8d7e2f72141c07f0d7e12f427c8c27170e28ac07e84ff154a09e40934251800a0b7c913809700fe000402c82830c6a2d7c05d871f10521ec41bb8bb900fe0164002922705be0a0c31a8b5f04a10a0e002922700fe016419f84f916be02ec1418c8109763212141c71f10521ec427c8005244e025c03f88e7050612ec260878915b232c227cc4c9097a330219fc00505be489c04b807f000201646088b5f01761c7c41487b1067e0dde60e8c81063204c456c8c7e867f01fc02c82518176025c35f86c10e4e1c8c40187d9000a0b7c913809700021afc35b86c104a2309c56d8543026228dc55f84fd09f2308c19f837698231afc36084bd19021c9c613478b8f1631fa5f5c6bf0d82329c6158ccf218a0d048fa8cb497731c7c41487b1000a489c00086bf0aa60a0e04b807f199e30ac1418ad919692c8e90a8b8295b30ecc9244a2b8d7e1b0451b48e7a44e28ac61542578386071464240058002001412b84a9245e0b8464d914d096612bc8cc81312302464465a4257800a1b04170800107060e4489880970d7e095c4738c0d01ea04c491780d91812326c04488eb0c2e2fca473c005012e095c9178c9b0d820b840008383072244c435f88e718ba319c86280f518be036404488eb0c2e306a473c257000a1b04170800107060e4489880970d7e19bc33383f5245e326c2ef85b918ce239c07a80d884af001489c82570372002c25d8bc684af001436082e100020e0c1c8825718ba12e4633489b80020b843608383072244e45dc42579136001464d86c105c200041c1839117fa000400282e10d820e0c1c88385227201fc02c82d90b7202ec12b871d04c6209c5dc8bdb0e96488c0f3489b8002001417086c107060e4425e8c66801707140dc8bc8800b001464080f5012e000435f800b245e0c6413f8c7d00ce431463f878b01b20b748ff8c1c8f171afc04491af11d509fe18c8bff04fb1afc337866707ea323a005c00519022ffc04b86bf0cde199c25c84bd192631f2002c09700021afc00284a90aa6002a0b9c6bf095200042a78ca10ac23292005c6bf0016453466784b3095e46fc64a400b895248ba002c00502da025c35f866f0cce12ec26284c90f122c8c6478c0c800b025c00086bf0d821e2c0028c0d01ea28dc47788f301b20d0491b4005838601fc02c878b245e1d6c05d872310061f6438f88290f621c744138705012e1afc3608beb07ea002c39386bf218a0fd403381c300fe00040b9800523820b7456c4173998230ac07a8caa800b019c0e1809700021afc47985410aaa05cc06c82dd184e001420b84de800b155404b807f000a117423a84dc82e7058436586c901ea039c0788bbf178e06c4057c18d2295002e0e1807f00b202ec38f88290f621d8439d80970d7e1b04662825104fe03d41a082150016117444d817304fa11d40478189052a02bc5a44beb812e1afc33786670bbe325464480970d7e1b0439382508f17070c04b807f00b21afc3608c3b0eb602ec38e88270e0a1e2c5f284b9181a28dc1a08c272442457c5f5478b838601fc02c80bb0e46200c3ec80970d7e19bc33383f50bbe1e2c6098c0d182e150c55d83fb0b663044532844318291e2e04b86bf1912070c03f80590176333c3c582509877035c0e1807f00b2130c25e84c7196233046068ca105ae02ec39088170f4a1cb48b98b87187632f2659c8290f6132ae04482dd01b111be045846e992b1afc3378667195a177c8cb8aba980f039c06c4be5812e1afc3608c07146e0d04610922117ca098c4cf4b2b97e61164595400580b20012649c319191f177c644c5b9157531ee5998459183930ee3398667027e0caa0b3d1cd0631025e04b86bf0002059c2a94c1f8d7e32048468bba980705840dc91a5064a2eea5f8c0e717cd1bd617086f497db1afc846913919012f0e35f8bb1811611ca5bed13101b1059e04b84bb1886000406b86c102ce025c25d8c8107060e446334b2f978a480c5c24a2585b22fd20b3c09700021afc0b380e1144a) (ReplayFast.packedGroup 6 0x4dc3ad80ff00021afc14181cb0aa60b7435f86c1010e00040c380f7221e00141128059000e0cfc1c991c118122e1410a81210e66200c3ac862704b10e4e35f86c1010e00040c380f7221e00141128059010612bc30b8b7502421ccc40187230176038406e8bb318f22cb219fc005000e1afc36080870002061c07b910f00b230c466785430102453439988030e460cfc05d4283800a0894000805917422eac5c98ba30262020c257922108b246445c88b21000e083413180dd0c4e446213ec0ff00021afc2a98667026e19bc1fa85df0eb603fc002800100b21afc003828308a2022c2398029075a0edc87c8b9d1756466c20d84b307fe243c3d288170e4202ec06e827d223a2c82141c667026e03fc33986fb05050cfe07080dd07250a0e333866f07ea177c0028001174a2eac5c9813101ea16e404482dd121a03620e5c6cb0d921afc36081ca8263001492740ff826e001411280010d7e035c393800701fe489c5b5813105060cfc30b875d193a12e4658413181ae04dc9138639221e1afc36080cb0002061c07b913303121c9c25486730cce0cb43c4813104fa33045c38c2709fe02040934789818a035c002822521260bf41c2872d0f12185c5974789971a480c5e6472d96ea480c5d94639800a08940008ba5175604c48ea40ff800a1c9c00380d7019604dc11280010d7e1b043ad863905061cb48878187004e03dc149833f0c2e03fc3aed0c50262328207fc0ff04fa12e464e472d974a12e45d0472781ae032c002822500021afc36084bb0f1213045d28cb1030e185c0138293184d18e633381370cde0fd42ef80d7000a000431c8131198a2e946068cc10b72443c5c384ff155918e60028007026e1d6c33986670c721bee88783328c7312a406b80cb000a08943608bab17262e8c8ea8083244211641498b911642082c06e8a3e81ff12a4002822500b203fc04080bb0e42205c39885430c2e04845c2454380b204845c640ff8952035c065805901fe020c05d914f2375150688791e487272f3463c8b4886ef0b5c5f9413782ce04dc64041cb810e44cc0c3801b0206072c06c413785c6059c13e81370c6909f6002800101c203745e38b4118f22e9209bc0050992001c26384a9019604dc169808102ce000402c86bf0d8202ec39088170e620ddc5d284f9221e061c13e8b8686ef001400080590d7e1b045d0910f030e2e0c07b812084fb03dc87a413782ce2f4409b41cb81ce03c40da41738f421c120b3c4bd245d025e00280010d7e1b045cd8c1d010e025a09bd22f03960b8c00280cb09861324263813702ce03fc00382d702e5072e06e8bbe82e7020c25482e3000a016405d8721102e1e945d284f90e5a443c8b98b8682cf001400086bf0d822e8404b8c20826f001400086bf0d822e4c04b8bf281ff001400086bf0d822e8c6118097a2da061a003c1c703962e248878ba8800b000435f8097000a036c070800701fe2c7c5da8c43010a447437d8137193644440b98bf5187a12e42a08c190c2e267403682670c72298a09bc2ef097a0e4c5be40ff800e0014070889a800f025c0b388e7012e00140b380ff000e000409b82df00ca1e2c1bb80dd01c2307c0808bbb0272320a09bc167012e001406e80ff026e1afc0038b3306322ffc88e8c7f0c2e07844ce816701fe0c6404b800501ba04dc599911d18fe185c35f806d04ce298c2178c8683c32ffc18c86bf0cde199c2ef8c7d0b722ae2003c00702cf025c00280dd01fe04dc35f8167163e3064042875d17ea289461e899f000a025c35f806d04ce18e453241678002025c00280dd01c22f3c63d816700ca489c16f8bb30a8611540f081391851059e00280dd165603fc5c08001012e04dc06d86bf02ce09f464a806711e6036416e899f000a025c35f806d04ce29942178c2e82cf025c00280dd01fe04dc33786670972177c5f285b90d7e2aea09bc6bf0d82310c6408727177d03fe00280db012e000435f86c102ce12f491780ff163e30dc0428341113203641768bf5026e30f44b88005012e1afc360806d04ce288c31cc42f189d04de0b384bd245e000407f8c37068204da230d1490f4504de00280e1176a2f8404b86bf0d8230d409b88eb145d059e00280dd188632045df80078682025c5154005800a001c31c816708c11d8661f84ad1895118600380050c72001461b8461000e00043b08c3d15b612b45524761800e001425584b1187e24d46254461800e001423086388e771afc8b04639a2ce3142230c0070e7611848e084ad0c7230aa230ca3108c11cee254800281ff310c60c82e901fd05b623a84da800f001404b80010d7e310c003816d18a205cc61e8adb097215048ff8c188a830b9c07f4173a2222fd462886cb0d7e19bc33386c70d820fd42dc85df157228cc4cd826302e609c430b8277187e273c88e82c882e730641738bd482db001c0b3c36b000a310c31284bd02cd001e0028c43012e01fc02c8c370386001c62882db01761c7c391882910061cec3b087b10fb205cc61e8adb02da489c5988c1882db12e461b8c510386025c000816d1896239c60c854101fe155406186bf157e12e4337866709be189c21785d9157505ce0028007012e289491388e71831001e0028c43097a2c940028c37038601fc02c86fd01761c7c414873b000a30dc0e18c43012e01fc003922902ea))))) (q (q (q (ReplayFast.packedGroup 6 0x489c0008b1b16c22bda057c0af000e0b7c8e940bb978e037c5a040af800e489c89680010d7e095c0578b0118fe30745dd8c8501da12b428b837706322d7c30b88e901fe31f456c87b110521c7c05d80df06e604021bbc16719010dce09e8c82815f001c16f8001015e0dcc58640af800e0b7c057837381da0cfe17e86cb0d8a47b2140c001029a2c0213fc061008a01e213ed08d026d094626285de845f000457b908b16a5089630b8cce83c3022436586c70d82451414741698e4602ea003c00702d2061e0008afa827746148c540078ce6199c0038332815f000436586c921162c5c5768b5315ee11640d880af15c1001e09580068263142c2be40078d82001c04482dd052600743398667026204ec0c38136827703d425c80d8826319cc33383330cce1b04003808905ba0a4c00e86730276072c0988136839703d40b5c4bb01b104ee0b5813b0cce19bc2ef80010d7e2bd458d8b09211632220c3c13b066505ae0b3813702d3479409dc6730cce04c609d832a812f463404a40078cde199c3608097000e09d40e1825718fe2ffc60e83192322185c2ef8c7d03c216e40b58a3c800f04c45cd8af1000d04c6578825681ff000458083f500ce1afc1178c81086201e4021804123062c744a640978ce6199c19980ff039609d4112813501fe072c13a825102d246441fa8225012e1afc0c38c7f177608bc18c8617190210c48c38131129a06345994187a3220fd413a912d030e2d846048bc50e7601748a68cb116c610c405d813101be2cf20c3c34123220fd435f86c1179a0dcc6628431230e04c449b818d169105a611281350cce19bc2ef82250d961b24360818718fe2ffc63e831904fe16e430b8a3d02d246144ab418786822da435f855306821b0422d8187199d09d6925876484a303fc0e5822504a204ec62f42518cce072c33780ff044a09448c885df097614ec360827517fe31f418c85b90c2e078451e8169230e255a13ac3410a024662128c25107ea12e46588cc10a2e1152128c25118fe0d045b4425184a2321466783410c2e1852128c51716a6078430b8318844b000435f866f0cce1b0457a8b01161a2c6c1a08617146a422c8c885df09f62c220e5c167174a48bc0b380ff190232c427c81878682145c515413780022c42098c04101da018c03c40ff80022bdc09e8c28812f025c16982d117fd025e1bb8c1c800b145c63840018d82000404b8251000a0bac1c18385064a03fc0989139234a09d426081ca82630014888809681ff00140988096800b025c00086bf0d8200140458137221e061c014847301ae13041c191a3070a09d2002c09700021afc3608137010e061c013916b026e03fc0028225067e025c000910f0d7e1b04177838323460e1414082758d7e1b040438001030e03dc8998189221e094413a920303922f2213acb6d037e2e22128c09704a209f413a9111012e094413e827500021b04175832507060e14913808b0d7e44e41c99133030e150c0e5818901ee130c39682d519350e4e128809704fa18a413a427d812e0004070827d0dea0e4a13ac2510116000435f86c101fe04dc0c3802908e6035c25484c309fa09d2128c09704a204c600086c105d60c5c1c192270d961b1409891330df21bee0fe83aa8df304c404b80692272481a098c00502622e5c31cc1671749150e35f86c1010e00040c380f72266062404b82eb064a0e0c1c2922700ca016489c81cb0e5a03142548081226a02ec2a18b6c8c530c5c0028b9884a3025c339866704a209f48878393050748441c8832e84fb038404b800523fa2e3a128c09700021afc33986670d8209f41678383070a0a0c043910f2266061c8d1832f0312009c07b83910526094439642838d82025c00082cf070600148f18b9684fb09f404b8005044a0a0c3148c9a850709f425491cd012d09f6002822501fe025c09b827505ce0bbc19f42758d7e1b040438001030e03dc01391330312443c04b80590706468c14983850e5a020405d871d0e42209c40b874b0e62079c0908b6c826f09f407fc097000a000433986670d820b841c1839123d60cba04bc097186e025c00280010d7e03fc1419227026e18e435f90c50116001400086c104ea2e840c3802908e612dc65042758d7e022c00080590d821be413e8187072600a407b8473095212dc26086fb04ea02ea37dc0590e42205c3988b8721ea330237cc005221e2e5a31cd13d000d150e02c86f881ff03fc1419227012e0014112833f987e306430b8c508507025c2a0827c81ff03fc59280ff0a8603fc00086bf0aa6025c5fa809701fe0a0c13e808700020e4c35f86c1030e006c31a82e900521bf404b8c3f187a020c20a8c190ec208543ab428381fe2c9407f82830a86025c1c9863505d20cfc61f4543800a000435f8553000d0e4e00080e122d22c7a19fc3b30956020c37e86bf0d82021c000818701ee443c02c80bb0e3e1c8441488170dde1cc460c833f16e646b4091433f8d7e1b040438001030e040c07b8059042a00340188b548507025c13ec005172d04de5a78c1881ff025c25e8c42812f001411280010d7e1b0409b80ff17360c6404381870052025c30b8c7f08e612dc640409781fe025c16e8c1c81ff04dc00080ff04fa489c16f81cb0c7109f607f800500021afc360827d0506022c8628473174200a40c3428384fa) (ReplayFast.packedGroup 6 0x23a617790ac91cf1314209489b8e561c5244cd1b903d121460158246909f12e485f48178b42205a41cc1232176003241bc4b909b106b607281ac906b454439642c185820afc37048338b5e1842418d1ab105520be1da90be905b13fc09148298f3644aa413c56109bd207e00e8240858f125c05642c3858e1b741614817876a10a41f748158b420fba409c3852405203e013811c901b1c548a891b290070ed41f747fd8d861e3c1c447f98a6a08223fbc3bb077219ea3fac04b0582126c05647ef852a02a23f6c73b0f1a155a198c0f309b106b626f81ad09b50ca6194866d06611f9e00b90a6812f01f404b47e581be463a3eec051214d1f6e25691728fb301f490c47d58d82431a3e6c0f1213104860dd81208f8f06ec59a47bd80fa2eba3ddc00121151ede027824080e70164039406f80b201ba03ac05900e901c602c80708c371ae430d46198d72186228cc6bb0a3105be03f816e812b01f404a417180fe05c20bac07f02e90ffe02f83fe812301f4048445f8106117a1fec05f07f9100e02f84028803017c200425580ba095212cc05d04b1094e02e82528247016c091412580b6049222ec08308b9024e03e809286231a14188430f8d0a0c3a189c685062513de34184f689eb1a0c27a44f38d0613ca186c6850619118e04184628a3b1aec28e451b8d76146a1a2c6bd06890d0e35e83428d4319fc35044f18d0613c22cac6810b29164634085908b271a042c947b1903e204a3d7c81f0f991eb640f87ec8e7320bc39c46f3902e1bca3d2c8170fed1cae40b872a8f37209c8ba46eb904e1baa3ccc8270f5d1e3e3cd87988f0f1e6c3c3477b8f361dea3b7c79b0edd1d263cd87488f1b1f9c3f2478b8fce1f523c4c7e70f8d1df63f387bc8e8f1f9c3a3476b901a1ff23b2c80d0f751d8640687ac8ebb20343f746f790721bda3adc8390ff11d6641c87f48eaf1e3c3ee475190061d42377c8290ddd1d4e41487528d8720dc361473b906a1b0a39cc82d0d851cce41986c28e6320c4361465b902a196a37bc80f0cb5003637b800c8de71bcc00646ef8dde0032375c6eb00190e4e070805907251cb607e805b222d1c9e34291e08e471aec90947218112433a38fc08921a11c7634390a88e13019c84446fd81de421a37cc0f3213911ae045846a8163021405840ad810a02b22d3c6890b4d11b6045846c88e3022c238426180ca0982149c08905250a2e044828a851b0224146428f81120a3a148c08905210d5636083548d5f1a1c35745278d7e149a294c6bf0a5114ae35f852a8a4b1afc292440f80ce103a055c085015502a604280a88b4b1a242d245ad8d1216b22d4c6890b5116ae34485aa80f3018403c46b18d0e1ac235ac6870d691ace34386b286b71b041ad43578d820d5a1a9c6c106a51bd6043906e8303021c0c0417f810e05fa0c2c087030914b635f852c8823019c208441380ce104a002c45100091bb600091b48c730ef48574629808a425a30ac0ef2141150e0008b1a8a83000458b450180022c5227ec001161913ee0008b0889f3000458244cf80022bda239c00115e9116e0008aec88b30004574445580022b9220ac00115c110160008aea87b7000458043a985de47421d1c61d0dc10e4e90f806e86ef0a5412043738926136a18cc777050720343b541ad892e15ba0d5c1ad0dbe06aa13ac6210589095e2d083ec844b019c20a413b83a6154209ac7db0f19002e1d486d30745001600386730cce00148878282800b001c89c86cb0d9219cc333831922620cbc0ed837301da002c044845904ae06c400a812f00f22c7409e84cf026a00145cc41358d7e253a005c373000e199c3398319065e44e409a800b0d961b240d8812f163a256a09ac0ed000e199c339832f226244e436586c90276001c0ed82e101da021406c804122721b2c36486730cde19c415b812f00f208ac0d78129005a02ac20283db078d002e00386670ce60c6419781db226244e417086cb0d921afc33786c70362002c8c88af10bbe326c13a861717e62ecc5968c21031a16e4428894b0396115c2518944801704d4003913906e60b84333867306320cbc00586cb0d9206c435f82250a2e213c0978b1c844b032c31a82248017001c89c800b1766185c3768167178d02ee3c787b68017001c89c800b06e6199c3398319065e076c8988377000e199c3398319065e076c170913106e603b406c86cb0d9244e40d880830d7e1b0460d86170dda059c26380bb22f204bc58e893704f244d21bbc2e101da44e400580830a2e304c6158b4500ba0b440c680df22690dce1178319800e1b041708391174e0e0a057c8270e71001e00380af0ce6199c887832c815f02bc0c38153015e3122090c0f9024102be003910f0ce6199c057832c85030b2c13ec0e705f902be05782df050203b413e4225844a30aa140c0af05be04dc07a827d866a0bf212bc6c10ef908be0008afe815f1504003c0af172e02bc0039227026b18e413a40af826a314c09a8281015d04d605786730cce04d40578007244e1afc13e822e826b04d40a6832c81ff0b7c17c40af815e30dc0578c3f000e02bc07f831904ad0cfe10d824686330d043848c5084af489c60c4101818203142a940ff800e0bb48eb8c43015f001c00080af02022c02057c007000202bc0808b0c815f02bc00380ff020303b416f833e81ff)) (q (ReplayFast.packedGroup 6 0x431e1b090c6a20b007c007859d07dd328634a8337194143d630f86e095e30ebc5784fa980ce01947d450f180ca3eaa84cc33921314356640830ca027273c80950d180c2366284cd099208e03440668550a133434435680d1019a143c2a89098a1a30ce486845dd8c6a1772868c0cf019a019403183290d2a0cbc65083030705433e007801d0c3a18841244b9b86ce2e6a863c53302fa06ba860c0cf017e0bf27bcc5330dc1351603280612182431c7bc82671a89431e032806104ca09a46a650c180ca01846cb8fcf04c63e8285ec0651f4d42be1318f7ca15b187c2d650a980ce0194853c5850bb5428603380611ae2098c7c8509d801e007412347df8aae1f2c3ef5099a082425e06880bf09bd147e068801f0902147c2354c4f8db2313a84ac6750cf208aa845c293051a4226181835f06a9421e29981b4881f131c207507f8b92304283dc36120fd05d628b8174a0df070407e8122a0db0f1433d4ffd817e02f41db805100593bf607180789c5f06745cb4cc78406331a6f7c76b0fa52e761ae8b9c840f018c030820702ad3696032826100460362669c6c106ba1b82667c6e72181332e2c085908f93192c32687c8998f14dc2bd4cc583a22f32660c8070c8132e636e86db036206bc02480ac992b161464a4b818b4e16940298b80996b0d9c31080a7059132c61ee83e500591dd63428774995b352c7da841b1f6d329e7d28fb90c2e3f0a485c90b0bda21d2652c69319431b943584c9d8e7219442794c958c061692649cbcf0ab1323e268857c99131e242784c878a72128a642ce391c5e06346d24b4982222d22641c08501120b24161861f188532063ae877698f30d94042808718f131fe08881b28eeb1dd43934c7d8b02164a63dc5f90d3531e629b820503612d2633f873b0e621e245a44c718be6164a28cc4570a31317e27384f298bb115c30d47c989e60c3c3bd87c898a717cc43a4c51805e01ba627caf70595312e405873298931ccc3ae8590988700440118246987f1ccc381863e987b0ecc5e24c3b8c520eaa61bc4df094530d618090b0986300bc617c071242e1ef2615c1fd074930a60ff81b0984f02140438133027206aa611c0c9017a0be25a9cb530e6130865be84f0983f1b7c1d54c1d8cfe1a6c40d87eb0e72193c2c94c1b85ca0884130498f85be30424c3c04d015925fe4c7898707a225fa60cc6490caa141260bc227045219ea60ac6d30d9a1b141848c138cf608a48614c1184360982606cb8506ce02aa604c0c109b9300e02e820d0dd52ffe04184ad0f352fd678084771df92fce0eb834f02fd2fb607881d101b12fae0e980d897cb131c2094be185ba0be2475c4b909b5231602988ea91732f3406c8087218522ce45c88b307a6231245cc3d5079e22e25eec70310412f5628b845c97a31cfc38b809282df070407e816e979f1e3439d4bcd81120b9c06c4bc9821a43da5e2c6ef0e0d2d5e5ab9208977f083c14b92089777162c5dcc6970cf52ed617983630c42027c16440b18b56187430f80b09767035c0628261175f005403c4b8d897e2e325d4c1bb174f455409247e38aae1f843f187c1103a13dc27984190c961a6a5d2c36b04e20d4a1a6c383069a252a17fc0e701590bde17f80c305ed1e4e86c8792973b0de41818352973714e405381b492d325a44b685f3142d25a62fc85ef12d1072e1d581cb0af92e6637286e0972f040c0bf4b918d061cca5c7c0e909b92e361de840e971316443d687fa87e71a1439943e987d2005c1f94b878e661c0c3204b8581d202b25c1c04d09162e061db83ea96fb1e2439d4b778f821fac2c8865509e12dd629880a716e705f40d94b6d8e661dac30d4b6b8cea169c2d2805307720faa5b4c78121b247a25b1c20507492d862998b5896bf1f842ab4b5982fa149a5aac58900592d4e3e184f2969f0b9c1c14b49903a13cc32590e0968b16242c3802c96830d7c37043898d1e43848fc83888407080c0fa80d8832b044c0ca4b3d86d60e2259ac14b035d2cce3a28749103a191e361864721c12cc6415830123560d12597c7650fa52cb618083449657020c0408b20964747cc870419380fe01f40f281929643160430d4b1f89ce147258ec01304812c6e29c90d506ca036404281b0962f14c42954b15876a109c85f48f383ce23cc0484b11809a02aa586c04f048d2c2616d8dee82d7074c079816a960b016c27f87db217a048a580c03700b6037c57d812115ff44843884afb8322024257bc689048d2bd629b81b495e300d420d83ff02e601c2576d00515d7106c7fe4ae9808202aa572c2e30c6712f43194ae183aa04240bf4adb8c42129256cc0c5018618d255cc2e105f12a9604888f303d1298e0768047212928fe0e391b2947b05fc0c1810f0a4928d6022844900f128ce17c80d709b5152e289854a8ba312ec2a845cb8b96174433d43c187820efc33d4a318ae6135a517c2e10722273a515c7f707d528961d0839b0dc10b1e15e82c6944714f40f449cf81ea0bf20edc06303b60362407c04f101e1eda4cec3990dc1266e90b809292e34484895494b87060d844a5495b889205624abc2d522fd253e06b84d8929b0d040e1816e92970c0c86141cb85c2077c0e548e983be23a24a2c3af07f924de02983ea8753076c03183a8926b07a404988f3a33e1d32475c7f707dd0c9e19383210cf5) (ReplayFast.packedGroup 6 0x341c2ae8d671b561f8c20b80cd00ca007c007801d1f5a3d2c8a280e103763e240198263041a457c38287070e161d7c3a9875103d207b41c28369052a0d7c11d8e2f0b1e3c441f6818d092637da1b4c18900ca3eb46c483691bee0cf40c68f1106923f741688bbe9b5715a40a19046961b105c6d547b7882e106c57685670f6e1792576ce5b19211ede00084170dc2233c57545e59d0640fa152c55d054a019c82d42a5904e341c2ae8d671dde159c000841700ce157c2b490331ece328c0708aed20be107c82888cf0dc24014033801d07321edc7ce803300ce01947e58267019e02fc03787050e0e1bc43a982fb041a0a54152823b1fca179416891928f6f0ad43db4aed9ace15740338d07104e3bbc2b48f6701c2328c0328fcb2066157c2b380010fc6033c00e904d1dbe457c7ce87b7161a2bb430f8e970dc13b7e03180671dbe15a47b381bb01c2033c809504d8aba018c0338edf1a0e209c6b38eef0ad23d9c0dd80e100ca3f2c3f180cf003a45147ce915f20271c2c3a881ed070a273c80248cf81a202fc4674fff8732427c17c4f578036003c08e4eef80ce41722b3c6e7019e3a542b38e99a182402a74ad01320c9359e2ae8d671d1f01846c94e83828615f26cdc01f001e14d41f54d678aba01846bb841701a202fc6b384da9b030d7c0bf4d679a0e209c2ae90d11d0636046b34d89817e003c8934d8180c22c4a6b3ce8f0ace157c74a8417019e02fc03380611b12360420c8d9b1d321b8431082f91acd3a6636e8339227d3a5e1cc89ce9d1f3a5400d800f003a433c3db8af721220d9c08e4e839a0e15748688491082e396c74780cf017e0bf47414e9581a203348b84e8f80c23a2484883991acd3a260308e09030d3a0e0308d669cb7007c007868907dd233e24884da8abb341c41380610aba233c2b0814b1af1391e06780bf05f13826068806500c2007c5e18005800a13f2467c55d00c2382441348c382fa0c0c1aa48b39166230c1e888ce9c13052c6ba455d9a0e209c704855c8907034405f848309b5382620d83c900ce38242b08e469c13019c0a5912a8abb00046838827082e019c032806300ae007c0078e090ac215942ae85631cb603840a5902507de39ec34486e1224a40c47678f171f76107403f80fd208620547c98033041a457c38291210dd60fdc3e34e7b803e003c1f7861d07d5396e0a58f549c1338240a581451ead391e0a590349c13105c723856d0ae2382272ad04d145e3ffa704ce09029640a2729c4db0c3a184a704c0e10002018c00f800f07de0fac344861d08ea124c370814b224a3c647698e0901fa070467b4e4782964102722d0250ac240a2683d1131a0d38fe20b85109c5b098c7c94d0780c2453c3f18d07082e034405f841d1c7e44d406880bf00ca205426f8fcd1c5a3e7a71fc41b082e034405f84df20a5341e20b80d1017e019c8899140904f209c0338d071cfd13de40d87c109ed38d600f800f07d5341e03388271d0633ec2b08e8099f7105c84b4827882e034405f8d07083a33ec74b8e91104e3a6267dcd070fc6105c67d9097083639dc71a909d1c8938d60328e531c5b098c4354cfb882e341c20d8b5b00c211543f180bf00ca018c00f800f19f638b47158e531cee3a342b2855d0ac638f407081bb102a44141f78e450dc2163c019820d04c6457c383870b0ea61d4411d81e903da0a540c4838501520da46d4818d052e38cc1a48e5a9c5b018c03085610ad2055a67dcb5b00c2115403280631d2a3a3c72a8e2d1cf615cc2b88e3f01c236ac23a849108fe33ec7448e3509560ecc885851308ba1ecc40a91b722be391a6d5c0d1017e136a67dc0fd0376038423a84931b5633de0c68eee843301840328cf5019e02fc16b8cfb246633da10bc219042e1bda8aac5b905b245fc8bd84030012049a683c06119f2341c67981511a09341e0308d0700c6078c0ab91130ac2340a3f1c41701a202fc03085550fc645548adc4df1a0545562aa91549aff10646bf51558fc6105c06880bf00c2455426f8d74a2ab052c3f18061229f034405f841709be364a8a6c5850b4d452e00d800f0a72047289fc6130c2216142d55131819e02fc309861f05f11f9603f87e48fc71f8c89f814b226144fe89f85e122964334350457f8afe16428a5d143083644fc3f184172132034405f8065003a137c7e69053228a3e7c1318872a28b16845865143882e034405f8067228144fe3f19131082e034405f8067227e052c8a0c4df20b544fe20e87e32262105c06880bf029644d626f90668fc7105c06880bf0fc644d420e913d89be3a4289cc773062544d620b80d1017e019c89a47e3882e034405f80670fc644d626f8e7e8fc7105c20d90971cee01947299099102a391413187e296b7007c007868907de2d6a899d033083a4122898c41701a202fc88984df207d44b6896841f083640da896d021083a40aa895d031217b106c8124815803e003c40a4863a15e42f23f1c8730fc6218a893c1a70151449600d800f033a047284ec5a121393bbe017880d0125226e0c8889a9b7736ec777818f1b8936ee0c8818b1b75446615d82f497530b5c5d451178c42029c2535113882e444684c8510a21b0ecc22e510b819a006c0c0907b21ed442640d87730619336e8848cdb031e3482884c19103163362883c2390b29226e049889b022d))) (q (q (ReplayFast.packedGroup 6 0xa9446b82190dc215c45aec14b15e7018468148d78a760344066806300c2007c00d86bf08b22f0c87c84ff0f76235a571c06102962b8a413c6cf0db6209c2bd499d85a23542304c0d1017e1b3c36d857b09b618743044841882e018c030845915ce345420c8d191a3e15b42b886ad108108660318061133a08640a58cf0933b018420c814b19f9086627f84b1037e2674579806100ae052c66a821900fa037c5d34b5ba1760492579c00f003a0afc120499d8dba105c4ce806102963422575c39f139d289627b839900ca01846a5814b19e91ede030806515e611cc42044f78732019c03284f70f6e3edc0a58e4e9083209c37047b78f6e00d427b800107320a940338841144a2bac2aa856d0ae615c45ad81bf16ba39bc62c86e11eae0384007801d03120d9c44c824121412d762b6806702962ea45ae8001073e398a5d4c067019e273c7314b5b80ce38ec0a58f5295d733ec512c4f70732019c818814b1cfd226644c806e933b1ab489f48418f6e107c27b8399082e21042f280671cfe3a143568826908313dc22a841701a2033c05f80672256136c31082f91fd5209e06880bf1ca51f8e2b990968f6f019c22a84f720420e640a58e748c7716142d244f7883a106c15284550732105c06880bf00ce1edc27b912b09be01947da84ff039212c402b85731ea21434070884111be455431d86a089ef105c1cc84550836107427b814b16b639f43f186ad0a6a267473047e3a12e39da3dbc0631d92052c71345678ae63d4227bc4170732115420d84f70296115420b80d1017e019c26d912a89ef034405f84db1ced115620b801f001e0fac27b8399029611522aec06300c206fc0e48d0e88ab11d41528567096213dc20b8e5b073214ec06780cd017e0194030805708aa1f8c29a8827039213fc51287b7083a3a4472b88cf08fe124c2b985711d1636b472086e1010603742ae8ba91c6e39a47398347073e0bec5cd8a3c8f6f072425880d1019e019403080571a0633d43db8d0908fe124c2b985b71a02335467987db01be45ec8bf82d90c6a342a512c2a50ace0e6427b87e3104e13fc1e485e10d5a2894211876110421a8446f4a25873213dc35682a50ace1f8c29a84171cb626745128da30926399a512c4171cb614d441386ad133a399c23f80dd082e184c30885a10b5e019402b8e4b1cca390c3ed817322bd2676030845510d344c446648278a6a018422a84171cb6033c0318e2b119e15c43708e971c491f8e0308455054a159c27b84171cb60e6403187e3083a209c84b8e2b039221a46d4849909362334733486980c2115420b8e5b212e1ab4733913110d22336860839f873e2672434c0631c5611d4066801b0a7214c40a881811c7a1574719482781a202fc89e47e380c2034405f915a8f6f01f40418cd5091634022b3c0670ace39fc27b85e582960e622b3c4f707320a9420b8cfb029615b4033806109f6396c46785710dc215cc00f800f1c76159c1f5456f819a006c87b83610301159e030806719fe018c71480e10392155429d80cd08ea11fc2498da7005e15747188567147a062449a456780ce033c05f835d06be0bec731455d81c2159a27bc4171cb60e6415280d1017e019c031801f001e15742b788cf07d611d424984f71cde3b2c70081c90bca137a3afc77b0625179603080671ae203740318ecb045e15cc2b88f530dc244942b38f1489ef15bc20b801f001e0fac23f88cf0aba01841178e5b07320a9429d806309ee33e46898d7309fe425c2b886e1224a349c294851711ad13de152856f082e0e6406880bf00c610742f28ed509fe13dc26f45e58bca10742b78417003e003c1f5847f119e1574030822f1cb60e64152853b00ca018c40a90970ae213dc37084ff224a3b3475b8e9f1d6614a428b826310d113de1e4850d119a237c27b86a08bcb15bc20b80610732034405f806309be15cc0aa456f80c20e64152841700ca018c2b78e711aea3b3c7dd841d039213fc8218815028a3e4c7aa803304c603840378705224204922b7c0672061157620b801f001e0fac29c848f0036047473843998732105c00f801b001e157429a853707d604742f2455d8aba0e6420b80d1017e1364247856f0bcb019c0308d051d02106c73c456f8732105c2ae80d1017e452c26c456781fa33da2aec2a500ce3a3482d855f00ca018c00e8e8f0836414c7e68ee5228a13fc7cf826310c90e661cc80631d860a942ae84ff11c515761cc806720090e6603083991a0a0e647468e09082e033c05f855d08362d6c73c9097139e233c66782f88abb019c7404399854a15742b3903f073243022b3c6d90da61b74704853b082e034406780bf09be15e451289ce8abb01842ae8d77207e382420b80d1017e019c26f9033207e105c031806108362bb481388cf0ade05722afc3691d1d1576152855d073e43022aec53b028615e48608417212e0e448a18e8f0962019403180571eda3f34772904f01c213fc4208ba886d3107483342a5882e033c4138d070aba359c2b382a50836157c1b485e5207e424c2be45e5882e106c2af8aed0ace000403180610bca233c3708dab02ba033c74b45e595da034406780bf204e273c7ff84da8abf366c82b855f20a50da64138d070aba159c2f2855d1ace0a94575855d1ace0a9420e9015104e341c2ae8d67054a1edc0318ec3104e) (ReplayFast.packedGroup 6 0x93c8138c551f6a457c7c78fe905f2273c15c84df0ada333a127c219006202540378061045e105c12782a5213a218a152c8cf1cb6034406780bf139e136c26f82f9091e333a127c417026a107406880bf049e40f423f84da849f04d420e8095043201947e08ff522be3e5c0318ed501f2019c899803100de105c02b808309560ecc127872f0fc604847ac424f80c63b540328fc1019e02fc02b86ef15e6093c7f09153054606ec0e382f51eb20e5480f4095826a107410c8031082e034406780bf00ce01940318057003a1c1c8cf82a5225a44cc7e08ed52086141c2b980f909b211d423f8493207a382c1d9809515e60a541468fe0854b1c148908707026a086403183710a0e1c3481f8ecf01f228fc80e8719054a15942fe9040854b086420b8e5b233e00c400f800f07d6033400d84750912121c2458e05012606240c790a31e2e0e5c1524719843204d40318ecf01f201947dd87050062105c81d80830766300c40a8f928e1b141c20b80d1017e114c03082190222018c0ad45fd839220b21b8c705224204d420d821900c6409c8128ec901f20dc42b98e451ea213fc3e34371826a106c67d9024854b334c0bf413586e2019c1528135082e1f8c818437180ce40cc152c13500ce0a941b890048797007c007847f07d506b672d80d1017e003c0d6849318190dc60a88134854b0e748604257819a02fc29c87f882db107c6454135854a0864033816d1ea63d1c09a8e47057a095c05f800f0156019c5e0806109f6105c06888cd0a6e13647b242579c8e0af40338bc100c213ec46684951ec904d603380631d5603e40328f370062105c02b801f001e371403e80dd026a095c38a809101260a5423a881f1e56457c10687070dde0f2c1f58f5e84af019c0318eab01f2454451f8f5b145e3d9209ac0671b8a03740318eab01f2019479b8031019e033405f801b031236ec0bf833d0bfa3d6c0e382d7147e1c3439a8263026a3cac1b8838505ea0a5415182571e7d17f600d80cd02fe0cf406780bf00ce0e445f98f3f2486095e03280671e6e085416880dd00fa105c02b801f001e48243b18767236e1bcc38c806f22be1ef41338f2b08ea0f2c7b482571ebd05b60b685fd103205b4152821900ce018c76e80f910264302410c6ad10d120660b682a50432038406680bf00ce019400d800f031206440c58fc91c2a3c84054817f052a0cf42fe9195054e3e6c7f1915f041a0b445ab45fd80ce400a10bc39f042d141e10c81110843018c0308154857f033405f801b001e06846c080a882db05b40dd806300ce06fc770821900c2044467d856102ad05b620b80d1017e05b426f4217819e02fc88c416d854a086407080310222105c05f8067001e2bf43a791b700de05b410b86dd181a124c21085070152143415d82bf0bf644fc8034507819e02fc033800f003a2e6c17c824117511086031806102ad085e8db806700c213ec20b8065042e30141e68fca842f0384033806109f6044420b806322be085c0ab83cd8ada2b8a10bc067001e007457b8be282db0a9410c80e100621d3c8db806f0e9a467c088806700ca018c030805702da2bd4413883b02ae1434425884d10a61a0c272868f0bfa1a6c41088190ec21f2c2108507079e0f3407c8a250dde376459c821682db0a9410c80e100621d348cf841701a202fc5ae8aeb02da024a5d4cfa922be3e0a40fc00f103d2e9e06780bf173f0e7c17a4aeb8dbe1b6436e806700c213ec0678e0115d637ca5aec0cf019a02fc033801b031206446dd817f06ba2d7257ec555054a086407080cf019a02fc033801b03d207b40c48191070a2bf46dd817f104e2d761af82f51be5209e06681890036019c10c82a515fa36ec0c0852f0322380420b8b5d119e383c20f8e171c321584356882696bb019c59b806109f61b842b88e1695fb062c0c480cd017e006c00780ab0a6a124c2428afd16ba060405f800f0156121429a806700c213ec5cf8663194615842924b9f817e003c05585350222105c031806115c6055a5aec06700c213ec20b8b9f15c63c8a57ec0bf0312003c054818b01c200c4066806700ca018c02b801b05620afc1af817f1e3e3bd47838f1d1dfe3a8c1d8915f01f22bcc3834a2583222892579c081042a1bba512c0df01251cae395873c854b018403382a51b0d24d60c889349137003c00e82c1048113de01b80df11350a9603080671ae2033c19a89cf1ac1086620b80d1017e086426f84f700c235d427b82a48bcb018469a439980ce01846c38d7f1b2d0a962f28af2843313dc1cc8219054a01845ae8573029633ca22ac53b104d0a9610c84f70732018469885731ae9086651284f708aa0e64152841700ce01840df8219045e2bf467c8d711ade12c41d78d750ada2e9c5d48ce315c6069c7ab4ba98e36034405f806100ae006c03e80df007602e416b82d109b635b46a98475012606240c68bf31a4d2e9e03080671ae2018c68984ff0962034406787a9080616bc2dc86371af9086627b839900ce018410c814b19fd2b8e2b886e101a202fc24b84da84330a9429d81e30732115427b8ae30432105c03085e519fa1064684850d104d26760308057133a02e406f8ce08c1312c40f1853b01a2033c03087a9080616bc2dc86090c6e3682571c56d16b9235e03180611a3122ce20b88b28433115427b839915c6)) (q (ReplayFast.packedGroup 6 0xa2c20b80d1017e018426c883d079a20fc1e78b0285f70a2c03f808300fa105c06880bf00c22b7c20a8cd919d2147c24184df058315c4370428b80fe01f404080cf019a018400d801d0582336466f834905160d9c0bf42c180fe020c05f8061001e0afc60684851a51095e03780611aca08ee0378207012a054409a8219082e018411d85e5073206ec35691311c8e430489f8295070a0adc67580370322094e06f88f28477105c03082110476084e20b821102a2034405f84db09be391c2b685610ae21434310821284772c6420c8b028427382406780cd017e018400d839f0dc20bec1b382bb06be05fc66d8853109a13fc2fb8d9c8423382406880cf017e1ab44e7913109be184c17c856d0d12333a037c207012a054409a841701a202fc0078001083601bc108823b035a2ef47a282c70426233211dc21100de04d420d8001040e02540a8841700ca08ec79a82a51e6108ee108806f026a107420d8001040e02540a8841701a2033c05f823b04a62ef47b186ad139e44c426f856d073d094e00084171cb6233c71a848f119908ee1088207012a054409a82190476094c06e8dc084a7054420e803101f2015c6e08f4d04a64274794423b842204d420d8207012a05447a2421180de081c20b80d1017e0844109c56d09bd08460378135083a106c10c8207012a105c06880bf0422137c0dd80e1006203e4067801f001e15542b085710476084c1f58475126a095c2fe8a3f1c1a28bc6fc425781c2033c05f915121761d3c38581ed22be0e1417e8dfb102a372a109c1bb01f2084c8a8874f03d207b40c88385139e37c211dc5550376038400080cf017e003c0d6821322a242ec3a7870b03d207b48af8189070a02a417e8c3905823e02109c5fd147e3952108c1bb01c201bc09a841d08360864018820701f2105c03290970ac215c42868211042617f40d68fc4842715540708001017e019400791510e9e07a40c480ab0152125c2498fc718020b0489f4211840e15842aa81bb043203e409a80650422375c7e2819112e217f2108c2070ac215540dd821901f204d420b806500ae007c00783eb08ea11fc11d8257102a24d45948b271bb6377c6e484ab076613fc2fe88df0e5e1cdc3508cb30dde1ea440d845d042608443ed85150d1a204212bc0f91bc23f445128aff0bf908ee03e80831bb501be09a841d083608640008207012a054420b806504ae08ec1d083f906e201bc7e786ad10d243c2037c0e1082e106c12b80010a7e01bc356850307ee0dda281c00122be140a1fbc4170836095c018800101f21c1489087c71c6a0fdc24d848b119a40247c38083180501be070841d083600c407c841700ae41546a28fa100de083438287071c6a448424587c720c60fdc04186ee8a7f105c20d8257083a000405f853f20aa1fd480782b7174d14fe20b841b04ae0004356909d06ef21a47fd4371883610741b883771c2242747104377832203840188057001e0074090872f233e0ddc048437181c2107401880f900ca015c29f83711f9e094c7d0453f81c2034406680651bba37348af8705224217f42a88e1e8a0721a47c3425380fa094a1fcc4170836095c20e803101f2019402b8f611e763dc41fc8dc700fa037484e8f2d04a70834129915f07ee2f121fcc0011c6a126c4668f4884a70834131807d01ba457c38291210de2300c09183f9016e094a1d0c219026a0254103823b083a106c018815101f2105c0328057003e003c1d08f611e763dc415c881507d6371c796848700fa03748af820d187a3daa1d0c135083a081c10c80f9082e0e8415c85030bfa4442281c01f001e0fac23a80e10062019439790bb233e1c2c512806f1bba388413188151b990e861038095026a106c20e905506e31ab471f423b8aaa105c20d841d02a20cd48608031017e019400f800f1e92403c7fd8fab01c206ec1f788150b1e3e1c131915f041a2264383818903221d4c6fa87ef0475095e72d8c8c840f0864088825706e2081c74c437184320444031806102ae08640888257040e15a40f1813506e2107404a850309fe0e8445492250d41140e0678e9484af04d404a850304ae0e8627f83a084af04d420b837108362bb410c8001012a044403180612132055c67d855f20a614fc12b8869201514fe1ce900a84af007c007825707d5140e20b80d1017e137c09a83710836414c0328fcd0abe107420b853f09fe140c34d88230f1a20547cf82630aae21aa29fc21906e204d420e811100c6018446c86a102ae208c0f185078f1a156a1d0c33911bd0dc610c811100c601840ab80611b2604d410c841701a202fc1b884de86e70e342ad878d0f2d0dc607c80cd017e018400d800f0aaa15a46cc81c9096213fc2fe873703fe1d5c426853f0a260604695818f0a2e33b46c784850155025603080950e1a35d2127c03701f206ec4068a24835b034405f8372812b025407080dd026a106c030822f082e093c7f78fe91bda06b47a0424f812a038406e81350836105c06880bf049e136c26f83710926159c81343719b8615cc703424f80ce44ac04a80dd1c0a03847aa8c6300c208bc12742b9803e003c24c83ea849f033c05f800f05fa0be40fe83a107360af405584990dc1025609a841d00ce019404a824f22563eec821915f213a3e4a127c095026a106c030822f082e034406780bf00ca) (q (ReplayFast.packedGroup 6 0x205602b888a90270b7417e481182b210fc0aa480d80ae22d2172c6810fc5088611082e50525200621785df0c151fe6081811c8fc71ae43f147f589e6196418747ef8d7a2cc23f1c58116d91f6e3478b228fb31af435c89de8f8f1ae450f47bd9d1223323dbc67f16651ed606f8aa480df037c037478d8daa313a3b4c1c9160905d60e281748ecf0b845f64763806e2bea3abc36116e91d4e02f87da8e6b00bc3ec46318a6618c2396c03714491c8629c9116858f03a4163412180b604822b3c0dd0f7900fe03f86bf01062e8c8628ba101022e549138b93007e2eac33786670acd1c6635f86c1030a00a40c180d51762075c00341358b7e04d2386c0411df915be2b786f101590a46237846d00560f0c5ac82908de3005400b86ef851a035c23646ad8caa1472318c17d0a5118be0be86098a4e19e486145e580fe0204596456f81860314146802b08d9159e2dc85df121d158e2628b148a7f225429f89188abf1a1435e87328a7f14fc35c8685010601f4399876508f514fe29f861d1195157683a829c8a7f241c2ae853f0c42231c59585810ff61eb428a88608abb020403e8239053e1da486c876f0d0a0c3432986c28a7f220459585810ff61eb428a885a8a3f0c0c1954515846e31c2281c8010ede0a72244c64117ba1a82241c679065d11568918070881f01148e443f9809e04721fbc6910d1e2b521a4c5f106910f362f885eb0bee2b2a1e5ca710c4e29ca1d0c6970b0a175a1b4c3691b250e7e07682fc8733430c15187d486d30da482d4371869229ac2fc8980869317ec2fb89a685f70f541e9897c857f178c2f885ef14dd0ae653585e914d10a9602084471df9093e0718ae8847719ec3fb82198b1a00b210bc5c1081d08461108720835b18bc06b8630826b19a4330866f0cea088c04ac2df04c1015e04a8057026a018c0d6841b1db2105c03084591dca0a9476141ad80c6018468d409580ae02540d68211082e034405f84df00c605447564211835a018c030805708b2025409a8219082e0afc018841b083a08441a482b9042e425c1274217882e0844031806108b21b6c36885312216085c24782fa842f11d420b806500c608ec75c8ee71b623a94243881500fa289407d8ee3042e3ad215cc349082e0dc415c849504750dc620b80d1017e137c20b841b0422018c03084590476126c4668ec08693105c06880bf003e003c26c83eb04750b5e29c81b4857f018402b8063035a33ec68c4257a3e61a820d6c057012a04d410c8257035a0afa108c0631cb62dfa0d6c41d0ac215cc20b8063035a0b5c0df8ee904223b1216bc06305ad06b620e857300c6105c0d682d79d5e084475341ad883a106c20b806305ae06b417dcedb04223afa0d6c063035a36cc1088dae85af03840188555126a11d458642bf84ae15842b9806300c2015c22c8095026a086420b8ae71a1e34742ae82d705160afc17d8cd6857f12c40318061017e003c0d68c0d057e345423a84851a1a0ebc68b80fb0316145c22e87b502e10bee031806100ae095c09a809505ae15cc2b08d1d0aba343c2b68555043200dc06f819105f60a5455242fb80c2015c0318ae708b2025406780bf173e344216bc4170dba233c420425780c6015c0308d19082e04d402b823b1b36396c031806108b2025420e824f9dce1ab44348ec08477018c46b841b1dad084e27384f0840f1f043f0855a80df00dc49a4057840e086404a813500de015c11d8212842f1c441d98c028427054420b8061003e003c10b82131a6a093c23a83ea8427085c20b8e5b02a238d423a821304ad0b065e7855a84af01841278d2e842f105c0308217035a338420b8e5b0425085e17d84171cb6054407c806500c236346a68d3519d612ac1d981bb0572359410b81230e6e1ea420185b71042365a10bc06105f613fc6ca91110572396c2b18e7b042e1b8211dc057082e007c00783eb082e015c00f80d11786396c04a84870912233402b8417079601bc0308d6480af01bc1038095043208ec12b805702a20b045868475090a01841278ce08583018469742b189be0a2e2b682c080af04d4103806f04ae0a2c11d809502a2086403082b1069212ac1d98d5f00c234bc01e80f900ca018402b81bb1aba352451f82d70e5e454c3778af301be08346a88ce1245a34fa1a4c0611ac50ac6037823b00c2358c04a82fb026a081c0378257051608ec0a8821901f2018402b83b306921b4c36c86df06e20afc1cc803d11360ac439781210e5a3482158c06500c2015c37782b1073e08541078d3a873f01940308d47041a34f2158c0cf003a0ac4146439980c2357a1b8c6df0dba054420b80d1017e018425284d90ac2357c36e86df094a033400d800f003a22cc1b8856f068e14940bf867506ce0dde12085aa86e304440308cdb0356212c1e78848869304d404a82fb040e01bc12b823b0432105c1a4909705f60a2c0a880610ada15842b8850d06e206ec0e48d3686e30dc43708417019e018400e8b0d08ea2b6c146837708320e6469c84551a6d0e66032806107321edc6a74399876612ac030824f133a33bc27f860886ef0184699824f19c90dc603086d50d122c0c25288b28693105c0308cfb15f20f3217dc0cf019a471c003428b81a2018400f808305162f0c27e428b85f60a2c041841701a202fc0308349090a2c2c1e684de8693) (ReplayFast.packedGroup 6 0xf2427981111a5e05845d14d2f86c234ca5d1c72314f9192618186bb0d0a1cec3c58ac709ce0d84540845720e605848618271103e192432b8361178200543428731103a1a6c55e85e1022234bc6874a7b94f62a5c35d86851542115c5d14d2b89ce34ac23cc3cf09e211e43b287c4984308b46104d3586c2139c4fc8b5f09e605841e481111a672ccc3ea8bc10b560054697c6db1a5127e658f89f91a57115c50f4d29835e06cc07280ac9a43138c3af4d1f963e2a2422b8ad69a37139c839485390a60a34688c01500560faa559c6bb0d722aca687cb330faa169a5dcc6890b0a2ee2600c6b91801342e323877b061a194c3268b229a13194c1864ceb8b12161c675421f86c22ccc30e85a50b4e0f7c10f8cea9a0f0f7c2d54d058b4a16b42c48240904314e430e80a31041340e29c861d002e028c1f38ae2966719dc2c48bc086ef0d841bb817d166630dc29c861d0aa2032c0688465098a13245f68b1707be0f841f3866b0cea19e4276802d2186084410e85df0c2130de0638c3c97db12ec232849c966718745998630917b021404580bd019630da45dc8bb102a015c35c88b717da22f2677c4e50ebd0066043801919d908ee6458ceb003613bc11d4c8b804e13bc6454ba986120d4a11dc689191608ec85b806500ce033c31a85de86ef1874681837707c20f9c1ef836106062e74680821117521a5c6778611043933be6778cea9a071ba461c4d01810e008c5e04cfda1fa128a67dc0f31731007e05f801e86ef18741bb8c390dd214e430e8ae3010a028c67d8b9c803f034400f84df093933ee42980cf051233aa1bbc02b002e161c1bb47d18e4614f43e84cf78b06189c30c4a098d761ae45044a079412281c313901099e713042a84cf1941a14f45024cef819e0a324b2c5f70bf2259212bc67f04ad33b61aa835701120c22675c361061200b40bc8bc086130c24185802c957b1a1485848258d761ae455e4647904a191a674c6530c9a2bfa571cae3094933962528cdf81d2137a66cc2dd0519335608b911f03d1328e41587cf20e532361db846c99171a2436083090b1219ea644c53d0fa241aa63fc4570eca11e25d4c379175131c6119830c9663169459885ac989f176c2ec84c7217d30f606981df21b5235e30e88d698731a2430e8b6c986b0dac5ee4c1d82c214725eec69506060d845ee4c018d762afa188c6850e621ccc86c82830622300414f4c0585061e541c34c01811a31fa463c11103c606ba45cc8c7183918be563862f186a0f0c5b08c008c5f14e41b08c0502fa18bc23285270cf20d545e082e7003a1bc41c088b896bf1aec5af4c3588e214cc113862e984317842d44c0d8a6618bc113861d16652f761a9821117b930165638c018d0a11446008abe84771b0401683090475300e1db847098031aec39d878b20d62aba5f6c68f15fd2f8e02480a897bb0ce428f495f847208dc4af4bcf8d2e163433d4bc5847208dc4b04bbf8cea19ac5df4bc1a1860d54173828c977f09742ef469d8cfe1a724d0c2331341231e32688c6977b0c0c1bf835297571a1c36083030d2a19ea429c85305192ea619a851e938b13a44e24ba7a1de1a6a546d06b15190d6e181835a97471cec3c5906b151d2e862748a8c8fe3332c64487f0973f1b7c2534b998a7243ca5cac1a305952e4e8598cca90a716244294b7f87aa1d7a5bac3d309e12db6360907a96bf139c3af4b5d84722bca5acc65d0cc2175a5abc27116412d561818b9d06f21a5419b821106552d0611b8962967b078c59e4b398b5a169c1f38b5496670d84298846502fa18bc29386750cf21f541aa85ab05ce122c14681b10de200746624b318cee1f52594c22d0b4d1d7e3418c208de302740fd81b08c5f14cc1b0862e8ddf0f0c83642918ebe1b0a113c6ef0de215bc108829106c205f40d88469216e149c0d982270cd604b40a1832e961b0d74181837906a91bbe01380290ddd2c2e08987c88feb08dc4d847c98f921fd2582c5111f79220608987c911011de63bc877b0f121b0c32884f495ff1a145914afd8d820c0c5dd4afb877a12fc2364af98d724212579c6b90b0242cc2c94aed8786043c85b8bb095d71b045a04ae9896e137a573c6930bbd236606180c511b1220644090e095c72ec425b84a6954b00a45d84a6f86c62182534c67f0d02285a51fc057117922ee02b88ba945f0b741494a25804e00a414980d71761277e06980d511b11f463e88b5e933b058459648f389a6036200fc01f11e525f634386e30dc124d63478aaa921f07c406c48f381a22ec246fc3c517611ab635e8685186919163c487f08c871ab432186450c3637bc28e46ad9056207c3e786ac845341f458f421d845208742d348d9852600ac5d848d787c23252467c1d5021206023fad0e110361dcc3e087f4919b03cc26f48c7a2121a8245ac5ef04ad22663008585113118ee300863a91672df427a48a98b02145244dc3810659226634985d6911743641894881a272206a435c4e7163e437c2784869802e091a431c1cd074d21863438b9890b7189c54e45bb87f616ea429c21d0b55213608990ea90970f4c86548498bbe176430290be840f044c0f2820721d5210626885090aed20fe02984a6907b134c41dc3e3094d20b61f3823f0b55209e33f868313f90d1632b834490430f9c253481f8d722db240cc3350651)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x112a113c53302fa089c29443118a6605f41b08b610a5630dc679429f853e007c4ec886b0a1e2014479829f06c205f433c835521860b9c5e0801d0a661bc468084e3003e2a6c1888bcd0996119424e83c9159e1ae43af431182fa0d844028679218608441388d010cd613ac33a86850a66007c06a8c3d000614a442484510c5e207c35c86570b060c4411989a491e719ac36783390d650a7e1b0817d100a19e41aa90c305ce143c33585330de209c45e0801d1a0221ac4798bcd09960ce423286b50d6618c42f086cf17da128c1e4808d053e1a144ed89b78d722e4a14fc239220e0a7c4d9c76f0fe523ce0be8361100a19e486182711a0221ac3428533187a14a422887e30c5d21ae435801f143121ae1b0817d0a66143c1818695067234045e090c306aa1ad4359801d182a09c417383810bc21b3c37884e30996036423284a3093a02341e4886b136e1fc44d9486b8f8e1a042ae480582fa0d8458b8b6108ca30dc2a847fda1aa31f23ced07d0e451e563c586488997132c479470388ae0f54109886b0f8a05843b58b5721851a861ea8cee8c9b1b045e090c3004e00ac2778c1686ef1a04579423b8c8a165200fc01f047627fa10fcb8502d606c200fc01f02fa08ec1b08377043e18743e38804843f007c350821e8c931ae439d46478e061e5231fc0d509b1007e00f823b1419007e00f823b1429007e00f823b0c7e0f84681861d0c920d843038b310b4a021c6758cf1213118fe324823b13fe1a0c600864d142111e6260846e803f19245aa801f0c0208ec23c8c390d520bdc0d68a1f1436189c80b4479803e18042f0823b09ae0bdc0d68a0708f227bc4fa86830c7d007e11d89ff0c8e187429c88bd003e0f2411d8b5f1419191e323823b13de191c11d89f10d06300411d882b0e761f3c3c483031a69191e11d8a0d08f327fc69589eb08ae139c23c89ec84770ddc5aa823a8c8301340d9463f8d722e1a11dc7fd0476087e0be836106ee14cc3ce853b2132087c18186951782343c00a86cf140234a40a186b084771ff411d86410c8e1a141bb8a1d0c7d214e65885a48c7f300439d878b0e72201c1b0885302c2280c55d86270c7d2876681861d0c821ff41bb8a1d07c2341250ec3610606340400f83c91a0618746008685143a2a4c4778ceb14f528765af8a1c803f340c29c861d003e33ac2d24a1d953a29742f58a1c94f716945d583c91a41282e19c86b494071c8c53e8d1b151d19063fe864704761902463c4f3118e324a11dc3770d2616141b086890d820c0c5d5823b10a605e45058a030d9e1ac45ee84ef062e0f042ed4a0b8b0a2eac3498a0b16d508ee1b083031a02161430e8d030b4a0f7c11d46418d0a19045508a871a662afa320c3610606340430e8d030c820f842d2891719d519066008739100e29cc56985eb0c811ff63fe86b90bc229de3428b86943b1ae439c8807153a284e313863c8ffb284c3fe86a186ee0ce41b0817d0f3a0ddc30383030d2a1a84367859d14021acc0a28d2e94270ddc17b83610c3a30e43548aa10ffa05f4623880596660c0c5d587d509c616ac1e4875e8ffb17843428c01170d1d660a88b348c8f0ddc5aa86468c971d64402464786c2191c34283770c96293c56386b90e72201c509830310a60d54687879d06d628040f187fc942717843204a1186c2214e1818695178200ac645464b8c8e1a141bb8ac70d721ce440388f7043e1784300863d0c4e2b1210fc5390c3a0d8459883e107ce22f410f464782fa2acc0b086850c8e1cec3c58ac710a6192a505c6cf14130ce43584a038c760f7427748539502346c55a464b952229dc83984e91515191e0be8ab30d0a0ddc54b8ac70e721b0c39d88070ede1e2c0be8d030c3a058404388f713aa2ad46758b1f0c7e189c30b8ac505361804594460987922d7a1bbc3770c92191c413864b1426287435c86088c97192c1b0864902fa191c41385330f3a14ec3e389ff10a61f1c6494a0186c230dc65c88fb818a1542325c64714221ae4413864a8c8f19240be8b0d0c8d214e0f18b49035d191e342864711f6214a304c7390fc205f429983610582155c0f1853b036218242b7852891f70ddc32488fb0f3927e635c8ad691f72a8c1b0817d0a7614cc1818bc1002a34a408885570fc21f0464e48538c8e2b22412c4c108d91a86861835505ce214a323c3610c9205f4599853306ee1a24360879d0a761ba437086a1104a0dac323868515422be4524482586c205f461b8357011243a486d46a186c205f434288fb149e2b1c35c8739210a1e441b5838d21b6078c0618cb88c8f1a1467487c90c8e04443bd8d29036606bc02681e309c21a823cec17d0a66303429446498c92209c3ce8a0b14121f6c500479d86060ddc324882713fe282439d87890f1634d2326c16120fa27e2325c7db140519261bb86491582192c34288250e761e2427384f302222d7c1e4878b1a3e05841818d2e8c972094342873b0f162a5454f8a7908ae2a32324c64915261a14600864d0c962c8a326c68518021cc440e90d90ebe0f243ce864d0d1a2aec2c286a08f3b300457f464986ee192453d43d98dd61e741ec464997461922350c6a118420c3269bc5850b512e8e5d18d338606139c35d86850e762d7c3c4878b079213cc0888d2f02c21c8c8398aae97470c0c27386bb0d0a1cec5af87890f16) (ReplayFast.packedGroup 6 0xce459044a180b6454a24fc4a10db6127a598c1bb14212ca617982f101b12c8e08991e8964314343594b1d80a20faa58bc28506ad2bfe16682cb05e20a4a57cc04d00a206aa579c08501161292561c4ad0a2e443200cc361010e022406380c91296006255ac0e301592ace33b866906591c1e8a4870695570d941028af489eb139c27a4aa78d2e176a54fc589047a169a10ec21d05252a760e690f6952b05ec08c81b295230354237800687ef00b40bc8cec86230fdc1884a8f84ee0a6a520c6bd0d72290251bc6bb0d7a28da546c0870112430a545c6d30369292e0458a4a94bf139452f4a879fba37dc14b8f88950b17442944a81817a032417a451b82f6146a53fc6e1228e06c253ec5510a5118fe060863e94f7034c8974a5583ae43da527c0271639293674481b1036a021c5038103239601440038a4b876e00b250ec4710b0e0edc2d54a1181f2048a503c02b004e1afc87b912901aa280e5e1800694030f0c23548278d0a209a4fac32b027e0cca4a6c2eb04c11d0607d894d0e82476a2ddc53309da05ec2dd88250a5516ee29985bb0a4e11b40bd90b693e319ac62749db8d2e243c33d49d584661c9a4e8c32f021619ea4e6c0c301820e0a487c305121d271603280cf0a3924d60948156921f0c1c01648ef89761362435c2ed04c121067de8f9504c635da3f8c17b0a551fbe47b88ef0a7a238a3f1c14903551e560538c868e0719e419546a18d0a1fba326cfa7215e356a083c53712f9041608281070cf519260fd890e8c6307441c146239f4e099c6ad46198a722b6a2ddc5330a49147603180cd07060ca228dc4ed0a4d0c463468aac825f0c4409745098d1e2e9a281c6970bb10c4628186810621140e35c89cc89e71ae455044e987aa2712097c303025d04c631385ba825f04bc311813089ab007c373820506c20de48f6413193f20d8455181310d4213344fc8a890e0624d2098c36102fa430c13889f90d02007c29b81ff036202342ae89dc825f04bc09841f586c205dc61b413195ae07d400f86e7040a14dc5588aa309ca27d40988a7483eb2b5c5588aa309ca277452989f90d02007c29b81f51582192439c87890f161e44279811109aa058428e8619047228820fac01f0a6e0d840be8355218609c417389d10a8e07d431881b108a202342818b2083331a4c274412f90d604bc34a8361003e14dc55085130d0e19340b084e70d761b8c340882b16be1f3c1e9851b13aa29ca097c86b0d2a04bc27385130d0e007c29b83610c9a05840bb819909ce27d43ca89c083331b8c29b850909a221044ed86af0aa606642f084c113e21fc23cac4e713ea1b8c34087e3108214ec3ca49f587a617c43f847e389ce1aec34086490f16147430c823913d913a637185090c0a1aba097c6bb09d21a4c0978a9c89d3144c34383610c9a058435d868113922a3c32484e90f1614743f1861890d72d5443549db8dc61424647486b97ba0dac1bf838113a230044358a4a93ab14ec42049d186c2340400f817d1782435c00e80d908ca151431849c587a6295249aca9f16fe2a123cac7950a351a8655386a114fd188e1b0801f0a6e1b04311897c8263134409848c789ce271226ac36106aa2cf40d744cd89ce2e82097c5e30c4e2742096c4d5099a036200fc01f025e2b3c09686b9025e007c50c893515fd04be181812e916b1ae465142198b160862097c12f116a04b434089f513a922d60978a148fc708d44c9412f825a19fc0978c01116904be096867f025e0c464ed89f5143d04be096812f06c205f486182710a6619fc35c87310fc61f0c228852b0c62138c29d88c6825f0d840be90c304e2272455089ff047204ba096c311025a007c56848f38d861dbc317c8f317390c4609689dd060604b456b812d14020c4434089f910561f3c361876f06c2288456082390c5e058430c8b1e8c5f430c138862e862304b41888a0313b90c4633c8310940704b44fc836102fa430c1388681144208e483b4a01825a2a8a097c5ef025e0a6a4fac2391a1527c61e4849e93d71e6438849d18d02312a4e6c681116926ce14188f384e20a6a096cb55025a007c4798ac30d7229345078685186a4212479c12d158e2d540968bdd06d6293c35c886b8d024212424c0a305ad1e7611c879c900b320428a479d968226ea317c2390535186634086c30ede0a6c30b8c3e825b18bc00f812d180218640b08aab156e1c8c3c5873b0de31a1450c462f8d0218640b0812d180218bc4e6879d13a118be3408c0110561f3c3178a0d0e462812317c6810c5e1c8c5578b5d0d2a0ce42f085f10d6a143c530462f8d022afc5ae8695067217842f886b50a1e299230cc12d06c21a1c18186950c990a7e3408738844f160430c412f936631f2096c12f0a6605f41b083110cd619e45e090c3002a08446948227186e15440628339015a0cbc09681b0843f1b046098bc0825f04bc299817d003e0d84402866b0cf213ac5e090c3002a08441f7821f186e15445f6833911e60cbc09c8133035d087e1b0817d100a19e45e085330de20d548618271003a138c00f852908ca33140d78111043e0a7c299817d0a521144172429f8d7228643428b531535087e3178a1e825f0a7c299817d003e0d84188866b0cf213ac6808bc121860d5400a801d04220b9c2878d2907e2089c61b821f0aa20ce4262832f025e)) (q (ReplayFast.packedGroup 6 0x22f41f08af290e30c0c546485f9086217a433c089010e0c0c1ac485f819202f42f082fd1942242a421c2450bc21d4e60a83a08bcf021404480870bce210c2db8d571a861d4c67f4843810a02240438d471a7633d43a9c29719b6210a2f3cce70b6e33722eec0850112354467082971a7d091612285e11832147634a80bd002201e41f6c50f1415091612289111212179c43c4245848a30841f685af1502022c60a85dd0a3a364427f88670be6237228ec0870ea6185c6cf851d1a591d4e044808710be34922eec8710be623fa122c2450116021c2f085dd0a5214b4368866b0cea176c18b86b1123d17763a9808b010e1784297852b0cd619d460a85d687db091406580c70116021c2f083ed18421544297852b0cd619d447b85d687e306340f443ed87da091406580c90bc21a5c19285dc87db16bc540808b004a004404385e11a1a347468b851709620ecc1f6845d0f6645ec1ff841708320fbc68a43ed9a3a022c68b80871a1a145c0428cd7004a004423a84771a32345443e83ed07e223b243ec08b1a2e021466b80cb017a0094008847508ee34541f6819909b909161228c188ea7032c06385508a3b03f43b442458d26032405e80850022022401180870bc232841ad83390d621b3c36982fd0592091428e8d550022008c1238089010e24244528879112e08dc69183411a791186044808706be0d5a0bac75308c205d242fc0fd0ed2356228ec08501120b0c28e85f311fe21f413b889c8a3b21c428e827710bd3066629890287e3022c0438529019602f401280110a5e14c426e83f108992a065408c191229308606580c70aa530660448d570116361430b8d8b182b032c06486349503021406480bd0022022401185e11942091c54082fd05852a065408d609827009400883f09673187459c48b98c3a169239cc6b90e7117d62fa88b895bb2b745c34567a42e159a4dac9b513f9274e09c832c936b0f544fb49a18a4242aa12acbe70bb10836106826304a9259e4b38a0f046a26d2428c05310a20fba4afc95f1342274a2cac2370b29195e32b830c8fe71a2434386128b2b16543f9877b1a1242d20b9c17308a9215e24280e910ad3036102857897db06fc0374bdd82e601d25d4c49316212e8e34b833297431af48424b93820a00b25c7c67b063e177a5b0c28706b122e611b88b896af187c2d341318bd604c25aacd691f5e098c7c54b2d8db61b740d84acb8056008c00e801506c22ea255ac0f90376335251bc6db0dbe0b2250bc041156926ae50183b7000d23de26491cc91c726ac47188f69357064447b47038cd61c0a174c2e90525269625c84129237213c00b807891ef370c0c58db891c7063c77545e391ee238c4d385e3135508e64d3896d04722582482c233046a285a47bc5f90bde17a44d248e38be617b456548d381fa05c2450c3650361224e0dd8b56910b144c0c0485d8b42092242bc4b709b5208e0de8ea0880b1c64202481d884a480240dc3b309560ffa40cc02f00e11fbe06080d509b51f6e0c6803901251f2e02282470482187c2d247bf81de111c26f870d09ae12dc25247bd8dc615f23d8c5850c02169a3d7c0ed211d04d609a898f0b55092602982488f031b3c31d477f8d2a1ac2383c33503fa002a34dc05314951a2e2428b8e8c47188c7fa467f8a2e3bea32dc285003d07360e6808701e6455a2d8c1cd02fd15660e891368a3b022404282c310b9141e01880fb031603840b8870700e1115625583b307f90e5e07d81b902e10e3e1cb838f0dc1034622280ef0ac223ba066c893019a034428388e30a3a05440a588f711a62c2c42b84550fde431c87688a088ab4334838412181c2048401884548a3b1474838881b0f822e4a28ec0cf00ca018c2ac851c8a0f141c48d455986060cba283c0d10a1e22fa068c0d1019a033c05f806700c60184471815703c6141c48d909921ca0bf476184ff2009141e47188f70a0e41c2068c8e3022223dc031806111a643ac3c487c110461f842d8815d03c603442ac45b191c641c4282c3391235033634a80cd123503460338063206613fc76840cd819a22bc06887ef11ee224c06880cd0b62079429d868b21c2206c3bf87730cd6215c5b089c50a0a21da2d8c68b11ee4384283c5071045034606888f68a0b19743358b610a662284293872713aa05841168237110a2cb448283670c3e09c43de82c481a31a2c86690e0819b03343ed889316aa1a2c34b833510320de451b867f11c6234c48688a109ca2e4c18087bf0f12196c3e58823183216c434d40cd819a05843ed889316aa238c469881909ca19fc345836b0d2e0de448688a10d7a0c041a18781103a1ebc3d8869b0b621412066c7db01a203342a8866b0a4e14cc00d800f023a224c47b806300c20cd40aa81e30ab21f843e08b9311c52066032806310310d0e18083428fb7238c5aa867f1742228435e87da97432d54838881b0f821fbc29d88930cd62d8442b8ba121d6234a5d0c11311a52e4e031806111a643ac088811302aa07f442b4b5d89ca14125abc0e103ce46e40384b558d2a246a45fc057117d2d267db8b4189fe3efa59ec06500c62cd633b8669065d1bde35e83010ded2cce033806500c61a5c5538677066518660538618905b1884416476381be1d8a28dc5330a352a7e30f8a9e94d31a145344a078d82281a590c6950dc6) (ReplayFast.packedGroup 6 0x43e408186cb0e321b2474480870052280c3b381b505c2301a5d4c0e91751200640086128c871aec32143f786c20fda4e8c30713a12bfe1b18afe95db1a1468547798d061de22ddc0130b751d060e1874093e313ac4f84a4d8d96293200cc011003120f62918aec8133026441e4b118c72480425140e581ca2c421f8c0df07e131ee0eb8bcc890719ac241486790ce416a638cd770c2a40fa1b9c1e506e52fd600f8b6d8c422db2270c4e120e12d561b28bf4967716148538b3b0bad08ae12e822a8f7b07fc29b850d0f79072e373853706ca072c5aa4c538a6e4372606c537181930fe3108aea987b1a2487a4c378c02328261acad50c4e2b5a618c5310c3a119c1ef84a4985f12f426f408f811e41d41504a598d021a0c52c4c2b8102470a198c5730661308602883ee98330cb419782eb0445305e2ce860c96a71a0c5a94c15846e164e34287330d861d743bd86570b25262622184d692ff06ec0f4439383760e4a0c2c17f030a076429242fb85f625fc4c449e9878242fa4f3c0270056344459c83ee93cb27a44c0c9e507aa279a4bfc97f05f60f3c4c042fb85f625fa609c4a70a622ec424f4c098dce334a5fac33518552f562568bd497d703546044be1836201240d74bd1809e012c0d9427784ee33da5e7c5a50b0e2b8a0c0c10303010f3602480aa85730f3415c41718076037c0c68bd102e10f161e28470977f1a148424ba18a1e1a5435a489b82560c0c44d426d8bf231ec8fb826c97031b44253464786ce06ba1c5c38b0c8e18f25b4c4b7090a11ba5b1c08b09822faa1aec35d07492d6e335867906592d56373836516c52c9e31084da951723dc64d4a8181ea426a14cc29906320c3253ec61f0b5528de08c8b9a944713941ea84f09413077c2a849a1817e33ec079869b0945252e310801e922b03a405447958c421e52195c6770cd20caa488c365074d0afe3688a8a85730afc15c490b81ce0a9c5f049098916261a470c56511c123d626d88f509be1884667420d8c4e26ba039c20d006601ca111c22304c1240e21b85c91766104a47fc31b02bd225e07984bd112d085e1da821691eb136c29a84de91db06fc5ff48c981ea2322470c4c11341173e086810f0b9d237606290be8b9f173c2ea867a91a30c145df8bce91930b8c8e84009801217f2456cc170525229621689a488031cdc3d48400913f10b431c489d89fe100244bc44308a52246191867b0fee220e08584ee87ff0ecc1ff40738eaa01ca43fcb5b0f4d10a625e842890eb0ef438444298ac215421a1cb690685085e21482168f270e1c3c98c7090cf414c20d8d9290bf238c64248558a721272421c689067d20d606e8c3087fb012408e426780a20472091c1c121761cfc3a88123144605c2004c00907f909961328f971f82098c6bd4265906a099c1328d40906b3ddc1348d4a8a9f153c13d80d882cb2d5441a81651a7d20d65aa826904ca35223a9c69514111bfe1a389cc8bcf0ce419445dd906a1c5228ec0ed07db011c03c436f8a1a15221adcb8107d109261f7802b04910bd600a82d380560fba13cc4250b49066631a83a0804300842fc8878832f023c0898196804309e40cc80210116021c46882d305ea0d6c47685310a510d6e13c88d104f2245435c819911ea1a0c470853d0fd90bd648a80cb004a089446486b911ea032c05e808b004a021c26e82f511da14b429490bf09c61b6c3af83c907aa325448142f58116115c830853d11c10b4e13c891511a2066429d86b911ea1a0c3f6427b8196031c045808714f909e601080cb004a08940658025004242fc34985e107d90916875868316f9066601080cb004a247c85f81990449058e31090808043008406480bd02c6091413d827905fa320a13cc879048a02f406482f504d20164045808500f600440448023010e090413c8f7d1f0a3bcc7c18dcb1ef6098418d831709560ecc20e80dd0b5e3ac47bf83ff03820b4c37f427b8d2a17843698a0884f3032405e801100460bd41208164848b1784650416584ce09a47ba416382c605941b2824510e2227a122c875122a1ae401082690eea22420b2c8ad02c621d448a802104ce016406480bd0116021403d80890046021c122835b113e059417a888304ee3e8c7ed8fd91bc63f5c130841d09560ecc06e836f06da16bc8be4165819202f417e836702c909160b180c9018e0224043894a82cb021404482c90c3e30620b1c02110ea09a413380c9017a00440448023010e058c44f816506b6219c17a82411eea0c5c7be4165810e2c320b1c875122a008413482670192008c2f0816304c21d4c60c416390aa0084122816504f2058c0428089010e3bdc6e7818d031e3cbc0a18e4884f3022c04280871bb63c040c6818f1e72050c7284165810a021c6ec8eff031a063c79b81431c9d058e0108245010a021c2f0841d02c637446da8b27068237541c88ba11159058e1d984ab0c2e09ec13b827900b201ec04380dd005e058c7828ef91de230bc045808708ea2fd47818c130b362a9c572416382c6059489d424580b2022c042807b0112021c7dc8dd31df63edc7d280dd005e058c0b284ab076609e413d913a8043210c42f824512162c842f0851d194203240118261018e02f404280210022022444b887d146e14e41048241023a17742f3887e90fb187443e4897819602f426e8d6490fb))) (q (q (ReplayFast.packedGroup 6 0xc7e1b183a5065a1b3c1818afe863742fc48184b920cd0abe155884f1fdd0aae0a9833900ee02dc4818d37038e1c2483341c7838e17bc1b841c786920dc42f98982838712d4257906082eb0fbc1f5861d229902de023842b00f20ed421588dc80ef011410d807700f2030c0628c11016e240c41781c2823f1af43ba40b780ee011403c80b7018a2c92080c32307fe224205bc0b7023e011403b807901de03ac3868e1520b63d940a48e7f19b62c0205bc11f008a01dc386821b00f2030c608885301de03ac15580b702a63db470e8e8d04820a5458040b7808a01dc03c870d01de3814022807700f2030c6088061017a086c429884301d6036c07786970b7e02dc08f82ab00fa05d471e8f7301f212cc25081c9038e04047b7417580fa01dc075804500f203bc06d870d055e12cc66d8174855f06ec25080f91ce10aae0348147029231c2080c31f07fe040208fc04500ee01e40618c1110a60aac0a9811f01de3b3a155c11f008a01dc03c80ef1dc9047e034831b027a31c205bc40f008a01dc03c80ef01d61c3414a80b7023e05d68348f731c4605245808e92823f02dc022807700f20a54077862901d61c34223900b008a01dc03c80bd043601840618c1110a6100491385bf0d2e210c5c7831f07fe0c5c05b811f055e0aac2d780ef018a030431480eb0e1a052412385a10c02144457a90a50dea280421f833d0aa6399c07c8174888f0b6c5848f431ff22c040a48e5e816f01dc14a80b70c52111c16d846b064a04f47fc446b808a01dc03c80c31822086c429862901d61c347618ea71b5e05241238e250c0200dc0c885110aaa1ed2223c0770c523b1c18d8ff688030a5403b862901d61c342358401088e0c6c09e904a88d711ac16a8f3d1bc63f7458081491cb111ae80b8dfd1e9e05245808e6a888f01dc3148ec7080301dc31482db05aa3aec1928fd6824b10040924253839213fc43f889c838f06ec0e38f5c81ff01f40418dbc81ef020403f8f0a812b3c6c8158f591c16070401d818d04a501de03b811f01ee086c07f8261129a030c04a8a3502a611aa136c35f06a5025610d80ff10d602541168069088e2e8480b824d04d9111e10d80ff012a111c805431d931617cc54140ff84360114392831c80ef03dc10d807701fe070c10d804500c20984094824701922d143e540ff81ee01dc07f821b012a253423581531d8509b661a831109da09b410644ed84da26b2235cab30f9503fe18e8077843603fc04a8077146a11ac18d8ff088d703fc10d809500ee28d476140ff808a03fa21fc22105910ffe35f867b067f13b419f439983fe14dc323433f89d600b218ec0f70436070e02282470b0a1f2a07fc21b0e4903de10d80f721fa025421f900a81ef11042ee843f21fa03dc0a380fe81ef070c10d8061088232e4010833f196203dc022842b10a6097c2d183dd07c211ac48785cd0d2e16bc2ee8077087e43f4421832d11d2319c66e89bb063a05641cc900920061da480641759d7a3fac7868fed02ea3fca1ccc3990ab103fe07f8e8c838743f4022821b00c210fc2208cb9004201dc2ee86970856214c19f83dd1962243c12083630da61b7c1b385cd10861b2c4dd8577029a0f8466e83170386097c2d1846b01ee16bc20b863509520c748d987370f5203fc73f83ff1d0d0c762ee831c8aef0cb40ac88e90aee0744104485384360e8412345dd888232e4010821b008a0184123812919610c7621f90fd1dc903fe07f843f21fa2f1c7b640ff863a01dc21f90fd1dca3c9407f8e1d1786402a07fc18b01be00dc2ee8091052a03fc805431d8436018465c8021008a091c658810d021e166c4298cd7087e43f4421831d178f053481f431d978e056418e867a90a7078c66b8cb9004210fc022806119c20dac421821b048e05642cd85a307c2214c658831d021e19ec35f8c03000d33860f18cd7087e43f482783171021335e65c802104360114030810919ad2f0e15b80fe88d711ac2618bc2880312cc2004cb9887e43f4833446b8116130c2358853197133761ee80871962043c4ed4cdb852a103a66bccb1048d0cfe022833e99ab273c06b8c9295172a2c00343f987f2099c2d54cd38096091a411c6bd1485070e0e181c10376071c77641c3904606e40e18ea89047208c74e4cc58d0a044c1484cb980ca00b413084ed1771328e06080d509bd2e4e29e8a60937701840218b92846b1e744b78235046e26ea64acc95035532760d581b50a6629525eec41b17b9326e17b8fee992b421c6404c9381ea137a5eec945006a2f72647c1d9098243e40148bc298a3029c3108ae2982b27a42ef49b78be630523dfc681136d09fe87e87be81d703ac13f442f8b0a29f200dc00f003601846284279885e09e2175cb5b05d6120a40bc053102d314608e815a983343241334a0f81ba31424f0c67718311ff618082370ff9214e33b830710a524ce507893303ca278249cc939143d322e33686650ce619e44564c85830a14aa1f8c1b907e1141e0dc85068853077c214489d896222723edc0df0fb516ee01385ba93e319d44f84a4d8d822932097c58f025d320e255910c981b1b9c6064ba186722e825f8c08517e1206606e88188ab30b842ac468b896e1a2a1cbc18b072d0066012801886231a641884c8183aa4452603c6670cde06b42ed84c70d7e43148e680068ecf) (ReplayFast.packedGroup 6 0x94c280844f0b9a04142e7840909c624d40ad8559066a0c5c07287cd1802422c1b48b570f91094e0078199084e094a1b4c22d18022bb43af89fe84a709742f7800f03320f941ee8021005a1a242c286970a120ffc2a485af0252105c12985cd09c60f24600833d8bf21d7c4c941a595da25ba0ccc5e10bde16142d48101845a1162007c6990a2206642f785e10b0a2d5c11f861f0b4a2a7c34b8689004204041ef83b50fba429c1b380770a0228ac007831504f205740d281fd0dd230f2080c6990a2217bc2f085850332187c2d28b57047e08b44b28a9f02ae1a5c3448021189e00b41f5850900ee0ffc34f8501066a173408286e9210624d40f1820913d20da419e810111022972146c563167506660cc8965045a2bb213cc3150646056a0ccc5ef04f2187436d81570d2e1a6434485e11a6e0f240cc80d7018a0be41f68987074200ac1dc83b715fa0ed4146851114822cec1b48a870a4a22344df43a1804217bc13c86c70bc234dc34b8585189e1a640cc80c507da0e845dc84e30c3a261c06b82f900421a642f783a104220f2430e86dd0a222c744488317111d224634c851104221b740ad8325111f0d4c52087c887430c54191850900a214440ad41998bde178469b869703320ed41d090a704be18d20ccc5850d2e313c85f825f03311f26543875f139109e62f785e1229a16142d280530d2e0904880888e82af17bc2c286990bc222740ab861f0b4a43f43e488d704f2137456c83a08f9317842c28b57047e187c2d28a9f113a1a240108ca309ae324c26f8493091e0f7c079802d01861a5c3e486e9187e0e0c50181050a2224d23e4c12901862ed419a81e1020a05520abc5e10bde22742c2889111ae13740618ad901e603bc3e483a1085a10942d4921d11fe055a44ec4b9097a0e82448c5e109ae18748a685851172014c120806715b230ba447c2af189d22363af8b5f14bd220e19a837d02560ca243fc42b00ee429a34fc129065e01dc280810502b5116657687c70d3d094e22c84fb04a615022d6c0210bc216b41ef850290ef14f456240eb82b603ac0ac47dd80a6161434b86890042178468883eb16d614441da90a700ee14045dc87dd001e0c540ad4209818a0354104433d867a250c5858a5c90e7044c5a9486f8a5e1b82435cb5b044521960f983a490a73214081852a9087030447d4407800a061a199c69713ea113c28084070d2e0ccc44185ca8703054409c832e86ff0dfc1c080d887c711c41f180a515c520562a881d90a55204e1628cd30591203600980a119391a7e34f8a04900f077c06c45ef8bde201a1aec37906b9201e2fc89a88fdf0cd428581ca8fd7097455347cb8d722b3a3e4c6970bb22a9c20486348ef304a4016477586fa036221fc539087d1da629a857c8e4b0d9c384c0a70a7206c2380c6e7040a24420e5c20518f2072c606440f8a72103a34dc68118911a3e55c83a48d1b381481d84772049033e06781b28caf43dc45046498a120cba1b8c36706e10a0614082c489c319d433c8c1482032504270893e801f003c08043ff801e0ffa19fc00f067d19160078c7a8397003c0e54641801e2d8a31ec00f13cd086600782188beb003c8ac45dd801e1a6a2eac00f1191173600789da8b23003c5a2454f801e153a2bbc00f1651073600781cc87ef003c1fb4559801e19222a9c00f149504b6007812c8a13003c48744cb801e132a184c00f061114160078cec8a07003c59c44ed801e32aa274c00f1799080e00782028943003c58d416b801e05aa06cc00f01b100b6007802c88d707941c64447801e03543f78cc6887f003c0538b9b0e4218640e681b288431884537440f86ce029c30c81b308a230721b8c621014e0b2a0f7c363075507ae35c8a7282cb296c2748a6a82630d845b940cf953a06d2066c0f11025019e12e8502803703d45f3400f801e019c19b80670036033205fc583026102ce8198fbd0b72412a033c8bb019a0dc419a800e80cb07bc05981ea80c719142c8401b8a1a006a030cfb104c635aa02bc3611185003e43b80570bf2003c4868061122d015e282805680c31a34207400f917e1a5c00786032151003e02b8063067222bc007890110de17e45d3868f11b5003e43b805700c60ce4457800f111e08dc1c38791003b1fac3b986570a29003e0328061019e02fc17e801d001e091c43b81650bc222bc43b80630bea142444640638d2e015c19c806700ca018c1b58ba3166619dc2f085df0c4a10fc439842110c910fe032869700ce018c1b58ba30cee177c3128b330bc2015c19c843f111e1084446443f80ca1a5c033806306d62e8c33b85df0c4a015c45f8b330c06178419c843f122617d447e443f8c7a201c3f588a91202236c210c68f0e01103e313870088030d9c053862105990e26059807080af033402b83718a16006e03180610036057202bc057084204441b88a3f102a1f24406405780c60194194836b03c622bc1b88a3f00ae0e2445b401b83fe006a1b8c06500c6120c59e8bab13890d260288640863f0b9c645431b8ef20c3c329865911650abe2c4821b0b4d0aae4af8966816f2c047aa409593ca27ec1e789f280870aac2ea8077016e240c69b870d04ba097c15780ed0f5e0be403c838519420a541b180130086071c18d813d029e42fc06a84b9063e0de464e817f012a3b9a19eccf11429)) (q (ReplayFast.packedGroup 6 0x269c4828bc51371218e92f8862934f269c48289d69537077c27443f78c3a164468383f695330a141438d03025a17a21aec6950dca0cdc1ae90e6943b1a4c50e4a8fa10a2e9483b49d583d626da18cc233151e0c644ea4a87847e08f40164a8380be020c255917e94d71b3c5c0487180a601342f747798d8221c43bc4a67803e0a3a52fc0850116128a52ecd7314b735e428b8d268fa741cc63f87d285231a141484a4d8546090a525c5c117c921ce06a80c101a6273c22188728bff10742ff44b181de038c24f4009a2421e8427f84b1001128fe06b8b709187004c4614a3b85c209b24a7c0c3129d23f634a88fc946f016402f8d70896b12d4259903494671b4460f425189920942517cfb709623efa515cb4f241e0b2250ec6010d61284e4e78cb4819b0b2c06682cc941f0d2c51b8a0287b30d9c31080a70a7229fa07bc549035a30d447480f720b23a6c7938fe71fa600f407d805d042a0f624adc95b02a9280e54f802d047e140a085c10b0cf51fb629e86bb0fd902fe2f580be9403181c5d04649808a04f432449fb8a72187453f43a38a720e8a4f9c95513e628624fac3df07ce14224f9c113153527be2f98928925b044c4c8469b938e044c496423b846e08ea32ac75f0caa1a6a481c90309ad21ae34a868710d60ca22bfc5e30afd271636786dd075521961b2837d10c90de61e989ee86bb0c0c1bc89d306b924561b281fd138902fe05f8a128ca3012c48a464b8c722c4425240638c9e19440f58b750be2018a05fc64b017d279e54483d515451de618187b68d2f1a5c28489f5065a09743bc49e5850e2b2a4f0c0870112021459682ca93b7004401283ef15e50dde1bb8a1e91f7011c1f7483f8a72028c41f483b8a72028c41d44d389a62e62219c5df086617620e2caa521ed07060e088fb1d3d07060e081c51da5103687f85d5081a1e524e4cb130e6a2d0a4e2c11b109121a60158868888f076422349bf8d021cc2052c0a507dd23fe1f28c4a887f0d9c21f422b8b1a08aa406c6c70d9223fa1f1c01707c516b629c85ac83730d9c4064171837205c22bfcccb0afe2b4a480c33506b9223e043808b0a511f261b289008ee30d9c3e441a58aa6069212dcc0104ad040612d81008afb223c2be45cf89ca173a37dc0d70ee11a761b283350df50c46188869c84ef09dc4d749bb8cea19bc4f049ab8b5611042d349a1800e0e441174987801e12224c1c10507f1195e5208b8685d3088417485de84570c141154603943a001a215c2050a6e10ac32b41978c06065a4b9c6031a6d159e2b38a0e92cf1c3453182c292cb1b7c166425b9836096c140486f8dce21ba4afc9cf0a461e524a0c4cb094d24fe8e7890c926b17cc63e40e581ca273a48bcc050535244e2f989d6922326442f98a9885ff012c17f490f92ea17cc51d48ff99fa1292429c53918a12096429846d104a03545cb852682cb23fc0b2464388ae190a12bc00f04ad243636f86dd094e129465180ef0be9082610488cc92072ba425249018d7e3de231bc0c3018a18da42dc85b154123fe47f8a99079e0f4c54148ff87a20f4c53c48fd8dc61aca437c6bf10dd23ee0e48f1891d32b24560853d156111be36486bf0d8e001c4d5846e8a03021404580bd0196140246ecb4b1925236e2be857901ea232625d84da918700a41f748bf8972137a45dc53907d122de44e85408b6b22dc2da85b7207122de7db85b31f8522ce2478a2a8493168412448af9eee374c14b8fa488df129c23748a98972324a44eca651726299a448c0e103d9223e25d8578911b03d45194881a06242f46ba487fa08a40ec30b8fde90e723d417c484b8c0232923eec141187508ee1e9823b10951f2635f853318791ede5dd82190b99103e0bd802c8427317c1098111081d1bde3868d4a8d3f1c3453182cc8d33115c23e463d8b421c822fccb9b0bef100406683708bdf0b2c51782cc8bd31c842a98794888f034c22345cf8d0a1bda131c02304c5140e1a585028b971b9c62940678b1a019a098c533026116ee01485ba86d31b24526434b8b0e0da207fc07f01fd0c7e1a5831e8b5b02744d0412381fa048a2d4c61d179d098e00a863c80e7098c03940bf8d2202fa270c66b09c1146600b80a500a22b8a02ac0a300a9140626f849e88b3027416b442b840a14dc55581031141103e1e4840e858b1b3c36982c485ff0adc17f44278a161b9c8fd442589ca21ca1f2c6bd0d7225ca1eec4e70a310e861b38c3c86d30f7c45c410198360402085c10b06590cf6025804f03690cce2c290a7076a313a146c61d0b59094e29b86e721a5069619f85248333187c667400f8bf20664007822d0349065e69b83330872453436d86cf1a6e15f4146857a801f17bc2f0914d0c3a16145ab8697001e094c285833303c607fc4b787b7131a264c4b1819712550cce8a686db0d9e34dc2be8579084a2cea129c5f71309003e2fc800f033317a44d641578d7226ba080c26105be0b12072c0c301ae1372007c5ef001e00840cc83e507ba14241e485850d2e1a242f080e5085621fc85385a704ba1b1c1ff85cd1802138c19e40e58bde055c007819907ca00841ee850901ca040434485e10d2e429c2c285d9180e172c20480210006473484a83ff0665039601085ef001e06641f283dd0a120f240ab88d70b0a1a5c34485e104ba097c01683ff0252) (q (ReplayFast.packedGroup 6 0x48c7db8bf917fa3ef428881491a96070c08285970b363f04132841d1309070e3538fc1083a0f2c0d68fc283832fe45fe81c0824701445fc8bfd1006048c13391030383161408286931609048e02883b507d6200c29c887d023201441da802d1f7a014440183b507d6033c0c4834b1df6158c0a48133028a3efc0e08d4b1d6e3ccc07081230386205c88185110d260cca0e1c71701c2016403f847503c23ddc13187db042e374c7d38fc309262e0c17c81c3059e05a21a5c05110060ed41f5861d010e040c2c883f900a2200c1da83eb0c3a14e40cd8b108683078425b84dc867f12ec26e431fa0de3bea188c17310310b3640e8fb68283050479942c9829e3ef2157c4451f790ab62b98fbc854718ac7e142939f660c7c7d2427f82923ef213ac5071df509ce0998fbc847b46dc40c41e183c23eea10ec19112e22cc20fcc13d1d6d078607a8fa683a306fc0de8fbf08523eca0e2c00902663ada0b5c34f1f49059e5b38b650dc1027e300809e80af0d84181817d00ae430c1b58271122d056e34483a2829b19040b58794821b06cc138899c81ef0cfc3f8802c81d7201418640d583ba1742058c0a307ce129204fc61d0d2a1a1c35f863b11ae16141f389f50cf60ffc15789f080371a4c35740058cde20b430f80050b4a0f8400d84930e1a04da00dc6cb003601e428e80c303c20b2200dc0b1000e101c18b822e800b1b2430f801b000a0a8c2d082ad021a129a002c6c10036088436586730cde199c338861f04e60f8434f809f059a0014058c47f026d027e2498136803719bc41686cb019e187c00d82cb016209d42498a63026d006e36586c90d7e19bc33380cf0c3e168457980d5013e0b2456d84a702ce431425b80f50c2a150c27d80d90036101426782e108e6177c1ed85b90682462204fc0cf013e03ac09b8a35197903ae8ca810c81ab187c36485a1019e1afc06a80eb00522b8c5d89195021a1272075c61f0d92168457980cf150e03ac8ca80f7021b18540c340f78b4204341d6814d0e3216842f086bf0d6e11d42c781370e1a01dc20b8a0111ae0ff418880f6829b03043b48a35026d043635f81d103a6073c0038b6903f2199c00383bd0ce60cb435f8151029a219c22588b681d7034c2d086cb0d92033c23a861f05922b6c253816708a218542a184150dda13e420284cf00be12cc01d82d50fca116c849822e819f1a241b380a7081a033c5cd8709020603ac5b681630ee227ec52a8a0701a603542378293142503ae0678b9b06ce1c240818087081a029c0758371196a08fc11e8a870bd2482c61889cf177a43da075c0eb0d8a033c5cd83670e12040c04380a70d12043454383df18621864377835113be2f22086c0cf17360d9c3848103010e1034200815b1a06164453e83df005a0a1c086415b88020b741b380cf0e1203ac362840d0d1205f44af88ac81d71b140678b9b06ce1c2408180870d1219ac334882d01d6140c53e86a307c20f7c2e68610821b482c87b40eb81d6033c5cd83670e12040c04380a7150e0f7c6188619021a277c87b410d819e2e6c1b387090206021c543834b0d46029c61880eb081a05dc54c86e881d719a4416866d019e2e6c1b387090206021c20680a706e232d411e8a87241617a461889cf147643da067c40d014e14e41b3861f03e2033c4108721190e297c1ef80eb036617dc11e8a8702f205ec0e28a2501ae2d3465a40eb8c3e033c39083df0a72297c08c840e819f07fc086840d019e18f406781ff021a2a7c0758a02821b14e443e40eb819e056c0f8840d014e14e41b3861f0d1204640d9810902f2043c0bd810d0bde28ac429854d000e0f842cd83a30cf6087435280ea82b7033c0ff80a70a720d9c10e815b028206cc29c887d081a029c30f85f704fe43f4543817b0b5108760ff853910fa103405383670c3e050c0d985f7150e134c0bd817910a60f844668cd501ae087465a415b819e19140ff853910fa029c1b38a03023206cc0bd810910a6056c1f085108c8b10340ff853910fa033c31ec5f709a7029c29c83670b422a1c54a8852819f07fc20680a70a720d9c344802906960f7c2c38c310c3229f425b8615019e0e8c26986e8819f1b040678143045d134e2068607119a18f42fb440f881a2a1c2fb440d83fa10320e2c1c51862103a206c40d15420d9c3848a0f0b421c8430a8619096e14e430f84d30c0e29bc553818689a7029c2068aa117360d9c3848103150e30c411f823d141e168430c8721096e1a2430f877911ae134c3228135110615da322c3670e1232d432287068ef318641b38709107a2e6c0818721096e18445538cb5157223d43bc88d895731b044ef90f8954f15dc64981d7154b1b9c5aa440d941e2a8429c8689014e0d9c30f837108020b7420681fd17361c2408189150b2216ac1f083df06d200b421086110a72192c4684a0f941e2a8604580bd019631e43ca861907c2137a507c1fd141d2a76143812e90771a14361431b8d060c6a265c621099620ec2f449d789961e5214dc233053520a6070882884e71a242d586c70cf508c638b84ad0106037c3b18169046209cc83b49a7805e03744d349b9876211dc4d3cbd513d6024a403c4bb100d1bc634086f092af02044ab49058a26152234dc69b1371080610080d8867b090c5f78239920a08e2120c33d04810fde68183f6920b) (ReplayFast.packedGroup 6 0x3845789253004216d438281d10f360b3c06c81d903ba3bec75b818b02dd03460f080d11f75048e40a854881a313142b0837480eb3ef47dd889f01a2374c03a8f33007639340c88fbb028a3ed401e8fbd028211d40918d4b195a085a068c0d1090a3eea068cfbb00ea3ccc0a08fbc80eb3ef40f080751ba63eec25b848501a104562898bb080eb05147de814f00ea105c31c8cac80eb00ec7de81451c9a01d477d818f029e352c7da803d042e11d408a407580fa3ef401d8e4d02723adc07c88e11f7e07247dd81cd059e06747db8a2f09fe049c06e8074833b227c7de419b8bfa13fc39b87a9128905167dd8fbd096e10e40a2418d88723eea0b9c56909b905c601d8e4d039e075413a8f3282b305cc038414588fe05041988f32822b07847dd8fbd096e03462b984dc80b700ec7268eb70376003402d84750e5a01bc38885550f321f4464186fd1f6d016e75b800d037600ec72681e3008e3ed423b806f1f7a15542228036808f3adc01d881d02b23edc0688b40806f078441b88ef169100360dd803b1c9a03e402d819101be00dc04181e117ee2fec598821d0e5e42ec2aa919f0e521cb408a847508ee3ed4023843b07d623bc1d68fbf04620032091c47508a211fc24281231f6a374c38a8717233e01f406f91510ea205c477d8875028905c601d8e4d01f60fc40b88c8920de07e20a2c14503b21484389418196623ada0a2cfb700be00ec72681e11f7e28bc0df8103245628441678eb703aa17d20a0c4b703c205046a5844509b5050625b803b1c9a078407081410e161d440a281890322374c055801708d9051625b81e109ba15542b081e9037e3efa0a0c0e10076393401884b703c201c420b84da824700ec7268475090a1cb46e9410589360fa2081c4ff01fb07e47de4075829e352a01dcfbd00ea041409180fd00763ed402883b510062c7429a861d0c9500ee08181e100ea05246a581231ba600bc06e807d00b204142aa8bf917fa3eec2b9856109723ccc7df81bf02823ee425683b108ee051477d80870336224401d87b3017646dc0c680b880770e147dc803b08ba144c0c08a7b1f4d066e06e802f028a3bec04381bf00b207845fc8bfd0e9e1d2c8db8bff031b494c1678fc101b221cc7d34145831a26e20a0c10501fa18e2081cfbb052a078403a803b0292352c0918dd3005e04142aa8bf90ae615b42b08571097210b47998fbf164e06fc3da8aeb031a3bec31c884f02060efc0c2412383c201d401d8bf917fa2f8c1e686211f760a2c15d8fa6820b3eec07e8fb700ea00ec0a485730ac23ccc7df81051f6a04cc2868eb709fe070460c410580ea15cc79985611f7e05246a580e11f6e106c01a8071038a1c1207ec50b00e900ee01d8dd3034e012403a8fbb17f22ff47d38fbd058e0a2a01dcfbb01fa3bec0ce81051e6609fc6a580dd00763ed403a81890aaa07845fc8bfd1f7a10e42b0828b1f7e12440df881d07d207a47db858f0b3a168c3a784db1f82003c13287a5097a16d42ff40fd820a3ccc13f8d4b005e037401d8fb5011a01d429b81890aaa07840b083f103621d3c3a686d3236e45448cf88190126105c23a8fbb01fa23242bc40fd80ea158458e8fbf02660ed475b8fb701fa17f2082c075055a3eea01dc03b01ba037c0a08d4a807701d47de82731d6e052401d83c9031215540f08d4b1f7615cc799897f0e9e1d348db919f1032494c0498cad1f8211d425c91ee80eb041420b8fbb03363ed403a81230312070c23a84851ba600ec0a28217903203744cd41c39f760d0403a412380ea3eec0f08123090a0f32091c123028b09fc6a54123820a374c7dd8075096e048c08284171f7601d425b81e109ba11d441a8295101d048e20b8dd303c2137423a8835052a22bc7d3925f09d901d61398fbb020a01d42218fbc80eb3adc7dc8fbd03363ed47dd8105082e05242168d4b1f6e12ac03a831108aa2f746e987a70c46099485d8145232901d67dd8105085a3edc25581491a963f04041819b1f6a105c27f8fbf00ea0624091816f897600d47db802100b6078407081bb1126494c57887050b6a02bc3cd8429059e3ecc06c836d03b205bc77d40759f7604142168fb703363ed40a48d4b006a3f0420b80750e0a1e8440d85af0b6a2b947d340759a9601d440c862304ca46546e9419b9f76041421c8fbc828b066c18f41059f7a0414091c1451e65041609181e11f7a05246a580e1020a3ed401a8b050fce04cc75b81bb1f76213c7db8cad00e2298438284ff015e1e647df88ef08ea17441b781d90a263bec4698c83031a3ee42428dd282473eec7de81e10292352c07082171df6070c09187050f32426c26b84df0d163efc25c8fb91f6e11d45614123820a3ed47de81491a9600d40918070838704147da8fbd0292352c01a81890385085e0828fb51f7a05246a580350312066c0e1cdd30386024c38a91b7024620620e1c1e108ea11dc31f894f0bea3ee2091c10503c232b445f8fba820b3ef40918fb703863eec23f8fb90766124c6e98491091e11d40998eb70292352c288810500a22fe45fe82171f7e13fc530841d1f821aa4370811d031206744d38efa842f3eec0f0909a8387135c7dd41c19a96124c6e9847f1f720c4420e8fc109560ecc0e08833080507066a580dd005e11d402887a3233e024c0c4818d0ff23bea082c8c30382))))) (q (q (q (ReplayFast.packedGroup 6 0xc40048f3303c2114c7de4031801a12e47dd400d80123ccc00681391f79003601b8eb71f6e01d47dc803b1c9a352c0188047001a010422a400d808e00ec7268d4b0062003475b80f900ea3ee47db83b30956017c0048f330106105c7dd841d1f7a3f0444b8fc300b63efc0e485fd10721cbc39b820b19661ea422f8403194e18b409380dd1f4e374c1538cd880b7002437c8f32808f016c6a5800d1d6e3edc0048f3309fe3efc7de8047082e1be47dd40479f763edc0048f3300ea3ee484680470a26124c6418dd3047a1eca02dc03b1c9a3adc07c80751f723edc25580091e663ed4656819b1f7e074c7de85650ba23eea023c0091e6615940f0833e801b00ec7268eb701f201d47dc8fb70956002479981e108ea3eec0068fb5006e32b40cd8fbf097605ca020c7a70f5242ec3878389142100de00482c91e6500367dd847500123ccc7de8439146100267dd80d1037e01d47dc803b1c9a011c7da803d00123ef40068417088a10b46a58fb701c201c48db8a82801b3ef400480471f6a03440df80751f7200ec726800d006e374c06f84770e5a01bc38a87110a7a45444768b3100b2063c75b40379f7a002402380d1037e01d47dc803b1c9a00dc7db8141150601048a880ae806f00dc0438fbc8083002401d8e4d008e3ed401e80d1037e01d47dc8141150645ec8db805a801b00dc0068fbd001201d47dc80471f6a0ec401d8e4d007a034425681bf0152374c0438fb702822a0c020917b236e32cc22e83cf00b701c422a805b1a95021e03a81e117f22ff404340a9876211dc39689eb08b9021e42783bf002e00a425c808711d6125415886d30342061457580a8810f125c5938b848083002403a8fb901a212b40df808300be05049154037801a3ef403a8fb9008e3ed41d880d10076393477d8517072e1cf43a1915101762f5423a8477079e374c2838d4b027a093c50b8eb7073200dc837400d807639340238fb5007a034403a8fb900823bec07d818b0a2e003408b40419f7a011c7da80d1037e01d47dc803b1c9a2fe45fe80b50aaa01bc6e980ab01c2352c7d38041058e0a2c15d8086815702d47de80ab1d6e04f407e406f88ee01ba07ecfbd0ada1554004803b1c9a011c7da803d00ea3ee406884ad037e14ec0418d4b00b220a48bf8189236e233c0388525195a13ac42740ab9f7a02d42b685710aaa002401d8e4d008e3ed401e80751f72034425681bf010607845fc80f9156a051409381891ba613fc7db884f0052005c1df8185015630fc05440b59f7a002403a8fb9008e3ed41d8803b1c9a00f406884ad037e020c0f084d709be11d425c8fb700be05048bf91510f3e0f5c057ccad027a040c0c040878342473a006c72b072d00260f0800d0012352c157805b12363eda02dc10301a1002605a803b1c9a011c7da803d00ea3ee406884ad015e105c0388705010e3edc57880091f7a3adc221805b1f823e9c01085d50b6902be03480471f6a2fe45fe80af083e32b47e084b9082617042e28fc313d20b6c16a8292815f011c03482cf00763ed406881e303c202bc7db84b9109e009406c805b02a902be05a82cf00ea3ee42568af10b5e18cc151405b80ea3ee40ea867f02e1003605a803b1c9a011c7da803d00ea3ee40068eb700b6352c05780fd1f6e32b40ac40fd859e078425c884f08262984012841f03b63f047d985c105b63f0a057c03b1c9a011c7da803d00ea3ee406884ad082e01c438287a1128a3edc043c42d1f79016e07e800d80ea3ee40238fb5007639340688b3100b6352c0068dd30e1a00ec72680f900ea3ee425684170862066c7db405ba1761c2c8a8874f016a0b3c01d8e4d008e3ed401e80d1037e07840348071195a105c25c84df0aaa016c0f6404781a206fc01d8e4d02de021c75b80af166245443a78047059e02d40c6404781a2021c75b80af0076393407c8047082e01d47dc84ad037e020c09380e11f4e14746a540af89fe0b32043c047082e05bc03a8fb901a212b40df808317f243f46a5805901c202bc77d81d502d23f047de881d02123edc28983b3119e320404388291506155429e917b080616bc30886a917ea135a043c08703c20b3c06c84bd1f860b6c16a816b1f65042640e8fb721fa02bc77d81e3021201d47dc804721fa352c0708059082e05bc06884ad037e020c414922b0aaa32cc641847509ad042608481d5010e00ec0f082cf01b212f47e182db05aa3e9c7d98fa5139e0d3c5f98365121632520b4c41d059902be6a580e10076393402c816f00ea3ee406884ad037e020c28b83970e7e02bc0b4874b059e06360f3805b870a273c7d3404782de3ef40c68efb010e011c0ea805b031f04f46a5405b80ea3ee406884ad037e00ec72681e100b200c407080710e0a1c2c3d0879911da1d4416781e901b212f425c8fc31f6e0ecc22a881b0a7a18b4231404781a200ec7268eb7008e352c01880e100e21c1400482cc808f06347de843903c601d47dc805b1ba6124c0238a60831b3ef406880751f7200ec72680fb0a2e141c1cb8d4b0e7a454409e8eb70bfa0b320b7c03b1c9a06240c88ba91ba5051623b84f681a33ef40688fbe8283037c07086f71ba503460f08fbb097603440a084de81a3063406841418ac23eea068c41700ea3ee40688fb70956017c041803b1c9a07847da8fbb097611142218d4b1f82) (ReplayFast.packedGroup 6 0x9ec04f8d110ba643245b5835b1132048c0b5408f811e29c20f5ca6d130a27544f641c18d0a312a083c6c1020e007a047c9ed130a16bc2f6868503d60f2c625405793da092452286db0dba1b1c0e08a6d0d9e30f44e0861d14ae29cc34281eb130a08cc120808f0606250c12b80570cb2006c83c88b505221d0484242578dba1e4c186836b0eee26cc1a941c183d6070212ac5f30ff9093e3ae83f28493092430f8a59028232842f081eb170d09264c2814106ba090653989ed144e0c644e04141828229d20ccc3610a7206d40d790c7011a05e414e82a104e208b456583f68287085c373877103321c0417f8142846b160c11a423d8d7a194c35c87d912720c3a084c1091bd908ee36488b2846b1a442e7423182a61922113cabd0cb22d4a10ec75504b1085e29a8005010d07e63448982807f00fc89d41e9807e1baa05cc03f0171079e01f922a836700fc3cd4195807e1bca0c9c60b034e18320a1c61f000a180a098c34f1929046e4c083d106f103ae30383e1117219a435a40bf943a1b3c3d8401b8262096c560801b1402299200dc01b130e2b0200dca93155202fc4cf85fb00360cec4258a0d04762ada00dc01b0a1a267c2fd80bf082e03ac55b860106723fd466a9042803702fc08d86e3003604c208dc99f017e17ec506811b202a1804098c0eb156d046e05f899f0bf6439c20b8cd51976419c4db8601156d041e1b08106817f2aa455d80bf157d03ae506899f136e193c329899f046e03aa084cfd5052e3df2066c92d12d9020e34a8a0a81030d8c084407f840a14dc37388a1088e10aa03ec0a7155501be088806e80f71a0c361403f930e00fc03d81f9007e06543a287c31112229c42688aa807f065401f807d010621ec0c987470f2e11aa03ec195123a01f4040829d0eda1d1c0c9811b026201fc0664131923a08cc066411b964221b203fc68500fa020403f40cd9642285203fc2990ca6087203dc07b03f201fc03e884702622222041cb21123900fe01f807b00fe020c03e88f110b2235458f87d70e92050a01fc89503f222c40ca803f11f2064c3a288d50f86044c87588e4807f0334451835f123a01ec01f811a832b01ec42c40cd80f61af40ca88450d0a03320cac07f00fa235411e87850e8e050e0ca889482630654453411b8a5e14fc4be40ff81b20a145de407b80f62472066c8310bc901ee0fc8b21019a01ec00f40cd80f601f404088871146085c44a407b810601ec03e82350236033407f8e1a80f701ec03e8235010203346f5811b01fd01ee03d811b044e033408d823500fe01f46df80ff91ca23e429e88f0819b046c2a4407b826201ec0bb81f10e4901ee11a813106ce14e403d8725036601fc03e81431b7101ee098868717ea08d403e808100f60d3c6f286ab1bd101ee4f28179046a046c09880ff019e14e44a5807b0186196c1b885dd048e0f8c0f4407b82f208d408d813106ce1a1c5fa894b00f61c842f4883f00a2033203dc07b02f2132c07f853908fe12dc21f81e70802013c46f883d175503fe067807b010601f404086191bce03fc1e4828502ee275c48c88c1120e2cac2c085f1171104c611a808300fa04c419c8e028263046c1e2847107862eaa08dc23506ce01ec03f807d010214cc118817d026203fc0d88db7050e0a1412085bb0ab2046c23490b6848314cc1b3817d036211942ac42318462033c0418081120e0b9448c423d8bca225211ac0a7047a08d447c423d847a029c299824100fe020478482a71e1d09063458beb150908f611e817d014e08c611888ca847b23e40538235919601fc041807d11e2239423d8b2f0e4508c648c808300fa11ec3dc875b235601fc040861b068a228a113c9df144a43da10ec07d0102157210bc5e50f060a0c14e42138a1a439a01fc719007d07e648e835d1146225403f80810d4107b61bd877483d3029c481872083cf03d426b8621120507863ad822715ad0776016830916c1076e117880900f107560908b8a83a71b0c55e877b06020c4c4ba82331379074631c884f093d073e0619238839b08dc11989c28397167c30641c98922135a0e2d20b0ba9070e7168d74838326dc4c241a78a1e439a0d2c3670db62e520cec337045d066e119811e833314dc1d041238992048a066c6cf019a0afa0b8c66302e102c629c80b0831f0ee41f7416f8cd205ba0c6c58d0fd5062e1b389e081bb197c38c86c70d961b243628a0704820adc53f81d70d7e09ac12380dd15210606579894082e7051c3ee41718ce213820b7c661137505ae44781a482d311044b3415980a609220a2c33b0a1a072a0a0c1eb04ad00163628004824f1a1439882331115045e3af8a96821b1a1439d41098c3e0b2a081cca90836325a00dc601003503f629a8c3e81f7044c18d40dd856a001461e40d18b0e16aa05ac289177902be11a89a913b208cc50c40ab84722f5a054c5230de9021e344819880eb0dac844407189ce084a037c53906ce029c086837080b7202c2af4041806e12240078037808200dc4898960806f0bdc121823900822f4c4b48a690d8641dc08f80370f1e1dbc3bd8271121e42141c682a106260c0c1b5819106a60d84023c9ef12a5010617b824304722f4c5348b868077164c1bb403792f2278c4db8a5080631b74367868f1389003606182e304a900267de8009001a10b47dd40099f76)) (q (ReplayFast.packedGroup 6 0x1ab44fe406598f207b201cc6bf08f2268200ec1450fde01fc00e8039130e059201cc07f0fde00741f486e7028a081429b8555052a0d940c48385038e184c7b18c9900ca027c3a6919f010e2aac70980df012200e40178f9902e6360a043c2bd200101fe3f786e718f214dc30f8087019e1dc4081807f0286028419a81da801f261c56889b5046e003a0ddd0c700350656342882a83270d7c5de828080a3064c0288ad083271ae45518683019e257451081130e761e248758ab080a3288435c824f0fea01444d841918b7e171c039418da052408c28b8f1283031b6c4b2406f8e4e47a4116806e82db1ae4113400d801a08ea085c00d021505ae00688c482cf00344fd4163801a088a0aec00d0f91054e00686ee82a3003485c414b801a1eda0a0c00d04a504fe0068326824b00344564123801a2fd2090c00d187d047600689e88207003460440fd801a234207bc00d02c503c6006838e81c300344e840db801a087a060c00d15f902ae0068aea813f00346674089801a0f02042c00d0fed01f600686e080e7003433d4051926a2b5a024c64b0972337a023c531003500760068537040a1b9c1b18621003a01f40b180a70e4a21bc28c8a07048e17ba021c88100ad00fe00683370dca21940fe83d8802317cc0088cc0807717ac02b403584661a145474029a33e079a011c3d300ad007600680fc802308dc00e400d801a310400880230d121a1c0e3842d005200d417691d6806b10b401185e10d12198432e86870bae178a014c0230bc21a24330865d0d0e0542011c011001a008c2218c4c80471fcc0068c4c80230034622400f93220f544c5400d8046003c34486870c2600340088141038a330a006c00d001e1a2434380290c1e0ae458c8cc902a631ca014c03b001a003c34486610cba1a1c2ec8b590052071c58c402981da01e400b8042801b011c007804901ea12e426d800f008e01243f984b9134a03d400886610cba00a417c925f001900a63448047001e012442788690fe61a1c31c8057103a014428881c717de1b5c36a864b121630b41078573179603842b08ccd037e32dc2568035075a005c01484b900b21b643668619023a059c6168c73027e2e2c07c8195007e255c167863519a1012601d800f0d121a1c0e38cc2808f011c64f8047001e015c3448687083a184c661404780d2003c02b86d70d121b6436686870daa1fcc02483e9092611d4023802318e6332428885610ae615540a58ccd17962fb40b3404980d2012408140519922107c6644035806a00cc5ef4049809205b45834049883210745814047968e2cdc20e8ade8077003c3f94023801e1a2434381c6801f003c008c0110112008c042878d1845003e3448687001e00de4c38ad0801f01cc19a8047001e00dc36c86cd074a0c944ad837d007601244c3803700e60cd45db80470db21b341d28901064a2de40dd800f12b6105c36b86890cc21b54331816b032616bc2e185c904ba31dc62c812509fe31a4637850b088610f42608549093a0f1c07b882480931b5c34386d5009201440c08c550133261c4f34047801e0264023809f0132318a04fc0370db201cc3668099074a003c34486610cba1a1c07a844310020ea40ae4099866a01ce007807305be273c2f0867d15b901ce007803b139e105c3448687073e182c13e85af00e604845878c0b184a2cfc10a82d1043a2062039c03b139e2fa401d82fd01b61a1c00786890c1616bc51f839f082e198432e80730c6a10ca039cb1300e6303a01dc00f0bc2261c17086870db2199416e835314821a2456889b1007608dc5104037806e2d3417082df0cba19945bd4047889231a201bc395073a197433289d318d1003e20b86d70d121b6434386d5006e003c09180c501da03c407a80e7089e11341e480c1013e0a540c88249191a24442f18969076e026418d80fb031a2ec457b8111008e1d5c2f7409f8d121a1c121823901562bbc5d6814b027e027a0c8c6d70db21b3436a8b1917962d1c6398735029606440b341518bb6178a091c1230282048c00780370dae1a2434386630bc62d640a884bd09861324213852511d232fa0a8c123001e05aa091c241001f105c36b86d90d9a1b540078c7303d6054c0a8812282d71b64366833501560bcc2bb81ed03ee0e920a0c33518e500de20b86d70db21b3436a8037001e31cc6648151086a048e0a5813f17962c640ea8166806f00dc34486870812048a01bc03701820502023c6890d0e011a0a0c14105e203641be81f70db21b348f641418d12198432e868724be2d2c17c8141001a178a060c6890d0e030406280f505e605ac11c8be8806f105c34486870daa28fc12080ed01ea039c1248afb077a11d460983c9162a00dc12b8295163220d45a342578d0e1a2401b896912220a5407d89c884931b5c36a84a30d0e1a2401b8295198625a44888249161e32bc59f847701f61cd2124c6890d0e0c72120ca3f24161a24330865d0d0e036400681238bc6048a0f5c00f199105ae3448c430aee090a055c6890d0e090c05541418d121a1c19e41238d0e06b461a8cd082431a24526409f96de04845a8408f8292053c386885e80af050459081eb011e050404f869500ae30dc31d86010672020c1b78333113a097c7f98a3f105e18d444c409f82820ce40a081eb00ae023c31d87b10c02161450e80530da2) (q (ReplayFast.packedGroup 6 0x1aec413882b0f9e007c01a81eb07ba050a01ac5390429007e29b82c9051500661b083030032430c138835506d62c3402081eb0d061aec04590850d761ccc14180ca8033058400f801900a202b4064401982f205dc0b081eb0d06010435d8051003203241b086c1006a056c26a86e904521144058802d016a04b43048854819708e414d8164806b058400fc0510d82007c0a08143008207ac273868301160d8445a8241006a0922064c051025e00da063c6cf00a20512056d10101a1022e028813680c30d541a9816102fa09c4321403586061aec01a8222808305f402040198d8200640a0801e80831b041458041011602f406380c90196006413e81410a9d01060288361008219d433b866901b5010604c80d90d820d84145807d00a202b413e82a70ad619e40d8835521861f5454d80e701c623dc02882110d8205040208051032e096c11180611f1902b604c80d90d8205041b0828b00fa014406e801b03ea15ac0d88be101fe430c0ef830901860a7405640ff86c215bc86b829d09d2141206ec09901b20a2c02883610cf20a4c86187d5178211b41448a9d21ae080c01b81b1121216aa06cc6c102820d8414580510532006c13e86750cf20a8425f84c306aa430c3ea8bc10ade0dac13880fd0362096c06c81e30b4e08742f0838a813707cc100409980a2007a03ac5390c420a1c142846106c205f41aa872517a20c2c2d6814d01b901460818051003a087403a809906d605f435d8bbe80eb0c0c1368271050a01d401b8051003a02640be8259028605dc0b080190d0222d42c08681103e114410a812d0f290266028823b00a207fc028853706c206c432381110132023403a809b006e0c0c1ac814304e2160407f87fb0ffe1f0c3be84f50d32093a07fcc5d0429026603a8099006d036601b825b03c21fa404c857e8137014429b83611852014400e80190a6e0d84050809b01ba0a6407f829701b103fe0288537003a006405080dd0532026c1bf40dd81ba006c14981dc80a3065414581ed0dd2095c360836100fa03fc0288215058e0a9c00d84c1141204ec1ab82b303610b1e03a803709c62dfc0f541ed81fe2c320cac05103da050c10a845702061aec0ca87cf20d607da07fc17d02c2014403a8037028608540f58099058d0146028814280eb050c35c80ff019e085408186850e761e2c03a816104b241ca03ac14305a21ae408186850d861e3c10e8075070d077e1b090c306ae077c1a640ff85a200641b086c102fa0a2c1678c3d0dd20a5c14c856b0362026c07f42d185a205f458642d1973a2c340678143042a09c40b08642859b0b3481d42cf851605f41b0827d01ba006c04586750786187c0ee8a87069216aa0cbc36102fa19e4861835505ce2a34335801f0faa084414c82030c6a065c0b8427d82fa0a2c155423b83fe1c92118d02d057e40e2102ccf9057e39ba0f4c1030226071a032c21300ca07a408981ea83d3084c081406580ca084c0e3418783d21c42066c0cd0475019608886e70a6e2aac102836518f200740d780650af603a413e8231223a43e40038013015a04b426882e10e1a061a118c11115561b9c29b820506ca0cd401840658222081429b8365035e01945558aa50462142c00e8365040a14dc373870d059e00c41c8869c859f47746478a8b099e13f430b8142846301942b087bc83b308c410f823302b90196102853706ca06bc0ec8aab0dce15f42e58065074e1d9c0a084970fde236a032caab0b9603a43738537040a15f40324031875601f407382bd00610b3682085171e2d08de01b823702050b260f6853d03ed0b1e27387d280af108c02b42bf8836015a035c06b00ad01b603680568577107402b42b98832015a15bc41f00ad0ad61fd8056856317ec02b42af8a2613ba0c1c51303050ab628990f68037149c00d42ab8a52006a153c52b00350a8e296801a8543119400d429d88ce006a14cc54500350a5e2a3801a82fb05f400d429389d6006a145c533003509fe00a887081631874058427d83ae218a085c307021509ee2f8805684eb1b7c24c8851059509ce50a8a390556047a0bdc17b003501fe4c3807e80a3261c02840cd930e03320f0c98703c1074e4c381d284d7261c34d4265930e2b5212ec9871045096e4c38c3484b3261c2664257930e27e2129c987123d093e4c38a788493261c4fb4241930e291a11dc987125108e64c389e28463261c4fe4223930e26c210fc987138d08764c38a52842b261c544420f930e290a0fbc987156107b64c38ac883d7261c55141db930e28b20eac9871275071e4c3895c838b261c4e54173930e265a0b2c98712f105764c38990828f1cc441590d9235601ba0a2c987025e30e45684143930e2b5a06ccb1701b104de4c389dc8207261c51040d18c3a0f7c06840df80ee08c206ec51b0035029e360830300e5029638686df030217bc0768bae813f188425180a5093902460ae801a810f149400d4039879e015a007c6c50d3a021c35f801b06ca07f404880a7001e027c01c87bb16d204da04fc36503fa1b2400781af028e0524636400f86ca021c0fe8091014e19bc363801d23b2443c04f870d034e26ac19a8bdb1022003c62b409fa21e476435f803902aa150419d898711d1024636486c70d8217bc50381b0810f1b241b281fd010e1b1434e4087856e03740d8407f945a) (ReplayFast.packedGroup 6 0x6203fc1b50356055409881a4807700641b286e5075601041798063074a439c0a4870d00f200ec0da81b9069e0692020c0190dca0d941d283ab05c243ec00c8063003e01041f483650dca0eac44683a52236001402190250c720bec34681cd1f25010600c86e506ca0e941d5911b008200641b286e50756497c00f8063111a0e9417082f910960064031801f219234441b486e506ca0e941ae8ca1193a305c7fe8141007e210c15682cc80830064425801906ca1b941d58b4b003e018c446807e805b010c0468b8d0599007e00c81a700321b941b283a507560b8400f821314ce048c48a853916960be492f8c230942026c04e811902ce0ab41218ca10c1a1544115802d053a0102046c8e7100e010a01fc0190dca024201dc70d0fc5001600c81a700320cec01f8213000a135c632884b007631845c3403f8032084c19d800507d200fc26b9024807f001408d8094803f00fc00c400580c6001400f808d143102661098018811b30dc00c4005803202344ff809f000a085c2108a15008e281404c8a1a813f007c50c40998a7a1a4415a87df16b902364ff801900761a0c00f8a050676286c15a8a19015a104462d8b86803f00640d3801e80c7069c00c401f93fe008c031801e8117015c5bb87aa807700ec158896a8113328400c408399ca135a03fc41300850146028818c80f700643498601143a0ccc3c04065949207944914061841a26b202dc0190d260224157815080a3297415f8082806f1544043403581a643a200cc10300c2006401b803500b5006600c80d104ae01943428b7d00a1019612b8065052a076403081db0d0a23cc00c406582861ae403280370d0a006408687330f120a0c03d80cd046618ba03dc291046643ac0b94065852a018401b8685006a074a030c6850d7a1cec3c480370195014601b821f04d643ac0e24037806e088c030811f046e033c10a803700a20974030811f03d61a1439d8789045a20ac0fb809f0072432a030c03700a2083a02dc07f04ba089a01bc019006e0264045825700ca016c11983130ef601ec0f5405b82ba09140b94037826e088c0cd820e803f008c05e4019803207ac00f81030d06050c35c86c30ef6071c591820e803f050c35c8019019204dc05a81028033006410e81eb042a1a0c0a18257210a0dac00f820f06c20c0c030401f818e032410781030d5a044408f822d043a0d9c00f825d00f61e3c341882b0f9e2e443b28253071a078c0da81af011a02840b086a10286346c0bd80c5006e187c2c88b570b5617841e4805b0c2e11f2062c25504450066413801901ba031408140dd8032031e111813702860c6408140198032083a062c6bd028d00660638018818328f4155409f9446432c01b83c9013d02f613d8654813f25cc0a1823504c9026e06280c3017a0d9404d8458809b204c10d82c4804b18e4024849c800f027c1f4862113b61a4c46180dd000e1acc071836706c61bc41338025009a2c8406085df0cee2cd4195838115c20dac42f893d070e1e443b9823d0e720a7c4a840e387d2188413f8024800f230c1f4862101ba1b4c371827f000d037634986b10bae1b4c13f8218818308841f4862104be21440608ca10efe1b4c14040c1918608841f4885106e2099c31082f507921784012804d15fe0b0c3e6920b02fe217c4aa87bf143e1654493409f87d218e440e83b5013d0096590800787de0ee41f486210d2a0bd42c580c105d209d4461855310a20dc40c282a70d76099c0b485e10de2001c3128c4a800f1a545738025062e0c540038084804b0ee41538621120a009424982cc80070fa431083391642214446186950d921b7c29c8047091e121c13a84990302037451f800281bb0fa4310835d15fe09fc1694003920a20bc00180fd0bde226c44282cc810740d478a8517205d019e03390fd0041019e19c85e102b2019c3e38bd90f3a1f2a033c6f1170d009659083b70946328c34a8339045e021418183b50772162c01086010de20f242f080670d5201f401281e30df2225c041839b010e177c1b18a410422042446382c1022d0096181858b004a0ce40aa832315ce18942ea864d11fd020e30086f103c61be410480870bf21aec160827280cf0ce4590827902be2b9c25e88cc80430ce45908ca10042019c81b80db19aa3fd2033c7530da21b3c19c8b210092410a010c339045e037406d8d7500421d4c36886cf0672020c6508695056e40948188b15076a104431c84c700ce038c251804d1006142485b869702ea1614039810f0df648b41ac8a4e81c724dc3d883e881bb1d4c36886cf16420ce465080dd0092038c06b89cf1fd5038e6498fea8093012426b40dd96421d4c26b84750672328c2e886d10d9e020c15c82bb1ade35e4249847f19c635cc06e80fb155a038c27f8c831a2602ec09981390e3633e43968d3081f716cc2db8d7d00120bb431940e390ee2ab206ec4d708fe35cc6518ca1045e1a5406e86750cee16142c5808702d630844618a5b055a22142fc810681bb0fd42ed85d704be475a06dd043057635d206cc2051cd903461ae80c8819707ac0fb81e921d503260648257006e26fc3d681430b02040c28a82228193040c02881c704ae07ac66280fb045a0f2421790ad04b617840e040b58446049c0f481ea8163406415f901a80830a4c043403583aa044c0ed401f8516)))) (q (q (ReplayFast.packedGroup 6 0x10dc4348841041900fe2f0803e811b189c5574067865e0ca4181808c801b00344a4403f800e00fa032c61d0c19001600280648033019c00c402180420062052c77f0031028605f8018813f03ac00c409d800a1bea04dc005041102660028a3e812b001466a409390d60062048c00501c902360028630811300144994083800a1bfa040c5e7003101fe00289cc80eb2eac00c40738e3a0062038c50f003101be286801880c700141c1405f8c02006202ec6050031012600282f68083181c00c403f8d6a006201ec6b3003100ee3548018807300344a3403386720062017c6dd173d007e00c83390005007600689308013001408040078d2a0062001c0190006143c81f4003800a000c51f8fee8007001c001800900f6104c818801d0086168406d401d803a3fba004c00700120174001903f10a221a41219025217e0a548188043075e04f40a4870d029e01147678e711c0a3d5412380f9007a1d8c1058186800f000c003801900ee008430085c910a2010a003c01900ee008460880d7082618342d08042800700640028003017e002c7f78a3f082640c400e81c301b6001c004401d800a0bdc14a870d003e3812003c019000a000c05f8fef147e104c818805f0aea411425982f70c3e482c7c987af05be306c09a8bf11aea2d3414082611fbe064c70280331eaa0d9c0138d1105aa05fc23a87e51e2d000e0028c9b1fde00140018e050e1a039c00581c3211e0022001c019052a3e4c81f801f1aea007413481c320860024354860d0b92170c02183e9000618840558006803b007423a8566803f40fc09e8149029e3b3c05b8e70802b23f400c400b932625bc00581130029002e4cc892b09ca002c0ab801913522d4c3af8b7f02220f24011898d0a1e006c002897b12de1a1436187870e62436439d878b0f1201bc1b38bbf00e217e421f897706d601d45de401b800a090c05782f71f11002e002801909ca24ac005897b12de1a1443c801b131a1874067896305ee007c5a9875f0d861ccc842811107921e3c3b7876b06d618ec1c689ad03c6066413b8976803f1aec1f28c33188e0d840be87588037055c00c84e50ebe280401c400b92de1a1400589a3003624ac14587ed1331006e002801b0016268c4b7897b03ca2664871884c80372664002897b12de002c4d1853d0516081c495401582da26ba007ca150d0a005400789a2802b1ae4563400f85622e1a006c005003229245908373152d002e5908018800b006419b800b13260064005800d06ba003c002892b164625da006c0190ef60014005835d07ca20ea005c019034e0ac4002835d0016319453b400b8032439c005800f000a00341f2857303c61a141608a97132a1094492400d8032439c005800d029e08bc00c90e7001615cc079800f0df2137c26b8ca3097212dc210848f008e060c028400d8032439c005857301e6003c00d884b0df2137c26b88dd029e035c25c84b70c3a00345278651182216c43118159094a0144023400d8032439c2b9814f045e135c30e80f309be035c09c884b0c9a098434a816f10d6005418285ab001a03c200dc01921ce002c2b980f30486053c26f84b900ce007a005c0190426006426b801b0392123c45e84931946003c34a8ca1005e067421080411926002c01d859713ea01cc125803f021e05fa01dc00b001e230c17a817f0e3e00ea020c019001e135c00d848f005e06742108ca10d2a11fc24981c91946035c25d828f147a237401fc00f007616842cb810903f2217c497403b801e230c17a826710ba217c084892e805f43f400dc01909ae003c372801b01de137c06b803b075600bc650403b86c624fa017c0190c5203bc26f84b709ae0a9440688dd08421884052401b8032135c00d88dd11520d8c310803b033a218200dc0190036212c37281ef048600bc00fc0af003d00be4e28a330091006e00d84b911522e3451989c50105006e00c8695003200ec0178ca309ae003c37286b10c1a18742528903096e03d431b81ef015a045401f85ab0cea05bc57085d1003500fe00c800f0dca07bc4078a4f01b205fc47180308077328c26b800f0902011c519818315020142018c9591fed00be65184d7001e125424b868b01d2020c84d84b9147a00b602882aa803f3e447c782bf1a81003e0fe800e803b0fa417d9024801f007c031809909ae026400c83650dca0eac00f800f05fe018c314818921ce0e140168d751eaa38140178393003a3b3a016c01900c60d9437283ab001e18a46ba806b00da016400f82ff1c0a3d541d282e1031200b402190250c720224346903b20fe292c04983b10012411438882d9095e1e640d988ed08ba06dc82084c50a9500b600c801f001e018c1f485a119410076099835d1929003e00c803b00c6007c020801d09ae0d9437283ab05e6062c00783a505c201fc15e80a1006200fc0d181a902aa0204094801906423284021805b005902061f583bb077204fa03fc0190076018c00f804106ca1b941d5800f074a01fc0888119011a02041548a6f033e02446888afe812300641b286e507560104154803f0076018c00f801d09ae0bcc0c5800f074a0b848738043194200b4353805b0cf20492040c0190076018c00f8041003a135c0c583650dca0eac1d2836b000a0b2c0408b2d07d205840eb857700860d0c26384bf0d1a21fc514408d86ba) (ReplayFast.packedGroup 5 0x1b741568055094a0a7434b4005801200140088041000500460388008800b0024038800d0012005c00181490136001401c87cb002202244f98226802327cc71c400580d21a0413d8023152e13cc1608a97003a004400240238046022a00bc0a100ee01ea009cdff057e3802000c475000201a415f8dff10ae125424b9023005a01f464181a11109003e4828016801b00240388013001a000c4528027039e328c04a86330ba2003c0308ff6801f002403881cf0c66008426b806508ea025451b85e1045e001c3268ff7183609840b184b51faa082c2c484e3001e216c16a85ab079211fc24984f102121f143e087610fc2015c2ab855b00da01ac0df8c2b012e185c7014027801a00240388090802f017457082ad0a72021a006c013001201c40038069027a053c386814902de005c3608303113601d4197832d09c60bac1268bb3183625346d28027005603b415782c3021206ec0188047005e0f2447d82630c3a0a3401d800d00fa13c41a387c5011e47c41378920805f03bc258802f0152430a018c00900e200fa00bc009027a01c40038017065a19cc00d8092802f004c004807100fe027401884df001201c4386813d02de0fb400b8a6b0c1a0292018c00900e201fc04e84d90005005e00480710b56187401f4013801201c40038013002e04f403c807702de023419480a700fd005e0048071002e26940014017801201c401081cb013e16642d0803b045e001c02184d71946073c04a85010ba230440708017008a04cc0248303187201d40258a870ca200c2025c22f000e054c149888500a101260048071004217840264045800e023404980a700c5005e00380490011004e0048071000e005c0228053082201cc0e78c110026012609c80668027027c004807100a6005c208804500e6073c60880211312072c2cc803b0bc2013c11f8049045e012c0098031009b013432b4031801201c40e78633000e30e403a851f055e011c03e89030106217c018409f801201c443480071886037c048c60d004102361758c11090501ce00480710085017616682a2809b06b4341885b18e9009640180248083073c26b814f0e1a052487e8040802b00547f54041921a0b5a01fc4d7000500f60588d6c802b0afc7f44009802a3fc4004807300ba00f2004cc6b0012002c7f8803d0006024404f8a1b136e2b3201ec0950005006e06180d709be000a004c1ad015640cc059904b007e412400d80090d9e00f2004c009007b001c01e401b80820ad404640098da6306c00d8009131e0132055d04b007e4124003803d0d9e1b4c0568413044a02ac02088690012006a056c4b9207d02ae20982250082)) (q (ReplayFast.packedGroup 4 0x24008800f026600340388005004202042e480170086025400a8d5a802f002403880050042003402f803b045e0fa407b8019003d0046006800900e20014010805f007608bc003813903e207ec008808116b62acc08585c904be01d400d83e901ee005a00dc0430df2135c2fa8539010e0ab40164011806207c40048071000a008401d81230036018a007c00900e20014010822f001a001c0aa8129001e0c84008801d09ae010c02d811d0376027200ec011000a0554007832500120c84613812902560034038802100be00ec1178b9b0246090c031809d00aa0bbc0b8814a80230014004800d00e2008402f801c801f00140aa81290256003400480710042017c01d80110356008c57c88bb07d2122c0c782a70246124c0074023801a002403880050042017c00184d70d16035429c80a3092e00940164011800a0554094812b001a0024038802100be00ec11780070022068c0d0807d020a008c26b80430c7217242de851f0e060ab40438035108609442a74023801201c400680050042017c00881a3045e00ec0d0807d020a05546138129025621240918497091a1a5c156804308160a4c01b4011800a003400480710042017c008801d87d22e6c00bc01900050046018800902aa309c094812b00e2008402f803b0a722e6c16b81230486) (q (ReplayFast.packedGroup 3 0x17c00381550002000c04a8e5c800f00240388003000e025426b84df0c9a03a4434885103a20052003c0990c9a21447f482bf000612e47f54001801201c4036801109520264001800d001201c40028021045e0c8c0c885c90b860c94094812b00da016402f803b001e135c06a8475000e08c401e81bd05b602e40f380bb233e1cb40008fea802300340048071000a00841178323032217242e183250256016402f803b001e154400184d709be11d40748007046200f400984b5037a0b6c014872c800f04a40958007091e0064042847f02420abc060400f800a002403880210076003c00184d7039e328c0918062801f) (ReplayFast.packedGroup 2 0x66000403780088003002c0048071001e000404d8002800300240388001000602547a04001801201c40028001000602546ad4001801a002403880050042017c00780070b9200043f38c210086025400a4001801201c40028021001a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33077 : (runProg 6 (evenMask 217) (s33077,get4 s33077 0) p33077).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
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
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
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
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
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
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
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
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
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
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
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
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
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
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z918 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1024 := (m.upC 20 0 [21, 22, 16] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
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
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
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
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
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
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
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
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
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
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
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
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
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
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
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
  have Z2616 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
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
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2685 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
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
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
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
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3102 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3103 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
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
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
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
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3899 := (m.poolC true [13] [2, 4] 1 0 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3935 := (m.poolC true [41] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4078 := (m.poolC true [13, 37] [2] 1 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4118 := (m.poolC true [13, 62] [2] 1 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4147 := (m.poolC true [19, 37] [4] 0 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4156 := (m.poolC true [19, 42] [4] 0 1 (by decide))
  have Z4158 := (m.poolC true [19, 44] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4186 := (m.poolC true [19, 62] [2] 1 0 (by decide))
  have Z4188 := (m.poolC true [19, 62] [4] 0 1 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4250 := (m.poolC true [21, 62] [2] 1 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4511 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4633 := (m.poolC true [44, 52] [2] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 52] [2] 1 0 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [2] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4718 := (m.poolC true [52, 62] [2] 1 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5902 := (m.poolC false [18] [57, 60] 0 1 (by decide))
  have Z5906 := (m.poolC false [20] [57, 60] 0 1 (by decide))
  have Z5935 := (m.poolC false [39] [57, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6049 := (m.poolC false [5, 18] [57] 0 0 (by decide))
  have Z6051 := (m.poolC false [5, 18] [60] 0 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6075 := (m.poolC false [5, 34] [60] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6266 := (m.poolC false [12, 34] [57] 1 0 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6359 := (m.poolC false [17, 23] [60] 0 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6363 := (m.poolC false [17, 27] [60] 0 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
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
  have Z6474 := (m.poolC false [20, 39] [57] 1 0 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6495 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6519 := (m.poolC false [23, 43] [60] 0 0 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6540 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6543 := (m.poolC false [27, 34] [60] 0 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6549 := (m.poolC false [27, 39] [57] 0 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6551 := (m.poolC false [27, 39] [60] 0 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6555 := (m.poolC false [27, 43] [60] 0 0 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6565 := (m.poolC false [27, 54] [57] 0 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6616 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6624 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6640 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6675 := (m.poolC false [39, 43] [60] 0 0 (by decide))
  have Z6676 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [39, 46] [57] 1 0 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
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
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 18, 23] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 18, 39] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [20, 46, 54] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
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
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  intro h24 h28 h30 h40 h44 h46 h54 h56 h63 h64 h76 h84 h90 h91 h106 h107 h117 h120 h127
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u27 := (R u91 Z1341 91)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have good : Claims4 f s33077 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3809,(R Z7710 u24 24),(R u1 Z5 1)⟩,⟨Z798,(R (R Z5382 u90 90) u107 107),Z798,Z798⟩,⟨Z1790,Z6418,Z1790,Z1790⟩,⟨Z2694,(R Z6994 u28 28),Z2694,Z2694⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4239 u117 117),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1047,(R (R Z5737 u63 63) u127 127),Z1047,Z1047⟩,⟨Z1952,(R Z6584 u40 40),Z1952,Z1952⟩,⟨(R u62 (R u57 Z2970 57) 62),(R Z7154 u44 44),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R u1 Z405 1),Z4686,(R u1 Z405 1),(R u1 Z405 1)⟩,⟨(R u57 Z1242 57),Z5996,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2208,Z6742,Z2208,Z2208⟩,⟨Z3333,Z7326,Z3333,Z3333⟩⟩,⟨⟨Z647,(R Z5132 u84 84),Z647,Z647⟩,⟨(R u91 Z1591 91),Z6204,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R u57 Z2512 57),(R Z6859 u44 44),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3593,(R Z7514 u24 24),Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3862,(R Z7741 u28 28),(R u65 Z28 65)⟩,⟨(R u65 Z849 65),(R (R (R Z5417 u63 63) u90 90) u127 127),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R (R Z1839 u40 40) u44 44),Z6468,(R (R Z1839 u40 40) u44 44),(R (R Z1839 u40 40) u44 44)⟩,⟨(R u126 Z2818 126),(R Z7029 u40 40),(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨Z290,(R (R Z4418 u63 63) u127 127),Z290,Z290⟩,⟨(R (R (R Z1102 u24 24) u30 30) u54 54),(R (R (R (R Z5785 u63 63) u106 106) u117 117) u127 127),(R (R (R Z1102 u24 24) u30 30) u54 54),(R (R (R Z1102 u24 24) u30 30) u54 54)⟩,⟨Z1973,(R Z6636 u40 40),Z1973,Z1973⟩,⟨(R (R (R Z3097 u28 28) u44 44) u64 64),Z7179,(R (R (R Z3097 u28 28) u44 44) u64 64),(R (R (R Z3097 u28 28) u44 44) u64 64)⟩⟩,⟨⟨(R (R Z514 u12 12) u27 27),(R Z4904 u84 84),(R (R Z514 u12 12) u27 27),(R (R Z514 u12 12) u27 27)⟩,⟨(R u91 Z1379 91),Z6040,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2336,Z6764,Z2336,Z2336⟩,⟨Z3385,(R Z7378 u40 40),Z3385,Z3385⟩⟩,⟨⟨Z686,(R Z5172 u84 84),Z686,Z686⟩,⟨Z1652,Z6268,Z1652,Z1652⟩,⟨Z2602,Z6883,Z2602,Z2602⟩,⟨Z3642,(R Z7559 u40 40),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z3939 u107 107),(R (R Z7760 u28 28) u40 40),(R u65 Z62 65)⟩,⟨(R (R Z911 u84 84) u90 90),(R (R (R Z5583 u63 63) u117 117) u127 127),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1860,(R (R Z6514 u24 24) u40 40),Z1860,Z1860⟩,⟨(R (R u56 (R (R (R Z2904 u24 24) u40 40) u54 54) 56) u64 64),Z7080,(R (R u56 (R (R (R Z2904 u24 24) u40 40) u54 54) 56) u64 64),(R (R u56 (R (R (R Z2904 u24 24) u40 40) u54 54) 56) u64 64)⟩⟩,⟨⟨(R u71 Z320 71),(R (R Z4511 u63 63) u127 127),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1121,(R (R Z5837 u63 63) u127 127),Z1121,Z1121⟩,⟨(R u71 Z2018 71),(R Z6680 u40 40),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u126 (R u121 Z3157 121) 126),(R (R Z7243 u24 24) u40 40),(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨(R u76 Z583 76),Z4995,(R u76 Z583 76),(R u76 Z583 76)⟩,⟨Z1461,(R Z6084 u40 40),Z1461,Z1461⟩,⟨(R Z2425 u63 63),(R Z6796 u28 28),(R Z2425 u63 63),(R Z2425 u63 63)⟩,⟨Z3447,(R (R Z7434 u24 24) u28 28),Z3447,Z3447⟩⟩,⟨⟨(R u7 Z716 7),(R (R Z5257 u63 63) u127 127),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u65 Z1701 65),Z6322,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2645,(R Z6935 u24 24),Z2645,Z2645⟩,⟨Z3708,(R Z7595 u28 28),Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4147 u84 84),(R Z7834 u40 40),(R u71 (R u65 Z115 65) 71)⟩,⟨(R Z966 u84 84),(R (R (R Z5679 u63 63) u107 107) u127 127),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1895,(R (R Z6549 u28 28) u40 40),Z1895,Z1895⟩,⟨(R u121 Z2951 121),(R Z7120 u24 24),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u7 Z339 7),(R Z4616 u107 107),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u71 Z1163 71),Z5956,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R Z2082 u120 120),(R Z6720 u24 24),(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨(R u126 Z3210 126),Z7275,(R u126 Z3210 126),(R u126 Z3210 126)⟩⟩,⟨⟨Z599,(R Z5071 u84 84),Z599,Z599⟩,⟨(R u126 Z1536 126),Z6148,(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨Z2485,(R Z6832 u24 24),Z2485,Z2485⟩,⟨Z3519,(R Z7463 u40 40),Z3519,Z3519⟩⟩,⟨⟨Z754,(R Z5346 u90 90),Z754,Z754⟩,⟨Z1750,Z6372,Z1750,Z1750⟩,⟨Z2666,Z6969,Z2666,Z2666⟩,⟨Z3759,(R Z7650 u28 28),Z3759,Z3759⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3828,(R (R Z7718 u24 24) u40 40),(R u1 Z16 1)⟩,⟨Z808,(R (R Z5393 u90 90) u117 117),Z808,Z808⟩,⟨Z1797,Z6428,Z1797,Z1797⟩,⟨(R Z2713 u120 120),(R Z6998 u28 28),(R Z2713 u120 120),(R Z2713 u120 120)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4263 u90 90),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1060,(R (R Z5752 u63 63) u127 127),Z1060,Z1060⟩,⟨Z1956,Z6600,Z1956,Z1956⟩,⟨(R u126 (R u121 Z2996 121) 126),Z7160,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4692 u63 63) u127 127),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u121 Z1279 121),Z6004,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2285,Z6746,Z2285,Z2285⟩,⟨Z3353,(R Z7338 u40 40),Z3353,Z3353⟩⟩,⟨⟨Z652,(R Z5142 u84 84),Z652,Z652⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z6224,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R u121 Z2542 121),(R Z6865 u44 44),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3609,(R (R Z7518 u24 24) u44 44),Z3609,Z3609⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3868,(R Z7745 u28 28),(R u65 Z32 65)⟩,⟨(R u65 Z856 65),(R Z5538 u117 117),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1847,(R Z6480 u44 44),Z1847,Z1847⟩,⟨(R u56 Z2828 56),Z7046,(R u56 Z2828 56),(R u56 Z2828 56)⟩⟩,⟨⟨Z294,(R Z4434 u107 107),Z294,Z294⟩,⟨Z1106,(R (R (R Z5795 u63 63) u107 107) u127 127),Z1106,Z1106⟩,⟨Z1977,Z6646,Z1977,Z1977⟩,⟨Z3114,Z7193,Z3114,Z3114⟩⟩,⟨⟨(R u91 (R u76 Z522 76) 91),(R Z4919 u84 84),(R u91 (R u76 Z522 76) 91),(R u91 (R u76 Z522 76) 91)⟩,⟨(R u91 Z1388 91),Z6051,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2345,Z6773,Z2345,Z2345⟩,⟨Z3413,(R Z7400 u24 24),Z3413,Z3413⟩⟩,⟨⟨Z696,(R (R (R Z5182 u63 63) u84 84) u127 127),Z696,Z696⟩,⟨Z1657,Z6284,Z1657,Z1657⟩,⟨Z2610,(R Z6896 u40 40),Z2610,Z2610⟩,⟨Z3651,(R Z7581 u24 24),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4078,(R (R Z7764 u28 28) u44 44),(R u65 Z66 65)⟩,⟨(R Z915 u90 90),(R (R (R Z5616 u63 63) u106 106) u127 127),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z1864,(R (R Z6520 u24 24) u44 44),Z1864,Z1864⟩,⟨(R u57 Z2939 57),Z7095,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u71 Z325 71),Z4548,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1126,(R (R Z5852 u63 63) u127 127),Z1126,Z1126⟩,⟨(R u71 Z2023 71),(R Z6694 u44 44),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u126 Z3198 126),(R Z7249 u28 28),(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R u76 Z587 76),(R (R (R Z5020 u63 63) u106 106) u127 127),(R u76 Z587 76),(R u76 Z587 76)⟩,⟨Z1481,Z6100,Z1481,Z1481⟩,⟨(R (R Z2448 u107 107) u127 127),(R Z6807 u24 24),(R (R Z2448 u107 107) u127 127),(R (R Z2448 u107 107) u127 127)⟩,⟨Z3458,(R (R Z7439 u24 24) u40 40),Z3458,Z3458⟩⟩,⟨⟨(R u7 Z723 7),(R (R (R Z5276 u63 63) u106 106) u127 127),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1712,Z6340,Z1712,Z1712⟩,⟨Z2649,Z6946,Z2649,Z2649⟩,⟨Z3715,(R Z7613 u40 40),Z3715,Z3715⟩⟩⟩,⟨⟨⟨Z141,(R Z4158 u84 84),(R (R Z7845 u40 40) u44 44),Z141⟩,⟨Z986,Z5693,Z986,Z986⟩,⟨Z1908,(R (R Z6554 u28 28) u44 44),Z1908,Z1908⟩,⟨(R u121 Z2955 121),(R Z7126 u24 24),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u71 Z364 71),(R Z4633 u117 117),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u71 Z1171 71),Z5964,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u57 Z2095 57),Z6725,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R (R Z3315 u120 120) u127 127),Z7290,(R (R Z3315 u120 120) u127 127),(R (R Z3315 u120 120) u127 127)⟩⟩,⟨⟨Z609,(R (R Z5082 u84 84) u90 90),Z609,Z609⟩,⟨(R Z1547 u90 90),Z6168,(R Z1547 u90 90),(R Z1547 u90 90)⟩,⟨Z2489,(R Z6837 u24 24),Z2489,Z2489⟩,⟨Z3530,Z7472,Z3530,Z3530⟩⟩,⟨⟨(R Z780 u12 12),(R Z5357 u90 90),(R Z780 u12 12),(R Z780 u12 12)⟩,⟨(R Z1759 u106 106),(R Z6382 u40 40),(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨(R u56 Z2671 56),(R Z6978 u44 44),(R u56 Z2671 56),(R u56 Z2671 56)⟩,⟨Z3775,(R (R Z7689 u24 24) u28 28),Z3775,Z3775⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3835,(R (R Z7726 u24 24) u40 40),(R u65 Z20 65)⟩,⟨(R u1 Z819 1),(R (R Z5399 u90 90) u117 117),(R u1 Z819 1),(R u1 Z819 1)⟩,⟨(R Z1815 u107 107),(R Z6436 u44 44),(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨(R (R Z2717 u84 84) u120 120),(R Z7011 u40 40),(R (R Z2717 u84 84) u120 120),(R (R Z2717 u84 84) u120 120)⟩⟩,⟨⟨Z268,(R Z4308 u90 90),Z268,Z268⟩,⟨(R Z1074 u117 117),(R Z5761 u106 106),(R Z1074 u117 117),(R Z1074 u117 117)⟩,⟨Z1962,(R Z6614 u44 44),Z1962,Z1962⟩,⟨(R u57 Z3032 57),(R Z7165 u40 40),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z440,(R (R Z4708 u63 63) u127 127),Z440,Z440⟩,⟨(R Z1312 u28 28),(R Z6012 u40 40),(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨(R (R Z2289 u106 106) u107 107),(R Z6753 u24 24),(R (R Z2289 u106 106) u107 107),(R (R Z2289 u106 106) u107 107)⟩,⟨Z3372,(R (R Z7349 u24 24) u44 44),Z3372,Z3372⟩⟩,⟨⟨Z663,(R (R Z5155 u84 84) u106 106),Z663,Z663⟩,⟨Z1637,Z6240,Z1637,Z1637⟩,⟨(R Z2581 u54 54),Z6871,(R Z2581 u54 54),(R Z2581 u54 54)⟩,⟨Z3615,(R Z7524 u28 28),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3876,(R (R Z7749 u28 28) u40 40),(R u1 Z37 1)⟩,⟨Z869,(R (R (R Z5558 u63 63) u107 107) u127 127),Z869,Z869⟩,⟨Z1851,Z6492,Z1851,Z1851⟩,⟨(R (R (R Z2873 u117 117) u120 120) u127 127),Z7061,(R (R (R Z2873 u117 117) u120 120) u127 127),(R (R (R Z2873 u117 117) u120 120) u127 127)⟩⟩,⟨⟨Z298,(R (R Z4467 u63 63) u127 127),Z298,Z298⟩,⟨Z1110,(R (R (R Z5816 u63 63) u107 107) u127 127),Z1110,Z1110⟩,⟨(R u7 Z1995 7),(R Z6656 u40 40),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z3119,(R Z7204 u24 24),Z3119,Z3119⟩⟩,⟨⟨(R u76 Z575 76),(R (R Z4942 u90 90) u106 106),(R u76 Z575 76),(R u76 Z575 76)⟩,⟨(R u91 Z1392 91),(R Z6064 u28 28),(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R u126 Z2382 126),(R Z6783 u28 28),(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3425,(R Z7412 u24 24),Z3425,Z3425⟩⟩,⟨⟨Z702,(R (R (R Z5192 u63 63) u84 84) u127 127),Z702,Z702⟩,⟨(R u1 Z1666 1),Z6300,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2616,(R Z6912 u40 40),Z2616,Z2616⟩,⟨Z3663,(R Z7587 u24 24),Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4104,(R Z7799 u44 44),(R u65 Z70 65)⟩,⟨(R Z938 u27 27),Z5641,(R Z938 u27 27),(R Z938 u27 27)⟩,⟨Z1871,(R Z6532 u24 24),Z1871,Z1871⟩,⟨(R u57 Z2943 57),Z7101,(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨(R u71 Z329 71),(R Z4584 u106 106),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u7 Z1141 7),(R (R Z5862 u63 63) u127 127),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2067,Z6710,Z2067,Z2067⟩,⟨(R u126 Z3202 126),(R (R Z7253 u28 28) u44 44),(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨(R u76 Z591 76),(R Z5043 u117 117),(R u76 Z591 76),(R u76 Z591 76)⟩,⟨Z1490,Z6114,Z1490,Z1490⟩,⟨(R (R Z2452 u107 107) u127 127),(R Z6818 u24 24),(R (R Z2452 u107 107) u127 127),(R (R Z2452 u107 107) u127 127)⟩,⟨Z3472,(R Z7445 u28 28),Z3472,Z3472⟩⟩,⟨⟨(R u71 Z739 71),(R (R Z5291 u63 63) u127 127),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1724,Z6356,Z1724,Z1724⟩,⟨Z2656,(R Z6960 u24 24),Z2656,Z2656⟩,⟨Z3735,Z7630,Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),(R (R Z4176 u84 84) u117 117),(R Z163 u12 12),(R Z163 u12 12)⟩,⟨Z1023,(R (R Z5701 u63 63) u127 127),Z1023,Z1023⟩,⟨(R Z1922 u117 117),(R Z6560 u28 28),(R Z1922 u117 117),(R Z1922 u117 117)⟩,⟨(R u121 Z2959 121),(R (R Z7132 u28 28) u40 40),(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u71 Z368 71),(R (R Z4647 u63 63) u127 127),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1210,Z5976,Z1210,Z1210⟩,⟨(R (R Z2157 u44 44) u46 46),Z6731,(R (R Z2157 u44 44) u46 46),(R (R Z2157 u44 44) u46 46)⟩,⟨Z3320,Z7307,Z3320,Z3320⟩⟩,⟨⟨Z621,(R Z5107 u84 84),Z621,Z621⟩,⟨(R Z1574 u27 27),Z6180,(R Z1574 u27 27),(R Z1574 u27 27)⟩,⟨Z2497,(R Z6841 u28 28),Z2497,Z2497⟩,⟨Z3563,(R Z7481 u40 40),Z3563,Z3563⟩⟩,⟨⟨(R u76 Z785 76),(R Z5365 u90 90),(R u76 Z785 76),(R u76 Z785 76)⟩,⟨(R Z1763 u106 106),Z6400,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u56 Z2678 56),(R Z6984 u24 24),(R u56 Z2678 56),(R u56 Z2678 56)⟩,⟨Z3782,(R (R (R Z7693 u24 24) u28 28) u44 44),Z3782,Z3782⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3858,(R Z7733 u28 28),(R u65 Z24 65)⟩,⟨(R u1 Z827 1),(R (R (R Z5407 u63 63) u90 90) u127 127),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1821,(R Z6452 u24 24),Z1821,Z1821⟩,⟨(R Z2741 u54 54),Z7020,(R Z2741 u54 54),(R Z2741 u54 54)⟩⟩,⟨⟨Z286,Z4390,Z286,Z286⟩,⟨(R (R Z1097 u24 24) u30 30),(R Z5777 u106 106),(R (R Z1097 u24 24) u30 30),(R (R Z1097 u24 24) u30 30)⟩,⟨Z1968,Z6624,Z1968,Z1968⟩,⟨Z3071,Z7170,Z3071,Z3071⟩⟩,⟨⟨(R u76 Z467 76),(R (R (R Z4719 u63 63) u117 117) u127 127),(R u76 Z467 76),(R u76 Z467 76)⟩,⟨(R u91 Z1373 91),Z6022,(R u91 Z1373 91),(R u91 Z1373 91)⟩,⟨(R Z2316 u46 46),(R Z6759 u40 40),(R Z2316 u46 46),(R Z2316 u46 46)⟩,⟨Z3378,(R Z7359 u28 28),Z3378,Z3378⟩⟩,⟨⟨Z680,(R (R (R (R Z5164 u63 63) u84 84) u107 107) u127 127),Z680,Z680⟩,⟨Z1643,(R Z6256 u28 28),Z1643,Z1643⟩,⟨Z2590,(R Z6878 u44 44),Z2590,Z2590⟩,⟨Z3619,Z7544,Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3881,(R Z7753 u28 28),(R u1 Z41 1)⟩,⟨Z882,(R (R Z5571 u63 63) u127 127),Z882,Z882⟩,⟨Z1855,(R Z6502 u24 24),Z1855,Z1855⟩,⟨(R (R Z2877 u117 117) u127 127),(R Z7072 u28 28),(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩⟩,⟨⟨(R u7 Z316 7),Z4490,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1115,(R Z5828 u117 117),Z1115,Z1115⟩,⟨(R u71 Z2010 71),Z6672,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u62 (R u57 Z3129 57) 62),(R Z7222 u40 40),(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨(R u76 Z579 76),(R Z4975 u117 117),(R u76 Z579 76),(R u76 Z579 76)⟩,⟨(R u91 (R u76 Z1430 76) 91),Z6075,(R u91 (R u76 Z1430 76) 91),(R u91 (R u76 Z1430 76) 91)⟩,⟨(R u126 Z2394 126),Z6791,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3441,Z7417,Z3441,Z3441⟩⟩,⟨⟨(R u7 Z707 7),(R Z5206 u90 90),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u65 Z1694 65),(R Z6312 u28 28),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2632,(R Z6922 u28 28),Z2632,Z2632⟩,⟨Z3671,(R Z7591 u28 28),Z3671,Z3671⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z4119 u63 63) u127 127),Z7816,(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z943 u27 27),(R Z5666 u106 106),(R Z943 u27 27),(R Z943 u27 27)⟩,⟨Z1885,(R Z6542 u28 28),Z1885,Z1885⟩,⟨(R u57 Z2947 57),(R Z7107 u24 24),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u71 Z333 71),(R Z4594 u107 107),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u7 Z1148 7),Z5902,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2078,Z6715,Z2078,Z2078⟩,⟨(R u126 Z3206 126),(R Z7268 u44 44),(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R u76 Z595 76),(R (R Z5050 u63 63) u127 127),(R u76 Z595 76),(R u76 Z595 76)⟩,⟨Z1498,Z6136,Z1498,Z1498⟩,⟨(R (R (R Z2477 u44 44) u46 46) u64 64),Z6826,(R (R (R Z2477 u44 44) u46 46) u64 64),(R (R (R Z2477 u44 44) u46 46) u64 64)⟩,⟨Z3503,(R Z7451 u28 28),Z3503,Z3503⟩⟩,⟨⟨(R u71 Z746 71),(R (R Z5302 u63 63) u127 127),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1735,(R Z6363 u28 28),Z1735,Z1735⟩,⟨Z2661,Z6964,Z2661,Z2661⟩,⟨Z3754,(R Z7636 u24 24),Z3754,Z3754⟩⟩⟩,⟨⟨⟨(R Z190 u84 84),(R (R (R Z4188 u63 63) u84 84) u127 127),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z1038,(R Z5715 u106 106),Z1038,Z1038⟩,⟨(R (R (R Z1945 u40 40) u46 46) u54 54),(R Z6568 u28 28),(R (R (R Z1945 u40 40) u46 46) u54 54),(R (R (R Z1945 u40 40) u46 46) u54 54)⟩,⟨(R u121 Z2963 121),(R Z7148 u44 44),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4671 u63 63) u127 127),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R (R Z1231 u84 84) u120 120),(R Z5986 u24 24),(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨Z2200,(R Z6738 u28 28),Z2200,Z2200⟩,⟨Z3324,(R Z7321 u24 24),Z3324,Z3324⟩⟩,⟨⟨Z631,(R Z5125 u84 84),Z631,Z631⟩,⟨(R u91 Z1580 91),(R Z6194 u28 28),(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2503,(R Z6845 u28 28),Z2503,Z2503⟩,⟨Z3569,(R Z7496 u40 40),Z3569,Z3569⟩⟩,⟨⟨(R u76 Z791 76),(R (R (R Z5372 u63 63) u90 90) u127 127),(R u76 Z791 76),(R u76 Z791 76)⟩,⟨Z1768,(R Z6410 u28 28),Z1768,Z1768⟩,⟨(R u56 Z2684 56),(R Z6989 u24 24),(R u56 Z2684 56),(R u56 Z2684 56)⟩,⟨Z3801,(R (R Z7701 u24 24) u44 44),Z3801,Z3801⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3823,(R (R Z7713 u24 24) u40 40),(R u1 Z6 1)⟩,⟨Z799,(R (R Z5383 u90 90) u107 107),Z799,Z799⟩,⟨Z1791,Z6420,Z1791,Z1791⟩,⟨Z2695,(R Z6995 u28 28),Z2695,Z2695⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z4248,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1049,Z5741,Z1049,Z1049⟩,⟨Z1953,(R Z6588 u44 44),Z1953,Z1953⟩,⟨(R u62 (R u57 Z2971 57) 62),Z7155,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R u65 Z418 65),Z4688,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u121 (R u91 Z1274 91) 121),Z5998,(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨Z2209,(R Z6743 u40 40),Z2209,Z2209⟩,⟨Z3335,(R Z7327 u40 40),Z3335,Z3335⟩⟩,⟨⟨Z649,(R Z5136 u84 84),Z649,Z649⟩,⟨(R Z1603 u127 127),Z6208,(R Z1603 u127 127),(R Z1603 u127 127)⟩,⟨(R u57 Z2518 57),Z6861,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3594,(R Z7515 u24 24),Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3863,(R Z7742 u28 28),(R u65 Z29 65)⟩,⟨(R u65 Z851 65),Z5524,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R (R Z1844 u40 40) u44 44),Z6472,(R (R Z1844 u40 40) u44 44),(R (R Z1844 u40 40) u44 44)⟩,⟨(R (R Z2821 u117 117) u120 120),(R Z7030 u40 40),(R (R Z2821 u117 117) u120 120),(R (R Z2821 u117 117) u120 120)⟩⟩,⟨⟨Z291,(R (R Z4419 u63 63) u127 127),Z291,Z291⟩,⟨Z1103,(R (R (R Z5788 u63 63) u106 106) u127 127),Z1103,Z1103⟩,⟨Z1974,(R Z6638 u44 44),Z1974,Z1974⟩,⟨Z3102,Z7181,Z3102,Z3102⟩⟩,⟨⟨(R Z515 u12 12),(R (R Z4911 u84 84) u106 106),(R Z515 u12 12),(R Z515 u12 12)⟩,⟨(R u91 Z1381 91),Z6044,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2339,Z6765,Z2339,Z2339⟩,⟨Z3386,(R Z7379 u44 44),Z3386,Z3386⟩⟩,⟨⟨Z687,(R (R (R Z5177 u63 63) u84 84) u127 127),Z687,Z687⟩,⟨Z1653,Z6272,Z1653,Z1653⟩,⟨Z2605,(R Z6890 u24 24),Z2605,Z2605⟩,⟨Z3644,(R Z7567 u24 24),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4056,(R (R Z7761 u28 28) u40 40),(R u65 Z63 65)⟩,⟨(R (R Z912 u84 84) u90 90),(R (R Z5586 u63 63) u127 127),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z1861,(R (R Z6516 u24 24) u40 40),Z1861,Z1861⟩,⟨(R u57 Z2935 57),(R Z7084 u24 24),(R u57 Z2935 57),(R u57 Z2935 57)⟩⟩,⟨⟨(R u71 Z321 71),(R Z4514 u106 106),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1123,(R Z5839 u117 117),Z1123,Z1123⟩,⟨(R u71 Z2019 71),(R Z6682 u40 40),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R (R u62 (R (R (R Z3194 u30 30) u46 46) u54 54) 62) u64 64),(R (R Z7244 u24 24) u44 44),(R (R u62 (R (R (R Z3194 u30 30) u46 46) u54 54) 62) u64 64),(R (R u62 (R (R (R Z3194 u30 30) u46 46) u54 54) 62) u64 64)⟩⟩,⟨⟨(R u76 Z584 76),(R (R Z5001 u63 63) u127 127),(R u76 Z584 76),(R u76 Z584 76)⟩,⟨(R Z1470 u30 30),(R Z6086 u44 44),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R Z2427 u63 63),Z6799,(R Z2427 u63 63),(R Z2427 u63 63)⟩,⟨Z3449,(R Z7435 u24 24),Z3449,Z3449⟩⟩,⟨⟨(R u7 Z719 7),Z5262,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u65 Z1703 65),Z6324,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2646,(R Z6936 u28 28),Z2646,Z2646⟩,⟨Z3710,(R Z7596 u28 28),Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z4150 u84 84) u106 106),(R Z7835 u40 40),(R u71 (R u65 Z125 65) 71)⟩,⟨Z973,(R Z5683 u117 117),Z973,Z973⟩,⟨Z1897,(R (R Z6550 u28 28) u40 40),Z1897,Z1897⟩,⟨(R u121 Z2952 121),(R Z7121 u24 24),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u71 Z361 71),(R (R (R Z4618 u63 63) u107 107) u127 127),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u71 Z1165 71),Z5958,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2083,(R Z6721 u28 28),Z2083,Z2083⟩,⟨(R u126 Z3302 126),(R Z7278 u40 40),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨Z602,(R (R (R Z5072 u63 63) u84 84) u127 127),Z602,Z602⟩,⟨(R u126 Z1541 126),Z6160,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2486,(R Z6833 u24 24),Z2486,Z2486⟩,⟨Z3521,Z7466,Z3521,Z3521⟩⟩,⟨⟨Z758,(R Z5350 u90 90),Z758,Z758⟩,⟨Z1751,Z6374,Z1751,Z1751⟩,⟨(R u56 Z2667 56),(R Z6971 u24 24),(R u56 Z2667 56),(R u56 Z2667 56)⟩,⟨Z3760,(R Z7668 u40 40),Z3760,Z3760⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3829,(R (R (R Z7723 u24 24) u40 40) u44 44),(R u1 Z17 1)⟩,⟨Z811,(R Z5395 u90 90),Z811,Z811⟩,⟨Z1803,(R Z6430 u40 40),Z1803,Z1803⟩,⟨(R (R Z2714 u84 84) u120 120),(R Z6999 u28 28),(R (R Z2714 u84 84) u120 120),(R (R Z2714 u84 84) u120 120)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4266 u90 90),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1070,(R (R Z5754 u106 106) u107 107),Z1070,Z1070⟩,⟨Z1957,Z6602,Z1957,Z1957⟩,⟨Z3018,Z7161,Z3018,Z3018⟩⟩,⟨⟨(R u65 Z428 65),Z4704,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u121 Z1280 121),Z6006,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u76 Z2286 76),Z6747,(R u76 Z2286 76),(R u76 Z2286 76)⟩,⟨Z3355,Z7342,Z3355,Z3355⟩⟩,⟨⟨Z653,(R Z5146 u84 84),Z653,Z653⟩,⟨(R (R (R Z1630 u24 24) u30 30) u64 64),Z6226,(R (R (R Z1630 u24 24) u30 30) u64 64),(R (R (R Z1630 u24 24) u30 30) u64 64)⟩,⟨(R u121 Z2547 121),Z6868,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3610,(R Z7520 u24 24),Z3610,Z3610⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3873,(R Z7746 u28 28),(R u65 Z33 65)⟩,⟨Z859,(R (R Z5547 u106 106) u117 117),Z859,Z859⟩,⟨Z1848,Z6484,Z1848,Z1848⟩,⟨(R u56 Z2832 56),(R Z7048 u40 40),(R u56 Z2832 56),(R u56 Z2832 56)⟩⟩,⟨⟨Z295,(R Z4435 u107 107),Z295,Z295⟩,⟨Z1107,(R (R (R Z5806 u63 63) u107 107) u127 127),Z1107,Z1107⟩,⟨(R u7 Z1990 7),Z6648,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z3116,Z7195,Z3116,Z3116⟩⟩,⟨⟨(R u91 (R u76 Z525 76) 91),(R (R (R Z4920 u63 63) u84 84) u127 127),(R u91 (R u76 Z525 76) 91),(R u91 (R u76 Z525 76) 91)⟩,⟨(R u91 Z1389 91),Z6052,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2346,(R Z6775 u44 44),Z2346,Z2346⟩,⟨Z3415,Z7404,Z3415,Z3415⟩⟩,⟨⟨Z699,(R Z5185 u84 84),Z699,Z699⟩,⟨Z1658,Z6292,Z1658,Z1658⟩,⟨Z2611,Z6898,Z2611,Z2611⟩,⟨Z3653,(R (R Z7583 u24 24) u40 40),Z3653,Z3653⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4082 u106 106),(R (R Z7765 u28 28) u44 44),(R u65 Z67 65)⟩,⟨(R (R Z916 u84 84) u90 90),(R (R Z5631 u63 63) u127 127),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z1866,(R Z6524 u24 24),Z1866,Z1866⟩,⟨(R u57 Z2940 57),(R Z7096 u24 24),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u71 Z326 71),(R (R Z4551 u63 63) u127 127),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1127,Z5855,Z1127,Z1127⟩,⟨Z2057,(R Z6700 u44 44),Z2057,Z2057⟩,⟨(R u126 Z3199 126),(R Z7250 u28 28),(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨(R u76 Z588 76),Z5031,(R u76 Z588 76),(R u76 Z588 76)⟩,⟨Z1484,Z6104,Z1484,Z1484⟩,⟨(R Z2449 u107 107),(R Z6808 u28 28),(R Z2449 u107 107),(R Z2449 u107 107)⟩,⟨Z3469,(R (R Z7440 u24 24) u44 44),Z3469,Z3469⟩⟩,⟨⟨(R u7 Z725 7),(R Z5283 u107 107),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1713,Z6342,Z1713,Z1713⟩,⟨Z2651,(R Z6948 u24 24),Z2651,Z2651⟩,⟨Z3716,(R Z7614 u44 44),Z3716,Z3716⟩⟩⟩,⟨⟨⟨Z157,(R Z4162 u84 84),Z157,Z157⟩,⟨(R (R Z992 u24 24) u28 28),Z5696,(R (R Z992 u24 24) u28 28),(R (R Z992 u24 24) u28 28)⟩,⟨Z1919,(R (R Z6555 u28 28) u44 44),Z1919,Z1919⟩,⟨(R u121 Z2956 121),(R Z7127 u24 24),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u71 Z365 71),(R Z4636 u117 117),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u71 Z1172 71),Z5968,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u121 Z2126 121),(R Z6726 u40 40),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3317,(R Z7297 u28 28),Z3317,Z3317⟩⟩,⟨⟨Z615,(R (R Z5083 u84 84) u90 90),Z615,Z615⟩,⟨Z1553,Z6172,Z1553,Z1553⟩,⟨Z2490,(R Z6838 u24 24),Z2490,Z2490⟩,⟨Z3531,(R Z7474 u40 40),Z3531,Z3531⟩⟩,⟨⟨(R Z781 u12 12),(R (R Z5359 u90 90) u117 117),(R Z781 u12 12),(R Z781 u12 12)⟩,⟨(R Z1760 u106 106),(R Z6384 u40 40),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u56 Z2672 56),Z6979,(R u56 Z2672 56),(R u56 Z2672 56)⟩,⟨Z3776,(R (R Z7690 u24 24) u28 28),Z3776,Z3776⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3837,(R (R Z7727 u24 24) u44 44),(R u65 Z21 65)⟩,⟨(R u1 Z821 1),(R Z5401 u90 90),(R u1 Z821 1),(R u1 Z821 1)⟩,⟨(R Z1816 u107 107),Z6440,(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨(R (R Z2718 u84 84) u120 120),Z7014,(R (R Z2718 u84 84) u120 120),(R (R Z2718 u84 84) u120 120)⟩⟩,⟨⟨Z269,(R (R (R Z4310 u63 63) u90 90) u127 127),Z269,Z269⟩,⟨(R Z1075 u117 117),(R (R (R Z5767 u63 63) u106 106) u127 127),(R Z1075 u117 117),(R Z1075 u117 117)⟩,⟨Z1963,(R Z6616 u44 44),Z1963,Z1963⟩,⟨(R u121 Z3046 121),(R Z7166 u40 40),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z459,(R Z4714 u117 117),Z459,Z459⟩,⟨(R (R Z1314 u28 28) u30 30),(R Z6014 u44 44),(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨Z2295,(R Z6754 u28 28),Z2295,Z2295⟩,⟨Z3373,(R Z7354 u28 28),Z3373,Z3373⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R (R (R (R Z5156 u63 63) u84 84) u106 106) u127 127),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨Z1638,Z6244,Z1638,Z1638⟩,⟨(R Z2582 u54 54),(R (R Z6874 u40 40) u44 44),(R Z2582 u54 54),(R Z2582 u54 54)⟩,⟨Z3616,(R (R Z7526 u28 28) u40 40),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3877,(R (R Z7750 u28 28) u44 44),(R u1 Z38 1)⟩,⟨Z875,Z5561,Z875,Z875⟩,⟨Z1852,(R (R Z6495 u24 24) u28 28),Z1852,Z1852⟩,⟨(R (R Z2874 u117 117) u120 120),(R Z7063 u40 40),(R (R Z2874 u117 117) u120 120),(R (R Z2874 u117 117) u120 120)⟩⟩,⟨⟨(R u7 Z304 7),Z4470,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1112,(R Z5819 u117 117),Z1112,Z1112⟩,⟨(R u7 Z1996 7),(R Z6660 u44 44),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z3120,(R Z7205 u28 28),Z3120,Z3120⟩⟩,⟨⟨(R u76 Z576 76),(R Z4946 u90 90),(R u76 Z576 76),(R u76 Z576 76)⟩,⟨(R u91 Z1393 91),Z6068,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R u126 Z2384 126),Z6785,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3427,(R Z7413 u28 28),Z3427,Z3427⟩⟩,⟨⟨Z703,(R (R Z5198 u90 90) u106 106),Z703,Z703⟩,⟨(R u1 Z1672 1),Z6304,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2619,Z6915,Z2619,Z2619⟩,⟨Z3665,(R Z7588 u28 28),Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4114,(R (R Z7808 u40 40) u44 44),(R u65 Z71 65)⟩,⟨Z940,(R (R Z5652 u63 63) u127 127),Z940,Z940⟩,⟨Z1873,(R Z6536 u28 28),Z1873,Z1873⟩,⟨(R u57 Z2944 57),(R Z7102 u40 40),(R u57 Z2944 57),(R u57 Z2944 57)⟩⟩,⟨⟨(R u71 Z330 71),(R (R (R Z4586 u63 63) u106 106) u127 127),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u7 Z1143 7),(R (R (R Z5865 u63 63) u117 117) u127 127),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2069,Z6712,Z2069,Z2069⟩,⟨(R u126 Z3203 126),(R Z7254 u28 28),(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R u76 Z592 76),Z5045,(R u76 Z592 76),(R u76 Z592 76)⟩,⟨Z1495,Z6124,Z1495,Z1495⟩,⟨(R (R Z2453 u107 107) u127 127),(R Z6819 u28 28),(R (R Z2453 u107 107) u127 127),(R (R Z2453 u107 107) u127 127)⟩,⟨Z3489,(R Z7446 u28 28),Z3489,Z3489⟩⟩,⟨⟨(R u71 Z740 71),Z5292,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1726,(R Z6359 u24 24),Z1726,Z1726⟩,⟨Z2658,(R Z6961 u28 28),Z2658,Z2658⟩,⟨Z3738,Z7631,Z3738,Z3738⟩⟩⟩,⟨⟨⟨Z164,(R Z4182 u84 84),Z164,Z164⟩,⟨Z1024,(R (R (R Z5704 u63 63) u117 117) u127 127),Z1024,Z1024⟩,⟨(R Z1923 u117 117),(R Z6562 u28 28),(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨(R u121 Z2960 121),Z7143,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u71 Z369 71),(R (R Z4648 u63 63) u127 127),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1222,Z5978,Z1222,Z1222⟩,⟨(R (R Z2159 u44 44) u46 46),Z6733,(R (R Z2159 u44 44) u46 46),(R (R Z2159 u44 44) u46 46)⟩,⟨Z3321,(R Z7309 u24 24),Z3321,Z3321⟩⟩,⟨⟨Z623,(R (R Z5111 u84 84) u117 117),Z623,Z623⟩,⟨(R Z1577 u63 63),Z6184,(R Z1577 u63 63),(R Z1577 u63 63)⟩,⟨Z2498,(R Z6842 u28 28),Z2498,Z2498⟩,⟨Z3564,(R Z7482 u40 40),Z3564,Z3564⟩⟩,⟨⟨Z787,(R Z5367 u90 90),Z787,Z787⟩,⟨(R Z1764 u106 106),Z6404,(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨(R u56 Z2679 56),(R Z6985 u24 24),(R u56 Z2679 56),(R u56 Z2679 56)⟩,⟨Z3783,(R (R Z7694 u24 24) u28 28),Z3783,Z3783⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3859,(R Z7734 u28 28),(R u65 Z25 65)⟩,⟨(R u65 Z840 65),(R (R (R Z5411 u63 63) u90 90) u127 127),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1822,(R Z6456 u28 28),Z1822,Z1822⟩,⟨(R Z2744 u54 54),Z7024,(R Z2744 u54 54),(R Z2744 u54 54)⟩⟩,⟨⟨Z287,Z4392,Z287,Z287⟩,⟨(R (R (R Z1098 u24 24) u30 30) u54 54),(R (R (R Z5778 u63 63) u106 106) u127 127),(R (R (R Z1098 u24 24) u30 30) u54 54),(R (R (R Z1098 u24 24) u30 30) u54 54)⟩,⟨Z1969,Z6628,Z1969,Z1969⟩,⟨(R (R Z3092 u44 44) u64 64),Z7171,(R (R Z3092 u44 44) u64 64),(R (R Z3092 u44 44) u64 64)⟩⟩,⟨⟨(R u76 Z477 76),(R (R Z4730 u63 63) u127 127),(R u76 Z477 76),(R u76 Z477 76)⟩,⟨(R u91 Z1375 91),Z6028,(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨(R Z2318 u46 46),(R Z6760 u44 44),(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨Z3380,(R Z7360 u28 28),Z3380,Z3380⟩⟩,⟨⟨Z683,(R Z5167 u84 84),Z683,Z683⟩,⟨Z1646,Z6260,Z1646,Z1646⟩,⟨Z2596,(R Z6879 u44 44),Z2596,Z2596⟩,⟨Z3620,(R Z7547 u40 40),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3899,(R (R Z7754 u28 28) u40 40),(R u1 Z42 1)⟩,⟨Z887,Z5575,Z887,Z887⟩,⟨Z1857,(R Z6504 u24 24),Z1857,Z1857⟩,⟨(R (R u56 (R (R Z2899 u40 40) u54 54) 56) u64 64),Z7075,(R (R u56 (R (R Z2899 u40 40) u54 54) 56) u64 64),(R (R u56 (R (R Z2899 u40 40) u54 54) 56) u64 64)⟩⟩,⟨⟨(R u7 Z317 7),(R Z4498 u117 117),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1116,(R (R Z5831 u63 63) u127 127),Z1116,Z1116⟩,⟨(R u71 Z2012 71),(R (R Z6675 u40 40) u44 44),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u62 (R u57 Z3130 57) 62),(R Z7227 u24 24),(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨(R u76 Z580 76),Z4977,(R u76 Z580 76),(R u76 Z580 76)⟩,⟨(R u76 Z1439 76),Z6076,(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨Z2401,Z6793,Z2401,Z2401⟩,⟨Z3443,(R Z7418 u40 40),Z3443,Z3443⟩⟩,⟨⟨(R u7 Z710 7),(R (R (R Z5207 u63 63) u90 90) u127 127),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u65 Z1695 65),Z6316,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2634,Z6925,Z2634,Z2634⟩,⟨Z3675,(R (R Z7592 u28 28) u40 40),Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4123 u84 84),(R (R Z7823 u40 40) u44 44),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u91 Z954 91),(R Z5670 u106 106),(R u91 Z954 91),(R u91 Z954 91)⟩,⟨Z1888,(R Z6543 u28 28),Z1888,Z1888⟩,⟨(R u57 Z2948 57),(R Z7113 u40 40),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z334,(R Z4598 u107 107),Z334,Z334⟩,⟨(R u7 Z1149 7),Z5906,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R Z2079 u120 120),Z6716,(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨(R u126 Z3207 126),Z7270,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R u76 Z596 76),(R (R (R Z5053 u63 63) u117 117) u127 127),(R u76 Z596 76),(R u76 Z596 76)⟩,⟨Z1499,Z6138,Z1499,Z1499⟩,⟨(R (R (R (R Z2480 u40 40) u44 44) u46 46) u64 64),(R (R Z6829 u24 24) u28 28),(R (R (R (R Z2480 u40 40) u44 44) u46 46) u64 64),(R (R (R (R Z2480 u40 40) u44 44) u46 46) u64 64)⟩,⟨Z3505,Z7454,Z3505,Z3505⟩⟩,⟨⟨(R u71 Z748 71),(R (R (R Z5309 u63 63) u117 117) u127 127),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1739,(R Z6364 u28 28),Z1739,Z1739⟩,⟨Z2663,Z6965,Z2663,Z2663⟩,⟨Z3756,(R Z7637 u24 24),Z3756,Z3756⟩⟩⟩,⟨⟨⟨Z194,Z4227,Z194,Z194⟩,⟨Z1041,(R (R (R Z5716 u63 63) u106 106) u127 127),Z1041,Z1041⟩,⟨(R (R (R Z1948 u40 40) u46 46) u54 54),Z6572,(R (R (R Z1948 u40 40) u46 46) u54 54),(R (R (R Z1948 u40 40) u46 46) u54 54)⟩,⟨(R u121 Z2964 121),Z7149,(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4672 u63 63) u127 127),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R Z1232 u120 120),(R Z5988 u24 24),(R Z1232 u120 120),(R Z1232 u120 120)⟩,⟨Z2202,Z6739,Z2202,Z2202⟩,⟨Z3325,(R Z7322 u28 28),Z3325,Z3325⟩⟩,⟨⟨Z632,(R (R (R Z5126 u63 63) u84 84) u127 127),Z632,Z632⟩,⟨(R u91 Z1584 91),(R Z6196 u28 28),(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2504,(R Z6846 u28 28),Z2504,Z2504⟩,⟨Z3570,(R Z7501 u24 24),Z3570,Z3570⟩⟩,⟨⟨(R u76 Z795 76),(R (R Z5376 u90 90) u106 106),(R u76 Z795 76),(R u76 Z795 76)⟩,⟨Z1773,(R Z6411 u28 28),Z1773,Z1773⟩,⟨(R u56 Z2685 56),(R Z6990 u24 24),(R u56 Z2685 56),(R u56 Z2685 56)⟩,⟨Z3805,(R (R Z7707 u24 24) u40 40),Z3805,Z3805⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3826,(R (R Z7714 u24 24) u44 44),(R u1 Z7 1)⟩,⟨Z800,(R (R (R (R Z5389 u63 63) u90 90) u107 107) u127 127),Z800,Z800⟩,⟨Z1792,Z6422,Z1792,Z1792⟩,⟨Z2700,(R (R Z6996 u28 28) u40 40),Z2700,Z2700⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z4250 u63 63) u127 127),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1051,(R Z5748 u117 117),Z1051,Z1051⟩,⟨Z1954,Z6592,Z1954,Z1954⟩,⟨(R u62 (R u57 Z2972 57) 62),Z7156,(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4690 u63 63) u127 127),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u121 (R u91 Z1276 91) 121),Z6000,(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨(R Z2210 u44 44),(R Z6744 u44 44),(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨Z3351,Z7331,Z3351,Z3351⟩⟩,⟨⟨Z650,(R (R (R Z5137 u63 63) u84 84) u127 127),Z650,Z650⟩,⟨Z1606,Z6212,Z1606,Z1606⟩,⟨(R u121 Z2535 121),Z6863,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3595,(R Z7516 u24 24),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3864,(R (R Z7743 u28 28) u40 40),(R u65 Z30 65)⟩,⟨(R u65 Z853 65),Z5527,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1845,(R Z6474 u40 40),Z1845,Z1845⟩,⟨Z2825,(R Z7042 u24 24),Z2825,Z2825⟩⟩,⟨⟨Z292,(R (R Z4420 u63 63) u127 127),Z292,Z292⟩,⟨Z1104,(R (R Z5792 u107 107) u117 117),Z1104,Z1104⟩,⟨Z1975,(R Z6640 u44 44),Z1975,Z1975⟩,⟨Z3103,(R Z7183 u40 40),Z3103,Z3103⟩⟩,⟨⟨(R (R Z518 u12 12) u27 27),(R Z4914 u84 84),(R (R Z518 u12 12) u27 27),(R (R Z518 u12 12) u27 27)⟩,⟨(R u91 Z1384 91),Z6048,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2342,Z6767,Z2342,Z2342⟩,⟨Z3388,(R (R Z7388 u40 40) u44 44),Z3388,Z3388⟩⟩,⟨⟨Z691,(R Z5178 u84 84),Z691,Z691⟩,⟨Z1655,(R Z6276 u40 40),Z1655,Z1655⟩,⟨Z2607,(R Z6891 u28 28),Z2607,Z2607⟩,⟨Z3645,(R Z7568 u28 28),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4059 u90 90),(R (R Z7762 u28 28) u40 40),(R u65 Z64 65)⟩,⟨(R Z913 u84 84),(R (R Z5597 u63 63) u127 127),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1862,(R (R Z6518 u24 24) u44 44),Z1862,Z1862⟩,⟨(R u57 Z2936 57),(R Z7090 u40 40),(R u57 Z2936 57),(R u57 Z2936 57)⟩⟩,⟨⟨(R u71 Z322 71),Z4530,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1124,(R (R Z5846 u63 63) u127 127),Z1124,Z1124⟩,⟨(R u71 Z2021 71),(R Z6688 u40 40),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u126 Z3195 126),(R Z7245 u24 24),(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨(R u76 Z585 76),Z5007,(R u76 Z585 76),(R u76 Z585 76)⟩,⟨(R Z1472 u30 30),Z6092,(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨Z2429,(R Z6801 u40 40),Z2429,Z2429⟩,⟨Z3454,(R Z7436 u24 24),Z3454,Z3454⟩⟩,⟨⟨(R u7 Z720 7),(R (R Z5268 u106 106) u107 107),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u65 Z1704 65),Z6328,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2647,Z6939,Z2647,Z2647⟩,⟨Z3712,Z7609,Z3712,Z3712⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z4154 u84 84) u107 107),(R (R Z7843 u40 40) u44 44),(R u71 (R u65 Z126 65) 71)⟩,⟨Z974,(R (R Z5686 u63 63) u127 127),Z974,Z974⟩,⟨Z1899,(R (R Z6551 u28 28) u40 40),Z1899,Z1899⟩,⟨(R u121 Z2953 121),(R Z7122 u24 24),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u71 Z362 71),(R (R (R Z4619 u63 63) u107 107) u127 127),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u71 Z1167 71),Z5960,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u57 Z2086 57),Z6723,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u126 Z3303 126),(R (R Z7283 u40 40) u44 44),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨Z605,(R (R Z5076 u84 84) u90 90),Z605,Z605⟩,⟨(R u126 Z1542 126),Z6162,(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨Z2487,(R (R Z6834 u24 24) u40 40),Z2487,Z2487⟩,⟨Z3522,(R Z7469 u40 40),Z3522,Z3522⟩⟩,⟨⟨Z774,(R Z5352 u90 90),Z774,Z774⟩,⟨Z1754,Z6376,Z1754,Z1754⟩,⟨Z2669,(R Z6972 u28 28),Z2669,Z2669⟩,⟨Z3762,(R Z7669 u44 44),Z3762,Z3762⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3830,(R (R Z7724 u24 24) u40 40),(R u1 Z18 1)⟩,⟨(R u1 Z814 1),(R (R (R Z5396 u63 63) u90 90) u127 127),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R Z1813 u107 107),(R Z6432 u40 40),(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨(R (R Z2715 u84 84) u120 120),Z7006,(R (R Z2715 u84 84) u120 120),(R (R Z2715 u84 84) u120 120)⟩⟩,⟨⟨Z247,(R (R Z4278 u90 90) u107 107),Z247,Z247⟩,⟨(R Z1072 u117 117),(R (R Z5759 u106 106) u107 107),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨Z1960,(R Z6610 u40 40),Z1960,Z1960⟩,⟨(R u57 Z3020 57),(R (R Z7163 u40 40) u44 44),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4706 u63 63) u127 127),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R (R Z1310 u28 28) u30 30),Z6008,(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨(R u76 Z2287 76),Z6748,(R u76 Z2287 76),(R u76 Z2287 76)⟩,⟨Z3357,(R (R Z7343 u24 24) u28 28),Z3357,Z3357⟩⟩,⟨⟨Z654,(R (R (R Z5147 u63 63) u84 84) u127 127),Z654,Z654⟩,⟨(R (R (R (R Z1632 u24 24) u28 28) u30 30) u64 64),Z6232,(R (R (R (R Z1632 u24 24) u28 28) u30 30) u64 64),(R (R (R (R Z1632 u24 24) u28 28) u30 30) u64 64)⟩,⟨(R u121 Z2548 121),(R Z6869 u40 40),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3611,(R Z7521 u24 24),Z3611,Z3611⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3874,(R Z7747 u28 28),(R u65 Z34 65)⟩,⟨Z864,(R Z5549 u106 106),Z864,Z864⟩,⟨Z1849,Z6486,Z1849,Z1849⟩,⟨Z2838,Z7050,Z2838,Z2838⟩⟩,⟨⟨Z296,Z4464,Z296,Z296⟩,⟨Z1108,(R (R (R Z5810 u63 63) u107 107) u127 127),Z1108,Z1108⟩,⟨(R u7 Z1992 7),Z6652,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z3117,(R Z7197 u40 40),Z3117,Z3117⟩⟩,⟨⟨(R u76 Z573 76),Z4935,(R u76 Z573 76),(R u76 Z573 76)⟩,⟨(R u91 Z1390 91),Z6056,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2347,Z6778,Z2347,Z2347⟩,⟨Z3422,(R Z7406 u40 40),Z3422,Z3422⟩⟩,⟨⟨Z700,(R (R (R Z5186 u63 63) u84 84) u127 127),Z700,Z700⟩,⟨Z1659,Z6294,Z1659,Z1659⟩,⟨Z2612,Z6899,Z2612,Z2612⟩,⟨Z3656,(R (R Z7584 u24 24) u44 44),Z3656,Z3656⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4086 u107 107),Z7773,(R u65 Z68 65)⟩,⟨Z917,Z5632,Z917,Z917⟩,⟨Z1867,(R Z6526 u24 24),Z1867,Z1867⟩,⟨(R u57 Z2941 57),(R Z7097 u28 28),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u71 Z327 71),(R (R Z4554 u106 106) u107 107),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1128,(R (R Z5856 u63 63) u127 127),Z1128,Z1128⟩,⟨Z2058,Z6702,Z2058,Z2058⟩,⟨(R u126 Z3200 126),(R Z7251 u28 28),(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨(R u76 Z589 76),(R Z5032 u117 117),(R u76 Z589 76),(R u76 Z589 76)⟩,⟨Z1485,Z6108,Z1485,Z1485⟩,⟨(R (R Z2450 u107 107) u127 127),(R Z6813 u40 40),(R (R Z2450 u107 107) u127 127),(R (R Z2450 u107 107) u127 127)⟩,⟨Z3470,(R Z7442 u24 24),Z3470,Z3470⟩⟩,⟨⟨(R u71 Z733 71),(R (R (R Z5284 u63 63) u107 107) u127 127),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1714,Z6348,Z1714,Z1714⟩,⟨Z2652,(R Z6954 u40 40),Z2652,Z2652⟩,⟨Z3719,(R (R Z7623 u40 40) u44 44),Z3719,Z3719⟩⟩⟩,⟨⟨⟨Z160,(R Z4163 u84 84),Z160,Z160⟩,⟨(R Z994 u28 28),(R (R Z5697 u63 63) u127 127),(R Z994 u28 28),(R Z994 u28 28)⟩,⟨(R Z1920 u117 117),(R (R Z6556 u28 28) u44 44),(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R u121 Z2957 121),(R Z7129 u28 28),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u71 Z366 71),Z4644,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u71 Z1174 71),Z5972,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u121 Z2128 121),(R Z6727 u44 44),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3318,Z7298,Z3318,Z3318⟩⟩,⟨⟨Z618,(R (R Z5086 u84 84) u90 90),Z618,Z618⟩,⟨Z1555,Z6176,Z1555,Z1555⟩,⟨Z2491,(R Z6839 u28 28),Z2491,Z2491⟩,⟨Z3533,(R (R Z7479 u40 40) u44 44),Z3533,Z3533⟩⟩,⟨⟨(R Z783 u12 12),(R (R (R Z5362 u63 63) u90 90) u127 127),(R Z783 u12 12),(R Z783 u12 12)⟩,⟨Z1761,Z6392,Z1761,Z1761⟩,⟨(R u56 Z2673 56),(R (R Z6982 u24 24) u28 28),(R u56 Z2673 56),(R u56 Z2673 56)⟩,⟨Z3778,(R (R Z7691 u24 24) u28 28),Z3778,Z3778⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3840,(R (R Z7728 u24 24) u44 44),(R u65 Z22 65)⟩,⟨(R u1 Z823 1),(R (R (R Z5402 u63 63) u90 90) u127 127),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R Z1817 u107 107),Z6444,(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨Z2731,(R Z7017 u40 40),Z2731,Z2731⟩⟩,⟨⟨Z270,(R (R (R Z4311 u63 63) u90 90) u127 127),Z270,Z270⟩,⟨Z1076,(R Z5772 u106 106),Z1076,Z1076⟩,⟨Z1965,Z6620,Z1965,Z1965⟩,⟨(R u121 (R u91 Z3048 91) 121),(R Z7167 u44 44),(R u121 (R u91 Z3048 91) 121),(R u121 (R u91 Z3048 91) 121)⟩⟩,⟨⟨(R Z461 u12 12),(R Z4716 u117 117),(R Z461 u12 12),(R Z461 u12 12)⟩,⟨(R u91 Z1369 91),(R Z6016 u44 44),(R u91 Z1369 91),(R u91 Z1369 91)⟩,⟨Z2306,Z6756,Z2306,Z2306⟩,⟨Z3375,(R Z7355 u28 28),Z3375,Z3375⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R (R Z5158 u84 84) u107 107),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨Z1640,Z6248,Z1640,Z1640⟩,⟨(R Z2586 u54 54),(R Z6875 u40 40),(R Z2586 u54 54),(R Z2586 u54 54)⟩,⟨Z3617,(R (R Z7527 u28 28) u44 44),Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3878,(R Z7751 u28 28),(R u1 Z39 1)⟩,⟨Z877,(R Z5562 u117 117),Z877,Z877⟩,⟨Z1853,(R (R Z6496 u24 24) u28 28),Z1853,Z1853⟩,⟨(R (R (R Z2875 u117 117) u120 120) u127 127),Z7065,(R (R (R Z2875 u117 117) u120 120) u127 127),(R (R (R Z2875 u117 117) u120 120) u127 127)⟩⟩,⟨⟨(R u7 Z305 7),(R Z4474 u106 106),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1113,(R (R Z5822 u63 63) u127 127),Z1113,Z1113⟩,⟨(R u7 Z1997 7),Z6664,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z3121,(R Z7210 u40 40),Z3121,Z3121⟩⟩,⟨⟨(R u76 Z577 76),Z4967,(R u76 Z577 76),(R u76 Z577 76)⟩,⟨(R u91 (R u76 Z1426 76) 91),Z6072,(R u91 (R u76 Z1426 76) 91),(R u91 (R u76 Z1426 76) 91)⟩,⟨(R u126 Z2388 126),(R Z6788 u40 40),(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3428,Z7415,Z3428,Z3428⟩⟩,⟨⟨Z704,(R Z5201 u90 90),Z704,Z704⟩,⟨(R u65 Z1689 65),(R Z6308 u24 24),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2620,Z6919,Z2620,Z2620⟩,⟨Z3666,(R Z7589 u28 28),Z3666,Z3666⟩⟩⟩,⟨⟨⟨Z87,Z4116,(R Z7810 u40 40),Z87⟩,⟨(R Z941 u27 27),Z5661,(R Z941 u27 27),(R Z941 u27 27)⟩,⟨Z1876,(R Z6538 u28 28),Z1876,Z1876⟩,⟨(R u57 Z2945 57),Z7104,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u71 Z331 71),(R (R (R Z4587 u63 63) u106 106) u127 127),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u7 Z1145 7),(R (R Z5868 u63 63) u127 127),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2071,Z6713,Z2071,Z2071⟩,⟨(R u126 Z3204 126),(R Z7255 u28 28),(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u76 Z593 76),(R (R Z5046 u63 63) u127 127),(R u76 Z593 76),(R u76 Z593 76)⟩,⟨Z1496,(R Z6128 u24 24),Z1496,Z1496⟩,⟨Z2454,Z6820,Z2454,Z2454⟩,⟨Z3498,(R (R Z7448 u28 28) u40 40),Z3498,Z3498⟩⟩,⟨⟨(R u71 Z742 71),(R (R Z5297 u63 63) u127 127),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1729,(R Z6360 u24 24),Z1729,Z1729⟩,⟨Z2659,Z6962,Z2659,Z2659⟩,⟨Z3739,(R (R Z7633 u24 24) u28 28),Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R Z165 u12 12),(R Z4184 u84 84),(R Z165 u12 12),(R Z165 u12 12)⟩,⟨Z1027,(R (R Z5707 u63 63) u127 127),Z1027,Z1027⟩,⟨Z1924,(R Z6565 u28 28),Z1924,Z1924⟩,⟨(R u121 Z2961 121),Z7145,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u71 Z370 71),Z4668,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R Z1229 u84 84),Z5980,(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R Z2161 u46 46),Z6735,(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨Z3322,Z7313,Z3322,Z3322⟩⟩,⟨⟨Z625,(R Z5113 u84 84),Z625,Z625⟩,⟨(R (R Z1578 u27 27) u63 63),Z6188,(R (R Z1578 u27 27) u63 63),(R (R Z1578 u27 27) u63 63)⟩,⟨Z2500,(R (R Z6843 u28 28) u40 40),Z2500,Z2500⟩,⟨Z3566,(R Z7490 u24 24),Z3566,Z3566⟩⟩,⟨⟨Z788,(R (R Z5369 u90 90) u117 117),Z788,Z788⟩,⟨Z1765,(R Z6408 u24 24),Z1765,Z1765⟩,⟨Z2681,(R (R Z6987 u24 24) u40 40),Z2681,Z2681⟩,⟨Z3784,(R (R Z7695 u24 24) u28 28),Z3784,Z3784⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3860,(R (R Z7736 u28 28) u40 40),(R u65 Z26 65)⟩,⟨(R u65 Z843 65),(R (R Z5413 u90 90) u117 117),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1828,Z6460,Z1828,Z1828⟩,⟨(R u126 Z2815 126),(R (R Z7027 u40 40) u44 44),(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨Z288,Z4400,Z288,Z288⟩,⟨(R (R (R Z1100 u24 24) u30 30) u54 54),(R (R (R Z5782 u63 63) u106 106) u127 127),(R (R (R Z1100 u24 24) u30 30) u54 54),(R (R (R Z1100 u24 24) u30 30) u54 54)⟩,⟨Z1971,Z6632,Z1971,Z1971⟩,⟨(R (R Z3093 u28 28) u64 64),Z7173,(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩⟩,⟨⟨(R (R Z491 u90 90) u106 106),(R (R Z4731 u63 63) u127 127),(R (R Z491 u90 90) u106 106),(R (R Z491 u90 90) u106 106)⟩,⟨(R u91 Z1376 91),Z6032,(R u91 Z1376 91),(R u91 Z1376 91)⟩,⟨(R Z2320 u46 46),Z6761,(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨Z3382,Z7370,Z3382,Z3382⟩⟩,⟨⟨Z684,(R (R Z5168 u84 84) u117 117),Z684,Z684⟩,⟨Z1649,Z6264,Z1649,Z1649⟩,⟨Z2598,Z6881,Z2598,Z2598⟩,⟨Z3632,(R Z7548 u44 44),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3931,(R Z7757 u28 28),(R u1 Z44 1)⟩,⟨Z897,(R Z5577 u117 117),Z897,Z897⟩,⟨Z1858,(R Z6508 u24 24),Z1858,Z1858⟩,⟨(R (R u56 (R (R Z2900 u24 24) u54 54) 56) u64 64),(R Z7077 u40 40),(R (R u56 (R (R Z2900 u24 24) u54 54) 56) u64 64),(R (R u56 (R (R Z2900 u24 24) u54 54) 56) u64 64)⟩⟩,⟨⟨(R u71 Z318 71),Z4506,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1118,(R Z5833 u117 117),Z1118,Z1118⟩,⟨(R u71 Z2013 71),(R (R Z6676 u40 40) u44 44),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u62 (R u57 Z3131 57) 62),(R (R Z7238 u24 24) u28 28),(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨(R u76 Z581 76),(R (R Z4990 u63 63) u127 127),(R u76 Z581 76),(R u76 Z581 76)⟩,⟨Z1447,Z6080,Z1447,Z1447⟩,⟨Z2402,Z6794,Z2402,Z2402⟩,⟨Z3445,(R Z7423 u24 24),Z3445,Z3445⟩⟩,⟨⟨(R u7 Z713 7),Z5233,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u65 Z1698 65),Z6318,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2642,Z6926,Z2642,Z2642⟩,⟨Z3677,(R (R Z7593 u28 28) u44 44),Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4124 u84 84),(R Z7827 u44 44),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u91 Z958 91),(R (R (R Z5671 u63 63) u106 106) u127 127),(R u91 Z958 91),(R u91 Z958 91)⟩,⟨Z1893,(R Z6544 u28 28),Z1893,Z1893⟩,⟨(R u121 Z2949 121),(R (R Z7118 u24 24) u28 28),(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u7 Z335 7),(R Z4600 u107 107),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u71 Z1158 71),(R Z5935 u40 40),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R Z2080 u120 120),Z6718,(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨(R u126 Z3208 126),(R Z7273 u40 40),(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R u76 Z597 76),(R (R Z5056 u63 63) u127 127),(R u76 Z597 76),(R u76 Z597 76)⟩,⟨(R u126 Z1530 126),Z6142,(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨Z2481,(R Z6830 u24 24),Z2481,Z2481⟩,⟨Z3512,(R Z7456 u40 40),Z3512,Z3512⟩⟩,⟨⟨(R u71 Z749 71),(R (R Z5312 u63 63) u127 127),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1741,Z6368,Z1741,Z1741⟩,⟨Z2664,(R Z6966 u40 40),Z2664,Z2664⟩,⟨Z3757,(R (R Z7639 u24 24) u44 44),Z3757,Z3757⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4232,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1044,(R (R (R Z5724 u63 63) u107 107) u127 127),Z1044,Z1044⟩,⟨(R (R Z1949 u46 46) u54 54),Z6576,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨Z2965,Z7150,Z2965,Z2965⟩⟩,⟨⟨(R u1 Z398 1),(R Z4678 u117 117),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R (R Z1233 u84 84) u120 120),(R Z5990 u28 28),(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨Z2206,Z6740,Z2206,Z2206⟩,⟨Z3326,Z7324,Z3326,Z3326⟩⟩,⟨⟨Z635,(R Z5127 u84 84),Z635,Z635⟩,⟨(R u91 Z1585 91),Z6200,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2506,(R Z6847 u28 28),Z2506,Z2506⟩,⟨Z3589,(R (R Z7512 u24 24) u28 28),Z3589,Z3589⟩⟩,⟨⟨(R u76 Z796 76),(R (R Z5380 u90 90) u106 106),(R u76 Z796 76),(R u76 Z796 76)⟩,⟨Z1787,(R Z6412 u28 28),Z1787,Z1787⟩,⟨Z2686,(R Z6991 u24 24),Z2686,Z2686⟩,⟨Z3806,(R (R Z7708 u24 24) u44 44),Z3806,Z3806⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3827,(R Z7716 u24 24),(R u1 Z15 1)⟩,⟨(R u76 Z803 76),(R Z5392 u90 90),(R u76 Z803 76),(R u76 Z803 76)⟩,⟨Z1794,Z6424,Z1794,Z1794⟩,⟨Z2706,(R (R Z6997 u28 28) u44 44),Z2706,Z2706⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z4251 u63 63) u127 127),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1054,(R (R (R Z5749 u63 63) u117 117) u127 127),Z1054,Z1054⟩,⟨Z1955,Z6596,Z1955,Z1955⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z7158 u40 40),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4691 u63 63) u127 127),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u121 (R u91 Z1277 91) 121),Z6002,(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨(R Z2213 u44 44),Z6745,(R Z2213 u44 44),(R Z2213 u44 44)⟩,⟨Z3352,Z7336,Z3352,Z3352⟩⟩,⟨⟨Z651,(R (R Z5138 u84 84) u106 106),Z651,Z651⟩,⟨(R (R (R (R Z1628 u24 24) u28 28) u30 30) u64 64),(R Z6216 u40 40),(R (R (R (R Z1628 u24 24) u28 28) u30 30) u64 64),(R (R (R (R Z1628 u24 24) u28 28) u30 30) u64 64)⟩,⟨(R u121 Z2541 121),(R Z6864 u40 40),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3596,(R (R Z7517 u24 24) u40 40),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3866,(R (R Z7744 u28 28) u44 44),(R u65 Z31 65)⟩,⟨(R u65 Z854 65),(R (R Z5531 u63 63) u127 127),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1846,(R Z6476 u40 40),Z1846,Z1846⟩,⟨(R u56 Z2826 56),Z7045,(R u56 Z2826 56),(R u56 Z2826 56)⟩⟩,⟨⟨Z293,(R Z4431 u106 106),Z293,Z293⟩,⟨Z1105,(R Z5794 u107 107),Z1105,Z1105⟩,⟨Z1976,Z6644,Z1976,Z1976⟩,⟨Z3105,(R Z7191 u24 24),Z3105,Z3105⟩⟩,⟨⟨(R Z519 u27 27),(R (R Z4917 u84 84) u117 117),(R Z519 u27 27),(R Z519 u27 27)⟩,⟨(R u91 Z1386 91),Z6049,(R u91 Z1386 91),(R u91 Z1386 91)⟩,⟨Z2344,(R Z6769 u28 28),Z2344,Z2344⟩,⟨Z3390,Z7396,Z3390,Z3390⟩⟩,⟨⟨Z695,(R Z5181 u84 84),Z695,Z695⟩,⟨Z1656,(R Z6280 u44 44),Z1656,Z1656⟩,⟨Z2608,Z6894,Z2608,Z2608⟩,⟨Z3647,(R (R Z7578 u24 24) u28 28),Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4071,(R (R Z7763 u28 28) u44 44),(R u65 Z65 65)⟩,⟨(R (R Z914 u84 84) u90 90),Z5606,(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z1863,(R (R Z6519 u24 24) u44 44),Z1863,Z1863⟩,⟨(R u57 Z2938 57),Z7092,(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨(R u71 Z324 71),(R Z4539 u117 117),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1125,(R (R (R Z5849 u63 63) u117 117) u127 127),Z1125,Z1125⟩,⟨(R u71 Z2022 71),(R Z6692 u44 44),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u126 Z3197 126),(R Z7247 u24 24),(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R u76 Z586 76),(R Z5015 u106 106),(R u76 Z586 76),(R u76 Z586 76)⟩,⟨Z1476,Z6094,Z1476,Z1476⟩,⟨Z2431,Z6806,Z2431,Z2431⟩,⟨Z3456,(R Z7437 u24 24),Z3456,Z3456⟩⟩,⟨⟨(R u7 Z722 7),(R Z5275 u106 106),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1706,(R Z6332 u40 40),Z1706,Z1706⟩,⟨Z2648,(R Z6941 u40 40),Z2648,Z2648⟩,⟨Z3713,Z7610,Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z4156 u84 84) u107 107),(R (R Z7844 u40 40) u44 44),(R u71 (R u65 Z127 65) 71)⟩,⟨Z980,(R (R Z5692 u63 63) u127 127),Z980,Z980⟩,⟨Z1902,(R (R Z6552 u28 28) u40 40),Z1902,Z1902⟩,⟨(R u121 Z2954 121),(R (R Z7123 u24 24) u40 40),(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R u71 Z363 71),Z4632,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u71 Z1169 71),Z5962,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u57 Z2089 57),Z6724,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u126 Z3306 126),(R Z7285 u40 40),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨Z606,(R (R Z5081 u84 84) u90 90),Z606,Z606⟩,⟨(R u126 Z1546 126),Z6164,(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨Z2488,(R (R Z6835 u24 24) u44 44),Z2488,Z2488⟩,⟨Z3524,(R Z7470 u44 44),Z3524,Z3524⟩⟩,⟨⟨(R Z779 u12 12),(R (R Z5353 u90 90) u106 106),(R Z779 u12 12),(R Z779 u12 12)⟩,⟨Z1757,Z6380,Z1757,Z1757⟩,⟨Z2670,Z6976,Z2670,Z2670⟩,⟨Z3763,Z7686,Z3763,Z3763⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3833,(R (R Z7725 u24 24) u40 40),(R u65 Z19 65)⟩,⟨(R u1 Z817 1),(R Z5397 u90 90),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1814,(R Z6434 u44 44),Z1814,Z1814⟩,⟨(R Z2716 u84 84),Z7009,(R Z2716 u84 84),(R Z2716 u84 84)⟩⟩,⟨⟨Z267,(R Z4306 u90 90),Z267,Z267⟩,⟨(R Z1073 u117 117),(R (R (R (R Z5760 u63 63) u106 106) u107 107) u127 127),(R Z1073 u117 117),(R Z1073 u117 117)⟩,⟨Z1961,(R Z6612 u40 40),Z1961,Z1961⟩,⟨(R u57 Z3021 57),(R Z7164 u40 40),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4707 u63 63) u127 127),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R (R Z1311 u28 28) u30 30),(R Z6010 u40 40),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨(R u76 Z2288 76),Z6749,(R u76 Z2288 76),(R u76 Z2288 76)⟩,⟨Z3359,(R (R Z7348 u24 24) u40 40),Z3359,Z3359⟩⟩,⟨⟨Z657,(R (R Z5151 u84 84) u106 106),Z657,Z657⟩,⟨Z1635,Z6236,Z1635,Z1635⟩,⟨Z2560,(R Z6870 u44 44),Z2560,Z2560⟩,⟨Z3613,(R Z7523 u28 28),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3875,(R Z7748 u28 28),(R u1 Z36 1)⟩,⟨Z868,(R Z5551 u107 107),Z868,Z868⟩,⟨Z1850,Z6488,Z1850,Z1850⟩,⟨(R (R (R Z2872 u117 117) u120 120) u127 127),(R Z7058 u28 28),(R (R (R Z2872 u117 117) u120 120) u127 127),(R (R (R Z2872 u117 117) u120 120) u127 127)⟩⟩,⟨⟨Z297,(R (R Z4466 u63 63) u127 127),Z297,Z297⟩,⟨Z1109,(R (R (R (R Z5813 u63 63) u107 107) u117 117) u127 127),Z1109,Z1109⟩,⟨(R u7 Z1993 7),(R Z6654 u40 40),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z3118,Z7200,Z3118,Z3118⟩⟩,⟨⟨(R u76 Z574 76),(R (R Z4936 u63 63) u127 127),(R u76 Z574 76),(R u76 Z574 76)⟩,⟨(R u91 Z1391 91),(R Z6060 u24 24),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R u126 Z2377 126),(R Z6782 u24 24),(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3424,Z7411,Z3424,Z3424⟩⟩,⟨⟨Z701,(R (R (R (R Z5189 u63 63) u84 84) u117 117) u127 127),Z701,Z701⟩,⟨(R u1 Z1663 1),Z6296,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2613,(R Z6906 u24 24),Z2613,Z2613⟩,⟨Z3661,(R Z7586 u24 24),Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4092,(R (R Z7787 u40 40) u44 44),(R u65 Z69 65)⟩,⟨Z918,(R (R Z5637 u63 63) u127 127),Z918,Z918⟩,⟨Z1869,(R Z6528 u24 24),Z1869,Z1869⟩,⟨(R u57 Z2942 57),Z7100,(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨(R u71 Z328 71),(R Z4566 u106 106),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1129,(R (R (R Z5859 u63 63) u117 117) u127 127),Z1129,Z1129⟩,⟨Z2061,Z6708,Z2061,Z2061⟩,⟨(R u126 Z3201 126),(R (R Z7252 u28 28) u40 40),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R u76 Z590 76),(R (R Z5035 u63 63) u127 127),(R u76 Z590 76),(R u76 Z590 76)⟩,⟨Z1487,Z6112,Z1487,Z1487⟩,⟨(R Z2451 u127 127),Z6816,(R Z2451 u127 127),(R Z2451 u127 127)⟩,⟨Z3471,(R Z7443 u24 24),Z3471,Z3471⟩⟩,⟨⟨(R u71 Z736 71),Z5287,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1723,Z6352,Z1723,Z1723⟩,⟨Z2655,Z6959,Z2655,Z2655⟩,⟨Z3733,(R Z7625 u40 40),Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),(R Z4166 u84 84),(R Z162 u12 12),(R Z162 u12 12)⟩,⟨(R (R Z995 u24 24) u28 28),Z5700,(R (R Z995 u24 24) u28 28),(R (R Z995 u24 24) u28 28)⟩,⟨(R Z1921 u117 117),(R Z6558 u28 28),(R Z1921 u117 117),(R Z1921 u117 117)⟩,⟨(R u121 Z2958 121),(R Z7130 u28 28),(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u71 Z367 71),(R (R Z4646 u63 63) u127 127),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u71 Z1175 71),Z5974,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R (R Z2131 u106 106) u107 107),Z6728,(R (R Z2131 u106 106) u107 107),(R (R Z2131 u106 106) u107 107)⟩,⟨Z3319,Z7300,Z3319,Z3319⟩⟩,⟨⟨Z620,(R (R (R (R Z5087 u63 63) u84 84) u90 90) u127 127),Z620,Z620⟩,⟨Z1556,Z6178,Z1556,Z1556⟩,⟨Z2495,(R Z6840 u28 28),Z2495,Z2495⟩,⟨Z3534,(R Z7480 u40 40),Z3534,Z3534⟩⟩,⟨⟨(R Z784 u12 12),(R (R Z5363 u90 90) u106 106),(R Z784 u12 12),(R Z784 u12 12)⟩,⟨(R Z1762 u106 106),Z6394,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u56 Z2677 56),(R Z6983 u24 24),(R u56 Z2677 56),(R u56 Z2677 56)⟩,⟨Z3780,(R (R (R Z7692 u24 24) u28 28) u40 40),Z3780,Z3780⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3854,(R (R Z7729 u24 24) u44 44),(R u65 Z23 65)⟩,⟨(R u1 Z825 1),(R Z5406 u90 90),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1818,Z6448,Z1818,Z1818⟩,⟨Z2735,(R Z7018 u44 44),Z2735,Z2735⟩⟩,⟨⟨Z271,(R (R (R Z4312 u63 63) u90 90) u127 127),Z271,Z271⟩,⟨Z1082,(R (R (R Z5773 u63 63) u106 106) u127 127),Z1082,Z1082⟩,⟨Z1966,Z6622,Z1966,Z1966⟩,⟨(R u121 (R u91 Z3059 91) 121),(R Z7168 u44 44),(R u121 (R u91 Z3059 91) 121),(R u121 (R u91 Z3059 91) 121)⟩⟩,⟨⟨(R Z462 u12 12),(R (R (R Z4718 u63 63) u117 117) u127 127),(R Z462 u12 12),(R Z462 u12 12)⟩,⟨(R u91 Z1372 91),Z6020,(R u91 Z1372 91),(R u91 Z1372 91)⟩,⟨Z2310,Z6758,Z2310,Z2310⟩,⟨Z3376,(R (R Z7357 u28 28) u40 40),Z3376,Z3376⟩⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R (R Z5163 u84 84) u107 107),(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨Z1642,(R Z6252 u24 24),Z1642,Z1642⟩,⟨Z2589,(R Z6876 u40 40),Z2589,Z2589⟩,⟨Z3618,(R Z7529 u28 28),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3879,(R Z7752 u28 28),(R u1 Z40 1)⟩,⟨Z879,(R (R Z5565 u63 63) u127 127),Z879,Z879⟩,⟨Z1854,(R Z6500 u24 24),Z1854,Z1854⟩,⟨(R (R Z2876 u120 120) u127 127),Z7066,(R (R Z2876 u120 120) u127 127),(R (R Z2876 u120 120) u127 127)⟩⟩,⟨⟨(R u7 Z314 7),(R Z4478 u107 107),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1114,(R (R Z5827 u63 63) u127 127),Z1114,Z1114⟩,⟨(R u71 Z2007 71),Z6666,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨Z3124,(R Z7217 u28 28),Z3124,Z3124⟩⟩,⟨⟨(R u76 Z578 76),Z4971,(R u76 Z578 76),(R u76 Z578 76)⟩,⟨(R u91 Z1427 91),Z6074,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R u126 Z2390 126),Z6790,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3430,Z7416,Z3430,Z3430⟩⟩,⟨⟨Z705,(R (R Z5204 u90 90) u117 117),Z705,Z705⟩,⟨(R u65 Z1692 65),(R Z6310 u28 28),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2623,Z6920,Z2623,Z2623⟩,⟨Z3670,(R Z7590 u28 28),Z3670,Z3670⟩⟩⟩,⟨⟨⟨Z88,(R (R Z4118 u63 63) u127 127),(R Z7812 u44 44),Z88⟩,⟨(R Z942 u27 27),(R (R Z5662 u63 63) u127 127),(R Z942 u27 27),(R Z942 u27 27)⟩,⟨Z1879,(R Z6540 u28 28),Z1879,Z1879⟩,⟨(R u57 Z2946 57),Z7105,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u71 Z332 71),(R Z4590 u107 107),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u7 Z1146 7),(R (R (R Z5871 u63 63) u117 117) u127 127),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R Z2077 u120 120),Z6714,(R Z2077 u120 120),(R Z2077 u120 120)⟩,⟨(R u126 Z3205 126),(R Z7267 u40 40),(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R u76 Z594 76),(R Z5047 u117 117),(R u76 Z594 76),(R u76 Z594 76)⟩,⟨Z1497,(R Z6132 u28 28),Z1497,Z1497⟩,⟨(R (R (R (R Z2475 u40 40) u44 44) u46 46) u64 64),Z6822,(R (R (R (R Z2475 u40 40) u44 44) u46 46) u64 64),(R (R (R (R Z2475 u40 40) u44 44) u46 46) u64 64)⟩,⟨Z3501,(R Z7450 u28 28),Z3501,Z3501⟩⟩,⟨⟨(R u71 Z745 71),Z5301,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1734,(R Z6362 u28 28),Z1734,Z1734⟩,⟨Z2660,Z6963,Z2660,Z2660⟩,⟨Z3741,(R Z7634 u24 24),Z3741,Z3741⟩⟩⟩,⟨⟨⟨(R u76 Z185 76),(R (R (R Z4186 u63 63) u84 84) u127 127),(R u76 Z185 76),(R u76 Z185 76)⟩,⟨Z1032,(R Z5710 u106 106),Z1032,Z1032⟩,⟨Z1931,(R Z6566 u28 28),Z1931,Z1931⟩,⟨(R u121 Z2962 121),(R Z7147 u40 40),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z387,(R (R Z4670 u63 63) u127 127),Z387,Z387⟩,⟨(R (R Z1230 u84 84) u120 120),Z5984,(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,⟨(R (R Z2162 u44 44) u46 46),(R Z6737 u24 24),(R (R Z2162 u44 44) u46 46),(R (R Z2162 u44 44) u46 46)⟩,⟨Z3323,Z7320,Z3323,Z3323⟩⟩,⟨⟨Z628,(R (R (R Z5114 u63 63) u84 84) u127 127),Z628,Z628⟩,⟨(R (R Z1579 u27 27) u63 63),(R Z6192 u24 24),(R (R Z1579 u27 27) u63 63),(R (R Z1579 u27 27) u63 63)⟩,⟨Z2501,(R (R Z6844 u28 28) u44 44),Z2501,Z2501⟩,⟨Z3568,(R Z7491 u28 28),Z3568,Z3568⟩⟩,⟨⟨(R u76 Z790 76),(R Z5371 u90 90),(R u76 Z790 76),(R u76 Z790 76)⟩,⟨Z1767,(R Z6409 u28 28),Z1767,Z1767⟩,⟨(R u56 Z2683 56),(R (R Z6988 u24 24) u44 44),(R u56 Z2683 56),(R u56 Z2683 56)⟩,⟨Z3795,(R (R Z7696 u24 24) u28 28),Z3795,Z3795⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3861,(R Z7739 u28 28),(R u65 Z27 65)⟩,⟨(R u65 Z845 65),(R (R (R (R Z5414 u63 63) u90 90) u117 117) u127 127),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1834,Z6464,Z1834,Z1834⟩,⟨(R u126 Z2816 126),(R Z7028 u40 40),(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨Z289,Z4416,Z289,Z289⟩,⟨(R (R Z1101 u30 30) u54 54),(R (R Z5784 u106 106) u117 117),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨Z1972,(R Z6634 u40 40),Z1972,Z1972⟩,⟨(R (R (R Z3094 u28 28) u44 44) u64 64),(R Z7178 u28 28),(R (R (R Z3094 u28 28) u44 44) u64 64),(R (R (R Z3094 u28 28) u44 44) u64 64)⟩⟩,⟨⟨Z493,(R (R Z4732 u63 63) u127 127),Z493,Z493⟩,⟨(R u91 Z1378 91),Z6036,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2330,Z6762,Z2330,Z2330⟩,⟨Z3384,Z7377,Z3384,Z3384⟩⟩,⟨⟨Z685,(R (R (R Z5171 u63 63) u84 84) u127 127),Z685,Z685⟩,⟨Z1650,Z6266,Z1650,Z1650⟩,⟨Z2599,Z6882,Z2599,Z2599⟩,⟨Z3635,(R (R Z7557 u40 40) u44 44),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z3935 u106 106),(R (R (R Z7759 u28 28) u40 40) u44 44),(R u1 Z45 1)⟩,⟨Z909,(R (R Z5580 u63 63) u127 127),Z909,Z909⟩,⟨Z1859,(R Z6512 u24 24),Z1859,Z1859⟩,⟨(R (R u56 (R (R (R Z2902 u24 24) u40 40) u54 54) 56) u64 64),Z7079,(R (R u56 (R (R (R Z2902 u24 24) u40 40) u54 54) 56) u64 64),(R (R u56 (R (R (R Z2902 u24 24) u40 40) u54 54) 56) u64 64)⟩⟩,⟨⟨(R u71 Z319 71),(R (R Z4510 u63 63) u127 127),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1119,(R (R (R Z5834 u63 63) u117 117) u127 127),Z1119,Z1119⟩,⟨(R u71 Z2016 71),(R Z6678 u40 40),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u126 (R u121 Z3156 121) 126),(R Z7240 u24 24),(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R u76 Z582 76),(R Z4993 u107 107),(R u76 Z582 76),(R u76 Z582 76)⟩,⟨Z1459,(R Z6082 u40 40),Z1459,Z1459⟩,⟨Z2423,(R Z6795 u24 24),Z2423,Z2423⟩,⟨Z3446,Z7427,Z3446,Z3446⟩⟩,⟨⟨(R u7 Z714 7),(R Z5248 u106 106),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u65 Z1700 65),Z6320,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2643,Z6929,Z2643,Z2643⟩,⟨Z3707,(R Z7594 u28 28),Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4136 u84 84),(R Z7828 u44 44),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u91 Z961 91),(R Z5672 u107 107),(R u91 Z961 91),(R u91 Z961 91)⟩,⟨Z1894,(R Z6548 u28 28),Z1894,Z1894⟩,⟨(R u121 Z2950 121),(R Z7119 u24 24),(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨(R u7 Z336 7),(R Z4614 u107 107),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u71 Z1161 71),Z5954,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R Z2081 u120 120),Z6719,(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨(R u126 Z3209 126),(R Z7274 u44 44),(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R u76 Z598 76),(R Z5066 u84 84),(R u76 Z598 76),(R u76 Z598 76)⟩,⟨(R u126 Z1535 126),Z6144,(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨Z2482,(R Z6831 u24 24),Z2482,Z2482⟩,⟨Z3517,Z7461,Z3517,Z3517⟩⟩,⟨⟨(R u71 Z751 71),(R (R Z5336 u90 90) u117 117),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1744,Z6370,Z1744,Z1744⟩,⟨Z2665,Z6968,Z2665,Z2665⟩,⟨Z3758,(R (R Z7647 u28 28) u40 40),Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4236,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1046,Z5730,Z1046,Z1046⟩,⟨Z1951,Z6580,Z1951,Z1951⟩,⟨(R u62 (R u57 Z2966 57) 62),(R Z7153 u40 40),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R u1 Z401 1),(R Z4680 u117 117),(R u1 Z401 1),(R u1 Z401 1)⟩,⟨(R (R Z1234 u84 84) u120 120),(R Z5992 u28 28),(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,⟨Z2207,Z6741,Z2207,Z2207⟩,⟨Z3328,Z7325,Z3328,Z3328⟩⟩,⟨⟨Z646,(R (R Z5128 u84 84) u106 106),Z646,Z646⟩,⟨(R u91 Z1590 91),Z6202,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R u57 Z2509 57),(R Z6858 u40 40),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3591,(R Z7513 u24 24),Z3591,Z3591⟩⟩,⟨⟨(R u76 Z797 76),(R (R (R (R Z5381 u63 63) u90 90) u106 106) u127 127),(R u76 Z797 76),(R u76 Z797 76)⟩,⟨Z1788,Z6416,Z1788,Z1788⟩,⟨Z2690,(R Z6993 u28 28),Z2690,Z2690⟩,⟨Z3808,(R Z7709 u24 24),Z3808,Z3808⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33077 ok33077)
