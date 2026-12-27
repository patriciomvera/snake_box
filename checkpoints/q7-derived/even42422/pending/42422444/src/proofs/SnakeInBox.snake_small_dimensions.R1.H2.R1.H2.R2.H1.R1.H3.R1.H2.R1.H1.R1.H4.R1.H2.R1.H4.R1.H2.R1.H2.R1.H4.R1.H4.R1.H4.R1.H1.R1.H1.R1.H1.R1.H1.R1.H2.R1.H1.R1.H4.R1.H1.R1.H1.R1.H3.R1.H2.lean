import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H1_R1_H1_R1_H3_R1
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
private def s30224 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 837764092583575563) (lf 90117) (lf 90117)) (node (lf 125905692565667) (lf 136347495596072) (lf 125905692565667) (lf 125905692565667)) (node (lf 114912724082885) (lf 9150611993433217990732) (lf 114912724082885) (lf 114912724082885)) (node (lf 8523817079) (lf 138002266783818) (lf 8523817079) (lf 8523817079))) (node (node (lf 352267) (lf 85772108202012) (lf 352267) (lf 352267)) (node (lf 3154468903) (lf 8412697176895033917484) (lf 3154468903) (lf 3154468903)) (node (lf 8120885333) (lf 8486529217773582450784) (lf 8120885333) (lf 8120885333)) (node (lf 3260681) (lf 828747003226963980) (lf 3260681) (lf 3260681))) (node (node (lf 10134659219) (lf 123155503644756) (lf 10134659219) (lf 10134659219)) (node (lf 9224227824150619963546) (lf 125351439925300) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 7181492323) (lf 134701986709516) (lf 7181492323) (lf 7181492323)) (node (lf 3359035) (lf 909828290133966874) (lf 3359035) (lf 3359035))) (node (node (lf 1279039888305635340) (lf 85770363371548) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 125907840344261) (lf 981890280339488832) (lf 125907840344261) (lf 125907840344261)) (node (lf 7315742821) (lf 12349038624) (lf 7315742821) (lf 7315742821)) (lf 3506539))) (node (node (node (lf 1335435) (lf 136347495333899) (lf 1335435) (lf 1335435)) (node (lf 15503515811) (lf 123152416636968) (lf 15503515811) (lf 15503515811)) (node (lf 8707854109071898083468) (lf 119853881704532) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 1121531563521933496) (lf 999913474338046032) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 95118293049477) (lf 10201415720) (lf 95118293049477) (lf 95118293049477)) (node (lf 97318457409680) (lf 94566456573996) (lf 97318457409680) (lf 97318457409680)) (node (lf 12765696388194831515674) (lf 126452293779558) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 3227925) (lf 7453340366678639755276) (lf 3227925) (lf 3227925))) (node (node (lf 86321931657349) (lf 1026943870544150624) (lf 86321931657349) (lf 86321931657349)) (node (lf 11732417495893935505438) (lf 9150503897146556252218) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 107598678076773038304034852) (lf 1103472078591655956) (lf 107598678076773038304034852) (lf 107598678076773038304034852)) (node (lf 3522881) (lf 882802294994272292) (lf 3522881) (lf 3522881))) (node (node (lf 2080595991) (lf 85770363551772) (lf 2080595991) (lf 2080595991)) (node (lf 15436726472) (lf 1035937872303784008) (lf 15436726472) (lf 15436726472)) (node (lf 1040487) (lf 138001058660388) (lf 1040487) (lf 1040487)) (lf 3473785))) (node (node (node (lf 4630814725) (lf 105560230330379) (lf 4630814725) (lf 4630814725)) (node (lf 102816082665643) (lf 1008900880973856812) (lf 102816082665643) (lf 102816082665643)) (node (lf 5436448841) (lf 136347898544212) (lf 5436448841) (lf 5436448841)) (node (lf 2105581) (lf 101166882029576) (lf 2105581) (lf 2105581))) (node (node (lf 647215) (lf 10201579572) (lf 647215) (lf 647215)) (node (lf 12416606375) (lf 109958276907060) (lf 12416606375) (lf 12416606375)) (node (lf 14832738461) (lf 1130493675550572552) (lf 14832738461) (lf 14832738461)) (node (lf 3178785) (lf 828753600833699860) (lf 3178785) (lf 3178785))) (node (node (lf 101715094462613) (lf 1026906483658653724) (lf 101715094462613) (lf 101715094462613)) (node (lf 141300197744817) (lf 1026922976736215098) (lf 141300197744817) (lf 141300197744817)) (node (lf 16577781927) (lf 137998775877654) (lf 16577781927) (lf 16577781927)) (node (lf 3178833) (lf 909828290939273254) (lf 3178833) (lf 3178833))) (node (node (lf 10625612834976808796176) (lf 5771788328) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 15638077641) (lf 1008916274808094792) (lf 15638077641) (lf 15638077641)) (node (lf 974931) (lf 138001058676774) (lf 974931) (lf 974931)) (lf 85772108652572))) (node (node (node (lf 40134926016521) (lf 119856096428122) (lf 40134926016521) (lf 40134926016521)) (node (lf 97318390292645) (lf 918828889097732140) (lf 97318390292645) (lf 97318390292645)) (node (lf 1008921229187940496) (lf 136347495776342) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 17248821441) (lf 5682263784414951669772) (lf 17248821441) (lf 17248821441))) (node (node (lf 5435957261) (lf 105563317682240) (lf 5435957261) (lf 5435957261)) (node (lf 12953526425) (lf 8456405044) (lf 12953526425) (lf 12953526425)) (node (lf 1843297) (lf 1130525561388253192) (lf 1843297) (lf 1843297)) (node (lf 3195179) (lf 792723704437309462) (lf 3195179) (lf 3195179))) (node (node (lf 102814874558611) (lf 8043645193033766928412) (lf 102814874558611) (lf 102814874558611)) (node (lf 1663171) (lf 8486421113790339317824) (lf 1663171) (lf 1663171)) (node (lf 108807751456828358694338600) (lf 1130494776270176282) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3211615) (lf 1044939578966605886) (lf 3211615) (lf 3211615))) (node (node (lf 15235080355) (lf 109956800512040) (lf 15235080355) (lf 15235080355)) (node (lf 120410416455883) (lf 112157300260940) (lf 120410416455883) (lf 120410416455883)) (node (lf 2023635) (lf 1130531061228175402) (lf 2023635) (lf 2023635)) (lf 837755301926486044)))) (node (node (node (node (lf 155655) (lf 1008900880973791243) (lf 155655) (lf 155655)) (node (lf 1026915284114751620) (lf 125351037157416) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 112713566560397) (lf 112158642618444) (lf 112713566560397) (lf 112713566560397)) (node (lf 8523800663) (lf 138003608961118) (lf 8523800663) (lf 8523800663))) (node (node (lf 1400971) (lf 1026906487148806172) (lf 1400971) (lf 1400971)) (node (lf 385063) (lf 8412724198492798189612) (lf 385063) (lf 385063)) (node (lf 6510256201) (lf 1035951066711900256) (lf 6510256201) (lf 6510256201)) (node (lf 3195149) (lf 765688905285763084) (lf 3195149) (lf 3195149))) (node (node (lf 10403111059) (lf 136349643374676) (lf 10403111059) (lf 10403111059)) (node (lf 12685107373) (lf 126452293746740) (lf 12685107373) (lf 12685107373)) (node (lf 15504023779) (lf 1130507969470382092) (lf 15504023779) (lf 15504023779)) (node (lf 3506491) (lf 8191291202118238208026) (lf 3506491) (lf 3506491))) (node (node (lf 121506572181645) (lf 1116978477548617756) (lf 121506572181645) (lf 121506572181645)) (node (lf 1026932878649893058) (lf 9150611986836148224064) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 893005) (lf 138002265882656) (lf 893005) (lf 893005)) (lf 3408241))) (node (node (node (lf 1597603) (lf 102260353220619) (lf 1597603) (lf 1597603)) (node (lf 57727112241161) (lf 1117018059967332392) (lf 57727112241161) (lf 57727112241161)) (node (lf 663631) (lf 123152416637012) (lf 663631) (lf 663631)) (node (lf 1007723) (lf 792710509358055432) (lf 1007723) (lf 1007723))) (node (node (lf 6346382602072256233604) (lf 918828892184739884) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 1466419) (lf 102261695397940) (lf 1466419) (lf 1466419)) (node (lf 122610245001371) (lf 137998776573974) (lf 122610245001371) (lf 122610245001371)) (node (lf 3227927) (lf 693635708623208468) (lf 3227927) (lf 3227927))) (node (node (lf 83572884127876) (lf 1035953268822163556) (lf 83572884127876) (lf 83572884127876)) (node (lf 12953575611) (lf 1116994970223018042) (lf 12953575611) (lf 12953575611)) (node (lf 9003074085041039229124) (lf 134701986775060) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3227973) (lf 936849888569327652) (lf 3227973) (lf 3227973))) (node (node (lf 6375596055) (lf 918828887084204072) (lf 6375596055) (lf 6375596055)) (node (lf 57729796874309) (lf 981894675970048072) (lf 57729796874309) (lf 57729796874309)) (node (lf 1040431) (lf 1103492970386636836) (lf 1040431) (lf 1040431)) (lf 3375485))) (node (node (node (lf 13221568645) (lf 112155958018059) (lf 13221568645) (lf 13221568645)) (node (lf 783720904639398026) (lf 94566456131628) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 114912858317001) (lf 1117012562409111638) (lf 114912858317001) (lf 114912858317001)) (node (lf 2007261) (lf 936845488643768328) (lf 2007261) (lf 2007261))) (node (node (lf 1433745) (lf 1035930179077980218) (lf 1433745) (lf 1433745)) (node (lf 12416508055) (lf 112155958018100) (lf 12416508055) (lf 12416508055)) (node (lf 69825498701911) (lf 1130496974085505032) (lf 69825498701911) (lf 69825498701911)) (node (lf 3326241) (lf 909823891684802580) (lf 3326241) (lf 3326241))) (node (node (lf 84122707067016) (lf 7084324429206577840156) (lf 84122707067016) (lf 84122707067016)) (node (lf 1153027620231151800) (lf 1035930177333149754) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 8121032807) (lf 1130496975025029142) (lf 8121032807) (lf 8121032807)) (node (lf 3424597) (lf 101166882308138) (lf 3424597) (lf 3424597))) (node (node (lf 1335331) (lf 136347495333928) (lf 1335331) (lf 1335331)) (node (lf 114912455598217) (lf 1026930673317609544) (lf 114912455598217) (lf 114912455598217)) (node (lf 1007667) (lf 1130517866820010022) (lf 1007667) (lf 1007667)) (lf 102264782405643))) (node (node (node (lf 9740205152082650513412) (lf 123153758814219) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 103915728511141) (lf 1008900880974118956) (lf 103915728511141) (lf 103915728511141)) (node (lf 5704933443) (lf 8486511200076538052698) (lf 5704933443) (lf 5704933443)) (node (lf 3219847) (lf 6272559594774731063308) (lf 3219847) (lf 3219847))) (node (node (lf 9731940489) (lf 109961364029512) (lf 9731940489) (lf 9731940489)) (node (lf 136352328261784) (lf 7114244148) (lf 136352328261784) (lf 136352328261784)) (node (lf 6510223393) (lf 666609718919331852) (lf 6510223393) (lf 6510223393)) (node (lf 3375405) (lf 1044931880640380950) (lf 3375405) (lf 3375405))) (node (node (lf 120409073868947) (lf 900805693018800156) (lf 120409073868947) (lf 120409073868947)) (node (lf 15235375299) (lf 105560230494272) (lf 15235375299) (lf 15235375299)) (node (lf 136904835899593) (lf 1130507970409906202) (lf 136904835899593) (lf 136904835899593)) (node (lf 3490145) (lf 936853188446388286) (lf 3490145) (lf 3490145))) (node (node (lf 1351717) (lf 1117002666804314152) (lf 1351717) (lf 1351717)) (node (lf 981897982156300426) (lf 1026932871938097228) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 2056371) (lf 134703329181764) (lf 2056371) (lf 2056371)) (lf 1116978477548142599)))) (node (node (node (node (lf 548883) (lf 105557411659787) (lf 548883) (lf 548883)) (node (lf 56627600613411) (lf 8456421416) (lf 56627600613411) (lf 56627600613411)) (node (lf 130306155323533) (lf 125351037157460) (lf 130306155323533) (lf 130306155323533)) (node (lf 2023655) (lf 1130525565012131902) (lf 2023655) (lf 2023655))) (node (node (lf 42333143932933) (lf 85772108546076) (lf 42333143932933) (lf 42333143932933)) (node (lf 12819243183) (lf 1008900882987483180) (lf 12819243183) (lf 12819243183)) (node (lf 1549304248956272712) (lf 1117015861346893920) (lf 1549304248956272712) (lf 1549304248956272712)) (node (lf 3162383) (lf 828755799320117260) (lf 3162383) (lf 3162383))) (node (node (lf 14161240211) (lf 10201415766) (lf 14161240211) (lf 14161240211)) (node (lf 12684992669) (lf 8043645209526441345082) (lf 12684992669) (lf 12684992669)) (node (lf 15504007331) (lf 1103503963892465676) (lf 15504007331) (lf 15504007331)) (node (lf 3277119) (lf 127555160834080) (lf 3277119) (lf 3277119))) (node (node (lf 990895282651873420) (lf 981870489130188828) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 1026932878448541828) (lf 8043699260418551283784) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 7315497005) (lf 134705073340448) (lf 7315497005) (lf 7315497005)) (lf 3506545))) (node (node (node (lf 1409359877) (lf 102261695397899) (lf 1409359877) (lf 1409359877)) (node (lf 1333122667058069512) (lf 136347495776296) (lf 1333122667058069512) (lf 1333122667058069512)) (node (lf 14027448523) (lf 125351439925332) (lf 14027448523) (lf 14027448523)) (node (lf 2056379) (lf 8191029983444245594120) (lf 2056379) (lf 2056379))) (node (node (lf 7527046286980775231620) (lf 1026915283241828396) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 1466515) (lf 105560230330420) (lf 1466515) (lf 1466515)) (node (lf 9224371956933029609626) (lf 138001460928574) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3162395) (lf 765693303332274196) (lf 3162395) (lf 3162395))) (node (node (lf 1252017190627065862) (lf 136349643374698) (lf 1252017190627065862) (lf 1252017190627065862)) (node (lf 12819325087) (lf 981886980462428218) (lf 12819325087) (lf 12819325087)) (node (lf 9003074085041038983332) (lf 1103492969312894996) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3195211) (lf 8560226089090658467876) (lf 3195211) (lf 3195211))) (node (node (lf 14966579355) (lf 1008900880973791272) (lf 14966579355) (lf 14966579355)) (node (lf 57729259970569) (lf 1117002666804428872) (lf 57729259970569) (lf 57729259970569)) (node (lf 13503584173789402480686) (lf 1103503965503078436) (lf 13503584173789402480686) (lf 13503584173789402480686)) (lf 3473789))) (node (node (node (lf 11074183301) (lf 112158642372619) (lf 11074183301) (lf 11074183301)) (node (lf 1417261) (lf 8412580083304722071596) (lf 1417261) (lf 1417261)) (node (lf 114912724066449) (lf 1117015860944044118) (lf 114912724066449) (lf 114912724066449)) (node (lf 1810621) (lf 936849886690279432) (lf 1810621) (lf 1810621))) (node (node (lf 1695883) (lf 900825488791502912) (lf 1695883) (lf 1695883)) (node (lf 12819161239) (lf 1117004865827602484) (lf 12819161239) (lf 12819161239)) (node (lf 123710025195727) (lf 138001058430984) (lf 123710025195727) (lf 123710025195727)) (node (lf 3227943) (lf 1044936278552674324) (lf 3227943) (lf 3227943))) (node (node (lf 1269787) (lf 981870486713958428) (lf 1269787) (lf 1269787)) (node (lf 1597507) (lf 7527172407557188288576) (lf 1597507) (lf 1597507)) (node (lf 8121032805) (lf 1130514567211335702) (lf 8121032805) (lf 8121032805)) (node (lf 3211609) (lf 936849888971980842) (lf 3211609) (lf 3211609))) (node (node (lf 3422904355) (lf 1035930175722176552) (lf 3422904355) (lf 3422904355)) (node (lf 1663051) (lf 9150620998433449492552) (lf 1663051) (lf 1663051)) (node (lf 111830139851395718072385586) (lf 138000521838634) (lf 111830139851395718072385586) (lf 111830139851395718072385586)) (lf 10201686100))) (node (node (node (lf 83572548509828) (lf 1117018059967332363) (lf 83572548509828) (lf 83572548509828)) (node (lf 130303739076749) (lf 94566456393772) (lf 130303739076749) (lf 130303739076749)) (node (lf 14698569875) (lf 1026940568922259546) (lf 14698569875) (lf 14698569875)) (node (lf 3293443) (lf 7231790286609372577804) (lf 3293443) (lf 3293443))) (node (node (lf 14026940553) (lf 109961364193352) (lf 14026940553) (lf 14026940553)) (node (lf 11585104751532957909018) (lf 1117012562409111604) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 123709958095056) (lf 1130488178260787212) (lf 123709958095056) (lf 123709958095056)) (node (lf 3506477) (lf 101165404782618) (lf 3506477) (lf 3506477))) (node (node (lf 8043618171440365453450) (lf 918820091662532636) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 55531042054213) (lf 1008911876090413120) (lf 55531042054213) (lf 55531042054213)) (node (lf 136355080093896) (lf 1130517866014703642) (lf 136355080093896) (lf 136355080093896)) (node (lf 3424613) (lf 1044946176573243466) (lf 3424613) (lf 3424613))) (node (node (lf 55528357437477) (lf 1117004865827602472) (lf 55528357437477) (lf 55528357437477)) (node (lf 59928820162635) (lf 8265123241897275113548) (lf 59928820162635) (lf 59928820162635)) (node (lf 9224480056518695862450) (lf 138002669371472) (lf 9224480056518695862450) (lf 9224480056518695862450)) (lf 94560953106443)))) (node (node (node (node (lf 1204357) (lf 123154631229492) (lf 1204357) (lf 1204357)) (node (lf 10847144904496058220550) (lf 1117012562409111592) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 8117504253868195217548) (lf 8456421460) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 141303956185273) (lf 1130517869235929162) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 81000834017446539126980612) (lf 10201235496) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 106114751783085) (lf 1026915281496997932) (lf 106114751783085) (lf 106114751783085)) (node (lf 50033349713947) (lf 1117018059967381604) (lf 50033349713947) (lf 50033349713947)) (node (lf 3293455) (lf 1044931879969292300) (lf 3293455) (lf 3293455))) (node (node (lf 46732801122309) (lf 1026940572009267290) (lf 46732801122309) (lf 46732801122309)) (node (lf 69823350956079) (lf 8265042167208377647162) (lf 69823350956079) (lf 69823350956079)) (node (lf 107598678076773038304280644) (lf 693635714730115092) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3408193) (lf 792724804888477732) (lf 3408193) (lf 3408193))) (node (node (lf 2214846491) (lf 9150611967044938924060) (lf 2214846491) (lf 2214846491)) (node (lf 15503843529) (lf 109956934828104) (lf 15503843529) (lf 15503843529)) (node (lf 130307430383788) (lf 134701986906148) (lf 130307430383788) (lf 130307430383788)) (lf 3375481))) (node (node (node (lf 2483134469) (lf 105558753935371) (lf 2483134469) (lf 2483134469)) (node (lf 90067113590792198824411146) (lf 900814488306352172) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 14966972619) (lf 1117019159478976596) (lf 14966972619) (lf 14966972619)) (node (lf 2056429) (lf 792723703497785352) (lf 2056429) (lf 2056429))) (node (node (lf 253963) (lf 125354526933044) (lf 253963) (lf 253963)) (node (lf 1387172460461703204) (lf 109956934729780) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 14832853197) (lf 1130488177992351752) (lf 14832853197) (lf 14832853197)) (node (lf 3375389) (lf 792723704303091732) (lf 3375389) (lf 3375389))) (node (node (lf 10268893331) (lf 85765396955164) (lf 10268893331) (lf 10268893331)) (node (lf 175926223028256) (lf 8486511182484352008250) (lf 175926223028256) (lf 175926223028256)) (node (lf 128108608643239) (lf 1130517865612050452) (lf 128108608643239) (lf 128108608643239)) (node (lf 3440973) (lf 936845490657034278) (lf 3440973) (lf 3440973))) (node (node (lf 999903581552459926) (lf 94566456066088) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 7047028745) (lf 981894677043822664) (lf 7047028745) (lf 7047028745)) (node (lf 958563) (lf 134701986922534) (lf 958563) (lf 958563)) (lf 3383707))) (node (node (node (lf 73735) (lf 7114244107) (lf 73735) (lf 73735)) (node (lf 1351139264859291684) (lf 9150485875051465343020) (lf 1351139264859291684) (lf 1351139264859291684)) (node (lf 8265082710607389065360) (lf 1117018059967332438) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 8523604031) (lf 8560172030501967134728) (lf 8523604031) (lf 8523604031))) (node (node (lf 927837191354318986) (lf 981890282084319296) (lf 927837191354318986) (lf 927837191354318986)) (node (lf 1107989974287270038) (lf 123151745450036) (lf 1107989974287270038) (lf 1107989974287270038)) (node (lf 123160269373598) (lf 1130514566271811592) (lf 123160269373598) (lf 123160269373598)) (node (lf 3408169) (lf 8191291198819703324692) (lf 3408169) (lf 3408169))) (node (node (lf 85232590831888008332066826) (lf 7527109337371195686940) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 1614019) (lf 900825485704495168) (lf 1614019) (lf 1614019)) (node (lf 8121032777) (lf 134700509429786) (lf 8121032777) (lf 8121032777)) (node (lf 3473755) (lf 111063023878218) (lf 3473755) (lf 3473755))) (node (node (lf 12013838499) (lf 981890277923356712) (lf 12013838499) (lf 12013838499)) (node (lf 99739700883462732043010058) (lf 1117002667207360584) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 2007251) (lf 1103496269324222506) (lf 2007251) (lf 2007251)) (lf 85764591550475))) (node (node (node (lf 109961364504713) (lf 8456585227) (lf 109961364504713) (lf 109961364504713)) (node (lf 8707709976289488486540) (lf 94565114232876) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 6376054807) (lf 1035947769519194202) (lf 6376054807) (lf 6376054807)) (node (lf 3383707) (lf 8559955859918876213260) (lf 3383707) (lf 3383707))) (node (node (lf 1812111379) (lf 1026932875427872844) (lf 1812111379) (lf 1812111379)) (node (lf 105015911211163) (lf 123152416636980) (lf 105015911211163) (lf 105015911211163)) (node (lf 140752589652176) (lf 1103473177566429196) (lf 140752589652176) (lf 140752589652176)) (node (lf 3424565) (lf 7010528444612839030810) (lf 3424565) (lf 3424565))) (node (node (lf 18143888236557) (lf 1008892084881096732) (lf 18143888236557) (lf 18143888236557)) (node (lf 97926681115941660810297348) (lf 8412697187890150195264) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7181262891) (lf 137999849668640) (lf 7181262891) (lf 7181262891)) (node (lf 3342697) (lf 8560226106682844512324) (lf 3342697) (lf 3342697))) (node (node (lf 29140078338053) (lf 123151745450024) (lf 29140078338053) (lf 29140078338053)) (node (lf 59928820162573) (lf 1008918473831350348) (lf 59928820162573) (lf 59928820162573)) (node (lf 958549) (lf 127555160989800) (lf 958549) (lf 958549)) (lf 123151745089547))))) (node (node (node (node (node (lf 155653) (lf 864785690750451723) (lf 155653) (lf 155653)) (node (lf 125905692565637) (lf 8456405032) (lf 125905692565637) (lf 125905692565637)) (node (lf 130306155323595) (lf 1026932873683042380) (lf 130306155323595) (lf 130306155323595)) (node (lf 8121147495) (lf 134704134553680) (lf 8121147495) (lf 8121147495))) (node (node (lf 614411) (lf 85772108218396) (lf 614411) (lf 614411)) (node (lf 4228243499) (lf 981879283881033772) (lf 4228243499) (lf 4228243499)) (node (lf 6510272585) (lf 1026943867457142880) (lf 6510272585) (lf 6510272585)) (node (lf 3293449) (lf 7010456379322219577356) (lf 3293449) (lf 3293449))) (node (node (lf 10403094675) (lf 125354526933076) (lf 10403094675) (lf 10403094675)) (node (lf 9224218816401005428890) (lf 1117018059967332404) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 6913024067) (lf 138000521592844) (lf 6913024067) (lf 6913024067)) (node (lf 3391803) (lf 936849887898239002) (lf 3391803) (lf 3391803))) (node (node (lf 1279038238836817932) (lf 981870486714236956) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 112713432342661) (lf 8412724209487914467392) (lf 112713432342661) (lf 112713432342661)) (node (lf 7315742797) (lf 16845832224) (lf 7315742797) (lf 7315742797)) (lf 3539307))) (node (node (node (lf 1597579) (lf 8456142859) (lf 1597579) (lf 1597579)) (node (lf 126455515504802) (lf 1117015860944044072) (lf 126455515504802) (lf 126455515504802)) (node (lf 1695823) (lf 1117012562409111636) (lf 1695823) (lf 1695823)) (node (lf 1153058410180968632) (lf 1130525566220091472) (lf 1153058410180968632) (lf 1153058410180968632))) (node (node (lf 112710479093893) (lf 10201579560) (lf 112710479093893) (lf 112710479093893)) (node (lf 864788446912544912) (lf 1116987274044571692) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 104576584825607806998102042) (lf 1117019159881777254) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 3277077) (lf 8191264172823892541452) (lf 3277077) (lf 3277077))) (node (node (lf 702645114753925252) (lf 123155503726688) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 96114251527134608856825886) (lf 102260353433658) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 128108474425541) (lf 1103473178103300116) (lf 128108474425541) (lf 128108474425541)) (node (lf 3547567) (lf 936845490522816548) (lf 3547567) (lf 3547567))) (node (node (lf 4228112411) (lf 1116978477951549468) (lf 4228112411) (lf 4228112411)) (node (lf 15436726466) (lf 109958277005384) (lf 15436726466) (lf 15436726466)) (node (lf 843855) (lf 1103486373316771876) (lf 843855) (lf 843855)) (lf 3539321))) (node (node (node (lf 9463472261) (lf 105561572507659) (lf 9463472261) (lf 9463472261)) (node (lf 102815948431523) (lf 1026915279751774252) (lf 102815948431523) (lf 102815948431523)) (node (lf 6510223437) (lf 1008926169741606998) (lf 6510223437) (lf 6510223437)) (node (lf 2105565) (lf 855780695350951944) (lf 2105565) (lf 2105565))) (node (node (lf 81605370723245044590002182) (lf 102264782618682) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 12416606359) (lf 1117002666804314164) (lf 12416606359) (lf 12416606359)) (node (lf 1826911) (lf 1103473177297993736) (lf 1826911) (lf 1826911)) (node (lf 3211553) (lf 7674593213570546450452) (lf 3211553) (lf 3211553))) (node (node (lf 101715094462601) (lf 1035913683047612444) (lf 101715094462601) (lf 101715094462601)) (node (lf 106115557171377) (lf 9150611983537613340730) (lf 106115557171377) (lf 106115557171377)) (node (lf 1108013067185963174) (lf 1103472078725873686) (lf 1108013067185963174) (lf 1108013067185963174)) (node (lf 3211601) (lf 936849888703545382) (lf 3211601) (lf 3211601))) (node (node (lf 10625756950164884652048) (lf 123151745187880) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 14027399305) (lf 9150593976835685220424) (lf 14027399305) (lf 14027399305)) (node (lf 974899) (lf 1130507971215212582) (lf 974899) (lf 974899)) (lf 10200875019))) (node (node (node (lf 9740061023700435124228) (lf 119855223881739) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 103915728511147) (lf 9150503889449974857772) (lf 103915728511147) (lf 103915728511147)) (node (lf 1728595) (lf 8456585302) (lf 1728595) (lf 1728595)) (node (lf 141303889002688) (lf 666609712812425228) (lf 141303889002688) (lf 141303889002688))) (node (node (lf 2214731785) (lf 105563317846080) (lf 2214731785) (lf 2214731785)) (node (lf 16711688377) (lf 119852807929908) (lf 16711688377) (lf 16711688377)) (node (lf 6510338129) (lf 1103509461182251016) (lf 6510338129) (lf 6510338129)) (node (lf 3244331) (lf 8560027923010472411158) (lf 3244331) (lf 3244331))) (node (node (lf 120407060603027) (lf 8486367050803601473564) (lf 120407060603027) (lf 120407060603027)) (node (lf 1728707) (lf 9150503900445091135552) (lf 1728707) (lf 1728707)) (node (lf 136904835916005) (lf 1130496975293464602) (lf 136904835916005) (lf 136904835916005)) (node (lf 3277151) (lf 1044949474571255888) (lf 3277151) (lf 3277151))) (node (node (lf 12013887651) (lf 109956934729768) (lf 12013887651) (lf 12013887651)) (node (lf 120410282221763) (lf 1117004865827668044) (lf 120410282221763) (lf 120410282221763)) (node (lf 2023603) (lf 16443179184) (lf 2023603) (lf 2023603)) (lf 85767544340491)))) (node (node (node (node (lf 155659) (lf 1026915279751708683) (lf 155659) (lf 155659)) (node (lf 125355399856260) (lf 126450683002920) (lf 125355399856260) (lf 125355399856260)) (node (lf 130306155323589) (lf 1117004866230616140) (lf 130306155323589) (lf 130306155323589)) (node (lf 7986798679) (lf 1130511271360757822) (lf 7986798679) (lf 7986798679))) (node (node (lf 1663115) (lf 1035913686403563548) (lf 1663115) (lf 1663115)) (node (lf 516143) (lf 8486511174787770613804) (lf 516143) (lf 516143)) (node (lf 8120967253) (lf 1035951068054077536) (lf 8120967253) (lf 8120967253)) (node (lf 3244301) (lf 101164465258508) (lf 3244301) (lf 3244301))) (node (node (lf 12013723795) (lf 10201579604) (lf 12013723795) (lf 12013723795)) (node (lf 12685107357) (lf 136347495776308) (lf 12685107357) (lf 12685107357)) (node (lf 15369789635) (lf 1130514566540247052) (lf 15369789635) (lf 15369789635)) (node (lf 3522875) (lf 96768029392928) (lf 3522875) (lf 3522875))) (node (node (lf 846763051944411276) (lf 85770363387932) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 918844288368394372) (lf 1116998268758081600) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 892973) (lf 114357061681184) (lf 892973) (lf 892973)) (lf 3441009))) (node (node (node (lf 873787397950750852) (lf 981886982677020730) (lf 873787397950750852) (lf 873787397950750852)) (node (lf 57727112224777) (lf 125352782102568) (lf 57727112224777) (lf 57727112224777)) (node (lf 6375989323) (lf 1117015860944044116) (lf 6375989323) (lf 6375989323)) (node (lf 1007707) (lf 792714907404632072) (lf 1007707) (lf 1007707))) (node (node (lf 7526974222789667537028) (lf 94568201224236) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 3959857203) (lf 105558753935412) (lf 3959857203) (lf 3959857203)) (node (lf 120410684874907) (lf 137999045009434) (lf 120410684874907) (lf 120410684874907)) (node (lf 3277079) (lf 6272586620770541846548) (lf 3277079) (lf 3277079))) (node (node (lf 85771907383428) (lf 125354526982244) (lf 85771907383428) (lf 85771907383428)) (node (lf 12953575599) (lf 1008908577555529786) (lf 12953575599) (lf 12953575599)) (node (lf 9003074085041039229092) (lf 96766956363796) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3260741) (lf 999900283352629284) (lf 3260741) (lf 3260741))) (node (node (lf 6375858207) (lf 94563637493800) (lf 6375858207) (lf 6375858207)) (node (lf 44535120437257) (lf 1008916274136924232) (lf 44535120437257) (lf 44535120437257)) (node (lf 8523702375) (lf 1130514568150859812) (lf 8523702375) (lf 8523702375)) (lf 3391869))) (node (node (node (lf 10000375941) (lf 1008918473160097803) (lf 10000375941) (lf 10000375941)) (node (lf 837765199746654346) (lf 7084387488397454164012) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 123709085573325) (lf 119855223881814) (lf 123709085573325) (lf 123709085573325)) (node (lf 2007229) (lf 1044931879700856840) (lf 2007229) (lf 2007229))) (node (node (lf 1695889) (lf 102264782798906) (lf 1695889) (lf 1695889)) (node (lf 16577405095) (lf 1008918473160097844) (lf 16577405095) (lf 16577405095)) (node (lf 69825364451415) (lf 134701986676744) (lf 69825364451415) (lf 69825364451415)) (node (lf 3309861) (lf 936845489449074708) (lf 3309861) (lf 3309861))) (node (node (lf 101165338640532) (lf 8412490002516081475612) (lf 101165338640532) (lf 101165338640532)) (node (lf 1153027620231151792) (lf 1116994970223198266) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 7047274569) (lf 138000521674774) (lf 7047274569) (lf 7047274569)) (node (lf 3490133) (lf 909823893161197610) (lf 3490133) (lf 3490133))) (node (node (lf 2617548835) (lf 8456142888) (lf 2617548835) (lf 2617548835)) (node (lf 128106595131529) (lf 9150611991234194735176) (lf 128106595131529) (lf 128106595131529)) (node (lf 811091) (lf 1103503965637296166) (lf 811091) (lf 811091)) (lf 102264783069242))) (node (node (node (lf 9740205152083120300038) (lf 123154631475296) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 97318390243469) (lf 1026915279752036396) (lf 97318390243469) (lf 97318390243469)) (node (lf 6107619411) (lf 1008926170412744794) (lf 6107619411) (lf 6107619411)) (node (lf 3227907) (lf 792714907673067532) (lf 3227907) (lf 3227907))) (node (node (lf 11879456909) (lf 981894680130830408) (lf 11879456909) (lf 11879456909)) (node (lf 1531963) (lf 136347495612468) (lf 1531963) (lf 1531963)) (node (lf 1585320401457250336) (lf 1130484879725854732) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3391789) (lf 936849887629803542) (lf 3391789) (lf 3391789))) (node (node (lf 6862900449933387776138) (lf 8412616103305648078876) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 1613893) (lf 1116998268757901376) (lf 1613893) (lf 1613893)) (node (lf 136355080093924) (lf 1130511268944838682) (lf 136355080093924) (lf 136355080093924)) (node (lf 3514795) (lf 1044939579503476798) (lf 3514795) (lf 3514795))) (node (node (lf 29139809902627) (lf 112155823800360) (lf 29139809902627) (lf 29139809902627)) (node (lf 981897982089117834) (lf 112157300277324) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 1859795) (lf 138001864065092) (lf 1859795) (lf 1859795)) (lf 1116978477548142603)))) (node (node (node (node (lf 548899) (lf 9328820276) (lf 548899) (lf 548899)) (node (lf 56628003282983) (lf 1008926169741606952) (lf 56628003282983) (lf 56628003282983)) (node (lf 121509793800333) (lf 126450683002964) (lf 121509793800333) (lf 121509793800333)) (node (lf 2039929) (lf 1130531062570352702) (lf 2039929) (lf 2039929))) (node (node (lf 42334217805837) (lf 94568200896552) (lf 42334217805837) (lf 42334217805837)) (node (lf 11745452199) (lf 8486529189186280128556) (lf 11745452199) (lf 11745452199)) (node (lf 1549304248956256328) (lf 1035953265735155812) (lf 1549304248956256328) (lf 1549304248956256328)) (node (lf 3211535) (lf 7010528436916257636364) (lf 3211535) (lf 3211535))) (node (node (lf 1220629) (lf 136349643374678) (lf 1220629) (lf 1220629)) (node (lf 1564735) (lf 8486367067296275890234) (lf 1564735) (lf 1564735)) (node (lf 1035953273856082082) (lf 1130525561656688652) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3309887) (lf 114361557975072) (lf 3309887) (lf 3309887))) (node (node (lf 8117414155484147122316) (lf 1008892085552283676) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 1026932878649892996) (lf 8486421118188385828936) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 15906676941) (lf 138003608223776) (lf 15906676941) (lf 15906676941)) (lf 3359091))) (node (node (node (lf 2483101701) (lf 102263910383674) (lf 2483101701) (lf 2483101701)) (node (lf 1400875) (lf 8456585256) (lf 1400875) (lf 1400875)) (node (lf 1712335) (lf 1117018059967332436) (lf 1712335) (lf 1712335)) (node (lf 1007725) (lf 792718205939564552) (lf 1007725) (lf 1007725))) (node (node (lf 139275) (lf 1035922482496585772) (lf 139275) (lf 139275)) (node (lf 12550824099) (lf 1116998268757737524) (lf 12550824099) (lf 12550824099)) (node (lf 9224362949183415074970) (lf 138003608412254) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3195163) (lf 101165002129428) (lf 3195163) (lf 3195163))) (node (node (lf 10256777031044682629126) (lf 10201579626) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 864796144299262110) (lf 9150566947541339553850) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 1892455) (lf 1130514567077117972) (lf 1892455) (lf 1892455)) (node (lf 3244363) (lf 828755801064947750) (lf 3244363) (lf 3244363))) (node (node (lf 12819095703) (lf 1026915279751708712) (lf 12819095703) (lf 12819095703)) (node (lf 7047094345) (lf 109959619199048) (lf 7047094345) (lf 7047094345)) (node (lf 893009) (lf 1130525563267301412) (lf 893009) (lf 893009)) (lf 3506557))) (node (node (node (lf 13221666949) (lf 119852807913479) (lf 13221666949) (lf 13221666949)) (node (lf 24741897609229) (lf 864785693569187884) (lf 24741897609229) (lf 24741897609229)) (node (lf 123709085556881) (lf 123153758814294) (lf 123709085556881) (lf 123709085556881)) (node (lf 9445858999802391134396) (lf 999900281473581064) (lf 9445858999802391134396) (lf 9445858999802391134396))) (node (node (lf 1433759) (lf 918839887301017664) (lf 1433759) (lf 1433759)) (node (lf 16577454231) (lf 112158642372660) (lf 16577454231) (lf 16577454231)) (node (lf 123710025195679) (lf 1103486371437723656) (lf 123710025195679) (lf 123710025195679)) (node (lf 3260711) (lf 7674701299961603538964) (lf 3260711) (lf 3260711))) (node (node (lf 50029725442067) (lf 1026906483658752028) (lf 50029725442067) (lf 50029725442067)) (node (lf 5033730115) (lf 900825484228100160) (lf 5033730115) (lf 5033730115)) (node (lf 7047258185) (lf 936831193717538838) (lf 7047258185) (lf 7047258185)) (node (lf 3277145) (lf 999900283755282474) (lf 3277145) (lf 3277145))) (node (node (lf 6644129827) (lf 102261695397928) (lf 6644129827) (lf 6644129827)) (node (lf 50032947060803) (lf 1035937873914544200) (lf 50032947060803) (lf 50032947060803)) (node (lf 2023669) (lf 138001058709546) (lf 2023669) (lf 2023669)) (lf 123155503997024))) (node (node (node (lf 900803498022609028) (lf 125352782102539) (lf 900803498022609028) (lf 900803498022609028)) (node (lf 6936768500368374268044) (lf 981879282807259180) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 119860928987282) (lf 9150612001129799385178) (lf 119860928987282) (lf 119860928987282)) (node (lf 3318163) (lf 7453151215494289850380) (lf 3318163) (lf 3318163))) (node (node (lf 14027202705) (lf 109961364357192) (lf 14027202705) (lf 14027202705)) (node (lf 11585104751532957843482) (lf 119855223881780) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 140752589668572) (lf 134699569905676) (lf 140752589668572) (lf 140752589668572)) (node (lf 3522861) (lf 6272640667264605274138) (lf 3522861) (lf 3522861))) (node (node (lf 8043618172539877081226) (lf 918820093004709916) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 55531042086981) (lf 105560230510656) (lf 55531042086981) (lf 55531042086981)) (node (lf 136355080077512) (lf 1130525562596212762) (lf 136355080077512) (lf 136355080077512)) (node (lf 3457381) (lf 999913478834339920) (lf 3457381) (lf 3457381))) (node (node (lf 29139809902597) (lf 112158642372648) (lf 29139809902597) (lf 29139809902597)) (node (lf 44535388921869) (lf 981896876067078220) (lf 44535388921869) (lf 44535388921869)) (node (lf 2007157) (lf 122057602801758) (lf 2007157) (lf 2007157)) (lf 112155286634507)))) (node (node (node (node (lf 1335429) (lf 7113965579) (lf 1335429) (lf 1335429)) (node (lf 10847144907794660253702) (lf 119855223881768) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 8707800064226900869260) (lf 1008926169741606996) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 1153058410315284712) (lf 1130525565817438282) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 112709673787525) (lf 10201251880) (lf 112709673787525) (lf 112709673787525)) (node (lf 106114751766673) (lf 1035922479409578028) (lf 106114751766673) (lf 106114751766673)) (node (lf 12765696389844703002698) (lf 125352782151780) (lf 12765696389844703002698) (lf 12765696389844703002698)) (node (lf 3326223) (lf 909828289194442764) (lf 3326223) (lf 3326223))) (node (node (lf 10182981046450943836164) (lf 1035947771264024666) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 69823350956063) (lf 8412616119798322495546) (lf 69823350956063) (lf 69823350956063)) (node (lf 107598678076773038304280612) (lf 1130488178797658132) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3440961) (lf 828753601907441700) (lf 3440961) (lf 3440961))) (node (node (lf 2214846487) (lf 1026906485403975708) (lf 2214846487) (lf 2214846487)) (node (lf 13826064578) (lf 981894675970031688) (lf 13826064578) (lf 13826064578)) (node (lf 876647) (lf 96768030105636) (lf 876647) (lf 876647)) (lf 3408249))) (node (node (node (lf 4630618117) (lf 105558888153099) (lf 4630618117) (lf 4630618117)) (node (lf 90068884478223274941366282) (lf 918828887084269612) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1827023) (lf 126452293746772) (lf 1827023) (lf 1827023)) (node (lf 2056413) (lf 828752500516749320) (lf 2056413) (lf 2056413))) (node (node (lf 385035) (lf 126454038577204) (lf 385035) (lf 385035)) (node (lf 1387172460461703188) (lf 981894675969933364) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 14832853149) (lf 134699301470216) (lf 14832853149) (lf 14832853149)) (node (lf 3473693) (lf 7674584206371291693076) (lf 3473693) (lf 3473693))) (node (node (lf 10671562903) (lf 900805692213231644) (lf 10671562903) (lf 10671562903)) (node (lf 21475368992) (lf 1008908578226700346) (lf 21475368992) (lf 21475368992)) (node (lf 16577798375) (lf 1130525562193559572) (lf 16577798375) (lf 16577798375)) (node (lf 3457357) (lf 1044931881714122790) (lf 3457357) (lf 3457357))) (node (node (lf 53328528777233) (lf 105557411659816) (lf 53328528777233) (lf 53328528777233)) (node (lf 14027399365) (lf 981894678385999944) (lf 14027399365) (lf 14027399365)) (node (lf 958547) (lf 96768164323366) (lf 958547) (lf 958547)) (lf 3408255))) (node (node (node (lf 188423) (lf 8456421387) (lf 188423) (lf 188423)) (node (lf 1351139264859291660) (lf 918828887621337132) (lf 1351139264859291660) (lf 1351139264859291660)) (node (lf 941365585509941392) (lf 125352782102614) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 14093884496544902398014) (lf 8191291192222633558024) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 1187857) (lf 1008911879848591424) (lf 1187857) (lf 1187857)) (node (lf 1107986675349635222) (lf 125351037141044) (lf 1107986675349635222) (lf 1107986675349635222)) (node (lf 1008928926708908190) (lf 1103496267042521096) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3457321) (lf 8560226080294565445652) (lf 3457321) (lf 3457321))) (node (node (lf 85232590957989897477251082) (lf 8043618171436002656284) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 13624713411) (lf 918839882737614912) (lf 13624713411) (lf 13624713411)) (node (lf 8121032745) (lf 137999044313114) (lf 8121032745) (lf 8121032745)) (node (lf 3490139) (lf 114361558761552) (lf 3490139) (lf 3490139))) (node (node (lf 15235063971) (lf 1026926274868150312) (lf 15235063971) (lf 15235063971)) (node (lf 99740291179273090748661770) (lf 1008918473160163404) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 2007219) (lf 1130517867088445482) (lf 2007219) (lf 2007219)) (lf 774704900767711243))) (node (node (node (lf 1138699) (lf 136347898544139) (lf 1138699) (lf 1138699)) (node (lf 8707709974640019669132) (lf 1116987273641639980) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 12618104422856248672278) (lf 1117012562409242714) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 3178761) (lf 6272568601973985820684) (lf 3178761) (lf 3178761))) (node (node (lf 1812127763) (lf 1035940074682630220) (lf 1812127763) (lf 1812127763)) (node (lf 102816351084699) (lf 1117015860944044084) (lf 102816351084699) (lf 102816351084699)) (node (lf 6913040483) (lf 1130494775330652172) (lf 6913040483) (lf 6913040483)) (node (lf 3473717) (lf 7674611231267590848538) (lf 3473717) (lf 3473717))) (node (node (lf 15944730714125) (lf 1026906483659014172) (lf 15944730714125) (lf 15944730714125)) (node (lf 97926681115943860034904068) (lf 8486484164185122619456) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 109412288167125515646877738) (lf 138000118136864) (lf 109412288167125515646877738) (lf 109412288167125515646877738)) (lf 3359083)) (node (node (lf 55528894341157) (lf 125351037141032) (lf 55528894341157) (lf 55528894341157)) (node (lf 12249124497688531386380) (lf 9150593979034708475980) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 958517) (lf 138004279984232) (lf 958517) (lf 958517)) (lf 7113867275))))) (node (node (node (node (node (lf 286725) (lf 918828887084204043) (lf 286725) (lf 286725)) (node (lf 94569074278532) (lf 119852807929896) (lf 94569074278532) (lf 94569074278532)) (node (lf 114912724082829) (lf 9150621000632472748108) (lf 114912724082829) (lf 114912724082829)) (node (lf 8121147479) (lf 138002669437008) (lf 8121147479) (lf 8121147479))) (node (node (lf 1155211) (lf 981870490875019292) (lf 1155211) (lf 1155211)) (node (lf 385067) (lf 9150566939844758159404) (lf 385067) (lf 385067)) (node (lf 8120967255) (lf 9150612004428334268512) (lf 8120967255) (lf 8120967255)) (node (lf 3326217) (lf 7453178237092054122508) (lf 3326217) (lf 3326217))) (node (node (lf 12013707411) (lf 126454038577236) (lf 12013707411) (lf 12013707411)) (node (lf 9224227823600260169882) (lf 125352782102580) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 6913024035) (lf 134702523580428) (lf 6913024035) (lf 6913024035)) (node (lf 3440955) (lf 7674701303260138422298) (lf 3440955) (lf 3440955))) (node (node (lf 86322065875085) (lf 1008892084881113116) (lf 86322065875085) (lf 86322065875085)) (node (lf 125907571875973) (lf 1008911876761583680) (lf 125907571875973) (lf 125907571875973)) (node (lf 7315742765) (lf 138001460477984) (lf 7315742765) (lf 7315742765)) (lf 3285391))) (node (node (node (lf 1335443) (lf 864793387331960843) (lf 1335443) (lf 1335443)) (node (lf 22542605918217) (lf 123153758814248) (lf 22542605918217) (lf 22542605918217)) (node (lf 5436465227) (lf 119855223881812) (lf 5436465227) (lf 5436465227)) (node (lf 2056315) (lf 1103509466014089296) (lf 2056315) (lf 2056315))) (node (node (lf 112711552835717) (lf 94568200962092) (lf 112711552835717) (lf 112711552835717)) (node (lf 105564995960976) (lf 981886979388424244) (lf 105564995960976) (lf 105564995960976)) (node (lf 122610379350171) (lf 136347898544234) (lf 122610379350171) (lf 122610379350171)) (node (lf 3326229) (lf 8191291194421656813580) (lf 3326229) (lf 3326229))) (node (node (lf 702645114753925252) (lf 1117015863091724384) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 11732696719620923834398) (lf 981886979388637242) (lf 11732696719620923834398) (lf 11732696719620923834398)) (node (lf 128108474179749) (lf 1103475377126588436) (lf 128108474179749) (lf 128108474179749)) (node (lf 3178821) (lf 1044931881579905060) (lf 3178821) (lf 3178821))) (node (node (lf 6375596059) (lf 864785690750451752) (lf 6375596059) (lf 6375596059)) (node (lf 1646665) (lf 1117002666804412488) (lf 1646665) (lf 1646665)) (node (lf 843823) (lf 1130507971080994852) (lf 843823) (lf 843823)) (lf 3187075))) (node (node (node (lf 10000343173) (lf 109956800512007) (lf 10000343173) (lf 10000343173)) (node (lf 102816082649251) (lf 94565113954348) (lf 102816082649251) (lf 102816082649251)) (node (lf 6510223433) (lf 1026940568519524438) (lf 6510223433) (lf 6510223433)) (node (lf 2105533) (lf 882802293115224072) (lf 2105533) (lf 2105533))) (node (node (lf 1187979) (lf 102264782635066) (lf 1187979) (lf 1187979)) (node (lf 12819308711) (lf 109959619084340) (lf 12819308711) (lf 12819308711)) (node (lf 53332690034775) (lf 1130494775062216712) (lf 53332690034775) (lf 53332690034775)) (node (lf 3244321) (lf 792727002838024212) (lf 3244321) (lf 3244321))) (node (node (lf 101715094446217) (lf 1116978477548240924) (lf 101715094446217) (lf 101715094446217)) (node (lf 141300197695665) (lf 1026922978078392378) (lf 141300197695665) (lf 141300197695665)) (node (lf 1908841) (lf 1130493676490096662) (lf 1908841) (lf 1908841)) (node (lf 3244369) (lf 999900283486847014) (lf 3244369) (lf 3244369))) (node (node (lf 10625756967207516225552) (lf 125351036878888) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 15638012041) (lf 1008916276150272072) (lf 15638012041) (lf 15638012041)) (node (lf 1007715) (lf 1130514568285077542) (lf 1007715) (lf 1007715)) (lf 94568200896523))) (node (node (node (lf 9740205138888510980100) (lf 119856096591962) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 97318390292621) (lf 94563772039212) (lf 97318390292621) (lf 97318390292621)) (node (lf 5839167571) (lf 136347898544214) (lf 5839167571) (lf 5839167571)) (node (lf 3187075) (lf 6051198665889813790732) (lf 3187075) (lf 3187075))) (node (node (lf 5435957257) (lf 918844285347528776) (lf 5435957257) (lf 5435957257)) (node (lf 16711622809) (lf 123151745466420) (lf 16711622809) (lf 16711622809)) (node (lf 6510338081) (lf 1130531058946473992) (lf 6510338081) (lf 6510338081)) (node (lf 3260715) (lf 792724803948953622) (lf 3260715) (lf 3260715))) (node (node (lf 120409073885339) (lf 864776897476165660) (lf 120409073885339) (lf 120409073885339)) (node (lf 1859779) (lf 1026926274868314176) (lf 1859779) (lf 1859779)) (node (lf 128108608659657) (lf 138000521707546) (lf 128108608659657) (lf 128108608659657)) (node (lf 3318163) (lf 1044957171152650334) (lf 3318163) (lf 3318163))) (node (node (lf 15235113123) (lf 1008916274136809512) (lf 15235113123) (lf 15235113123)) (node (lf 8043708269824413548682) (lf 112158642438220) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 2056419) (lf 16845832368) (lf 2056419) (lf 2056419)) (lf 981870490002604060)))) (node (node (node (node (lf 286731) (lf 94565113888779) (lf 286731) (lf 286731)) (node (lf 125355869642884) (lf 7114244136) (lf 125355869642884) (lf 125355869642884)) (node (lf 114912724033677) (lf 119852807929940) (lf 114912724033677) (lf 114912724033677)) (node (lf 16712130791) (lf 1130514569895690302) (lf 16712130791) (lf 16712130791))) (node (node (lf 1155085) (lf 85772108382236) (lf 1155085) (lf 1155085)) (node (lf 11879702699) (lf 1008900881645305900) (lf 11879702699) (lf 11879702699)) (node (lf 8120868937) (lf 1117015860944126048) (lf 8120868937) (lf 8120868937)) (node (lf 3260685) (lf 8560027917512914272268) (lf 3260685) (lf 3260685))) (node (node (lf 14161207443) (lf 119856968712278) (lf 14161207443) (lf 14161207443)) (node (lf 12953559213) (lf 8456585268) (lf 12953559213) (lf 12953559213)) (node (lf 15369789603) (lf 1103496267310956556) (lf 15369789603) (lf 15369789603)) (node (lf 3162431) (lf 1044925280483049504) (lf 3162431) (lf 3162431))) (node (node (lf 990878240020267148) (lf 981870487788011548) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 8412634141899923931268) (lf 105561572851776) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7315693645) (lf 138002668584992) (lf 7315693645) (lf 7315693645)) (lf 3457393))) (node (node (node (lf 1089541) (lf 1008908580441292858) (lf 1089541) (lf 1089541)) (node (lf 1333122667058085924) (lf 126450951569448) (lf 1333122667058085924) (lf 1333122667058085924)) (node (lf 647243) (lf 123153758814292) (lf 647243) (lf 647243)) (node (lf 1007675) (lf 7674512142180183867400) (lf 1007675) (lf 1007675))) (node (node (lf 7527046280383705464964) (lf 94568201240620) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 1532083) (lf 981890277923356724) (lf 1532083) (lf 1532083)) (node (lf 9224371956933029675210) (lf 137999716098084) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3293463) (lf 828747003763834900) (lf 3293463) (lf 3293463))) (node (node (lf 85772108734596) (lf 125354527146084) (lf 85772108734596) (lf 85772108734596)) (node (lf 12953575583) (lf 1116994970223034426) (lf 12953575583) (lf 12953575583)) (node (lf 9003056068993060733092) (lf 1130507970007253012) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3342661) (lf 1044936279626416164) (lf 3342661) (lf 3342661))) (node (node (lf 10671579287) (lf 94563771711528) (lf 10671579287) (lf 10671579287)) (node (lf 7047028805) (lf 1026930672914841672) (lf 7047028805) (lf 7047028805)) (node (lf 8523702351) (lf 1103496268921569316) (lf 8523702351) (lf 8523702351)) (lf 3416479))) (node (node (node (lf 11074117765) (lf 1026932871938015243) (lf 11074117765) (lf 11074117765)) (node (lf 837764100167843978) (lf 837764095804915756) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 123709085573321) (lf 1026943867054456918) (lf 123709085573321) (lf 123709085573321)) (node (lf 1941725) (lf 882806691161735176) (lf 1941725) (lf 1941725))) (node (node (lf 1302667) (lf 1116994972370796602) (lf 1302667) (lf 1302667)) (node (lf 16577405079) (lf 1026932871938015284) (lf 16577405079) (lf 16577405079)) (node (lf 105784551419033653416149022) (lf 138000521560072) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3162407) (lf 1044931880506163220) (lf 3162407) (lf 3162407))) (node (node (lf 101165338640520) (lf 9150359765465805717532) (lf 101165338640520) (lf 101165338640520)) (node (lf 1153027620231119024) (lf 102263037968442) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 7047274537) (lf 138001058545686) (lf 7047274537) (lf 7047274537)) (node (lf 3408215) (lf 1044931881982558250) (lf 3408215) (lf 3408215))) (node (node (lf 2885984291) (lf 981886979388424232) (lf 2885984291) (lf 2885984291)) (node (lf 128107132035209) (lf 1026930674659786824) (lf 128107132035209) (lf 128107132035209)) (node (lf 811059) (lf 1130525563401519142) (lf 811059) (lf 811059)) (lf 105563317338123))) (node (node (node (lf 84122371432581) (lf 125351439925259) (lf 84122371432581) (lf 84122371432581)) (node (lf 130304007577741) (lf 94565114216492) (lf 130304007577741) (lf 130304007577741)) (node (lf 5839151171) (lf 9150593986731289870426) (lf 5839151171) (lf 5839151171)) (node (lf 3252619) (lf 828743704692031500) (lf 3252619) (lf 3252619))) (node (node (lf 14026940557) (lf 1008916277895102536) (lf 14026940557) (lf 14026940557)) (node (lf 34638576050203) (lf 8456421428) (lf 34638576050203) (lf 34638576050203)) (node (lf 123710025212113) (lf 1130485979237498892) (lf 123710025212113) (lf 123710025212113)) (node (lf 3440941) (lf 8191291199919214952470) (lf 3440941) (lf 3440941))) (node (node (lf 8043492070650799079562) (lf 9150485866255372320796) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 46734412161093) (lf 105561572671552) (lf 46734412161093) (lf 46734412161093)) (node (lf 128108541542600) (lf 1130514567479771162) (lf 128108541542600) (lf 128108541542600)) (node (lf 3228003) (lf 936856486981271620) (lf 3228003) (lf 3228003))) (node (node (lf 29140078370853) (lf 112155958018088) (lf 29140078370853) (lf 29140078370853)) (node (lf 1679437) (lf 1117004865827684428) (lf 1679437) (lf 1679437)) (node (lf 1859763) (lf 138002266718282) (lf 1859763) (lf 1859763)) (lf 1116978478823964700)))) (node (node (node (node (lf 77978150488493595035746308) (lf 9328836660) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 10846892702916925472774) (lf 1026940568519524392) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 130305886822541) (lf 7114244180) (lf 130305886822541) (lf 130305886822541)) (node (lf 1693419988264583272) (lf 1103509465208782916) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 80999653353768227677749252) (lf 10200973352) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 12819226795) (lf 1026915280154820652) (lf 12819226795) (lf 12819226795)) (node (lf 1794139) (lf 9150621013826612281444) (lf 1794139) (lf 1794139)) (node (lf 3244303) (lf 7453250294686092181516) (lf 3244303) (lf 3244303))) (node (node (lf 46732801122323) (lf 10201579606) (lf 46732801122323) (lf 46732801122323)) (node (lf 35738356244511) (lf 864793390150582330) (lf 35738356244511) (lf 35738356244511)) (node (lf 1876069) (lf 1103509461450686476) (lf 1876069) (lf 1876069)) (node (lf 3350935) (lf 127555697704992) (lf 3350935) (lf 3350935))) (node (node (lf 990895282651824268) (lf 9150593952646429409308) (lf 990895282651824268) (lf 990895282651824268)) (node (lf 13893181635) (lf 9150503904843137646664) (lf 13893181635) (lf 13893181635)) (node (lf 15906676909) (lf 1130494776941264932) (lf 15906676909) (lf 15906676909)) (lf 3539315))) (node (node (node (lf 4630585349) (lf 102263037575179) (lf 4630585349) (lf 4630585349)) (node (lf 58827026571307) (lf 136347898544168) (lf 58827026571307) (lf 58827026571307)) (node (lf 14966989007) (lf 125352782102612) (lf 14966989007) (lf 14966989007)) (node (lf 208915397509228) (lf 828747002958528520) (lf 208915397509228) (lf 208915397509228))) (node (node (lf 385041) (lf 1116987275789402156) (lf 385041) (lf 385041)) (node (lf 12550824083) (lf 918844280247222324) (lf 12550824083) (lf 12550824083)) (node (lf 9224371956382669815962) (lf 1130480481410842632) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3244315) (lf 909808493555613716) (lf 3244315) (lf 3244315))) (node (node (lf 1252047977422446598) (lf 136349643423864) (lf 1252047977422446598) (lf 1252047977422446598)) (node (lf 1581121) (lf 981886981804605498) (lf 1581121) (lf 1581121)) (node (lf 7047274535) (lf 936830094205911060) (lf 7047274535) (lf 7047274535)) (node (lf 3342667) (lf 101166882275366) (lf 3342667) (lf 3342667))) (node (node (lf 14966579351) (lf 94565113888808) (lf 14966579351) (lf 14966579351)) (node (lf 5436416009) (lf 8265123239698251857992) (lf 5436416009) (lf 5436416009)) (node (lf 860241) (lf 1103509463061299236) (lf 860241) (lf 860241)) (lf 3539325))) (node (node (node (lf 13221798021) (lf 7114227723) (lf 13221798021) (lf 13221798021)) (node (lf 59926403964965) (lf 900814489111822380) (lf 59926403964965) (lf 59926403964965)) (node (lf 123709085524113) (lf 1035953265466703958) (lf 123709085524113) (lf 123709085524113)) (node (lf 8523800671) (lf 1044936277747367944) (lf 8523800671) (lf 8523800671))) (node (node (lf 1695903) (lf 105563317502016) (lf 1695903) (lf 1695903)) (node (lf 855785096216887446) (lf 5772050484) (lf 855785096216887446) (lf 855785096216887446)) (node (lf 123160269373646) (lf 1130507969201946632) (lf 123160269373646) (lf 123160269373646)) (node (lf 3309863) (lf 7674728321559367811092) (lf 3309863) (lf 3309863))) (node (node (lf 50031738724379) (lf 85769020932124) (lf 50031738724379) (lf 50031738724379)) (node (lf 5570650179) (lf 8043681241621995257920) (lf 5570650179) (lf 5570650179)) (node (lf 7047258153) (lf 1130517865746268182) (lf 7047258153) (lf 7047258153)) (node (lf 3359067) (lf 1044936280029069354) (lf 3359067) (lf 3359067))) (node (node (lf 11208532131) (lf 1116994970222805032) (lf 11208532131) (lf 11208532131)) (node (lf 58829979623499) (lf 1117002666804592712) (lf 58829979623499) (lf 58829979623499)) (node (lf 2056437) (lf 1130507971483648042) (lf 2056437) (lf 2056437)) (lf 10201415691))) (node (node (node (lf 109960827576452) (lf 136347495776267) (lf 109960827576452) (lf 109960827576452)) (node (lf 8707709976289488486564) (lf 1008900880974135340) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 5704818709) (lf 1026940570264436826) (lf 5704818709) (lf 5704818709)) (node (lf 3449251) (lf 7674512144379207122956) (lf 3449251) (lf 3449251))) (node (node (lf 1204243) (lf 112160387268684) (lf 1204243) (lf 1204243)) (node (lf 11585104749883086422042) (lf 1026943867054456884) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 1153045214564942032) (lf 137998104789004) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3375413) (lf 828753601236353050) (lf 3375413) (lf 3375413))) (node (node (lf 1286173) (lf 9150503880653881835548) (lf 1286173) (lf 1286173)) (node (lf 97926090784102505085681668) (lf 105561572687936) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 59930564976683) (lf 134701180551200) (lf 59930564976683) (lf 59930564976683)) (node (lf 3539301) (lf 1044949475108126800) (lf 3539301) (lf 3539301))) (node (node (lf 55528894308389) (lf 5772050472) (lf 55528894308389) (lf 55528894308389)) (node (lf 42336231399437) (lf 9150566957436944203852) (lf 42336231399437) (lf 42336231399437)) (node (lf 991349) (lf 138003608895582) (lf 991349) (lf 991349)) (lf 9328820264)))) (node (node (node (node (lf 1597573) (lf 9329000500) (lf 1597573) (lf 1597573)) (node (lf 10847144907794593103878) (lf 1026943867054456872) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 8707854109071898132620) (lf 1026940568519524436) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 9445854497302812360888) (lf 1103509465611436106) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 95118293082253) (lf 123155503644712) (lf 95118293082253) (lf 95118293082253)) (node (lf 864788446912544912) (lf 1035922480751755308) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 12765696389844703002650) (lf 1117018060370149476) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 3178773) (lf 936849886958714892) (lf 3178773) (lf 3178773))) (node (node (lf 10182981059645083369476) (lf 119856968843354) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 69823216705583) (lf 900822187169611834) (lf 69823216705583) (lf 69823216705583)) (node (lf 107598678058756990325784612) (lf 81372115107860) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (node (lf 3473729) (lf 101166882258980) (lf 3473729) (lf 3473729))) (node (node (lf 4228128799) (lf 9150620974244193681436) (lf 4228128799) (lf 4228128799)) (node (lf 126457663258818) (lf 1008916274136907848) (lf 126457663258818) (lf 126457663258818)) (node (lf 1040491) (lf 138000521789476) (lf 1040491) (lf 1040491)) (lf 3424633))) (node (node (node (lf 2483200005) (lf 981890277923356683) (lf 2483200005) (lf 2483200005)) (node (lf 90068884532267570048622602) (lf 94563637559340) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 1712209) (lf 136347495776340) (lf 1712209) (lf 1712209)) (node (lf 2056381) (lf 792724803009429512) (lf 2056381) (lf 2056381))) (node (node (lf 385055) (lf 10201415732) (lf 385055) (lf 385055)) (node (lf 11363716796102272647188) (lf 1008916274136809524) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 15101305037) (lf 137997836353544) (lf 15101305037) (lf 15101305037)) (node (lf 3490077) (lf 8560027921910960783380) (lf 3490077) (lf 3490077))) (node (node (lf 86871620378770) (lf 85767544438812) (lf 86871620378770) (lf 86871620378770)) (node (lf 106115691421873) (lf 9150593969139103825978) (lf 106115691421873) (lf 106115691421873)) (node (lf 15638257831) (lf 1103509461987557396) (lf 15638257831) (lf 15638257831)) (node (lf 3490125) (lf 855785095410728998) (lf 3490125) (lf 3490125))) (node (node (lf 53330676293661) (lf 109955995041832) (lf 53330676293661) (lf 53330676293661)) (node (lf 15638012101) (lf 8412724213885960978504) (lf 15638012101) (lf 15638012101)) (node (lf 1007735) (lf 138000521805862) (lf 1007735) (lf 1007735)) (lf 3539327))) (node (node (node (lf 319495) (lf 1008926169741606923) (lf 319495) (lf 319495)) (node (lf 11068532857727317475340) (lf 918828887755554860) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 1008921229322190992) (lf 126450951569494) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 17249018081) (lf 8560226073697495678984) (lf 17249018081) (lf 17249018081))) (node (node (lf 1140957193) (lf 1026926278358106176) (lf 1140957193) (lf 1140957193)) (node (lf 1107989974287171734) (lf 7114227764) (lf 1107989974287171734) (lf 1107989974287171734)) (node (lf 123160269275294) (lf 1130517864806744072) (lf 123160269275294) (lf 123160269275294)) (node (lf 3522857) (lf 6272586621870053474326) (lf 3522857) (lf 3522857))) (node (node (lf 85232590957989897410068490) (lf 837755299711893532) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 14161584323) (lf 8043699256020504772672) (lf 14161584323) (lf 14161584323)) (node (lf 7047028777) (lf 1103472078994309146) (lf 7047028777) (lf 7047028777)) (node (lf 3539291) (lf 122058140155998) (lf 3539291) (lf 3539291))) (node (node (lf 11476983971) (lf 105560230330408) (lf 11476983971) (lf 11476983971)) (node (lf 99740291233317385855918090) (lf 1026932871938080844) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 2056439) (lf 1103503965905731626) (lf 2056439) (lf 2056439)) (lf 85765396856843))) (node (node (node (lf 106507) (lf 136348771008632) (lf 106507) (lf 106507)) (node (lf 8707709976289488437388) (lf 94566456410156) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 6510272597) (lf 119855224012890) (lf 6510272597) (lf 6510272597)) (node (lf 3211529) (lf 7674521151578461880332) (lf 3211529) (lf 3211529))) (node (node (lf 3422740499) (lf 10201251924) (lf 3422740499) (lf 3422740499)) (node (lf 9224227824150620029098) (lf 123153758814260) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 7181475939) (lf 1103475376589717516) (lf 7181475939) (lf 7181475939)) (node (lf 3506485) (lf 8191120065332397817882) (lf 3506485) (lf 3506485))) (node (node (lf 18143888187405) (lf 85769021194268) (lf 18143888187405) (lf 18143888187405)) (node (lf 125907571876035) (lf 981890278997311552) (lf 125907571876035) (lf 125907571876035)) (node (lf 1941613) (lf 16443113504) (lf 1941613) (lf 1941613)) (lf 3441003)) (node (node (lf 55528894275589) (lf 126450682986536) (lf 55528894275589) (lf 55528894275589)) (node (lf 12249124496039062568972) (lf 1008918475173527628) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 2040053) (lf 138001461477438) (lf 2040053) (lf 2040053)) (lf 9329000488))))) (node (node (node (node (node (lf 548869) (lf 94563771711499) (lf 548869) (lf 548869)) (node (lf 125355869642914) (lf 123151745466408) (lf 125355869642914) (lf 125355869642914)) (node (lf 121509793849541) (lf 1117004865827848268) (lf 121509793849541) (lf 121509793849541)) (node (lf 8523800679) (lf 122058139721822) (lf 8523800679) (lf 8523800679))) (node (node (lf 1269899) (lf 1008892088639291420) (lf 1269899) (lf 1269899)) (node (lf 4228243495) (lf 981879285223211052) (lf 4228243495) (lf 4228243495)) (node (lf 8120885321) (lf 1026943868799320160) (lf 8120885321) (lf 8120885321)) (node (lf 3178765) (lf 8191048000041778364428) (lf 3178765) (lf 3178765))) (node (node (lf 14161191059) (lf 10201415764) (lf 14161191059) (lf 14161191059)) (node (lf 12953559227) (lf 126450951569460) (lf 12953559227) (lf 12953559227)) (node (lf 106993846205060452603936802) (lf 138001058463756) (lf 106993846205060452603936802) (lf 106993846205060452603936802)) (node (lf 3473723) (lf 7674755346455666966554) (lf 3473723) (lf 3473723))) (node (node (lf 103914386137229) (lf 1026906483659030556) (lf 103914386137229) (lf 103914386137229)) (node (lf 125907840311429) (lf 1008911878103760960) (lf 125907840311429) (lf 125907840311429)) (node (lf 893029) (lf 138001863180320) (lf 893029) (lf 893029)) (lf 3342703))) (node (node (node (lf 1597587) (lf 918836583665713163) (lf 1597587) (lf 1597587)) (node (lf 57727112241189) (lf 1035953265466703912) (lf 57727112241189) (lf 57727112241189)) (node (lf 6376005711) (lf 1026943867054456916) (lf 6376005711) (lf 6376005711)) (node (lf 1040507) (lf 5460866824533992112136) (lf 1040507) (lf 1040507))) (node (node (lf 112711552966797) (lf 900814493675225132) (lf 112711552966797) (lf 112711552966797)) (node (lf 105564995944592) (lf 1008908577555300404) (lf 105564995944592) (lf 105564995944592)) (node (lf 122610245066907) (lf 137998105485324) (lf 122610245066907) (lf 122610245066907)) (node (lf 3162391) (lf 7674521155976508391444) (lf 3162391) (lf 3162391))) (node (node (lf 85772108734610) (lf 123155503890528) (lf 85772108734610) (lf 85772108734610)) (node (lf 11732696719070832476190) (lf 1008908577555513402) (lf 11732696719070832476190) (lf 11732696719070832476190)) (node (lf 130307497435301) (lf 1130496974890811412) (lf 130307497435301) (lf 130307497435301)) (node (lf 3195205) (lf 855785095276511268) (lf 3195205) (lf 3195205))) (node (node (lf 4228112407) (lf 900814488306286632) (lf 4228112407) (lf 4228112407)) (node (lf 5436416069) (lf 109959619182664) (lf 5436416069) (lf 5436416069)) (node (lf 1040463) (lf 1103489671851704356) (lf 1040463) (lf 1040463)) (lf 3219847))) (node (node (node (lf 11074084997) (lf 109959619084299) (lf 11074084997) (lf 11074084997)) (node (lf 6862972516324592599178) (lf 1116987273641361452) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 101553310987325458780586000) (lf 119853881704534) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 2007277) (lf 909823890879496200) (lf 2007277) (lf 2007277))) (node (node (lf 1302673) (lf 1008908581313708090) (lf 1302673) (lf 1302673)) (node (lf 12819308695) (lf 112155823800372) (lf 12819308695) (lf 12819308695)) (node (lf 69825498701915) (lf 1103475376321282056) (lf 69825498701915) (lf 69825498701915)) (node (lf 3277089) (lf 7674611227969055965204) (lf 3277089) (lf 3277089))) (node (node (lf 828746454143238280) (lf 774704901304713244) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 869299194305118384) (lf 1035930175990972474) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 7047274597) (lf 1130494776001740822) (lf 7047274597) (lf 7047274597)) (node (lf 3342673) (lf 1044936279760633894) (lf 3342673) (lf 3342673))) (node (node (lf 10625756967207516209168) (lf 7113965608) (lf 10625756967207516209168) (lf 10625756967207516209168)) (node (lf 128107132035269) (lf 8486529204579442917448) (lf 128107132035269) (lf 128107132035269)) (node (lf 1007699) (lf 1103496269055787046) (lf 1007699) (lf 1007699)) (lf 10201686068))) (node (node (node (lf 79791760605864921497911300) (lf 123152416636939) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 95119232770189) (lf 981879282807242796) (lf 95119232770189) (lf 95119232770189)) (node (lf 6107603027) (lf 8412724223781565628506) (lf 6107603027) (lf 6107603027)) (node (lf 3195139) (lf 6124985642184786214924) (lf 3195139) (lf 3195139))) (node (node (lf 5436088337) (lf 109961364013128) (lf 5436088337) (lf 5436088337)) (node (lf 136902151184537) (lf 125351037157428) (lf 136902151184537) (lf 136902151184537)) (node (lf 53332689952801) (lf 1103463281961631756) (lf 53332689952801) (lf 53332689952801)) (node (lf 3309867) (lf 828753600967917590) (lf 3309867) (lf 3309867))) (node (node (lf 120409073901723) (lf 9150449837458353291292) (lf 120409073901723) (lf 120409073901723)) (node (lf 14161633475) (lf 1035933474257272896) (lf 14161633475) (lf 14161633475)) (node (lf 136904835915977) (lf 138001058578458) (lf 136904835915977) (lf 136904835915977)) (node (lf 3408225) (lf 909831590682116158) (lf 3408225) (lf 3408225))) (node (node (lf 8338730055520019054755) (lf 1026930672914726952) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 927853687049044106) (lf 1008918473160179788) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 2056403) (lf 138001461411902) (lf 2056403) (lf 2056403)) (lf 85769020735499)))) (node (node (node (node (lf 286739) (lf 94566456066059) (lf 286739) (lf 286739)) (node (lf 1368103) (lf 136347495612456) (lf 1368103) (lf 1368103)) (node (lf 121510062301325) (lf 123151745466452) (lf 121510062301325) (lf 121510062301325)) (node (lf 2040055) (lf 1130517868430622782) (lf 2040055) (lf 2040055))) (node (node (lf 24740957888517) (lf 1116978479696379932) (lf 24740957888517) (lf 24740957888517)) (node (lf 11879702695) (lf 9150593961442522431532) (lf 11879702695) (lf 11879702695)) (node (lf 8120967241) (lf 123153758896224) (lf 8120967241) (lf 8120967241)) (node (lf 3326221) (lf 828753600296828940) (lf 3326221) (lf 3326221))) (node (node (lf 12013756563) (lf 123155503644758) (lf 12013756563) (lf 12013756563)) (node (lf 12953559197) (lf 136347898544180) (lf 12953559197) (lf 12953559197)) (node (lf 15504007363) (lf 1130517865075179532) (lf 15504007363) (lf 15504007363)) (node (lf 3244351) (lf 101166210138144) (lf 3244351) (lf 3244351))) (node (node (lf 990895282651873428) (lf 9150566931048665137180) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 1026930679425286276) (lf 1116998269160849472) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 7315693613) (lf 122053643190304) (lf 7315693613) (lf 7315693613)) (lf 3482023))) (node (node (node (lf 872488965) (lf 102261695397895) (lf 872488965) (lf 872488965)) (node (lf 1333122667058085896) (lf 1117019159478976552) (lf 1333122667058085896) (lf 1333122667058085896)) (node (lf 778319) (lf 1035953265466703956) (lf 778319) (lf 778319)) (node (lf 2056411) (lf 792716006916276232) (lf 2056411) (lf 2056411))) (node (node (lf 7527046286980976582794) (lf 981879286968041516) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 1466531) (lf 1026926274868150324) (lf 1466531) (lf 1466531)) (node (lf 9224371956933029675162) (lf 16845766773) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3326231) (lf 7674539170375017906196) (lf 3326231) (lf 3326231))) (node (node (lf 1237015) (lf 126454038773862) (lf 1237015) (lf 1237015)) (node (lf 12819325103) (lf 8412697184591615311930) (lf 12819325103) (lf 12819325103)) (node (lf 9003074083391570215076) (lf 1103489670777962516) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3162443) (lf 8560199067492894195748) (lf 3162443) (lf 3162443))) (node (node (lf 12819095707) (lf 981879282806915112) (lf 12819095707) (lf 12819095707)) (node (lf 4899512329) (lf 109958277021768) (lf 4899512329) (lf 4899512329)) (node (lf 8523669583) (lf 1130517866685792292) (lf 8523669583) (lf 8523669583)) (lf 3441021))) (node (node (node (lf 13221601413) (lf 112157300195339) (lf 13221601413) (lf 13221601413)) (node (lf 837765199679471754) (lf 9150422824656682041388) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 123709085556937) (lf 123152416637014) (lf 123709085556937) (lf 123709085556937)) (node (lf 1941693) (lf 909828288926007304) (lf 1941693) (lf 1941693))) (node (node (lf 1433739) (lf 102264782962746) (lf 1433739) (lf 1433739)) (node (lf 12819259543) (lf 112157300195380) (lf 12819259543) (lf 12819259543)) (node (lf 105785658228184424664121374) (lf 134702523547656) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3211559) (lf 936849887495585812) (lf 3211559) (lf 3211559))) (node (node (lf 101165338624136) (lf 85767544537116) (lf 101165338624136) (lf 101165338624136)) (node (lf 1153027620096901296) (lf 1116994970625966138) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 66527500754985) (lf 1130507970141470742) (lf 66527500754985) (lf 66527500754985)) (node (lf 3178841) (lf 909828291207708714) (lf 3178841) (lf 3178841))) (node (node (lf 2886000675) (lf 1008908577555300392) (lf 2886000675) (lf 2886000675)) (node (lf 1044949476249731208) (lf 1035937872572366920) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 679987) (lf 134701986955306) (lf 679987) (lf 679987)) (lf 105563317952576))) (node (node (node (lf 110511187370117) (lf 1117018059967332359) (lf 110511187370117) (lf 110511187370117)) (node (lf 103915460010125) (lf 1116987273641623596) (lf 103915460010125) (lf 103915460010125)) (node (lf 14698569923) (lf 1008926171754922074) (lf 14698569923) (lf 14698569923)) (node (lf 3260675) (lf 7010429357724455305228) (lf 3260675) (lf 3260675))) (node (node (lf 11879456905) (lf 1026930676404617288) (lf 11879456905) (lf 11879456905)) (node (lf 32439015923739) (lf 119853881704500) (lf 32439015923739) (lf 32439015923739)) (node (lf 141302345490641) (lf 1103466580496564236) (lf 141302345490641) (lf 141302345490641)) (node (lf 3457325) (lf 765696601867157530) (lf 3457325) (lf 3457325))) (node (node (lf 8043618172539944263818) (lf 918820091528314908) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 55530505183301) (lf 981890277923536960) (lf 55530505183301) (lf 55530505183301)) (node (lf 1117020816129425608) (lf 936833392740794394) (lf 1117020816129425608) (lf 1117020816129425608)) (node (lf 3391845) (lf 1044942878038360132) (lf 3391845) (lf 3391845))) (node (node (lf 24741763391493) (lf 1035940071326973992) (lf 24741763391493) (lf 24741763391493)) (node (lf 44535388921925) (lf 112158642454604) (lf 44535388921925) (lf 44535388921925)) (node (lf 1728691) (lf 134704134488144) (lf 1728691) (lf 1728691)) (lf 85770362912779)))) (node (node (node (node (lf 1138821) (lf 119852807651339) (lf 1138821) (lf 1138821)) (node (lf 88859811084653856798556166) (lf 119853881704488) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 8707854109071898132676) (lf 136347495612500) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 141303956300009) (lf 1103496271471706186) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 81000833945388945089052676) (lf 109961363914792) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 12819226791) (lf 9150611975841031946284) (lf 12819226791) (lf 12819226791)) (node (lf 52232909840411) (lf 1035953267077333092) (lf 52232909840411) (lf 52232909840411)) (node (lf 3260687) (lf 8191120057635816423436) (lf 3260687) (lf 3260687))) (node (node (lf 46732801187861) (lf 1008926173499752538) (lf 46732801187861) (lf 46732801187861)) (node (lf 69823350956091) (lf 900822185693216826) (lf 69823350956091) (lf 69823350956091)) (node (lf 57731139018789) (lf 1130485979774369812) (lf 57731139018789) (lf 57731139018789)) (node (lf 3375425) (lf 1044949469739221024) (lf 3375425) (lf 3375425))) (node (node (lf 1302559) (lf 1008892086894460956) (lf 1302559) (lf 1302559)) (node (lf 15503794371) (lf 918844283602698312) (lf 15503794371) (lf 15503794371)) (node (lf 15906480301) (lf 1130496975964553252) (lf 15906480301) (lf 15906480301)) (lf 3252619))) (node (node (node (lf 1409392645) (lf 918839882200645643) (lf 1409392645) (lf 1409392645)) (node (lf 58827831877675) (lf 864785690750517292) (lf 58827831877675) (lf 58827831877675)) (node (lf 1695947) (lf 126450951569492) (lf 1695947) (lf 1695947)) (node (lf 2105595) (lf 8191047997842755108872) (lf 2105595) (lf 2105595))) (node (node (lf 647185) (lf 119856968712244) (lf 647185) (lf 647185)) (node (lf 29140480991253) (lf 109956800512052) (lf 29140480991253) (lf 29140480991253)) (node (lf 15101305051) (lf 1130485978969063432) (lf 15101305051) (lf 15101305051)) (node (lf 3277083) (lf 936830091722489876) (lf 3277083) (lf 3277083))) (node (node (lf 10256777031044682629126) (lf 774704900767809564) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 21475369022) (lf 8412724206189379584058) (lf 21475369022) (lf 21475369022)) (node (lf 15638257891) (lf 936830094608564244) (lf 15638257891) (lf 15638257891)) (node (lf 3375437) (lf 855780697364217894) (lf 3375437) (lf 3375437))) (node (node (lf 14966841503) (lf 1116987273641295912) (lf 14966841503) (lf 14966841503)) (node (lf 57729796874249) (lf 8412697192288196706376) (lf 57729796874249) (lf 57729796874249)) (node (lf 202317388120144) (lf 1130496976098770982) (lf 202317388120144) (lf 202317388120144)) (lf 3359103))) (node (node (node (lf 7231862348606289805445) (lf 8456405003) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 1351104630041640972) (lf 8265042159511796252716) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 1008921229322191048) (lf 125351439925334) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 8523800639) (lf 7674728314962298044424) (lf 8523800639) (lf 8523800639))) (node (node (lf 1695919) (lf 105563317518400) (lf 1695919) (lf 1695919)) (node (lf 1107989974287270054) (lf 119852807913524) (lf 1107989974287270054) (lf 1107989974287270054)) (node (lf 1008928926708908190) (lf 1103489669972656136) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3326247) (lf 7674755343157132083220) (lf 3326247) (lf 3326247))) (node (node (lf 85231410240267290920763402) (lf 1116978477548339228) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 6644392003) (lf 8412616123096857378880) (lf 6644392003) (lf 6644392003)) (node (lf 66527500738601) (lf 1130525562327777302) (lf 66527500738601) (lf 66527500738601)) (node (lf 3391835) (lf 107764488994884) (lf 3391835) (lf 3391835))) (node (node (lf 11476967587) (lf 105558753935400) (lf 11476967587) (lf 11476967587)) (node (lf 58829979607107) (lf 109959619362888) (lf 58829979607107) (lf 58829979607107)) (node (lf 2007267) (lf 1130514568553513002) (lf 2007267) (lf 2007267)) (lf 10201579531))) (node (node (node (lf 109961364447364) (lf 136348770959466) (lf 109961364447364) (lf 109961364447364)) (node (lf 8707655931444491223180) (lf 1026915279752052780) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 12544308434414017740820) (lf 1035947768177016922) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 3482023) (lf 8191020978444014092300) (lf 3482023) (lf 3482023))) (node (node (lf 1543675923) (lf 981896879154085964) (lf 1543675923) (lf 1543675923)) (node (lf 105015911276699) (lf 1035951066443415604) (lf 105015911276699) (lf 105015911276699)) (node (lf 140752589668560) (lf 1103472078054785036) (lf 140752589668560) (lf 140752589668560)) (node (lf 3391797) (lf 828755800259641370) (lf 3391797) (lf 3391797))) (node (node (lf 18143888236565) (lf 85767679016988) (lf 18143888236565) (lf 18143888236565)) (node (lf 97926681079912863791333380) (lf 8265123235300205346880) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7181459531) (lf 137999715434528) (lf 7181459531) (lf 7181459531)) (node (lf 3178857) (lf 1044957171689521246) (lf 3178857) (lf 3178857))) (node (node (lf 55528088969221) (lf 119852807913512) (lf 55528088969221) (lf 55528088969221)) (node (lf 44535388872717) (lf 981896877409255500) (lf 44535388872717) (lf 44535388872717)) (node (lf 958565) (lf 134705745100904) (lf 958565) (lf 958565)) (lf 9328836648)))) (node (node (node (node (lf 1204363) (lf 136347495333895) (lf 1204363) (lf 1204363)) (node (lf 11745419427) (lf 1035951066443415592) (lf 11745419427) (lf 11745419427)) (node (lf 8707854107422429315212) (lf 1035947767908483156) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1153058410315284664) (lf 1130531063375659082) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 112710479126669) (lf 125354526933032) (lf 112710479126669) (lf 112710479126669)) (node (lf 105564995961004) (lf 1116987273641803820) (lf 105564995961004) (lf 105564995961004)) (node (lf 12765696389844702937114) (lf 1117019159479009382) (lf 12765696389844702937114) (lf 12765696389844702937114)) (node (lf 3195157) (lf 1044936278015803404) (lf 3195157) (lf 3195157))) (node (node (lf 86321931657363) (lf 119856969007194) (lf 86321931657363) (lf 86321931657363)) (node (lf 69823216705567) (lf 918836585679126586) (lf 69823216705567) (lf 69823216705567)) (node (lf 107598678076771388835266596) (lf 137998641659924) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3506497) (lf 855780697230000164) (lf 3506497) (lf 3506497))) (node (node (lf 6375612447) (lf 1116978477548781596) (lf 6375612447) (lf 6375612447)) (node (lf 15436677314) (lf 1026930672914825288) (lf 15436677314) (lf 15436677314)) (node (lf 876623) (lf 134702523777060) (lf 876623) (lf 876623)) (lf 3449251))) (node (node (node (lf 4630683653) (lf 1008911876090232843) (lf 4630683653) (lf 4630683653)) (node (lf 90068884532267569981440010) (lf 94563771777068) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 53331750395977) (lf 8456585300) (lf 53331750395977) (lf 53331750395977)) (node (lf 2105589) (lf 828753600028393480) (lf 2105589) (lf 2105589))) (node (node (lf 647199) (lf 136349643374644) (lf 647199) (lf 647199)) (node (lf 1387172460461588500) (lf 1026930672914726964) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 15101304989) (lf 1103472077786349576) (lf 15101304989) (lf 15101304989)) (node (lf 3522845) (lf 792724803814735892) (lf 3522845) (lf 3522845))) (node (node (lf 84122774184073) (lf 85767678656540) (lf 84122774184073) (lf 84122774184073)) (node (lf 106115691389105) (lf 1008908579568877626) (lf 106115691389105) (lf 106115691389105)) (node (lf 15504007335) (lf 1130488178931875862) (lf 15504007335) (lf 15504007335)) (node (lf 3539277) (lf 882806693175001126) (lf 3539277) (lf 3539277))) (node (node (lf 53330676293649) (lf 5637570600) (lf 53330676293649) (lf 53330676293649)) (node (lf 13490495625) (lf 8486511190180933402696) (lf 13490495625) (lf 13490495625)) (node (lf 974947) (lf 134702523793446) (lf 974947) (lf 974947)) (lf 85771235328007))) (node (node (node (lf 1122313) (lf 119853881704459) (lf 1122313) (lf 1122313)) (node (lf 1351139264859242508) (lf 8265060173910305767468) (lf 1351139264859242508) (lf 1351139264859242508)) (node (lf 1008921229322158224) (lf 126452293746774) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 17249018049) (lf 5534689831825006821388) (lf 17249018049) (lf 17249018049))) (node (node (lf 2214731789) (lf 1035933477612863552) (lf 2214731789) (lf 2214731789)) (node (lf 1107989973884518550) (lf 136347495596084) (lf 1107989973884518550) (lf 1107989973884518550)) (node (lf 122610177917086) (lf 1103503963624030216) (lf 122610177917086) (lf 122610177917086)) (node (lf 3162411) (lf 7674539171474529533974) (lf 3162411) (lf 3162411))) (node (node (lf 102815008792731) (lf 9150422815860589019164) (lf 102815008792731) (lf 102815008792731)) (node (lf 15235326147) (lf 8412634137495366893632) (lf 15235326147) (lf 15235326147)) (node (lf 66527500509225) (lf 1130493676758532122) (lf 66527500509225) (lf 66527500509225)) (node (lf 3162463) (lf 127555698294888) (lf 3162463) (lf 3162463))) (node (node (lf 12013854883) (lf 1116998268757737512) (lf 12013854883) (lf 12013854883)) (node (lf 99740291233317385788735498) (lf 1035940071327039564) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 2023651) (lf 1130525563669954602) (lf 2023651) (lf 2023651)) (lf 85771235524636))) (node (node (node (lf 221195) (lf 864776900563173404) (lf 221195) (lf 221195)) (node (lf 1433647) (lf 8265123224305089069100) (lf 1433647) (lf 1433647)) (node (lf 5839167561) (lf 1117012562812010586) (lf 5839167561) (lf 5839167561)) (node (lf 3227913) (lf 6272586616372495335436) (lf 3227913) (lf 3227913))) (node (node (lf 5570224147) (lf 119856968712276) (lf 5570224147) (lf 5570224147)) (node (lf 9224227824150620029082) (lf 1035953265466703924) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 6778806307) (lf 1130496974353940492) (lf 6778806307) (lf 6778806307)) (node (lf 3522869) (lf 936845489851727898) (lf 3522869) (lf 3522869))) (node (node (lf 1279039888305635348) (lf 1116978477548601372) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 125907840311491) (lf 9150566950839874437184) (lf 125907840311491) (lf 125907840311491)) (node (lf 893035) (lf 16845766688) (lf 893035) (lf 893035)) (lf 3457387)) (node (node (lf 88255274378863047984037892) (lf 7114227752) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 12249124497688531337228) (lf 1026932872340865100) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 2007269) (lf 134703329247300) (lf 2007269) (lf 2007269)) (lf 8456044555))))))
set_option maxRecDepth 524288 in
private def p30224 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x812881c4e508f2130c2798c4ea20309ac0ca50ff8f761d5e3d68756a1fb18bc499891d0996244287dc79f0f391a6634c80c293bb35a483b8d4e938f18c44e98a330c7a18dc4e38313062e27741a482e1114143e683b8d66938f18c44e9862f142e28cc3128a0d0c12132c32d87bb0f5a1c0c4e350f78bf643d615582baa1e7093c6ea4a538c622934550831714a543c62f485dd05bd43be19f8d66a1db0bc4800c33720021c02875c6090992196a874c2ab0571439e2168e0ca1cb021c318824d049600940699014a0ef06b483b50e1810e18bc31890e0a1c7021c3178631005e00c46848d2d21c3040c0c28170938f0bc415589c68d3f1a7c3d3867ca1bf358c2bc8d6c9f633ec465c50dd885642c286dc0e916914366081903aa1af0754102501d818e033480e50d5a1aa435c675817719e1435e0be81791a35435668f8d5b02f633d2869c63121a542be2fd90aea1a70b8419950d19b12066c6a850af855642ba852d0a51a7e06646a050cf832e35ec0cc819b1ac641dc6a450cd826203ec07b8d1a8b5f017434b86d3018616bc10e50cb8476432606190410dc11b7e3d286dea18f03a403850c58c5e3f9470c80f121870f0c03c50c18c5e3f946eb50bf8f2e1b4285ec1311a9142ee0a18070a1731b1485bc7970cfd4206318807b00fe02046b08db7035e420285ac05b026142ce317842d21633f946e2413780b6030c8328136a15703d407d90aaa15f0ae47fe82f0a15b1ee438050aba0763582854c62f1fc9429e8068614a14b066c0d08d5aa1471e9c3444f978ba218d47cb87928cf319e432d50a18bea19e4807509fa12a388a84ec5a12137166c63e5099809a02a284bc7a70dc1418e83186d0a10f0174843509588764212849c19902f2030c04b90918d221e943434b49810a010c0544b478c622d242ce8b46a11f18f431d908d00e604fc0c7508d8c7a18ec0218045032540b6218902ca1171a5406150898392093a843c1cf042d40b6042862f2059421631784dea10718c403f80811aca3744840d015052a41fe012824ea0fb0a54127420d8332066c6b2820d1a9541ee317842d20f33f946f65077810e083283ac6a9026141ce07d9068a0e3018c00181309f7b011c7de506f808a01c2836c08b08620362835d065018541a683080c2a0cf1e5c35448a38b3a228a832c6a920c71e5c34a50618d2e3f6c098505f8af2354282ec07f0102358a82dc04d040907de3d286a683df07bc0fb81f31485199602d8664a0b3016c01980e320af018c80fc0c3203e19ea82ac2c51ba51ade3c286b6a0a70b146f250518c620774127504f866a0702826c1f5189940ce81580c28d9b40cc366504b834204c2824c7a50d99411e3d386b2a08b09f4821c1d7049d41063d38692a07f1b040e1502ba0561a6281ec6310666036419a84230382030c80f86c08cdb18c43178669810e05ba332c0fb01861a4434986950cca19a433686c10d661aa40e18159098a04ca81dc1af202940e635587850da540de0988063206b1a9c819c7a50cf540c6361902f8f4e1a7a816c40507d13f260458fc8a0570854339c6730da940a60218070a04f03ac15050218daa030c3398698841b18c43179020840f081c00d820ca04b021c8105023839e0852810c10902e5407e3d28690a03b012c054478d83aa088a33bc6770f19406e31c85e50baa011c024852ea0330d641cf5017803a00a410247b780923eb233cc7b70cf21ea63d48634a02b18c43179013810e05ca808c43b09bd3ff67fe870083bf077c0f085f0813f027c210500f8c023ffa806c79b20171eb437b46758f3a19d4804c71b066d401e06b84dc8ecf18d427587670f55401630785fd0cbe0b8c30f500383b600aa800c6790e2d1d9e3d687669fff189c32d46f98df20ce433a871a9ffb1ee437a4ffb85763f3e31a8fcf0df11d263cf87488eab1d543dc86b89ff31ee43aa4ff78c620bfc18082b304913fd63cf86f89fe713047f8c09f03213fbe187865288c30a4c124445788ae032c2304fed8032009c1c541d983b2075c7f04feb85fe3f8404481d7052a09227f4c0ef00e13f9e1b08fb49fcb022c21b836107d53f8e2a385511809188e32e8622860718c418483029fc318c4181470d8f4a1c327efc5f10a7e0e8a7eec30d0ca53f6e3c286aa9fb30e7429bc5370a7617c27ebc0d100553f562c38fd38bee14847e8c6350ee23f3e3cf87ae83b707640ed85f09f9b10dc1cd4fcb811633847e4c43907d53f1e30d860d07453f1632f86229f8718343104fc1804e04aa3afc7a50ebd3efe25e84209f7b0f3403a4fbb8bfa188a7dcc0ef00e90f2e1e580749f6f1e943a04fb5811610dc1f244ef8c6e18ec27c44ed89de13b43294fb3886a117c06384da9f63336424b8ce09f4f022c1ad8fa69f5f10cc1dd84d986b20e7226ac4d901aa13527d1c4331f453eb607883c900e93eae21983c307393ea607883c900e53e9e200843107c93e9621983c307353e8e1e1845e9f4318d419b87ab0f5a1c627cfc4c10622194a7cec4c10ca53e6e31583d50b06126c7ccc6350eaa3e5e3dc87a89f2b07741234f938bea185428d8f918f361dbe3d6876e9f1f09647c6c6350dde1e3c3d84f8b8b2e3e2625e86529f0f18ac1ea84a09f0b113422a80d89f071ee43db4f81822205b27bfc58b0b6d3df631584c508d6126a7bdc58b04b1) (ReplayFast.packedGroup 6 0x8b2465c5f52105141e4aa90770f46021c02f863d0bd2177431c80ff028e232c16f87010a0e09ea465c63d0c7206bc8698295052209d23d1c65b12aa017c3d180ff028e0b8446581af21a60a446ce48cba0ee17a42ee82df1b3a2236043863d0c7618bc318828f053a031c075816f0fab405408181948f4725543ca82050f3b41dc2f485dd004a075481d82de8f2b021c31e863b0c5e18c400c8051009a442232dc2550dea17d44e3822b12aa017c31890830f3a1e7c38d80ff0cb6051c1708aa915621db618b83368def0a3412746f592aa017c07f86f5028e0b9458546f584aa03fc4aa805f028e0b9417086250c622e2c8908b4a8cb7271c0f6822b03d203fc4aa805f028e0b842fd825520ee021c31e85e90bba18e431890830cb61e7415582b70f3e2c54526871b066e0c4c16f87010dea09ec8708d268cb7271c11585fb12aa017c07f825521061e6c3d686f720ee196a380c631223d1bd631c863d0ed9141e870814884ab271c4aa805f01fe051c3188b4d161a0b9465290770bd2177412a82df041e0aac2fd80870baa179431c850705721bec3c786db045a15142af854f0aae2f5c6508c9b044214ac294805506fa00ac08181488a0f18944e3895500be03fc0a38631169a0b845c68b0d0a0e41dc2f485dd04aa0b7c155863d0c7207a40f68a530dea1ee438082f50edb08cc13a827b01d6406a37ac5fb0dea196e15d81130291141e15590ec84ab189418982c5035e42bc8698225052236f20a3d0770bd217740a390d905b103fe4aa8255036206bc0cb865b11c20b8c19a9077126622f449887d501fe43244ee40ff81c624cc300863111960aac2fd8955010e271c3178625111a03d4008800f01fe03dc0b890f502ea1bfc0e087230d8a1e8c3ca8797210617443b685570a9e141a446c0e30c5e2474318893300b2255404381310d4e1e9436090fd038a05d426381710206223469d47d59266361432c8d9284ab196c47082e3066a01644aa9077010e271c31785e90bba1894318816f202a05d407a81031266232c3ea88bd12620aac4b290fd1a3e403c09886ab04aa1e1405a86e51afe0cfc88082df1aee0a3c0f581ed20a208ec6bd500f8352069c80782f10e071eec18ec7ad0e05095601882ab0bf6016435386ab0f4a1e1433d86e500ca157c841879b0f5a1eac37b87030c6a0ae417882f504aa07ac18e823aa1fb0164071819b038204c468dd0670d89259632d88e112aa22f43ea8631119624cc83b8d4101c6352c4aa90771a82021c317863102de05d419a89c70bd2177419f910105be27746a2828f033a0c740f581ed20a207046a489650d8d238632d895520ee18f42f485dd0c6e0d3c16c81af220217a42ee895520ee0b6414882db138e40ec01282230c62175418986250c6e24cc46588bd05560bc438087b90f322384498853d0c3923862fd90830456368232dd11b11c20cdc31888cb1266189438c87210f5a1c8c38187bd05e2170c87e865a9677031c152495592aa3592491c47d124525564aa8d1b0bd2177459d804501de01d40388145027e356c69f82d9220e0cb46558d73089b18ec317863709aa137c22684f8995718ec31b9102967732e459d90ef1676255465589c70bd21774318912d05b20b841718933119624c445e82ab05761bfc39187a3223944b659d89551a360404882912d01a604f2896cb3b12aa346c8828101138e18f431d912d1ac208946af805102460644889c0eb222544b61648d66a2571d1c38a868ea23718c488d4b3ba20e2cea894c433224f0d641cd51078c7618dc31882911ab60ccc0d981b71a7e35cc27991069677255468d89c70bd217746b48b3b20360b5c6b090f1044a04040a08d5f224b01440944b3b8c7618dc31880f31ae2356c27c84e91676323c18b8b84a247357c866c0eb04d60a7280dc28f054925566b38d5b12aa067485282c71ad125566b2863d0c76044c0c78d6720360b844aa90d52132357c0758085224635a489282c9051e34fc828829d00b643346b1905d04a21aac14181cd12cb1e144b25125a036359c4e38d6121e208940a18cb8a247359431e863b0226063c6b3901b05c2255486a90991abe03ac16282c70522358469f829d00ba072c866825104ca1aac6b1905d0f0a0a044b2c6e504752556312863112aa25944d0895d22430aac18b90eca1330214075826b2131446687d871aa03722f488c901b0c4a18c449988cb11c20c5c8575119a036271c31888bd1ace446465c82251ac20b146b4911b9266232c18b88e0a233044c446863d0c76064c84690c6a03722f488d8cb90c4a18c4465901b1abe42bc1899118a037271c0fa892b1aca406c7f4511f83ba0a4c12751198c7a18dc88c8fe90695446e6b382e3022632ac4e386311266232c3ea88bd1262446c3d6879b223b156c841511b8556016465589c70c4a1bdc38182b905e20bd40f581ed044a0c7418f823b1ac21b8c16487971a7e1aa48665119822618f431d804d0326445e45e888d920e045c446511589c21352338c6e7002a1d94338511384d60a82888c615221f18d43cd87ad0f5544363c786daa21700640219109832a05c2883c47909ca313a837c0c720dd441631e863702820d22864c6591aad420e3008614841b420c1068dd120f6333411d80e321914406043862f0c6205cc0b7863d0c76009400c81032202)) (q (ReplayFast.packedGroup 6 0x189431890a91aa2125c2bc8c7d166219541778d4101c6030c34987a70dc21cc411d83dd07be42c62c8835506ae3e5a855c5e90bba06dc840c1b505bd365e06980cd0c6207240e7824f1a91341e317842d21b11a2634490b0962b15e46ea46898d12031c0698d83162a35fa681c1b71b0933ee1ce83a500cd1a9e12882388d13340c34490b10d4e06dc6e690dd215642041078d6101c6065c06980590db643f435581790f0a33ec34b8ab101860a146db4d03a1621a246de86a7841e1a9c6b28d67067e340a353c19701c6016403f80fb0db643f435386ab02ea05e43d287851a0619ec34b8da11b2e0cfc6834da180b2089401980629a0f341c84c8da0a16304bc878507585da0c826cac0fb00fe36540ab506b81a6033431881c9039e43ca827c3a5209e0ebc705504f81aa449a6cac62f0d661e9c3618b1da22a070a344c33501c6083c0cb80c701a601643448d031ac201fc36d86a70d561e943c286870d2e42cc061906b1b2a00cc6de8dc1053a2c74128904f19f541ae1078d6100fe0cd407180c701a636f484c829d19f60944821c02f209d340e10780c701a6340c1528d649a07065c82180e300b201fc36d86a70d561e943c2867b0d2e05bc6818d97005e0894031504f82f20252821c0e3032e031c069805920d601fc36d86ab0f0a1a5c83a8225054a365e0cb80d31b3a0a0483d80c28d130cd4107863d0c760644344906b00fe18f431d820f032201640cb906b0db641d411286a90f2e1ad407d817501a6413c0ac8157092e365c6ce8df5046606dc4e34d9781a62ac48668db31b2e06dc8218da4a0eb038c0cb82890da941ae071820f032e034c83586d5050235945588d62a0d7083c069822520d5413e107819700b218bc82787850d561b6c828cfe51ad9413e0718681209e4142835d1231ac9413e31e863b041e06443178fe50066034c82750518c7a18ec107819101a6016403182252152413e6d590cd1bd91a261078175025e065c02c862f1ac201fc07d86db0d521e5c35a8159216217a42ee84971b9a06dc16f420f8bd2177483b81af05be259488d8235085e083a11ac08101064302107c965041e06bc0cb8059046a37546bd80e30516030c34a86890f2e000c83a4689841e25946bd80e32236065c06380d3019a016431786310d221a543d287970d0e1b04354813120a203d419a81711ba205d414e90d704a2025211ac689041e06bc0cb8059046a000c8718131050641aa11ac689041e065c06680590c5e18c411a817101ea04c435587850d2e4472344c0dd209d08d611a9089035e08d487081752236083c0a880ff032e016406186910d2a1a5c86b87a50f2e1e1434486c10d521c4411b81351afe379c0e184c9064d43861418de6846b05d488d819700b208d4827911d21af083c0d79077032e016431785e90bba1a4434a86970f4a1e5c3c2867b0d821aa40328131026a03dc87090d70386132448f82d905ca123c63f50e199ea438468f504f82a203fc07180e51b1a33d481687958af2362211ac17512ca054407f819700b2023406e868904a208d412980c30d221e94360904f03aa1e54102468981ba065c02c80950d121e9c349911d850a030a88dc965041e06c40d78197018e034c06680590c5e18c47088d931bbe038c04082832236030c34886950f4a1e5c34386c10d524144098833501ea000c07b8df502e234ec14e817521c2094404a8d12a23706c43179109885a441e7f28e1aa20715e470d510180b200d41d88064a1bb18bc86e50f58c5e3f946d5420fa0ee352c83b81b11aae420c0d78d4f041e351c4b28d4905063504071819700b2020406186970f0a1c44876c197018e034c32c8325066a0a92107c1af20ee17a42ee820f05bd42260718d7ea06f034c0668631204608548448d7a8dab016483887650daa08540078005206d41c602c86830d5a41c2831d063043543667f28d88a1af1b1c3558197019a01643178631026204d407a84c502e205d40e150d38f0a1c42864cd7b11c235da828c197019a016431786310262070407a9050a15f2ac467650838c5e10ac7f28d50a0a305d40b8504f832e031c069863d0c7209ec6bb904f0539410e07d81a101020bb40ab86db2083419c35a500f802a030c82086668dcf1d943734d9d8c6236746e88089208523860eb88e08e531e5c3944fb783ae09e258ec27f01d62ac46db82831b862c5619f82a495630214318826504952aa684880c294a7013413381d70409293634980c293bb030c2238fb70d21271e6e882ed1bcd2596044870091c318c4044826104991e8e02890d68f3b016406e809500ca1bd685b868a8db703ec098465b85da08e22afc46b098a1272283c63104ab06bc106c291066505be0698b3a828f020411c40ff8bd217744e3895520ee141c07f82df035e44040b782291b7903fe4e3865b04aa2554283879d0dea017c07f814705c208343ca820b0baa18e42f2852920ee021c3128631041e1b6c2af8149020600ac1be8b1d16b2448456046db919608b488687a0841b25544e3865b04aa1bd483b85e90bba151446587a10f1e1b6c0b781af11c20b7a0b7c9550a0e017c3d180ff028e094483b808700b218f431d862f0bd21774318816f202a4404081819504ce259416f90d304fe36f46bf8dd1039e08324b2c9c70cb6095437a88cb0f421e3c36d88e1841e) (ReplayFast.packedGroup 6 0x19ac0da8239041e259482e819700b218bc06186910d261e943d3867b0d661b843988fe50cfe03ec0ae82ed1c1a413c88d8b81800e019233fcd4f1aa20c8e1eb911a83731a240ad81b70cd606d44b28ced0645056e344896502b619ac142905482b71a248848239041e259482e819700b2030c0ad82c5037218bc7f2820f0d12259482e819700b2030c34987a70e621a443d2867b047219fc88d8e008cff035402c8351000e0e6c1d2806483731a244b28dd282b71a5c3c287630d261e9c39886b320ba065c31781b90cfe056c0ac8011163a0bb47f2911b1c192c7634b87850ec637546bd8ddf0cb2436233fc197018e033431781750cfe2c746c28fe502ee05e47068d2d1a1215e402583dd07da02aa58ec62f0c620bb459a8b311fca1a6e32c91028cff18bc6ea8d7b1a4e377c32c84cf037a2e04882891e8ccb1a6c061429d85da18943188579092e12641eb8b4d047a08fc1ed8cb30cae432211cc689032e18bc14e81b7036a08e433586650cfe3f9487382ed163a36546834b1d885a354233fc96519d919ae142896505163752332c239053a06d4107868912ca41740cb80590c5e030c34987a70d661b847f286650cd6055c00780fb20be08fa335c29d0472199434887a50d82065c31782ed1639199634a87970d52445211cc6651a0e1a244b28ced0182054c0aa8175215e083c82e80d500b205dc0bc842d215234cc6859099203a36ac1288033039a08e437187970cd619fc00a806506a2340e1d2839a99db10b48604665853a06dc34489650cca1a9e14590f48ccb0a740da815502ea083c344896520ba065c06380cd00b218bc06186930d2a1e9c3cb86b30dc21cc435483231fca19946818d8907ae15e41ed823d07da024c12880af19e919960aa8175036a42bc107868912ca41740cb805902ee05e436d8d1719da42643534323841e1a244b2905d032e016406186950f2e1aa4879429d841e1a244b2905d032e01648969109053a0a1406186950f2e1aa419186db1aad0c8e191868912ca44b4107829d050a442482e81970c5e125c7f28d890cca3542191c20f0d12259482e9109032e0164896828501861a4c3d386e10c5e05d40aa8d3b02aa05d4107868912ca41748579109032e0164896828501861a4c3d386e10c5e125c7f28d8902ee05e46998d0b213240741288d44853b1a248848965225a083c82e819700b218bc0d9912f05da0a0c06191310d261e9c35986e102ae003c11c823f04a240dc107868912ca41740cb805901861a5c3c28711215e031c0698659053a0c8a884c62f085e4422898c1750d12259489681b3225e0a0c176820f20ba065c02c862f01861a4c34b87a70f0a1b8438891311a77364c7f2817702f2386c69d8d130af24074128823ca26344bc14182ed0c5e196419191311fca32a2898c63b0c6e18c40de84f3167d44be3178e111fca125c706512da182125c6ef51239662167459a50f5850a375258ecb1d1a053516107868912ca417411c823d039a15e487a4d279af605dc69346a79a9233b46a2901d039a1a9a890c0c701a60a8214ec3350539447e3448965041e447686f80fea23715e41ef5115841e1a244b28d63032e01640da90f38db63522871c62f0cb2125c4c850dda16e1d12857c689215e414c6f350afa0f642ba864c1d303a242c62c88f9687af0a0c1768011002605741eb823ea15f083c344896520ba3744141819700b2030c34b87850e221a543cb86a9041e3594344819700b242bc6fa81b50db6352a857c9651ba2365e1418d96a157196419350438d2e1e1438883269a7f1a4406146898d1206cc69f903385120a2c6e14d79844a085269fcd3f0d1206cc855820f0c5e35e46e68e111ae640cc6ef82ed221240cc6ef81cf041e35cc03f819700b218bc06186930f4e1b8411f90378af2441a819c20f1ae601fc0cb80d501a6033402c862f0c62093c01481c903ae0fac6d98e1b044a00cc21690369af334fc6bc9043215e36f406990b1206608946ce50b181a6072c6ce5033885e065c02c807f206542be1078d64a08735e410790af1ac935e62178d3f041e18bc6bc80ff1ac2410c7f290dea087083c0cb80d501a6033402c8631049e2ac44708029039233c46af807d005e089481bc0c319f742cc34885330f4a19ec67d4d79885e34fc0cb805900fe030c34a87970da242bc8218d792192089481b5043885e34fc0cb805900fe030c85790b10d2e1e143b186910f4a1a1c34481b301a6033431890e30cb2437424b8dd704962ac412890431a15438e03f80d3019a18c46ea824b156209448218d08a1bb065c86cc4e5099d42c606a80d3019a18bc31883d107d600a412790c0a15f10bc69f819700b201fc06186970f0a1c4434987a70e621b8434481b30c5e3f9403f842f032e18bc31286311b2e370c8358cb11c1a125c841c579166208ec63e83dd07be0bbc32a90b09b2f19641768326995318bc3188ca91b09351e2bc8b309a7f1a240d990ab041e034c317863101c603740728d5b1b0a364c6bf8cf51b1a2ac48168d7b195336241768579092e2cc2344d0ab0d12083c0cb80d3019a01643188d3f1a8e355c03f8d97210632a46a4824f0052075c6a282250512436485980dd215e352a86cc0d521af14cc1d150b3a042085a654c6891a8e0a048558d572106365c1078d3f00fe32a40cb80590c5e))) (q (q (ReplayFast.packedGroup 6 0xbbc32a83f11f2d36ae10789650d4e01fc02c80c30d2e1e143b181530c5e18c46d58d9505da448a6cac43b1bbd1a6e176865916690a760d181a51c21083e10781530d360a74318829102b60ccc19f862f1c0a3f940798e0101b202244308d878af2374a34dc29d041e18c4148815b06660cfc2198e04853b083c0ad90951b0610f431d863709ea1a6c14e4d8382b60a443188333067e360a34dc1530c5e139c6c346678502408a107c62f0d36083c7f290e6841f083c34d8e0f02b618bc6ca86671c213656107869b1c1e03cc6588dc302a601fc0ad80590c5e189431881a51b2a40cc06186930f4e1b843988fe51c1a2c5406c828d1baa073c8414b158c5e022458a88609b2b083c34d8ca98866383a34dc15b0c5e1a6c21184df22111a6e33881a300fe01641078d952066030c34b87850ec61a4c3d387310d221e9433d81530c5e18c47f28ca905da2cc434d8b34995318bc7f281a300fe056c6e48db321820a346544dc99c46377c0798d029b67068c0a9815b0c5e196443284cf09c236cc06c828d1bb637241d2845e9b9313840a9807f17020f641f6845c9b67054431e863b01e603ac5588d8d032236be0bc90e29b2b068c107815300fe016431786312066030c34887a50cf610cc7118dc90cb22cd41768ddb11c236846d7438d8f4e1cc2107c20f02b618bc1c684de9a07022414680d897ef022c1f4438d8876083e21e815300fe0164317820f1b2a2fdc7088dc3034a3f94706903301861a4434987a50f4e19ec3598731087e0d44681838c9b2b18bc2138425220d2fde819807f0346016406183b50c5e3f9434987a70e62054c03f86311b2a2fdc3178fe50d2e1e143b186930f4e1cc40d1815300fe36ac6e6420f82a601fc02c862f0c4a034406b8423041e384465881a51fca383481980c30d221a4c3d287a70d0e1acc3708731087e001c008801306aa0d5c0ae8db31baa0bbc2bc8c7d04760f7432a90b09b6718c41e9824b1a1209441f98098887f446c1ec8dd507e60f4c684438d8c5e3f94706815300fe016431d863906a2001c008835300ce05647058229044a05d47098da5077a149402a9099083a0e32107c42302a601fc02c862f0c62068c81980c30d261a5c3d387850e621d8c7f2820f1b6610fc5fbc2ed22362cd432c8e1a887f10f431d862f0c72373432c84cf087e0f645fb90c107a610726e6ce1b1bbe0f641e983f31a2536ce02c8153084601fc0d1903301861a5c3c287631b66083c1d286950f2e1b441a88013073e14cc10e4db38346108c6e68dab8cb2138c267420f8c5e3f9434987a70e62054c6ca820f0cb231f45dd83991b2f166c63c420f8346108c06b80d102a601fc1078e1b2236377a6cac6910f4a19ec5c04d8798de35de2ce8c6a970301645c04d4f9a120f4c6ea4d45886a036269dc151033242941688d849a6703ac6564d278522349a696c62f1a1f022c1f54b478c622d1c2d08b4c99eb0a246de4cad851e0362653cd7b07a633d2558cd0f07a6376a0e8c6b30dc21cc40e846578756111a1ebc08b0c5e0fac1ad83e90c720a3c67680d901d63efa11ed0b90389074e06580d7054107461768283034601fc312863109320f5c2bc83db047e20cc11e8b4d07da164400781cd03a60744128865702ae05d40498f97194e32b402680b08d13056c842415382a619c60ad90948ccf10d426f41538c5e3f94344815301c6364a1e9c28d1561054e3448e1b02a638443448df5053b056c31882910ce20cca0a9c689085a01fc02c81a30516030c34987a70d661b84398815312ca0a746ef41538d1210b403f81a300b20a2c06186930f4e1b846e681531bbe15e417681cf047d054e344842d00fe068c02c828b018637d404486930f4e199c34887a50d0e1a2403f80590c620a34558824b049e344c12881c9005e32cc04a83d302a60052693cd8d19db022c6764d0786b603ac2104ced886203cc06c46898c5e3f943444cb3805e0262344c4970d1233b424b8cb31bae1a2413f842f034a01fc02c8d071a2f196417681a5208532ce344849719651b8e83180c28d13125c3448dd7050a10bc0d2807f00b21b8c683c0c3163f038c6c446e3892e1a246eb815b0c622c7c34b87850e221b8a67dc0cb05491a2624b842f034a01fc67d8689195133ee06e8ded1562342a676ce0d052237b2659c28d1bd92cfe70c863b0c6e18c427a8d8909ce2cfa58fcb1f1c1932a602c863101121c041278dc5005207240eb82891b56030c112803319f52c7e1998e01067e37b2371c1a51b2d1a260688497085e069403f80590c621c041278dc50392075c1448dab01860894815467fa16e1b8a338c33f1c11083e02c86310e02093c6e681d7050e083c6d941b98372030a11cc63d0c7218c4044824b049e03640eb80ed04f9083e0618225006606e634a90b700cd056e107815b01ba03940dc8cf11ae240b488f41b982b6038c34481b9058a360a0dcc15b01c6037467a80e51b1a40b46c4868912ca35ec2bc862f0c6236140dc82ed06a62cc46c383d3081a2c7a0dcc15b01c6037467a80e51b1a40b46c4868912ca35ec2bc8d7f016a083c82e8d8519520bb46c981b51a8203ec0dc8d7703aa09ac82d41b980b200cc0e68671047d056e317815b1fca447a0adc15b036e08e43178631037219fc7f290e705da2cd42d68b308cff06e4344815b036e) (ReplayFast.packedGroup 6 0xb140308d6686ab054c2f485dd06aa167c83b90890a0f141c19f82da8b3f038c0308d5a86ab054c0ad862f0bd21774318859f04fe0ccc19a8691010e41dc336817305b605d401280f5067e093c1aa86b28d2318c40a9815b04fe0ccc03090ef1ac9167e34880610b3e03fa348c06101fe0fa40a9823903820a542d641c18c5e18c4043815b02e603d4012866d02ea41dc0a980590666093c19a86b30102030c34886950f4a1e5c36086a9038204c46a0423984720fa60a9806102b617a42ee863105220ccc19f90f905b50f7602c87010185054e0a983e907a20f72380c05920c10fa60a9806101fe0fa44b285ad9bda15e46e843e982a61a2411c4357a1c2374211cc0611ac9054e03080ff0c5e054c11c85791fca383211cc15306ae0a346ea415382b618ec31786390472054c4b2828f07ae16b4338843d01160fa41f58d071959054e3178fe5206608e40ad862f0e020f5c26f828d0c5e18c4043815b02e603d483b806101fe01640a98795218237146a881cf02621aac3c286d30b3608723cac62f0c62021c0ad817301ea41dc03080ff00b2020c21685791a9204c435587850d2e030c0718d7a8e03018407f815b00b235846b68671010610b447083d3212a357c67881530396089406e859b21650f5e31e863b0c5e18c41eb467180c2447211cc06101fe18bc338823912ca10fc2bc8fe508663862359cd4921fa35ea2d6c06101fe056c6b88ced21bd08e603086710d66054c06b80d102b618bc31890330e0241dc0b9802501ea093c7f28239086616b2380c4331ae11ace06b80d100c203fc0ad862f0c6210d421c8d711c3205cc2bc8025049e376a338c0d701a201840ad862f0c6219c40a9870105161acc0b9802504463f944b2806101fe14f43ca85790b6a387a3cac5b51bc11c06030867102a640cc07280d701a2056c31786310d6641dc0b9802501ea093c7f282398846018407f80590472020406186950f2e1aa42bc81311aa108e621180d701a2016411c80830186419485e46b381ca108c06b80d100c203fc02c862f0c623f9486f8d6d11c20f4c12580831abe33c412880c300660fcc84880988d1341dc878466b850e36da1ebc0870cda05cc08183d701b116b607180e51b190f5e075819486af01840ad862f0c6235a46ea820f810e083a11cc06102b618bc3188d6d1bae083e83f817282a7069c0d58d5720ee35ca030c20f01c635fc030820f01c6360a030c20f01c635fc107806101c63612030c15b02a6083c06e80e5047201841478ced06ae036c317863105da2cc44158cad086a1a6c881406186ae054c10780dd01ca08e431783d71a12370c8168e0d0af2285c1ab8153041e037407282391a1240b470685790c5e01841148bb90782384a1ebc35702a6083c071862f0c620bb45988fe50f290d5e10780e31afe083c06e80e3194d08e631786311be2383c55882ed166215e47f28e18841f083c83d8238864718bc883423987ae083c0a9815b0c5e18c46f88caf0646414c6de83dd086608e46e88579166231f450b82ef045208946f2891d05ca2bbc63d82b90c02429a11cc29504710c8e1eb820f1be2054c03f80591bce068c14580c30d261a5c3d387850d661b84398876307ba0d5c4b283231ba10d5e2198de70346054c0ad86891bea0d5c32c8dd1099e08e427080c90c5e31f421985e50bba117c2cd83c10a8631e21ebc42907ad0f76317907887af083c1eb905319ea01fc0ad80591b7a0f7406181a5212a37d21eec0590c621a4c34a87a70f2e1cc436883dd1ba2022414a824f1b3a07246bc43dd8c5e3f946f6815300fe15e488d83dd142e0d4c11484411bd637ec1de8bb887af083c0a9862f1bce0f5c7f28ded0b5a1a246fa81a300fe016414580c30d2e1e143b186930f4e1cc434887a50cf6054c32c84cf088a110c5c083d88b5b083c04487011b7a08cc14581a302a601fc02c862f0c62035c21d824f1b3a37d40e482250cb2426c85943d78c5e18c44e3912286af1a6c6f34355850236f2107c15302b618bc107828f06aa108c214842f085a0d5c07980d910ca16b443043578c5e388c70c83d709b50d56107835706aa083c147896502a601fc0a8815b00b218f431d862f0c6219ac199833505a232c469d828501861a543cb86a9162a03cc67680d9010a21840c885790fca36240bc8d0a9a77056c6ed8d7b1a9203cc07d80d921fa02140bc8cfe996301fc02c843f050a030c34a87970d5210cc58ac0590db63552335c355041e0a3c4b2815302b632c458a866b0d3634ea58ace0f01e633b458a80d89a7718bc6ea8ddb0cb203cc43280d8996310ec21f8ca90cab195434dc62f0c621a6a21fc4331bb50d56107835506af068c69d435586aa083c16882c512ca10fa1aac357041e056c1aa866b212a384258acb151c1919ae4b2815302b618bc26f86558c5e18c46ef8fe505da351c70d435580fe0164107866b01861a4c3d3873112ca054c31786250c6219546588dd51fca0d5470646558d2e1e143b1820f12ca054c31786310cb22cd426782ed09ce35ea1abc20f12ca0d5c18982c51a760b4421fc07f00b2374c14280c30d2a1e5c35486db1a990fc668d81c486af0d5c21d829c86af083c4b286a702a601fc02c862f0c4a18c406186930f4e1cc46d58cb11baa3f9421d8e0d1c220d562bc843f166231f41ee835506ae)) (q (ReplayFast.packedGroup 6 0xa3c34840c382a641dc2f485dd01860b62354c27b0d2703ac15240c386460a3c0a980c301de08e4038869185c20a92061c323051e25940a9806119b2332406180f30d22338432c82a50af20b844994691810e06c41eb40c380c225946648579085a0a0c83b8cb700b632f40ce8083051e33740e080c30d261e9c37087310d222234128823b002607341ed8cc107e6433465a46918d2e1e14388828300c232f40ce8335064a196467081b121291a2631886f687d7018466843238d12054a11cc045010e18f431d862f0c62442a0e8c1f51f25054e0e8815312ca0faa0e8c1d11bce07446f681d102a6056c11c80f10d220bb419186548d4f0754105469192ca374211cc15303a2259431b86910c7618bc11c46919ba21a446fa43238c7618bc31c8631008a010c846804921aa107c4ad895d07aa25620e8c15300c207441918cd483a3054c03081d1064633620e8c15312ca41740e8832381de0a3c19141d18346259435380610c5e18c46648cbd085a15e41768b31105e07443d386930186036c06f8cb500c2259466482ed0af20a3c5a3853d19ca18c42ea85e50c72274c150855504d614ac5a04323854a18f431b8349064603bc14789650c720a8413d82e120510c8e02382e11fd1054e19181531ac90c8e0a983231bcd1a8e0248fa88d37011c03a449989323e5a34ac0c30d2e1e1438883248647054c6f686950bd21774840815300c233341918df48d2b054c6f6815300c218bc6668323202237d2335c0890c7a18e4318904504950c8e31785e90bba125c32c832305be050c48f4655878601d22cfc69701850c8e2f485dd05ad0a766f884250186039c6bf415b80c233320a9c63102a60334069819702b635a46b68d610106017414383eb11c20f4c125824f085a357c6788251003600e414e809901be356a14ec06119720fd41f98d6b1f5a35c20adc153032e034c06680610bca1774318807f053a33546e1805d20d640cc873815b1baa353c470824f1b4a00a42cf85431c263eac29a82271c1e0384859415b853a054c70685e90bba15e416f80c7036a056a14ec5e90bba0b7c191806119b2054c06980cd0c6206d470d86590caa0bb46eb824f053a380232ace1b00c2336459f843d1c02050c86243238bd2177416f8153018e034c0668631036a0c8c33583c3211e1a5400d8043049e195234ac0c700e9195634a82ed0caa18c424b8d931a2615e40bc895c8d2b33fc6bd8daf1bbd19ae030863d0c763ec46708cbd0d3633241e981911b5e32d2191c153036a0c8c3354691892e1a6a191c0d5018e04ec191466b8c6e18ec27a80610c5e3ec46708cdd197a19642738c6e864717942ee807100f200741e28543074508e627c84d482a717a42ee82df0472018465c863102a60224146824f053a359a11cc63102a60224146824f00c208e466a80ef01b2167c65485b51c2508e603f863102a60224146824b04a20f4c47085e90bba068c1f4823906460b7a2cfc0ef003610fe1e280748473018411c8cd887d303cc21980d88647054c0448631051a0c8c127423980c210b4662805d04710a76077829c87af03cc6a2432381de17a42ee82d7053b006c85d423980c2331466e8cc1196a0a1c01c83f301c20266554809882a7054c1f590950539056e0308cd50c5e44bc1eb83c300ea0114021908d21aa26320a9c5e90bba0b7c0ad83eb212a0fa407781530c5e0c8c7068d85225e15e41eb83c3211e08e44c681791a110f5e7088d850c7618bc31b84f51c1e139c6354323a12a0fac82e82ed07ae37146c4832300ba10bc32c8b3f1a2e0f0c061823901be342a1ebc2ed212a18bc318842d0af220bc598849703a2364c3d386930186037c0738d1307ae427a1f5d0df12a90fa6030862f0c62335466c82ed0af22cc484a8fb08383018465e80e719b9056e6eb842d1b6e01740308cc91ac6054c82e8d7b02b6070406180df01ce33fc6ed83d7878608e21aac13f00e108e60218fb8838318bc26f842d1bbe125c58e415b9af6375c2168db700ba054c0ad80c301ce10fa0adcd950d2e1e143b18d7b085a375432c849721b1054e0a982830502370a0a9c66b1ba903fe24b8e0880c318c40ad81530382018414b8333066a0b4407f8239214a0d5421c83d684730184829815281ff054c03082d112ca167a030c15302b618bc3188061011608e40b9802707d6035c21c8333066a0d52030c15302b618bc3188239010e05cc012907d07d201842d680fe8ce31e14351459f8382018407f90cf0af243421aac62f0c62021c0ad817301ea19b40ba907703820d5487e81a91b250d566a0819f1aad07060a983550b3e0704829815306aa167c0e0815b0c620a5c1688333066a2594045862f0ce219b40b986a902ea03d4380467186aa054c2cf86910381167e0a9815b01c60394693908883830d54045815b0c5e18c41f4823902e6009c1f580d7084633d40e0435582a6018407f815b0c5e18c41aa8965052e0ccc19a82d10ce22c7c2cf80870cda05cc0ba80f50af21aca338c15306aa0a5c16889650d2a18bc3188671010e056c0b980f50cda05d40a98333066a1c0614286b28d2b054c1aa815b0c620a5c16283330c7a18dc34a834f0d5318bc318808702b605cc07a866d02ea054c14b82d106660cd44b2805907ae1acc0658423010240f406187011a811a560a983550d23) (ReplayFast.packedGroup 6 0x1372678c2c3059a0d961b283630be109de148833f19c909b613682769343072c4d08da099cb03cc1524ce1877a0e7266ec4270e5d33660d980d892b314942b9478580a225643c243438686194a66ac02f07560fdc668c065199b1bd404b4cc586660c2c6624cc982860d52662c2ad1fc1330619f829105490f5e14881b707ad32f6013839a9973070c04b8cb7a1461b0a65ac43b074532ce350868a85bb06cc16e4cb1876a13a403590b9038532be1ac8cab88760e6a470d0b70d42419c470806499530fdc04b4ca788660e6a63cc719066d2e068248666969313a40e14b47877a0e6a59fc52512e52cee2198458881f1d6c24d4271a0ce2232137c27104de194a0c4c0ed0312103c0554b1fa15a1ea258ec4e508f2070c68d8132962b1cbc81f4ab188ea046a554c133208205624e9c3590745271e85b8066934319ec824821484ef1044056427384ee193c13949918b0e1daa4b9c35912cb0ef41c7495d8e82111a4acc02502552556076840d015924ce1ac838e91c3046c23f81328f7318d4390833886bf0d7c1ae85f08f6b0134138841501591ece031903511190b76080813c85ab0b542f182dc8f6300747e0409980fa02623d6c05d21651b8e02e86e28cf3189c33c45af851216ba3d5c0df21251e9e0cd9058853b017414e465b8102196a32bc0e50cad1e96041911a8f3f189c850479d80fa1e723cbc5fd1f8d1e3e3188fea8263066c098478780fa32ca3c2c05104091dfe3178fca80cf0164033406380b2018a034c05900d1019602c806480d70164035457b8c5215ea251c62b0945127e315849e893718ac24d451d8bee147228fc5f70a3d085602e82148477020411d415980fe05620aec07f02b9025603e809487b7020c1ed421980ba086210ec05d0439085e02e82168437017410d413380b604ca09ac05b02690f6604183d8812f01f404b42bd8bf60af215dc5fb05750afe2fd82be88ef17e423b42b98bf60ae211fc081047d0f7e04183de8c2b17d430a44a18c56128224ec62b09390bd631682f485e718b417942f18c5a0bc2290c5f70a4114662fb85188a3717dc28d47718f3e1dc23b5c7ad0f551bae3d686ea8d431e5c350472f8f4a34fa391c7a50e5d1c8639187208e171c8c38546ff8e461bfa379c7230de51b7639186dc8d7f1c8c35f47698ed61da23adc76b0eb51d2e3b5874a8e7b1dac39e46bd8ed61af23bdc78f0efd1cee3c7873a8ee71e3c3b945d18f7217423bcc7b90ef51c5638a87868ecb1c543bc47478e2a1d1a396c7150e591b2e3b286ca8ea71e143a946c78f0a1b1a393c7a70e4d18d63da86348f5f1ecc31a47ab8f5618d23c9c7b10c6919be3d786348ba31e4c2e840158cde0052333c05d0ccd223607d805b2095055e0cc815690cb03a481448618bf643a22afc62b0abd20be31390ea88c3022423046238bfa188a415c5fd1f851f962fe8fc48f2b03c47d143e581160f92058c085016102b604280ac8a5717fc29543e781160f9a127c089049d091e044824684930224124424b8112092a3b1c0891f290936044824c85ff18c417f461b8bfa186a257c62f095d12c631784b0896718bc25944ad8c5e12b2055c085015502a604280a8815f021405745298bfe14a2298c5ff0a6114b62ff852c8a5f17fc297461d8bfa1872310c5fd0c41187e2fe861e860b18c418243018c620c0217ec63105f91cd60438f8082db021c0b6416b810e05aa0b8c08702e112d631784b481ff0f4407f473186c23f32389c0471f711c460788fbc8e1f018466e470180c2336237bc06119911bbe0308cc48dc3018466046db80c232f2368c061196d1ace0308cb48d2f018465c46898b26194a0abc07f01f205dc0ab466d8df606363c786ee83170634328818a8a0f165c13a444d8cc20c347c543d38b2e105a1abc1a300ba1b6a1a6c04b02450d1e3b2871284730a1c02e81a320ea08e4811429d850e068c1769023064e08e636887970e1d05ce1a68645068d03fe06185e90bba03fc83b850681ff030c189863d0c76175431785e90bba189431b823905b606cc14e80ef06ae02241e986890322006c191807502e6435430f844d01fe25544b9898d1342267c24b8589214103fe33680ff1acd19b6317859d13210d5e14e80c30bba17a411c82db036619b41ab90950d2d1ac663e86ab8b4231da34bc9550c7a18ec0c880ef0c5e0c8c86a80ff131919b607785dd0bd20b6c31e863b0cda2d24191818e8cdb030c0d9829101de021406c80430bd2179413590c700ea079c09c8395005516b638a873486af08e46c34355808e3fa2191c04506a90a761f58239818618c4148833f16760cca0a9c7a50d61030e0a980c30bd2177483b82d882e718ec31c841d1f5a107a061c0c31bce030c6f680c3064625941ab86370c7a0d2c0a9815b04721acc370805b034e05cc06381b100ea16b468f8d9301ee11e414e45ad8c6e18ec27986311bea11e42728b7116560c5c629417382a6030c31e896506ae056c37081a700b608e4043863b0c5e18c43368173032a03d407480750b5a1bdc14ec1330d561e1434b83c305391bde23c844d1b2516b6061815b0dc2054c11c863d0c7619b40ca80e900ea030c4b285ad195611346fa46e18186054c83b8d4a853b020c14e46b3820605148379014826303dc09840c38646054c0618dfd00c2335411c80ef00e2)))) (q (q (q (ReplayFast.packedGroup 6 0x165c405886d0fe7096c3148f8c8fe315f489f87f10b2e213c6af84fd0efa1dc481e87f2a27f15f4040807d03f60974376c6ed1fea1bcc2fd82b90b9218d23f8c57d101a357c27e877d0ee240f43f8513d855a0b5a81ec1f5207944ee21e84f88f231cf43c8481b9036167441151398f061bcc12d411d88ea047289bc0250032082a83cc1cf20f144d6028812a9eab3dc42bc8f54a2670dcc70c51318afe16242c38bfea25f162c536512d8c1618143048ca2a21f154c88751238aa6152c2ac8c9497a7448c5e9859b17ad448e2d0859d179d447e07782a4a23b3f84130878ea2372afc5cf811712d544568878bcb0ab6279a887c55d0ab228a25e8c5470aa615445e84bc7979615245e344a78222129a885c043079a41d2884c1cb050e0852693c0e91a4d441e0228101027e04924a9c2610a4a252e0eb8208813303842148098928f1444015494186a60fbc1ec446183ba1182020c0410752145c1bb4939887212a426d4937926e24e44a381f5129524e60f681f112a524de49b894103f624e2882c5df0bae17942f581df051e088a820d04102b9440e2c68518a1ff13040ca4cb9806e32e287ec4a902d943e6102852ea1eb197427c50f38802116a878c401071543be0d390c6a1d7161c31a50e982fa037c04b50e78d421ad265cc17d197132ce01b80df19650d16284852886870d141a150e38dfe0afa806c615201a0aea870c1cf0f59437e37d8520a10f0a0484349a1844a268207fc0ff0e0143660b282ad05fd43461128f28a19f170c15d50cd8a1214aa864c5730ae2142429747ab80fe1eaa863c2870da9431680582be996705f465950c18b2e029c21050bda0160ae285dc1fb0b1e1482659c0971966046a859c03500ca42c61bb87270cf9197e30782e30cbd42be2ca8652a1571c6419d50a989f6429e37d82b8a073087481c8132a14b1c843de4dcd86223732850c2251e3940a63259028a13f0ab484dc30905fd425625d8194a127072c10c49c7888e271c3a25091808603a4039508f884a0fbc1ec8375211b1ca439950898a7a1e32842c35b07c9129e25390129f3b0c2c7ce508383560a2c8555081834203ec099507f80b606a434c507d86d217c283dc4a91fcd41e6140821ca0eb03a403a506f87a212c23acc77b0eb137461838dd08eab088c01080d883031d540c0506b8c620c1c3294fdd8cc23f72832c04500ed418e27e851889eb12fc27a50618f1216da82fc64f0c9a06440c7804b0159415628490548937131c24d505d8622165c0538278870b0df41c2802aa0b707a4821c5fb2085416679985791e811e2e3b8878a8cbf197c30e50558aca14a2829c2810e5d413e22784f89d67130420e4ead9d663ab40bc8e6c8df71dcc37d504b861e3f1a822c1130325410e7e78860a07f17d481f4eb189fa146a755c0891d56410c0bc817b1d61410e7558085011239a40bb8e88a07f443c2ad8614a07b155428d503787aa126a3e3c7c10f8e045c3e8503387aa15ea815c02f00c540a66a0827a9ddf1e4c3b985189d57021404480871cfe3bbc0be8eaaa047005c010820aa03b18b43b550118aa2146a7f5c45f08393fa61558ffa9f9b131c24e4fcb805e019437a87869f8f021404384bf03213f1606780c505413f0e14981dd04453f06880903521693efe147878c9f7b013c0564fb983c607942f84fb18be207947f04fad89ba3ea6063845c9f4703cc22e4ce186b233827cac08308561cba7c8c2870356422a791c0e51e453e2e075826501593e060d782f902d53b2614682a09d8b10cc22d4e23851a09840eb824689f7161c27d4e1f88ce127270dc5510a423e4430a4e1989fa147a709cdf501b2021c7f04e1187e60fbc7384e0f8cee1e82706cec90af23b12705d0ff0939382601783f3012d380624b83d89bfb15e41ed4ab1807e2ac26fac089052a036234fc3af08ea1a7c0324df181ee03ec730469f8d3e046a6f6c10f202537ae02a802a9bcf143c6f2c6110be1378629785930b2a02c26efc0d70196088c00d80749b4b10dc6d24ddb862608cc17e4dd586660bdc66242a781d602b214fc2a701920a7a6e9cff50e35374619482ad05f9373626080a7032937266e289c90aaa2c0a6e2c55b0aa227126e1c34f1b7b0f5c27c44fb89f6146a096c65f0ca5049e0968019024d36de2c387a89b6717e43c94daf81da11726d5c2e70c3d36961b0839c872714643b8877c87130e2400e83929b3b1e4c33b85b69b2b0d6c1c54d938c36177c2954d8d8e961eba6c4c5811abd128e26584a29b0f0c5c1794d858b12356a6c1c7930ef615ea1aec5eb0a5614a402a835d07151c163828ff521ed35fe18982fe9af712ec0b284ae9af31434015449f898e127a6b9c295066535c6221858907f535b6286850b005535ae18486529ad3045c0c14d678ef61e4a6b2c7a9055642b417a4d638e761d626b0c2ab05e9356e041807d1ab5357e04180811aa9356e22183fa9aaf01fc03e81bd0301355627e857a9aa3119c25046bb8e761aea6a7c0190409353625c84b29a97013c0554d4980a2082a6a3c1f70d0d35160be80949a8317fc1054d3f897e065269dc4b7097a05b400c80aa9a4f010c0554d1f835a04240b547358b2e107a27bc4a70e6913c627b864309e1346e04a8cb70385345e07783cb80920f2a689c1a72169342602581289a0f03cc1504cf5886a) (ReplayFast.packedGroup 6 0x1684644524386263e828c2c7a91ff24612920c4bb101a47742c991eea47f162c54f522d8b162a8261bc2ff05fa057c0b0846124592f3e2fd8bcf091630fa5e7c59322c615245e7848b233630da7becc7d08ce3df291ed239151a320c64781fb0aa2180491b4bcf8a8a15642a485290a122f3a207c40f189d147e31585fb1efa19bc2e5846b0ee2315c53c81fb0a3d48ee1ad8fb494c316242c58a60881f11ac3158c8f0f5e132c20752398b16161c54a4f7d8c561ebc3ad8f7d0936318a91bc8cb246b3e4c3cd85cd2179386e0fd85510b16386c85d92338b86429a918c04b015148be4178c46a45b0b7c89e82e5027926c60fd81f5136148ae0fd81f5136d48a626584c718a1489e23082fca44b3f8417f82950491488e1898300a44307b45124a1d83da287290fc2ad065e0bf290ec4851829486e0a88d7ea43317f431882ad0c1e17c28bbd177049119d633a8614a42f3df460b52158f5e1d6c7be8c18a42711ac60b52119efa2b524d2c1fb03ea269204fc4c1013d483e2fc876aa0c73f44831518f8c4e17e4541918f15192fce31385f917f2463c5f9520d8c4e17e4638918f190545de2869176a41731ec2458c6aa40b1bfc9024f9d8c623e72904c5850f5d481e0f88f92a40b170c15c4c538902314a901c1fb2391480632c8fa0a3ff07b44fd51fd84663742171c2ad1ba20ca430782e308c20b5a4dcc1f5137147ee2c08585148535e6298852b070e35e28fcc1f5135547de8d38c26a3eb1bec15f51f38aae280a8f8c4c90cf147be18584b902ca12bc2f585ef0f1e14bc2048190a3db17b43c751eb8c220b6a8f4c1e90a55479e23e8bb2a3cb12042468baaa3c72bec575882f161d45868b08c8ca3c311f453c4af795fa16ac57b480d89760c2c406507d86ce41f2871d0e30c6904b6183812ca3bf12042458c4c947716142c18a3aa3bb1fcc18591db82ca06428ecc307055a0ca417f51d789ce320a4bbc48512ed47560de87b8a3a7120457251d1822e1ebc2e382bb0e96173c23b514d88fa315a2e3c6fd0dfe1d2c31a85c708ed32068a6847698ab320423e8c54a39f18c41568de6a39b0d848e5c43707cd26162408984a39318a427e8581238f3f4428d51c586ce04447eb8d0e9ad718c46b551c38862117a8d0c0c9019646828e0c609099619e28dfcd0f086210828dec30d025946ee2fa85f7160546e6146824ea36f0094013824f01ae343a8dac0d301aa46828d9c295236306bc19951af81e201d26b0c1511ac146b6013801d025146ae22880d8a35317f432e8652a34f121460851a58c0a316a6aac5811aa93fa608981510325359e1b48d0e8eb318b42ddc5fb1fd116e66b385b90b7615ec3ac84a09acf1ea46c18ff91acd468e7cc8d50a343093c0148d0ea32f465c56e519f890212345d7519d8902313a8cdc38120a946660d6810902d9458e3139162a32f167457050cf8ed619bc3cd8ff5219e18528cac36b08ed464e2658c4ea323045c15f43458ac60d126c6cd8d08ed463e7cc9182a31b30fc23e8c62a317168461b51899fea0afa8c3c117112146167be8c14973312142478b98a307119c24d5181822e21fa0e8c55703a145fe00e820aa2fb174c329412d8bfa04b27fecd611ffa21828bdc59b187545e618b8b42a2ef075c29751758a86159c1cd5173888a2f5a8b8c48908fa2eba8b7c45122db0e0c210516b961a20bc5745169870e080c29751678bea17e456f51658b9a0bd28b1c76b0f36232a8b0c47d18c1360e3148d82a2bf0a34152515d8bee452a0bfc1bd02fd456e2418c14a2b3122423e8ab8a2af0774149824ea2ab040c09551538912122c23e8bb091d3122423e88e8a2a32c342d08b06a29f121447e4d9189c613a46c8514b8c5216048a5514d8b9e0aea6b2c62d1ac9452e27e8d82a293161c64c5147891611f457551458912122c56151438c4e18a4586514189ca3ada89fc5870afe2c02854c5472151271e07289c69a37037c68d4b1d833e2c72658c0e51961047601f811c9973037c65c50298c8e40a2847c353211d3e4602e8f90a277038c0e14fad886a3eb281ec587207944ce2c09132995303846544ec581e63b1269dc4bf1a75351601b8d44894711ac2514cd581c2335232dc2830cb51e76017879ca20b188c26a4d5b8976356a4a9c05512a525062128940927306c449c50e9836243f2860c03721d1386626090c08f0f160470c44fb8a8e13ea136c0ed04d904c602d8130887f03bc21f477f81ba1e1a030c0610efd414603f862f01064142334c62f0c6205c4013866901aa343c0d780c2894f06c425345398a72441283ac04320e913de0d884f68313012c0c4476385261d8a3f9c7f3015a006c00e824901ae0f9a6b3c5cb0941356e0b284b0901b059425785ef1fc1201603f80811ac11fce06480cb049200a41f34739887603621fdc81b0e720fea3f8c183022e21521fdc7f301061fc432686410afa01f46ad83fb2276219a3fdc6270c56218a39fc08310b23df442f47398e721cfc39d87710de61fcc2fd857d0f2617143fd857d00fa020412d880c8ff71fcc2be8805207a1fea6afc1fb04b920162ca886c8fe715f43f988051abe1674407859510e520162be86290bf6359a3f9c6290bf601f4040884c8fe317ec2be807d01021fc42ca8593109e1fcc402484d9f1a096a3f8c7f10bf615f403e8081109a)) (q (ReplayFast.packedGroup 6 0x323c2339192970b05945ae85fb10d649d45c2857f0c6a1ebc379875b2402059492d859302a2021c5488c6f249235442cd857919163dec2b191e8a40316745c2c16516ba05442fd8c6b151a323c5c284670b161ebc3ad920109393df62d08c890ac608842a1486b90d63df490bcadf228e2bea7becf7d10d6122c8cb5211861647bc82f90f9819613727becf7d10d72b3c0b291d910d6484487c52158c4e18a46525211a30611f4632859d18c1460e61e91778b3a310287cc86b191a1674648500f88720f9a7fbcfe105fe0a548bb4115822a403a435c30b159e12ec87c85ff0c62458426186630ca621ac7fb8313091629842fd879f187e48b45b64ff7861605948f783010112401c7fb486b861605942fd8bf9230621ac5c38c8f0c523e841898ff70192417a8c1cbf902ca12ec18586270f3e0c4c17f82a91ff6044c0c7516182ca12ec92084b0959f2b3c8b08af115ae12045715161959e458456f90f915a22bec8b38467161649547cd5161a1f22b3c8b38f7d24ae45842458a45158e0f543d7875b24212b4e0a88f9915a545862458adc9efb474c56c4be58b3a2be2567d0f9159e2f946368c2308fa31225f2cbe522c2119c2fd921508fa488c7be87af0eb62fb41ea918318c948565fd8c9124523e6a70fd2151c3d310e54f82ad05fe0c4c7ff85c3057207b45184be5a44617ec7be87af0eb630ac61e8be307aa485a567cacf17ca122c62152778c8214c28f6c1d723d9310e5f2848518192f9660d848118852b3e87c8be509162b3a939c5090a592b3e156862b0bf62fe43d7875b233a119c185927307aa3e1c0a88fe10466360c2df85cd061617ec33790fb0c2a3fec2a28113159e49aa939c48117cd464e8c9849ca42b139419d4be597ca49d4939862b0bf60c2c93b83d5242a17ec185849aa4ef0ab431585fb187e180426387af0cf21d6c18982ff02a2157c60a4be597ca16745f05275985a16746145273a4e616442c18a6ca4e72f842c28a5aa4e33e6470f4acf8c9a063a522ca3b159e2912569cfcd1aa22b4c1ea8b0ca4df119c7c35177a2ee0924936c01b00520e2a5aec62b0c5231aa5aacb5506da2d72935d1530f1e14aa6f2c5ff0a123792207c629081d3f362338fcc97f32fe42c1858514bd2fe65fc8591151949a62e482b8a49314342859248a4cf0c2c8a985930a5214ac1bf81d9249144be2bf912ea4cb18ac3148c20a4c714a4298850d0409496e2608593003a028c1c391bea49f462c61f51538bda143491251458252493a55ecabd1586496c57d4abd957a45142478ab6957b2af42468ad8a1f30c2c87c816522a649868f7925d887613728f7c0cd179d479621a83e1082d454e2c991ef1ab53fae042808b018a03447f550f9a1f20e045cc4b9d810e49325cccb9d22a62e6492e518d804a11cc8c64bc3a47e0bf20f3c1e7048a03625cecb9d23ca2f0a5cecc0f1856121c5ce525f810e00849124bc3978611fc628525d982e120c5d250f98b2643e428f86630982164c8df8085014637448bb8245249143e6014801d0a1643e292dc48315d54966578848515c5495e315862915dd49562628aeaa4a710e426e5251a4a22bcc2628aeca4a313242638ae2a49f0c2c0c7502785fa0d2c1469026959f1644567524d85fe0c04044923ea497021c0448300a4930c2c91f802b248f0584912523f85660ad4015523d850e26827fdc5fb1ff548b63148fa0a44718ac3148c7aa37f46fc20f520d81da117a905c337170947b61468248a3a3046c81881c2a3371ea47fc8f86a31f0f5424d518d8bfe18c4159850d0be146162bf922ca0e7016c83950458afe48fa7becf7d0b0616145314f7d953e16446034d7f8ac61882530c57f14c130de0a882fe9813158c6344bf38a5247b42984bcf81a606dc7fb4a178b3a29c24c9c5ab183d20362c9919a8a3f17fc2c98f9c89f70c4c275449b8c521ea47fc87930ef6131c24f849b02a2172c2e0857b0cf208cc91144eb8c1e0ab41858c36881f189c3158c7c857b17ec33787931fea063415e825d011a4112096c12d081e13ac27d918d06ce35ec096923907a2147c406920d06e62fca406cc9b06e6302227dc4c1061613ec0b2880d07c212bc2f782ff052a3fc41988e1289f70f440969239081e13ac28f918f0bf63df42fd8627241a19bc3d481fb06e21dc47fc84fb230631dc9058bb90ace17ec31387a91ff2460c48e82e51055147e096923907a2463c1e889930a3e31f24c9c5fb0c4e48343d481fb1ff23f4c8c18555142d1da62f78d7f105d13ae91c85fb14da30fc61881fb0ed212ec40684eb23b91da631383d1230a3082275c4c114da0c2c0b2880d095e305411985ef05fe0c4c41787bb0dd63dea207c12d247248f4646840f231a0d9c1b49218881f17ec1e884eb081e31aa275cc8f248a101e30684c102ca20341f183e1095e11842f59174825b47349238bcf06d6164c2038381132645c42fd8631225e30fc4be8ba30c4e11143d78769091e30f409686270bf606f43dc865909d5264e2fd8c29151a323c4c9858b0c4e4742923cbcf06b646342c991ef1fc9463e8c78aa0a3c31dac855518d9f6a12ec8ee880c979f47349238bcf225e162c8f04bcfa48e46349238bcf2492164c8b0834508fa168462e52498b2630fc61e8345231504b60968b68a48f30a464791cd0b2646746468345248b) (ReplayFast.packedGroup 6 0x103c57b87a91ff2157c7e68c478b3a305257bc5f7081e1dac3dd8c770b3a311a543cc550bee2fe40a8812d081e31f453e8af7150d31f62fb840f0f523fe463e8af30abe2bb263ec5f718fa157c6848c6298fb17dc63e8d09a406328630782e50a8a188262acc550bee2fe40a8812d081e1ea47fc8a9d194212742e084fb0cf132862ce891c96e716745b94b7d8b3a2df263bc4fb105d31be526838d128131565fc85f702a204b420787a91ff2247c2af891497f304b418585fd17f10af60fd82bc97f30ab43078aca953b131c264890c880f16742cd8b08825b04b45f2425d8c623ec4912412d84ba12ec0b2854b06162e142f7846f244a006c1c78a9d025a47bc26e8bf923c904b61858165170a17bc25d8fe1046609742a584b1080e04b46378c55091211f45d64c6f8976059425883d122b9315661a85ab185d04b6096915084bb09745f2c165061621342f78fe124c22e3625d816523ba12c2426c4bb02ca0c2c6bd84b323de494a12ec54b04ba1da62bf923884bb09741858165170a17bc17f83130ed217ec2a5884d15322e3453b484d8ed22a745c28bf904ba0c2c0b285ef05fe0c4c7f08295046612ec7f8925f0bc217ec2a58be518de37d422482e507c2188420e8567011a315464d86271099315623e8c550b56316a637c16506162e142f78fe108c208cc92f85e108de17ac2fd84bb0a9603545e784b122ea0f440968d830c52173428082bd181f07b45134bf98bc219045f9c2e50c3d2f9661a8c11171b18248f8425d8a9609742c0923884bb0c2c0b28b850bde0bfc7f08295153a178425d8ff1062608cc92f8769171a37d422482e507c2188430f8d5b0a8a159c32084c323ca10741b5808d04ba17ec5ef8aa11536181c33c4bdf8c52418a12ec1fb217609743798774971b05941858b850bde3f84119925f0ed217ec25d8bcf09620f448a5812c8ed3152c8a18b8d16022b6c8fd85f90ed61eec2a58b0502ca0c2c573876917092e36185816509762a742a582ad0c1e0b9492f8fe105fe187c1198295066244fc3208ff1089203641f0841d011a2e3451e847d147d2e368a185f710992a7654e8b8582ca0c2c6a68d7b07c247bc26e489583e222525aed0a71d611c767bf871d066d1e2e3c585b6960f374c15d4af79f32157a569c3e10961135e21c84d6889311248d54acb8c6248947f0802515952b3e1b283a2959700a42398fb8958b17dc8e44abb8c5217e47e891328fcb063c68481908a971f942a5919691db2aec47347e58a961f9452248eb8b3a2bf2435cb5d11d91f962a587e508fa2ba23f2c7e502ca152c314886b11d62e142a285630ad22b12475c7e517f223aa560c62924111c7633b871c9477044c8ca47e58fca152c58685a1171a2c1a3f2c7e50a962b2a3f2c7e50a9629123f2c7e514760e0492d8593159e0c2c2b48bf30a52021c9244a3b959e152c8cb85f91476103c5698f7c8fcb2b3c3f285630a8a152c5608af715f12b068cb8bdf09122b025efc40f158b12242fc8a390b0a46323f2c54b148a152c8cb87e5081e152c5628bb995de2b2e2ce8af2958b12242fc854b14722b145608b850b0a131c0a892708fcb1f942a58bb915952f5e7fc849c97731f942a58ac70fca12242a58ab48fcb152c18587e496bb11fc4874abb890623f23f2c7e5148b2f9457e47e59576465c1f68a4509121f945604abb95ae122455d47e587aa17e424d848915890b9e17387e48a9721ac171854a953b059425d830b181d264e02781928a972a742a588eb82ca0c2c8b08b85055a4844935454b971a152c5ae85fb10d623ac4c94385870a14a24c9c40f14c21ebc3ad830b18de05444c9859d1b2d264e5dc849b1f9a0f542d58bde91d7496c2c9854b153a2d74435857f11d60e0493148eb91d63fdc30784890c420b9447948eb8616164c156926b02a2496c20785fb17ae264c307848911d62fbe172862097af0c2c156925f098e1ebc3ad9249093a118c90c4bb98abe2fbc9378c188a972a745ae886b0a962e36435860d0a120c2c2ff8631055a4864637816106ca11ca355c2c505f9152e20785fb0616152c5308c6f0ed61ebc0a887190eb6493c3558b8d1c3e31f22a5c30b055a497c2c9925b0a960e0492485288a970c2c156859324d60544307854b225e122431082e511e1152e207876b0f5e1e243ad924f17723f345eb8ca10a9645125dccc7717722a0c2a59152953b21ac8b985630ad215145ae857f232616742cd8a9ca32718a42fd918d8ed61e248a9cf7f088a2f4a7fbc59d22f52fe6185816522a612ec43582ad24323fdc912847105ca2fe27fbc30b02ca21ac2b482ad0c1e3fdc320861ea2e721ac2b18b5d249e15a48b85145a28a2a82355cfcd0d5545168b98f7e981f17bc238922517f3006c8a24bdb8bc212ca5aec30b16ba17ec4358bdb17f2303c5fe8c8f152218a43b58789231a0ab4637926b242245828c6c5450ad23dfc2208bc4981f16746074f7d861631be156860f244a00a48c64c0f86162d748a9886b0b42322430682ad1efa48925edcb5d10d62f6c6078b850ac6306e2cd8c8a981f21ac5ae859d17b7323c5c2856324892e16260859306162fcc1c083871fd6499a5aec86b05c605945ae81510bf62e145fc87af0eb6464c5ed859d17fa49bc6374bdb98362f6c7c3846b181d464e2fd8b5d17f21ebc3ad8c2918d6))) (q (q (ReplayFast.packedGroup 6 0x213224cd215055a17dc096830b089e126451082ad025a113c24c92150bee12fc1858abb089645dc3378749209e13c432084c314ca137c938843902a2105c51d818e89330c2c0b28fe1244a2bbc122849889d70c2c156925f025a19742758331065e12fc15484f8961b130c22784f0915b22ac24088ac95fb467c5d1848718292bde2fb920303a2154c5d84aef825a0c2c8f784f095a7103c5868ae903a22bba453c8ad08fe229a565d0df05712b062ce8b0e9577167463f4a8d855a31dc096866106163744194834b06920a341708249204e006c0948d3e950f189c3148c3e88a70dcc2294a7183f647e2532c30b02be47ba510cc61194a074463d494797ae1ea2426c12d097e0c2c0b282ff1fc208cc14a849909a6356c0c883d1011a44e46aa479f871a1d0a3c3c60d0cba159c30d45778aee18347fb4577892a17f41858acb02a2167431585f714e23064560846b0eb612842bb8a868f071974827454b8cba36aa24cc30b24be04b40b28ff301b20f842688d5a88a70dc45ca444b88ce484a154c453089603620e8c4cb093104b60e8854b055204b45698c8485530aa40e8854b23be469a0e8c2ad03a1170e314919a8b5748cc28d450f8a1e251a24cc46b0f5e47043ad8313186e127215ec2e10691074624c82bd03a22a340fd858f0552323c30092370aae288224dc5810c5217dc24d41d1857a126415485ab0b0213f40e845ab8b0218a42fb8c2d1522126e3378ff50ee21e1a0e8c60103a227e42408a0689330af457c82bd148212642d586010936270a2d5c2bd15f9126615e812d15f50af618582a9057a16ac24285c30932131c53c86010c5617dc2c787828b870aa42d582bd0616126426385c30c02160431585f70f0707ec33c866f0f5e0c4c7fa875b05fe0ae40a8877b8b9e127224dc4fd0b02126a2d5c2a9025a12148a38ad4857b0aa424c85ab057a12142458c0c857b0aa418581651fc208cc15e85c3890a122c53242bd83f6163c25d81650c4e17dc18582bd0cde17343b890108b5712640969259055216ac2428a3e8b570c2c0b28fe104660bfc18984bb0b1e189c2fb876b0f261e7c3dd877b098645ac8378d548aef07c4501449b8aae481a24cc2a9091617d45388c3f15c247cc90142a9855a1264096854b242a32746428c330bf2326454b858506161dac3dd85ab18e6126c2bb82a918b116ae185816505fe0c4c4178c5889330ab40968499151e2bec0fd8c8d170a1e0c2fb9215061616ac63686350f521bcc7fc8bed04662e347f045ab825a12645478afb03f632345c2878315162aec5fd44fb8c6a1bcc27d8dd0893304b45c285f7242a0c2c426849915462a7c54284fd09360aa453d4499855a04b45c285f7242a1e0c3d48ff90c6a1bfc3b587bb109a0c2c24c8ca5161631ec2638fcd02a2310a24cc5f7025a48545c287830f523fe4426830b093216ac5f285c317ea2b446028fcd15ee480c308815108c215142a181e52449170e185812d0f062e1442684990bee48543d4876b0f763fe431a86f30b8605447e68af117da08cc17e8313105e31225f6c1fb1ef5170e0968783109a12645c292150b852f962fb918f157607ec57845c38bee0c2c7f082330ed61eec17f8313105e130462484c70cf2170c15e91e289332e142fb92150f523fe431a86f306162c3c63f81fb09322e360a88a871aa112665c28fe104661262426c12d170a17dc90a830b02ca213417f8b8d06262a8c3b587bb105e29ea426c5ef10992e360b2830b1fc208cc17f8313025a2e142fb92150f0619bc3a484bb17ca2a2c5c6818f0986044c23e8bed06e619e42e0847695170c2c92f816505fe3f8491281e508c21e3c25d8ff106622a2a5f2c5f7161e07ec7c74b858b1e160454f4783825a30f427e8783185631042fb921506162e14611849b0552305a5c2c12d18822b7c185816514de30f42fb92030a8a0ab47f092250b5611840f28c39170718442a14ad3984e12046264a6da256111a3c3c1fb0f0e11d415f47838b1e160453646e98c0a3e4a27dc23304b10b8e240890e825b0b8c096854b0dd2320c54485850c522e0c57a85fb09f63e82374c2e3025a1e0c3748c8f18d6313c30484cb09d60c4c7ff87bd0e42482a374cbe5025a1e0c62784bb02ca2a3457c81fb0b1e0c2c6478b850c1217bc7f082ff04660a541898ff104b21ba47c183311ffe384c2618ad298fb0ab4913913c8f070b8c3c14b718c1211ac2658e0b1ffd1e0e096878309d60c4c5b84c77861600949234b718b0217dc5b885810c5217dc7d04b71970e2ddc8e08b70979f028c87f478389760594185884d17ca17ac2f7925f1fc248943c784611fe21e0c545c1e707c210ec6ad48eb8b3a306a3c1c165061621342f78fe108c208cc92f84bb11d611bc2f585e1025a160406a8bcf22ea0644258808d07a235543c186f31abe2a442d58a8a91d704b447549b983f626e262ac151031d2fe637d903c937326e45244b0198aa31d224cc1fb04b10aa63d48ff90ed61eec304882f0abe1264189815105520bfa57bc4c705fa3f8418981510cf2170424e412d8a961da40964a878bee18d437985791ef504b6543854b025a103c5fc815115ee31dc2a5840f1602167462b4b018abe1d6c3d785fb0b3a2c0263bc54b18ab16746384af798b631d42af875b0f5e17ec5824a8797f205440968a870bee) (ReplayFast.packedGroup 6 0x313253ac6490bfe18fc2fe8be709f116ae3258649032a02342ff863f0bfa16ac27c8a7517cf413c20685731c2929d6324863f09f210f42ff8fd50f232fa48f185b70f220ffa2d5c5ff0bfa313462885ab0b1e163453a8dcd17cd47c62e682b898232b4c8fc8ad50bfe30442fe91f1182d47ee2ff85fd0ae547e62ff89f5182207d456a51f38bfe011c10581d7040e192c32390750e2609e251ec1f11479309e2ff8c2713f207d456c4fd58b0e14843ba86ff24d23f528f8c5870b5546ee2c791baa3df428c86051e9881a352a8f2c3bb07823852573c0e520dd261e2ff898715cd478e2c3858917d12b0e2fe8ba51586045c4b651dd8b022f7a615c995022e30aa8e8c5ff1265261e08b898695a717fc2fe8ad3141e15445044ad38bfe17f42ad855518b124ee4de811712751156324863f08aa13e2476c8ed15a6249a8e4c62d1f4146ee0fd85aaa357090c18151a7809602c28cfc1f50b55466e2ca852a8f171e2c2904e1b8362386a8cbce4b1e76089479251958052008400d830b178535260ea8d48a16303dc0cd91d0a11b12dc25f816c992b0d4c1ed908d06ed03a602180e8989331241ad80c2945f42c45178c94a31b164c29850b182fa325210dc28704352bbe2f08aee9de300d41a983f521623bc2454c25307ea22a2778c0dd00cd35662a88bde99df3bc46ac817d19dd3bc60bd817719e53a2e6538e81803a01d264ace8b02ee3a02517c17b1de1151e8c68c951452151c5175193945227240fd89b6a31f07b40f88b029c1f383c2db518d8ab615442a48a26992b15542a68c94996f162c6ce41c781be05f48608cb7038d45de0198064a2e703ec0ac516b861e0642842c439095242128b4c6690d2d459e1dd9128a03700bc0324d97818e035422d4b49810201fc73f43f183360fc485a468f8e5a1a3a531c0470416081452fc5950a5129760738b4894b714242b1852a935303bc80d48e38212365a46bc43706c20e8a441c8d7037a220a448c8e3124e06f444845398a723efc29748b586b6403a2d8c42f0b6116ae45a85bf0b5522d691a8614915322a4531855b135122a645a82e5115122d62a28fbb0cba297c52e847d14b522b62f584af09660da48074761915a22d2266c4cd02b2411c3b0417385c205ca8b1c5f522c5458602a8d5e9b5f10146d751598cba186a8a9ca211ebd454624b8ef4a297090409641b980b206e28a3c62308bd3fc601880f902ee038c0ac8ff100c945161f78040a2870b041658ace9a9b06a423c8d4ca27f0eec657513981f206640ac4cd1875e0fd4668513389ca067c89d512f821243a234fc0310d3d44b60d08132a25711d41ba4d47a182351c09850eda14a30da86fc30b05fd42ee15582f09c1f383c30a4a17814e285a3c1c4bd0f05429e2cb91689d8b0f047624d4581be3512453c4bb114d3df62ca8f7c966b189c59a4b4d8c4e2d32850c5fb237531ae3188c6a97e7183c32e8bf29fbf0d947ef5069851643b220dc05b20d1106620d864d083141be1d5803500c9418e14d829901b13fb67f68a8aa07701140395027822e43da808c05307153ff61208300960f2c1c61b4c078afe16246034cc5810a022c20f4b9d8616021c04480cd019e33145ce40e981d202b27fbc5ed0bbe0b627f8d0470cf93f461878d3e9f9b119c23b4fb1836e0cca7cccd73035e06427bec50d040214aa374c1950322040c8924259a25a1ba211bc23704b1384e1558e1283e707cc4304b4d8c5a18a45a64b358c5618b459a4f278cb23c9a758c08701123f8270fc6450329357e0458d5e9c3706dc17f4e13862e0bc2705ccf50961229e0b188a68fab194c3ea81909b5713742584247851a091a6cbc1ad027935ee02a8528995300ec6544d65835e404a6a7c0251a9d357e1ad802a962f2c5c58c848d164d2c5e2458b169ab73ed4285835b0a5d3556005872e9a9b03dc0994d09852a093a63bc579047531ae01480250c5e404c81d80d5189334b406146f98df20ae2621c5fb22cd30e614b8222986f0c5c19c4c0d87c6105a602c4bb08e2058c602900f0965301625d88d1095e0f9c0b18fd697f718445c885f097eb07b47fe4b17891e2c5a5f6c1ed10c12f9606480c706652f5e52b848b14a92e461578b9092ab013c4aa4a5994b22a3c2448a6e976306d40a64b95827205225c8c2b100551c0e18b8fff0e060bca5c6d15915aa120c55b4af7814e3aca577c5ef05ad2a762fd8d6491db2a7448b84cb121d23a647488ec95a7247c55dc4c512292a8679a90a11c812a2e02981289477183c51d4a7d897e46a253cc105020e17c251dc2b105ad288679a82291c81285e260873491a312ec256484d88822132453c471095d21362c48d9c8dd3180c62f4577888a110c5c844eb921623cc23f891489372354468847f11ad126623783e683a31da442682ad0bee04b425f830b09320744275849b15fa113c82784f10c82299426f8439082e0dac70d8ad283a3103c5508a8303a229e224dc40f144112663b484990936285c240859d14f9126e2bb848109361674576457789fa15442ce8ae1183207ec37444998ed2213420782ad0bee0c2c24c857715762a8c0e88a7a8aef2134156812d097e1974307861f05ca15dc3c188a68aef15dc53344998ed213ac24c484d855a2a2a24cc629055a17dc1858499109a2aec5608af72406154c5ec484d855a)) (q (ReplayFast.packedGroup 6 0x84c7378f910d210d1e29983dd1cce03541a38e7119c239e41148d55000233a21a3c2771cea0f74733805d032e41bc33d81f70e5e01fc0058e61216a06b472f4325810643fa13bc3dd1cce031c13b8e27064a39e41a382271cca0f0c34d4347868e09dc1e18e26868f09dc71380c700ea007400c869b064a39e43db8ae51ce203346cb8a89075a279a192c2771c4e33ac6738e6b079a035406380d30542339422f844d1b2d09de1928e6f1cda09dc735432587ba399c0cb80d3050e0c9472f81ad036a398473b8e6300fe038c73583570b5e1b041a345af87ba399c02e8197085e1cba1abc33519c90d1e27281c4864b0f747338197064a0d5c09a8e61036211e473b432587ba399c143819701a61ab47ed83470ce6199c1128e651cd6341c6728261066a398c734832501c602040e785ae8ccf0f7473380d32212199c7328e691cd609846834fc181c6398a7c8d03500d535561ee8e670452355473b83b900d619ec85b81f71f2239bc0d981af1cbe398423c8df1225933a61ee8e6700ba065c82b807f1cc206b46744ead9f72093a6aac3dd1cce065c0da81b71cbe431c73741b9876e06e2348c1b3035e355472f43dd9caa0f7434880d501a63ab4711c53d044506e621381b88e3f1af438f833a8d231a4473543dd9cbe39b41628e6307ba39e406a8ceb19ce39b429e91429aab223473043dd9cd6389c07183dd1cc206c473b842f1c46065c066805919d6339c834822b1cca39b40ea8fbf05960b0429f85f1022237ac73891011f82355433d50699cde39dc071819720e20d1c83451c984c20a821eec0fb1c46389c1ee8429085a39d47398361032e03547138fc11ce20eec1cd43dd81f601fc0cb83dc9c47389c05a8285051639a47378e6b036606bc72f8e611c463994019822b0f65388e1988e22a1870a2c71d8e6e8d230a3c736869122f239d2348c0ef218603bc348519f86a60f6a7d5c3c31d023eaa8cbc5b51ce940e60d3805b001a422c09b90bf001e0872006c00b001a40e28c3ce5f05a239ba8bcc5b51cf1446e3668066a1ff235c73950e1858e39b285ec0ef01b1086e731821b00b2017c06d814f05920b841638e671cde0a1c0ce872f13420204732904d9cd23fae130829e84373fac6758ce7085239d410d8e6f059e0b4c1b28fa49fd7053c1638e6f043610a473a4fcb81e639aa10dc0b7084633ac6738c111c4e053c16482cd0586399c56783650a66329c1dd83c11ce239e488082290cf6412410d4f2d86c23e926f5c35f1bd53ad619f8e6c9d5b00a411083a29d570e6c06580749d5303940334e55859239b271dc2c51cd936ae1a98e711af30efc3e04d1d8102438268cc7311ce533a636a8e5e99930c2c87f4c27984e39e41138e65199239b2613c3c501de01e4608c1431cd92fbe0bf85b51cea39ac14883e88e0b1c1485d4bad945e3ab25cbd1791711136e26d890a95872b0c76b83f51ce92b0e1fb83ef1ce51a9e2ff86a693b703dc20d49c381ba3f2a40ac04b0255155e2ff8ac32236155c40a49bb8e860e341ed493b80a604aa419c659172d20662fe8833103211f42428ade903320cc2fe8819184d20ce2ff85fd1066309c2408c8503ea288a419c5ff0bfa11f424289c2905b27ec5148481141120762408bac9033120457d481592762782409c40523991fde02791d08feb1fd47968f47044a39523fac7f50452089c71d47f59e3608ac71f44dba30e2302177c4db05de03623e9d1970fa6304471c47e18a2e2e7a3efc9bb134a276a3e9d1970456089c71e47cf85ca0b523e5c2710d151f1e07787c1809201d23cbc3172391170e2c185c282ff05fc2ad87f509021fda2bac1171ff505fe0bf8d7885df0344066808b010e36aa0bfc0d100460e8c2a2865f0c1a15145f787971fd602140438017003e04a40c587c701161f3c177817f103a0aac3e0882d102a20ca177c7cf002e007c0948085010e062c3e3857510261f2c15588190fbe06f475582ef1d5115d60428087031618b468c8ce91a3a05e43f0417f810a021c00b801f0252062c3e3881d05761bf480586bd0e321f043e9808b037a3aac0bf8eb5067215d41768832903b0214043818b011620643ef881d102b06f475585751d69204e0428087002e007c094818b0f8e3fec40a881908fa204a3cbc54515ea034401186450f2d3fae06880231af20e6c3c383a29f3f165c7cf4d7990ee167443e4cc580460e8a628c58b1f412c1e1558b06982308a41158f18893b11ac24e4be7837a47825efc5931fd60e046624af5855a3ac2575c089010e0ab41814ae59cca145c7384ad382f2070a55cc089010e0c241804a898b2635e253ac5930a5128762ab919e82d30c240b48243178505a60158169249925ce2ff89731bd1173685e85cd0a3928360728dee93db32b42a142198396089410c49c3986607d450045ab95a6304423a85ab138618fc32484f90bfa2bac24691e51571270e60885ab1386122c57249c38bfa16ac57549b193862bd40f88a408f17161c3c5498793622874544493f83ea25122d5cc11022e11d456985ab127e1e444c345ab982211d456985ff0bfa16ac2458a0f18b21e460fa8fd48b57192c0898649032a0234608847515a617fc31f85ab14ea2f9c27c843d0f22304423a8ad30be607d44f6858d17be28325f3d04d140d29d63258649032a17fc6e68a751362) (ReplayFast.packedGroup 6 0x10cc1cc8e7708322b0c41943218082389c0cb83211cce0d1c6818e690b3e421c824867b00d601041dc8e2686430a3c0bf81970641077e0ef8222868f05fc0cb80d706430fa48cb429d8082389c114822b1cce3efc732410b809201c2020c0411cf2042c299919701e23eaa13bce6b1cca08e614691c88217042c2198e75008245e2085ce6b0216010473c817f068e398c0cb80ef1a0642f46568e690522399c04081cf1cde017413b819d078639d410e8325217e16ba085c0411cf205fc0cb810b1cce39ac0778cac821739ac0858e77047239bc32c8e63033e10bc0208e7902fe0d1c0cb80ef1a0639a48438d1d0dae0c9438a8e750b6215e47968e728473010473c817f032e39ac14890bc8217010473c8e63032e042c0ce8bef1cdd042e73580411cf205fc1a3819701de340c85e8e69052239bc84386d321a61b3c1c680ef0002065c11c810b053a0d7c193410b866a421c3679097039e0c5c08542398002065c11c832106bf39841759013092a12a4739842d1b561e92020c0411cd508fe1e2853d1bbe0e82020c3c51a2e39c411f8e5f06be11e40208e7686bf0d7c73a83a71cc613a45d5804109e10d7e1e68e6a847f00040cb8c11027908568bc81b91c4506ce0cb8cad01e639d40d1ce6d05920b1416582c11cbe0d7c737415d8592053a09bc45b097a117a087c19f1f29042e0a38251053d02de040801fa04241e2002c0cb073500060858e5f137603d40008423087610dc2198e771ce639d40d48083064a11e409b4001804e0e6c0028e671cd6065c000828f0ccd00160878e27003e3f6c34086ad0ce6001473580b70001043e1e18e751cd610a40004005874a26ec00282291cf20f041de81b31ce9001603380050429007e00f80bf000239aa00fc10b1cbe03d485a40018216397c02d89bb01ea009c000828f05220a347338e6f1cd2069c040815d21160c9473a839b078239e429a90790ce61ab468940018216397c4dd80f5004e007c0cb8ceb19ce03641f490bd01b639d47138e63033642d420d8fdb00fe00043408e6100ca043c08883a5076e3f6473c415da17e435c83c410b834604340858ceb19ce39ac146828f1cd2399c0ae86cf047e14cc8438c271c4e08a429b8e788b3f3f04713423f8346035c01383a282bb042473081a31cd60a44737828d1cd20bb41478e67039e1adc06b89bb01ea009c84b9047047e05742bc859e8d6f042473081991cc5068e0d190e11cdd167e24a8d0f1ce50c160cb82291cd642f471341a3803e065c0d180db064a0364104c4331ce9068e10481091cc201fc4dd81a31caa399c02e83050cca16b434c8673004e167c73b86b70a6a39e446b839f0d2239cc1de8e75092e250473846b786263954733810b0212009457290791cd1167e0138cb4860b10b487f42098c2214cc0848e6103460c4c72a8e6700ba01fc086810b137603d40138019004a33ac67385f10a122b947348305039e0bb4372865b047e09442bc8e7318ee167c68e86b702ba082424a8e651f9207c473b8659168931de013801f032e108c21483e71cea112465346e580fe26ec07a86e5212e1adc526815d085a12547f28e7295cb093c84d82488a8314fc2a085f093cf3f2c73a49bba1860a2473343dd83560b1c73741e1884e0164192908b216e41ba0eec429087a39cc56183dd0af20d4c4dd41b980520e8c46b839f084610ec7398e770106279c73381dd1cd215e40dc83c5077a389c7388e1109c60d4c4dd865683730774734828503aa39940f08e77064a39e45728e27045600cc0dc81a90356461a572ce791cee10f41df8e6309e214b457291d693cf10ec73b842322f20e941e283bd1c4e39c470884e306a600d432b89c70e8608941c68e6507b6075c2bc8e6892cb0724014801b0a66144430882210a86399c21f8289043a389c824867b0d2239d4192906f1b4239c4732852512c91a461e08ca68ccf10a42168e7519da39ca1afc1a700b60c94333835f0cf642dc0fb90b5001616ba1afc32519d6339c8378e7106be01941d283b71cf214f41cf4667834e016c1928001000642d483385af88520a2c845444d80ba39a4040867b0e5e0fc6737819d1cc50f76192843d1ce62b0c2128446879b0f340798e8a8753038c0324357833e398a109c28518ed010665580411cf2007421f8e6a808332ac1b08e7306b239c41a883571cea2b0c2128e7507520c9473184e9088e1d14394804104250d5e65580f11d010d1e0cb827f217a39aa13bc227042739943898e6a832f084c7138197074a09dc73a80c70f820e9c7384213832e09dc1da8e74836741bc738419784ee39d40cb84271cee06d472f8e63036237c419284e9089a0fc20cbc2771cea0c941ee8e67032e084c1a383571cde06cc0d781b71cbe37c473b8479051204da1abc2771cea0c9410983471cc60f74733805d032e0a1c2cf86c706ae397c0da8e7709ce0714226c0c701a60cd41528e6a86af0f74733805d04ee39d41928347032e0a1c84590bf043a003c20d434784ee39d419283dd1cce01fc05d8e61035a06bc0d88e5f1cde39dc23c9038864b039c73142138a6609dc73a82131c4e398c1a383c5077e39e473884e9064a235c13b8e7507ba399c02e819701a639cc5618353088e1d143a087290e5e45141408e651cd239ac0eb826104910d1e06a83a084270d1c1ee8e67050e))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2bde04381ad1f092ba6019822b1d510d060d78df4867b0cf41a0865295cb12a47e44add897a164c2278381082d2b2e3d982f4958704b4554c5971f3922f656e8ae9117a11f457c49d3851208721e7c9d3079d279e18782bc937715148ac49058c120c5c3b690a51ffd22f64828b0b17e622f2166c661097e0c3c6e182cc928f05544a349ad822631524b2c4bf09e5254e2cb8d6a924b162c33749138bfe42ba482cadd09022ba2480c567105523a62b1865e917716742d08c9e9117328c2cd8ca490d712e42c983e306fe107a419c5f70bf22e7a288c511049d1ff6474886b12011ece04090ca8f5b1c643b647a5897e13e23bdc1f523ea40f23abc2d905b60a5c0ef47559e660bb479e47338bea444238ac1f50a351a3e01d83750d1e025a28dc5fb0f2618d43b986ff23e2146a372c1f513591b560da84dc8d9f0c5c41746cb9d7a3c347468ee31e5e3cc41f98d468d6f066c0e1469585562b2a178c31d0eae1dec178416b82d605c40d884ac827b10b409e468386ca0e6a1c7c025005249b4544838e8ccf222c4828117117516c621084b91a1e10622cfc66120d515b61d78537a26642e41d4453594ba40c4558451d81f21a7a28cc42b1c01113606a8fa8885f0644025818e881719bc2e28518880716342c18c9a87e3040c0b643e9809602aa09bd123026d0d2e0fa834b057d01de023807686d30da47da43dd8b12458a1e6c5fb1f410e763078620872b0dcc881435f8b8a3e4a1abc311031d0d2e37d851c868f161c50e4123804e007409141ab83563a62192c587190d0c86183834885c70b8c492890908fa244a182c2ad1bd90b8e18282e312010c16245914e859b198418783488587238c16c429d8b2e116a12bc2570cda0ae213bc5950a5d098e07d8aa8847307d4512421b836e137210ac5970259082631585f924e107862cb8af68373102491d41b3861e0d2a0d5cf4d04a63c920d1c6431c3d065e0738cdc827b0d4c6fe413797a22f1a020c0eb04ca3b2200fc4091f7900060d98e6d026e397c0208e27003e036c0d58e65006604f41438e6f1cd60cfc1408e69034600040cb829f04c61ecc73082f91f02425480941ab827a0a1c7378e6b067e0a0482641a3827a010471381a31cce0a1c14082251cd639bc7348e651cda0cfc7f5413d827a007c21489e6827b04f47338e3b035504f609e81371cbe007c06d80411c4e398c0cd86d4827b04dc72f801f01b6032c06480c50082389c02c8305044a39ac73c8e6501e639d4731819b027a1cbc33d81b90006106a09ec1371cbe398c0cd813c8373007c06d80411c4e0ed403241ab835606ce73381a38346279c00f41ab826e397c73781a7003e036c06580411c4e016486389a10452399473c8e6b01e639d409e872f2116106c33d90bf001e41bc10e8e710a66338209ec01f01e639d409b8e5f01b601047138081001639a485a89531fb639c4340906e826f007c4f38e6b0082389c1da8001032e04f400f80db019603146758ce7029e0b34161821b159e0d9433d8965005600b40324057874a1cc200fce6b036639e409b8e75003e399c147853d0429007e09b8e75085206e40d58e69050202040208e27026e39d41928e6b00ae016400f41b99cda39ac66083f08357010471381ab044a09da0d5c1371cea0c947358057032e39b40dc8d030356108c21d84371cca39dc73981cb0106424c144867304121eb20dcce6d026e39d41928e6b00ae01047138059032e39a40408281210e42fc33981e103720364211843b0d3239dc104c3dd20fe397a0dcce69011606e473941e19cd2020419280411c4e01641488e6f07e216ba0dcc5790ff906ae11c8e6a826f39ac0cb81b31cf210cc0d58e67026e340c73481cf0782015c14f825120f21b3c84b82131a3106ae147853d0ea904de0d98e7908660f040cb8d031cd204dc76283ed00ae06ac201840b1ce639c4216857906a60f6c0dc873283bb116c09b845f0b2e3f720dcd0bf20f1068e02081a31c4d06ae6758ce7068639b202bc533036639e402b81ab1b4a06e473a8ec51f5e10cc14f81370e6906e602b915f036639e429981ab1b4a39cc0208e271cd206e480c8e70837315e421e842d006a0eac5618c950a2a15b20d5c3a50412399c0d98e7905120f041de8e751ce206ac0cb8d031cd214cc46b8e7503ba13a473141ab887610dc73b8e73010606e202bc2091cce14cc0d98e790082389c02b82a101ae09fc148828d19c239c401a81ab0ada36940f08e751d8a04dc2c9841e83c3010471383ab17a506ae0d98e790082389c1d283c11cea0c94214844d0752398a02bc2091cce14cc0d98e79032e0a641908e750356015c7348081050206e473b843b198a03620dcc3bd1ce20104713835703c1015e0d98e79077a0104000819704c2340c02b839503723f5a0d5c299035507fe11281cb00663aa40ff86cb0d0506ae0d985330412399c1908e75032e369414e843b1cee39cc2128083064a0cd40208e2700b20a2475a8e6f0cb206ac34a429d853a0362190c5331cf2065c21983e907820a76011839c841314cc0cb828f04121d520d9c0411c4e05fc14e85330642399c0d98209851e085410443218a6a0a7210cc2190066446a14ec17f0082389c000819719d6339c190822904560a747338e651cda32b40ea82cb058a0b046f58e71076239c4737843b086e) (ReplayFast.packedGroup 6 0x9d2503c0c901ae11724fcc55b11351e8e2ad82d5940e27e2038c5450a1214b430880710a8505763d1815d029104ee170832d02760b52591cb23090a2c9a4c2cc2d090a30624bcc98512f137c625b86529bbf052c0a68045235d374e0a5814d024201d26e1c0c721f136be07f815a93f327d424289f89b570cbc19880d885b70b5c16d832f19b10e0e7da8383014a46fa6d3c275133a09e26d0c9e309022782341c4330d0535562a88d549b2f3e1427c432186520c826c6c8611ad7374c3b642cd85c20b326aac55b1412156c24089fa9a8f238c16f4d3d814a1082699c6270c52326a5cfc1030249207640e8b9e9a6312f427c4bab968a131c2658baa9a5f0c44696c0a7098206420d9c661036525962c39162859b412c166896483b709e40ed899c937b3ee412644a1a3320b7a0c0c1810941269e4d389bc9a3b404c8b549a783f6269a4d8c31113611aa635482749a3317bc3414d138c0a1cca687c0eb015d33be0de833a91cb0dcc4724ced92a6074259fc555167d2e9e6cb84f49707165c8de4a41862631424d8c597014e09ea4c9c6030e65261e2c38a9c92eb189c4ba8627130e2f645f988f2930f189c49b4975978a479c5d34937976612045d34453974a114c5e548a98c220e8a110c22117051fa633083488e730c2c86c46cb892a0562327c60f22b1173e3b7900b23e240f22e3c311014e165c13e45578622165453e4541a06a420227bc19f03851186029899285270e0453a42738b8e0aec2e485cf1b1908fe2b492770ad2186c2ef852c8357011403a416b930e26c200cc5791eb1001600289a9073608fc32f8433087633b2002c019047e20ac0388005047e006493981711ebd01b674f817d1e2900660a1814505c20b9400c907500e2001411f9273135205c413981ab20ea1cc41cd8fa508763d9436584f10fd2261c52040198032176403684610ca219143278d6b22ad01b6170801920ea01c4036864d05261182036c2e505c20b1483a814500da05ac230417182e2154488a4171a21e44542aa89e882d7190483a873880db455c0ca85ef05fe13dc2798b9880331cc400c82c501860b042a040199d560b140368019002e41d40a28071000a08fc93986470c96176c324819502d625d413d82fd1fca05c48df88a919de24dc6d38db5075a155a4bad07505c2118432586470e7301c4149c9a904f905ae32485db0c9625d4149873102d612b470d873892eb0bf4398816a9153349469e8d31000234bc4548d20800b01241df807506b20efc0024071808e075403880750192032c3c6823f224e25d2676c4f1173130e603e80831d09298e03f907293e3321462c847d186514fe18482fc85970fb41f3413993e215546004071877e0754038823f059625d40ea8047044604e410580cf1ada298a165c3bf047e14fc0ea8047187233b453185eb0582088c2f282cb01ae1a9c7ef4ced9fee298a29fc23f0a7d33a62bf9162970b11d401f837892eb011c105850914c501c611f804700e203243c6853f877e075429f8a6292e3066c85a496f92de25d42408970940f12042458a0694af041c6f2820a9493011c10549cb99ca035c28249b9a26a24ec297499d809a082a4b6c6270c5a2d3a4b3c5fb022e438a45dc4792101222e26384c517651fae246848b14ad1fa627284e31e2d182e4dc89cb03e207d452445a595da12045704585853e3d6a282c0f308bd140645d888a88cb06c421c9015004e34b218ac5e30bda150a0f9cb85152e161464c4115862226244bf811508fe25b208ac311022a25d4184895f0c5a255c4c481f30c16267440689990b0e344a0f9c311131225fc23289570612257c155862d0bf607cc4cc858719da3e5a0f9c311131225fc23289570612257c155862d0bf607cc6748f9683e70c4408a8975101a2674280899e822b0c444c4897f08ca255c184895f055618b42fd87e90fd60c344b38d0f133a182c2c486350f263e5c39086ff0cee140c2828945067615340f983cd0b6e3fec07385a508520c5408a4d0f862225fc4c4830912be18b44ab858908fe25b468789991a2733ac4a24d0f86120c444af862d12ae193c82d8cc08d2b07d42aa86949a0f16243d44ced862213f44cf4ceb8aaa1c52674c57f133d339e2fb91dc99bb110c2db4cc58bea433a2a7c6030a9e1852660c565219930de284827696bb0ce488c88ca967f161c38a43859efa0e12484c055167d22fe06e902a916f23fc08b88b680cf0e94033488f9212223c08b88be93a306f461b47578bda1d5a4a1c2ab03ea2d722ddc9d11286045c2dd4cad8afe2f82651c5ed05620e1264fc58711f132560bb8c3698ef178c2ed85e90bde3ab262ac3f3138505ae0b584b28f3f06643cf4c2783323fc22b6c0350ad92f460cd8134846f161411b4ae9804a2f420e8c51503a10ede1db8ae892cb19844b2439d85ca0e72608c0851a65303606e901a980b10c46d74b9d82ee44e2011c023173909663098258969301f45a442b3835a4092076c0ed23d1079e15981e68b7318ac2dc48e181ee23825aec58116b9171e2fc85c697df18348ba4bd1803230125cec01717392f1e25c8c0c84b3180412c4bb5897a413a5d4c4ab2389026e04d916e968b2ea45dd84c917692c2e398912908392b4e02890028f3f037c569469988560fbc27389410f3e195a0d3c05b034e1a6257cc43121e5)) (q (ReplayFast.packedGroup 6 0x165428682010a5d2e0e31784b9170515662ac85f0985b436c6164da18ad20e72161c2ad05860bfa6a3cc6b0fc9331626085930fa91a2626086889337266c6628b049937168464d4cc5822e30d2651c5f90bf62b6a616d1a7029d30a614f81710ae63c925f5c55512892fa64cf8117187928f608b8a00929b29bc08b894c947307d40f88a3893c707d451e49b588fa12244f148a59cc6115a44ac8bd03f626d2449c895112607d44524be1a0fa3ed218ac31523d528761878a1c979f1cc4585841e912b07ec44a46a98d52120424689e2974f0ab470949a58a2a2692591c59d11792bf61219194959b06c425484de95931e5420c4ac5958a22f2545c0a7062213046e68a8b03212b1e26080a322d9295e0b08fe088a3295c614409f88a2027a545c1031515298e8d68a8b237d28ce2ee917c943b04845e74a09805245fa4d6d0f7135a42ea137c26f0dd127ae0d88ba6932317dc2c3866e92bb1c8c4ae49658bee2642205c5bf0aca102c5f445bf92ca01c42c48d130b7d259620585651a6516fe038858922c6102c2b28c5a88ef0dcc23b440b881601c430985bf12de259450e8695022e27aa4b2c58117c212045f545bf958e1204564458d88ea1a52205c0710b7e163450e858d00e2102c1b99163140516fe2c6916312ca102e2fa840b0b7e16f477749f38c4e19ba472c8f912060db447748e19b42239234accc50b7a17248064383803a0e0a300c1a114c516462c38694855f0abc65144038b2225e21eec7330c0a28221a3c071080618041a389f3140628cc1b988e0868f0f741a384038c02159451585651806100c69991a5207d18062b286010c4e44c439943dd87ba16924b2c37315c10c86170832087bb15943098dc912ca15946e2856507ba2b3205dc0bb16461cca2b2cafd0aca1654660893694c30c447114565926e2bf42b28a6100e2458c61689848a930ab46a382fe844735542408548843f087c1114d5b9c4e13e2631c6270c52318a57ec07104b218543cd8d5b0a922bf26adc25900e218543cd848115fa35562bf858917d52bf62fa876b22c635523abc5eb0bca1d5a49bc9370b3a2bf268ecd5b018532b625f8cad1a3927d62b28c2c8d5327d44f040998512026210fcfc3043e1aa2250c4a121351aae7e186aa9be319846f84e6f99ca12ac0f04e6d8aaa2a5a596cb3d165211f45964c339402155461942a7809a0a9a547c9d50aaa2d0a53dca6f14f611f45474e6b8b16161c4d94c29a33a30a2734cc61191a2e5e23e8c3c85ab0b545118a0f08fa28024cac99512fe11f44c444538afe45221b7c36f08a516e65cb8c9c87ab0f542dc4e6794de2f8c049897e989346c47d884ae987f318c2408c3e964716fc6244935964612042458b2a926324c42ce89349ccb11fc4bf48e591ce23944774e63a386107a600cc010b3a462a600d17b187d0dbe1b78c3306da0dc4600436f86de0dc45f14e618b12161c6004e5d8cba187a64fc589193d37c63178df0989317dc8e34a758b3629d25e2c63b0c5e18e40618c49178939660cc819b0d2e41dc3684e579cb20ee41d683b31cad396672c83af074e397272cce59076a3de272fcf751ede0fdc74f4e55803a0e7a129cf1b1d1e094c799401980323d225e2c42117ed2eae1fb89c2968b09848f6488b97562d144458bc49c7700c401780009c4f10d42794c5f8b3a166c62f4c4fa29a30c25e0cc4f175e2e8c23e8bc0989f389c8b8847f189d389e8ad8c289c4718bc25d891297d32fa42408bdc9c27379c287c50f17f532567098c9521ed387e2c58732881718543cd90fb0ede102a70dd07504f938462e584769c0341d471f4dfd986a120462d4add901a235c56e4ad9a0ea345c13e4a9b95362b542428ad89abf0f541fe4d598afe1daa676c593219246325e3c59306fe2f1a668c27b237209f261cd09120ca06525ebd18111a928de70c8d5f03c126964d287df03e228da470c5f711c118ce06e863286bf130467640bb8b7a0d7a05cc0210171003605d800c95131e8c5444bc3897e43d2574c02715d11e8e28587a2957301fc61c440b8bee102a534c05920ad23862c08d588c6700ec66844cd834a13320f3c02103cd0e3e01888e086bf18cc1af40b980360e3a006c0b90019065e0cf819694b30a1c81c4219844a08624bcc62d2085123e2478a5882d32ae40b447eba4962f0a247cbd70fd6123c534497792f2122c4bb4dbd918612044624d198bc23462052c01d014a014c8df4da186e20dbc47a4937926e121c2468c189aab18a4543848118c532b625f8fd1020645aa629cd0305f92e56320864504e90a9e13582a6928f11ac26589469537122c8e94a758b3a325a52bc48b243926164c2848b18a5282e8ef91f693f3119c81b49f5890e27d2468c31112251e8e1bf8a7484473f0c1114559821a0b622a4c5891959149e0268051032913be25f86611fdd0e164688d1e844316547ee42058afe162c54d40718ab601c42a489fd0902282a0aec3491b7a13ca038c2211b42355410285950a4e01c42a285090c2205742a14205840a088644c848113f108160bf85591aaa41541be8da100aa2e442a285090f4608147be8385077e01545ca8a57077613ba102cda10ab2355482a80550a12151411082049b4335542a287a30ab230b6866864d0c8249cc1dd84f88ab315646d04b278b2a0e12111c223051e) (ReplayFast.packedGroup 6 0x4a6029893306b20e2c2c98dbf1b8229e4295853b073d02e6029893306b20e2c0948ef5005635b404f85251e6a02e478d80bd0542034c06b828d0522079c6708f331e7a3aa4176848f157a2c5c0f689d48a4b0d6405e89091e8e1f0471f83b90a4a454c293c9e1136a2792292c2a101ae0e6a094c05312660d641c58593010e040c6b689b900a624cc1ac838b0b2613040c28b0a824b014c08181251ba604a2092c053024a1f040a6450d88f232ac7a24419817a0e9c1da8f3f1c7e014c03a43d388320f4c86d450789d23c3a267c3c31c7d108605e843108b9107e09f86a285f7420477a427787ee1a3a11ec3f3088d080e1fb8a6d195104ae022812a8403309c77a41c189d208f41d440bd883e02f478741b9884a3d0205ec2fb1c7e00bc05e827703723d0c27483a90cfa1a0434290a30d8e1d1c3cf8ef504063cfc10083ed07e60702100c27703723d0c06d80c72182025c2238ec1084a0802101c2fb1c7e00bc13b83a90d0a1d1c33e90a303723d0c27480bd018e0fdc6548e732182080a1c0cf41092a10944ae894085733bd40e0d0851e8102f60dc8f431e8a138c20f8f4505720e040e08f41017a06e47a1842704ee036c210867b0d0a1d7c3a3844707da3f9c24a85a9099d14160bc8ef4884309dc60641c183723d0c213827708421d1485b8f3501d603bc0e08e8e884309dc0dc8f4301b6111c1f9841e85730ae420fce8f01d63cd215ccf0f00fa06e47a18f45084e0ae40cb8059070338fc17dc0ef1e690ae613b81b91e86036c33d8741088e0fdc1f98f3f1e821cc41df901b1c7d09de0dc8f4301960e941d391271e7d080e76082019e8207760ba81791dea040c87e41c1981a38fa0dcc0f31e69064e2fb8db682e717fc344413b832608cc6b040ff97f20ae2051c0a3070e107a030c3b5138d00e62f290a7013e165401c919b0a520e04030909920ea056a030c63d00c201d43e380c9013319ac13c40618c5e3f940618daf058a0faa01cc63b0b2a05cc01c82610a4a099c09d8420807318c40b99157013e18f42f485e50bba179c1f6859504a2149c1c0837f15b245a437086ef00ba06e413e86b301fe00e420080610e1e069404c41b984ca056a0b9c5e5214e18f4317809f0b2a09440b9827b1bc2141c0dc840d1a2e030c07f86f70e021b840e081dd05a2073421686d10af20a1402d87b282e718ec317852502e63f9439a4173813e16540b9862f0c7614947f2841683bb396436d4173a13204ee388815a813f17fc18880a7013e3734696810302762aa47cf8a61198a359463580d301aa2f141278e22827737341888d2d0206021c04f80a7027626c482e820304023a0451b816f10d6339490f9012827704ec31b8dcd062234b40818087014e17fc0b98e8106fe21ac50b907d05f646d46f641739b9a0c446968103010e027c2e381dd24b635b413b837f0056090c0b941dd8b8e0a341888d2d027618dc04f85ff02ca39bc756413b8c6e37341888d2d0206021c2ff85e10bbe429c09d8a8904ee185c1c0837f17f615c20b9c16f202504ee09d8dcd062234b40818087014e3a041bf886b142e05cc8da901282e737341888d2d0206021c74087a30c2e029c435813b013e057c74c86628277177c85385e31b9a0c446968103010e027c05389b120ba0804740816f146e21ac6728e632025027e28683111b9a34b408191250a1a3b241888d2d1b8a149470c8711142e10c42608595013e15a48de850502b5027e053850d1d9237341888d2d02063a044358203040237142928a171c3210c42ff859503ba203404f81730a7204ec8314173862234b482e834102e5077650b83111a5a2ea46e681031c3210c42b8850520ba279c0ee8a392341279e31891b5202914168318505035e19844f3450d9d92029c18885951b9a34b4081850d143a35b4297838109822f3a286cdcd062234b408180a7098216545458a630a1a05947094dc59b8a3b2604580c501a2412c7644dc58f460c446e28dcd020634b2764c1e1142e0e0422f4ec58486074263ccdcd022643dc8058c7885e3131c0aa82f09ad735ac87b4ac7862e029c3b6871920160c7487b8fe9217509ce2fc82728893165c2248ac7146d384622481e08e971d2c7084d4783da3dea31cc0e31629149e2ff852f0c7217c2137d1370a4e09bc6a3820a84df09bc1034ca38bee328a75ec1591d6b125426a494d929a291a6dac2071b6a3aae8c98eab231e48ac52344a5894a1352755ca29231e2a5a754c60d1afd3a66120824324b60aa451b4e8d8c6a48143994e8588fa19b26edd0ed0d9d152615686ab0a912fb60fa8d8c976717ec80e4baf98a2376c7c7466d975e16745d9423783da08dc3368bec992b1c8437f870b19293a06101820100552abe30782e8932b38ec0324905899224124bbc97713292946071806a934b277c4ea831714691f7e4d287df155e07b45284e7984f609f4727c28d223d2e9e1df905495eb1914320829f02de340c13d4a6b94d647fc56d4a398c622bd45d3424b825a092a4d3ca39134d38d67278e53092e38d272ec5ff1cb939de2fd90e29ceb09841034e73884a0fbc32b42f785ee37b2738c08120a5220e441890e99f7035c67d4e63852214fa72ec5931f11389e3078e5c9c47339482e47d58622165c05384c10fa9384e2ca8cd09b8b3df401582031511197e2b4865e8a1b))) (q (q (ReplayFast.packedGroup 6 0x3a3c78781851dea0664001817509c204a471f803501c6070c36290b7075e0192094c03b1d1e061477a8187009605d400180bd08660f0c039813f1dce116c07d84e11b7e370420284111e8213b47a2849708f210ac26640b9a2ce02e2092c7b71c7d02e605e80b91af238fa05cc03b1d1e3c3c0c28ef50332000c27081751e86039c0e186c90e8e1b1485b8187097e02f46e0805f017229448bb8f1b0f6a46a409182a722a60ef44ac412387da10240dc844681730ed47a1403b800612fc0ba84e1011a00ec79f80b91c7e3c3c0918f43024a0e943d2864106b22c2c808412581ba30340d486811e8a1b1c27b41238076459c79f40b98172000c01d8f3f017e13c2090c3231dcd02fe1df8cae8173000c01d8f3f040602f40ba84e10792107c7738f0f0d6e1b148338359024a143417d403b840602f405c8ee7007602fc77a800309c20ebc60686810d8e047e3cf8f0e817f0c8c71f403b9e1e021c05c8ee7020200ec0ba800309c202f46df8dc1017e0fb404b868d0d8e070c0cf819d1e8a3cf421d82dd059e0b4c6d58121159e0d94253850e817f3c3c01d81750006138405e811f012e1a1c34687230d8e070c05f819f033a3d1479e843b20f60d047a09059233d047e1fb83f51e86047c7a040b9807605d400184e1017211e47a281231e1e1adc36190a3012e0fb41fa907b1e81048e77a803b02ea048c3e58096824704bc1fb83f51e863d041b088d70d220c5205cc03b02ea02e43468ca9012e3d0c1f683f51e823f9c24a811f1dea0684131411f886605d405e907b1e8a3c3c2b684cf08b502e60ba800309c21b1c35b8f0e800702e41d2800302523cfc08f812302ea04f41f684051d1e00ec0ee84ce8407037c78741dd981a0374666413d8006108408f41359536485a091c11f000602f4091840507d1048e09181351c7d048e05c8e8f0006047c218812301720e94001811f086202f422e83ed138609443c24123874a3a3c05e845d07da270c12882531e6a4484681411f82523cfc05e811f064638fc01a80b9074a048c09e8e8f017a047c1918e3f02523cfc7a083530cf61a0439186c703ba06d40d68f451e1e3bd4899851902ea0fb41f441dd827a3a3c08f81dd017a000c08f8323025210cc71f8f3f02ea3c3c2b684dd1e8907760808814827b07747a380bd023e0c8c09480b91c7e3cfc7a08353074a303406e83f50cf6270c859872304a2145428b8f1b00a2252c09e8f3283bb000c1e080b8831309fc06c411f800602e41e0811e82470ea4787411f9e8204a479f80b9074a3d1c08f804b008a01447478e3f1e361fd428b8ef0823f3b9c00180b9023e11e47a28435078606240a6812305c620ac1d141899c7e3d040948f3f000605d43198e8f031206140a682e3220a2f6c310411f823e04d605c83c30005047e7738f4102523cfc05c83a51c7e00d409a81c10cf607dc840811e838338fc0348c0d22a61fd484c8e8e826b04a479f803501720e940ba86331d1e06147878ef50a820ea2094c003077602e2001cf430a0e04d479f80b9077e3d0c78780e702523d1409a8f3f00a602e41d28e3f0006080c74781c1181a06a40a68685036a1d1c0ee8f41084a08f2101c0e7017a0fa41f684091e8210942238745216e45dc10140039c7e3d0c78781291e8a04d479f80b9074a05d40d480031d1d06a6073802f181a19f434090a30d8e025c704879f07da0ae2001c1751c7e04a47a28f4301720e940c28ef50332297436286c3216e411c1d480031d7904a609a8f3f1e8602e41d280bd09c6109c094817503523b9c1918e3f01ca3c3c0cf913319621b1436490b70e8e30348bb8447077a3a3c78d83ed054e454a0d4c12902ea3d0c09a8f3f01720e940d48479070238fc13881f702663c3c0018536870304d479f83bf017104a60948f0e84e311e41d28271077a3d1a138c0e509c619ec3a7827100d504a67a184e3026a3cfc05c81291dce11e448783bf029909c62ad849083832e7c28288868253067c7a180e7084e138c09a8f3f01720e9405e83231c7e0164138844707da352c747807d005e30340e0867b066a04a40cb427181ce1d1485b8c0d22ee3a3c101cf1b02db426479a41359e8602e41d280bd02da3d1427184271e1e04d477383231c7e2b9c2b6868502ea1d1c0f38656826b067c073842709c611e409a8ef501f622ec58e86af02ea1d1c0f38446826b080c0f384470e8a419c09a420382ea06141018e8e82db3c3c0b68ee7036a49720b6cf4309d2039c05c83a5073e079c1388ef5020606c4874838102d909c67a184e901ce0e7c0f380b9074a09c43a2848f8852111a1cfc19b1e8605d452e86c50d86419c8518ca91d1e06144468ef483cf02f41f683f707d23a3a0d5d1130fe904a613f82a51e6902e605c8f3f017a079c3fe81291e8606ac26a84951c7e2b9c33d872312823d0421c8bb109b9079e0f38f44871706ac71f41e79e1e02e479f80bd0e623d041a9842b03ce38fc01a83af01c60194445867b092a1c8c34c83d91e860fb459d41e78ffa02e479f813f0f2a3b9c7a18479074e19b2094ccf5036a377a08fd1551de902e60298dbf1b8224cc05c893b2032142453c860d173102e60298359071624cc2608bdf00a624cc1ac838b013e02e46a780bd023e40ec012805312660d641c5809f0252148c28487f5025a09346d290591141) (ReplayFast.packedGroup 6 0x2ac435081990a6a3d0c08781b5020101260248f4506c22b92024c0491e8600dc74780031d82138c0838f0f033e0d8407381c30d8a419c6a68ee7035a047c79f84092395047e07384e3033e070c36286a10d82022c1e880031d8202f455880090016047c0c48196820f00dc74783d100923d0c031804309c6109c04580031d8202f40ba8d2707da102479f803f08ea0e9c08384470e8a419c3948d4d06ea3b9c1a884371a3e22a45c882da820f01247a180e71e1d018e71f80e500c5012601b88131d1d00de0018ec1017a023401b8f0f01be05f409080571e8a012477a84a903623e9c8368f3f08ea041c77390b109c224e2083c4a9225e041c159830b1a7e281a024cf0f02423d140018ec102fa015c07c8199020206d408786a11562012479f86c31f4e411c365412187a204840018ec102fa3cb402b41219c7e0374031cf4100063b0471f803100c63d0c1da84e3084e019434287470242111a08fc4371e8103860018ec1035a080478740639c7e02f4218806308ba000c760803107da10142008e8f1e7e0ebc0ee817d1e1d02e61d78475029e239a031c4e100063b0471f803101c2018c3408753023e3cfc1d7847509260d8434880b8823f02f408f40e19c7e02f4070811f87762be2070c4e100063b040188f3f075e11d403286810ea6124c1b086910ab63d1a02bc0031d8200dc08f805701c238fc0ee812187da4732070c12101c1047e07080031d8200dc7a18f4107e6047c71f8121817a35e208fc3b503b903867a18f3f074e3d0c79f80031d8232a434586a101c211d4558801104ed041e8cc8cc9056501260018ec102ee03e40838ab11c7e012479f410f817a41b421880031d821ad40ab8f351a060a443aa404986b601241e490f0820f000c760819914ba3d0c07191330a3a04167a2913f1e7d04060cc80031d8203e47738f2d1c7e038c1c7851d0d6a3cfc0ac84951f4d001e003835902020e6c21d84f082033d0c1de8132817301c47a3403b95ce43747394019810610941f789dc800f000c7608f3f007e3d0c23a83a7000e3b9c07b8f0f09e2066c21d853502ee3bd40d88018800f3cfc7a183a700063b0423a803f09e210ec0da8007097e13e4322818f0033137c24a84a9211e3d02003c4f11e1e3cfc7a183a700063b0423a8007029e00644b483c51e8e188c038897e803306d40018ec1017a05f40bb8e8f1dea010c0558d3b225e0f4a003c0031d82238c44081771de9000e01d80071e7e02e4773810100063d0c0f391071c7e00640914003800602e47738101000e3cfc01d91071c7e0ebc09240038866000c1cd803b0f61000e33e8727000e3cfc01d8003017a0e941e1844f078238fc1f48f470c4600d4747810506a20d841cb8f4107ea3f8c1bb410587823d1c0bf80030c46113c1e180b91dce04040038f3f007636fc6e081050bde178c2f68ad31e361fd4296840b0a2e28a2082c3c31c7e02f401d8003089e0fa474780dd07823d1c0bf80590d021b1c33d843301723b9c2708f0f0f3e3bd48cc8d1f15ee09fc0838f45020a043c2558f40820f32d430882da820b02e47738003020206b4846803b2332113c8e684ac8173001c79f803b0006138405e8dbf1b82047c0138105020e040c77a8121025238fc01a80b91e8604ac0e0867b0d0207dc36390810a1a113c1f48f0f0f3e3a3a095c43307823f6205cc1291c7e001c79f8429017104a608f81291e8604ac1e281338b6a3d1a095c00309e210ec65e4129823e009c7d24121820e041401380071e7e36fc6e083a5074e0eb4090411f800e3cfc05e811f074a0ebc1c5411f825e00ec08f8ef5025204ac71f41299e1e001c79f803b0006138402f80f5029a1a04363879f069a3a3a092c03b181a048e40a8e8e823f047c097803b000602f42788123029a049a091c0450ca9047e043812f00b6001c79f803b017a10ec0d890e907e203647a0849504fe020c0938f0f029a066c022807507863d0c21280e718dd03d601a83a880e714cc5e9400780a602f41ac80071c7e0efc039813f1dce143407a8f43083219b207ac125000f001c8b38f42800f001c74780f506b200641f98f41086e16d45a38f4680330ed460686850e8e1a0436380dd0076000c2708447084e10947a28f4121d2047c77a4007807602f491883e901da10241f68f431e8210940948e3f01ca0ed409187450e8642dc1c6917700ca3c6c003909904ce00641ed412980a602f41df807481eb0d6401d800309c202f407a810102063b9c77a805b00fe06840948e8f07d203b47a1813d0a1a04cc357874702461f0471f4123807603b47a180bd07d2000c27080e5076a048a09ec4091e8210941d283bf077a38fc7a380e502461d143a090b70e5e01ac13f81ab144104a61ac8129077a0eec7a385b51e8504a60808ee702063bd40d080f500061384286813320ce1b1408f41219e863d1c2198fd8817300ec00184e103ce2b9c86e86568077000c01d8e8f027a02e479f81291e863c3c0c28ef5033213840ba80e703861b243a383a70242061c7f3844707de3d02090c0b91e7e04a47a1803b1d1e3c3c0c28ef50332000c270817501ce070c36290b715ce38fc3619047017a12548b98120830f10948e68f40827b02e479f81291e8600ec7478f0f030a3bd40cc800309c205d407381c30d921d1c1f683a7091d04a605c8f3f0076)) (q (ReplayFast.packedGroup 6 0x2ac30a8e1f0f42290c88681eb0cea08bc143821c815714cc30280ab0b1629da055c6351f42367436e842901ce296411740a99bf239ac1ee403d853e023c7884015840e3c9400a833b0e3643ec30a86031526303c57f40159bf202a400a8a271cd6264a00ac2071e4a005454981ed15fd00567af8e4b028a3b340a18ee902623f6c07b805b040e3c9401e8df90c06153c3d08799221a08bc1088e1f1486202c15b80150a0617442348a6a81533d7c1038f2500b200cc07180a91dd2066c05582c51f863d847a68081050602e405e8a4315fe162c3018e0f0b460ed402140bd839a07b4549859b0b461eca05cca270b461e9a055c05f0fa63cec51390ef0c0619d2054c2c9058e3cec91e8f60811f01c4018c031011e39b44db408f853e081c75580311b3607cc6e490a10c6a3e3c4bc803f0e421bcc37f8233151e314419d825f057e0ab4189817d05fa0c2c02bcbeb133100c61038eab185207cc8508031011e0a7c6cd80a900ae146c4e4405789c20e946cd851b1566207c41080568153291c67589b6811f081c755829f185200c427083a503e6428454b8a2910e221bc5c480579b3618d47c78fa11b3a1c8436e86f3050610a421e833b0462097c791819d0c72023c0214031853e081c7558c29074a366c0f990a10c6a1e4c01f80570e421b7437986ff0cee2a5c5818a29190a0cec118825f057e33740de803080af0a7c1038eab1b3607cc85086350f263f4c28d803f0e421b7437986771392291c57d833b0462097c7bf81bd19a9012628d8ac4807f277c5598b3f171100c601881dc806f16842ce8a2c801303244f6400380063c3a003c2f91a11000e02480371d1e00fc00180591c01000e00480491e86139c07380071e8210ac0cf808300063b04055908b149a2c54833909702ea05dc77a80571e7e00240018ec106b202a46a68ee6815302f402480371d1e015c79f804f0152094404281092332347c015816905d60be40e481471e6502ae79a827f009200dc74780571e7e013c05e8dbf1b820a2c1428f3d1e663e2c132841508260cf41514057807e012401b8e8f00123d0c27380071e8200ec700403f801201247a184e701ce001c7a0842b00063b041d280571e7e00fc1a983ef088e1d14394912a80af0e9402480371d1e00247a184e7033e001c7a0808300063b0405e83bf1c7e016402b813d02ea352a024c0071e82020c8b38f3f001210ac0cf80ab00c638fc1e180031d82001c7a0800922ce3cfc05c8ef5010610ac0cf80ab00c638fc02481ad0986001c6df8dc10866329c1d083631bce473c1c28304817303e40bb84971562439c5ce40ab817a02ac71f83c31d1502ae13f8009015602e41d280031d8202f421983c11e8e35340bf8ee7017e036205cd16700be02e205fc0071e8206b48a880e0817338fc79f800301723b02055cfdb0d02419c36280b504fe000c76091671e7e00fc004819f017a01941d2843308be13840e2833519ca3cd202bc031075242e489d4009800e3d0421680088093000c7608475000e3d04773814b01ee42440748e8e8087016405f400980863a3c01b80090209010e0048f3f1e8a02f46df8dc100ae0e940248f43086a2554076840d0085015e02b8f3d051606740038f410106000c76080ab1c7e016401880e3017f407c1d440ab80123cfc05f8f4480870c4414e84ed08b1002602b8f3d051606740038f410106000c760847500c638fc021805b00123b9c0748e8f015604041f78f4307862112080c0071e820d4c0018ec1007e0dd4392872b0e4619c41ec811b092a05d40bb91991de903a61fa8cb28087001c7a0808300ae3cf40ce828b00c638fc0018ec1008602ac74780df07ea47bc52640ab874a41d2021c0071e82020c02b8f3d033a0a2c0318e3f00063b0423a836b0156039c06f8f431d1e3cd4021910b04da3d1c1e187131e3614c43f040ab800e3d04041819d0516018c71f835300063b0423a803f211629343508729212e0dd41f683f51d1e010c69380e902ea09445588f35001e3e2c1098f3280c701641d780e3203e03d202bc0031d82018c79f803f1e8a06dc05e8057086a37d479980071e820a1479a83d7010e021477a818b175a3a3c3df83f50f55018e8b38057806e3a3c7a280bd010a06dc21d80d905223cd2024c3a5074e32bc79f403780063b040be8056800f00dc74780630086001c79f8409077e3652003c00702ea0d8421b80491dea04047a281a500063b0407c80371d1e2ac434e815302b212541f284051e8614d47874007806e3a3c031804302023d140248ef500063b0405e80ab080a10247a18f3f074e138c23a81070926184c003811d12ed041e0018ec101f21d44817811d1561018e0808f45006e3a3c1e8806310263d0a080c0031d82012477a80f9006e3a3c083840508123d0c79f81011c7e039408e869e8203041c01b8e8f0202029c0018ec108123cfc23a803f080a3d0c1d383ed00923bd407c810f1e36047c55889690d4a0f143968f470a2e0dea08fc0031d8204760bb8f0e821f041c01b8e8f0202029c0b64101800600dc747810708123cfc05e8ec100923bd407c83ed080a3d0c08781010151043e0018ec108ea00fc1d38043009a38fc78d8ae70cfa1c9c817837b14e20472083c107003a403a083c8b51e7e00dc74780bd015604060ba8f0f00063b040248ef501f2) (ReplayFast.packedGroup 6 0x1384304859d0b4e16a4313813f0cf21d9c18f87a9215a1ebc39e81bb1b0a1af402d80fd203a1d3423e818502ea0bac0078d7107fe060c1e8806306a6276c23d814707be118c68f80438b5a12d44298664801f1324095858908861384304859d0b4e16a4313813f0cf21d9c18f87a9215a1ebc39e81bb1b0a120c35e805b01fa05d417580910126010c00781471a3e1e5471b41478f2a38c207ec17505d6051c04981791e12347c776800f834e106c373800f01fa08ec17a414787da0ffc75280631a4e396a02dc3ed1f5a370c92e83ed036206d40a38edf00b6276c20d8183001e03f40498aca828f05d40bb81790c023a9c1f48e7c827f04ac1f684430b52169c270813f1f5a051c0dd843b09ba06c40da8d6f0c02354a0a3c4e1027e04ac1f68fad0886362a09fc12b07da110c2648e2109c210cc7d18df282571674095813f028e161c6274147994606140a3412b8b3a12145cb862703e617dc2c386350dfe1324304859d0cf20c5c09588bd08fa2da45c18b3f112a21820f9c13f0b3a313a0a0cb3f028104fe095813f101a11f4600414788fa308209fc483025604fc18b84850b3a2d645ea88e917a504fe41787bd0e421eec178848508fa120c4e88b53156e2e6c5d28bb31706162c52a412b828e04fc095414783ee40140a385a103ee07cc3678b610ace0e7446941f38c4e1eec3de89650e4227445af4147828e04fc0fc41478c4e120c55a8147167e04ba095c1f7025607cc0fcc48316a107ce47481f2825707dc23e851503f220bc3de8721025627445ad41f9862e197c5ad41f7890a11f45f1412b97ba04ac47a41f3890616845c941f191d632220f5c627167e06aa0eec8c503ba07ac08741e782de33ec26e41dd83ba079c3c388c90b42233a0f7c65d0ad2186c5578fba83cf079c0df41eb88fa230a0f3c8c508fe230a0eecdbd119907363148d58838b045c0e1c1f5057e0d2c3a586fc837306e408041c183da25e20dfc8f10b3a23ca0dcc1f5035506be3b781f50b9906ae45188a0835312fc46841a5913a226423e889a82db17640b64199805e0772051c4c10145065e31789e683130174738416b8bbe05aa07ac3af01e9061e0d782f682bb05741a741858c56251a0b6c5e71a3105ae2eb875682b30b0435541578b16096a0a9c56324e50506293814117e6225a0a3d0050281050e2fa8e8c82831aa44f4413f837a376a09ec11712ce09cc0f4836b231904ee2fd892503da4622098c071119504be0978b57103a40145e5412f826204ba099c16f041904be0978bbd106625d409d82ad0f5e04cc3ad813d037a25ac39c90df176e05442af866c827b20cc4ba91e082772c6c5e688330f2d04ce1898975079a2afa098c81d17962fcc477412f8afe2f22095c56905cd04a62998407117904962c1903282470df482a41218242163c0fd825f0bf63f3c15f817d23c104860fd858f0dd9047e6d58c52823733ec0b780f319ca340c90f410f926a2cf408788c71b42046c59b411d8ef6171459f411b926a2cf4553810f073a159c4e780151671043e93a8b1908fe2caa083c1f50462173c36c410587da16fa080cb23118103e66ce843d21e903de25e895281db045c13940e99af614aa071c2ad09410386285852e817f3c9c79540bd848a487a05dc60b14562a640f68b048027224c00940b98ca6176c17e40ab8bfe0882054c313213d023e2608311014e04ec4d8404b88a239a201ec627167d00660388d12802b161c0fa8ceb0b9242a2008c0150022023c01885870175005600a80110062023c00c91bb0dc9005601e80310c0a005201ec0310022121c4d34019938207c451f4015811e00c430a80110b0e43ec850829f002a15ac01e40158b0e383c1038019002900f66fc866e803312044f189ab237626fa00ac6150f361dbc79285211f2613fc00a83c51c7100562998ae70cf614f482489d31e310046103829f00223c2c8508031011e00443ef833b0e3643ec46586150b7a47842c58a988023081c14f801105d23c74009c8b1117207b444f4011802a15cc1d2856b0a66023c0188207053e02a405580191c72012c1d4867b0cfa412439380111dc20b240a082c71e323ae478f8287043a004c5c2803c80230e941d4867d0e4e19ec0fb897117a2004424083bd06f23c82025c035007b0ef479040198fbe00640f789b303f2271200cc3a5015614cc00c814905920b1c01e80e30752086434086851d7e3cdc3638747033a012c1e08f3880970e94103804a807b0e941038e2b1c7a390c0e5819d050e087436986d70d8e1d1c01e83c11c92012e2748a5d02ea102c1f6899b0b4e111a01ece2b01ce39241e3803d1c89006600c80db01ce037c07181bf1c9238a40b5804b089e02b200cc3a50156050405c8e2f077a39140cd805b074a0f0429e83991c9238f42748429051205ac00c860109e2391c5668e32817305041d285330752086433d81f7078214f46dd8ee51e722f442d98d12815714cc1038f1d1c82038c10c853d000502a600a83c50ae500f623a8a6a802b023c01890a1040e0a7c7928f5f1bf21f7c1748015007a02a405c8ee9017a05140558ecc817b081c7af80b91dd23c940f78e4b0fa60b0407182071e4a02f4032867b03ee2f442408a6a817b18446fd8df7074a0ed43418f6281730b240a187d2815714cc850812f02620524356805f0ce6)))) (q (q (q (ReplayFast.packedGroup 6 0xa60418081005209548d98f4a8053020c0598f66801b00a426180070016003406a400b800e200c412807f0102002a029cd87063a1eb2006c053000e00343b180290872065c38c876d066e0c4c03d87c8832f01f404086eb02ad014e003800d0ec600a421c8843106a014c18987d700f71b543e7405380fe020480082f2801b001c03d800700fe020402980291272003403f80811dee02ce17281dc801b130c03f80810e060c5c30386091df206dc19982971dee3bcc163800d1db900a6003807b010200a405981970f920b947a94197800e02cc04080d500fe065c30487030015065e41d80070166035418b819681ab01fc04088031002203c3818609100d02ce00380b301aa068c40484c9100d068e00380b301aa068c08784c91051068e059819780fe02041798707031a01f40ab40d580fe01f4040880f01aa20d2059c007044601ec26480b2830f208c5fa87fe81ab07e4179407b80fa0204407883503f6208a014c029000e17f487281970956183c4de4029800e01ec3b1824b049a035c01481e517de235a03dc00700fe01f40408b491dfa301477d84e300f502ce03f807d010201ee41f8869021e20240fc8d8680a7200c412800b9022162c54e40078166076c03d8ab900fa020c0408e95000e002c7508be50681002e041807b00fa076c10280070016014c75140b3840a001c0ed807b1572020c03e80811d2a035c06a820e80f701ec0ed8b4900fa020467f8007040a17f40598255030e41743078be0816701f40ed808100163a5c003820500a63a4a03dc007040a01ec6b981970016001c10281db00fe01f474380531d0501ee00382052369014e32c822310d21314431400b840a1352003c20503b60844003805309ae002a029c15f1a5d002e1088d2f03b605d4059800b00fa020402982f91d2e3a441638e89163a39ea029cafd02c2076c1028211000e027c260821500a603248a589b122c2082c1c181b080a705840ed8205042217f4561807b1c3228dc02981a280f701ec0b08449000e130420084311b9a069c2e380511ace2ea490c4007813e085403d808300fa020450b8eb31d2a2ae41b582430482057c0038e111d423ecc751865910f2211c439857f1b1213f42a983928423076c041807d042208841728e9a844308141104211840a0844110c3691f6a0d9c90c421183b601f410882050622020c0408e9515720be47508195044219642528ea2842308440ed8205010601f426a88ed1d45084610291ad1f6908160ed83110976476c102809f0422081404f859d00fe02044368831130e22f2108c083010221cc8ae8878840b12ec0ed831100fe01f40408235045e084473f8f991d0608141224211846a0844117c07f0102212c434810f24ea16243138d870bf22c7a111c83b10b60c5c41442218ff601fc041886310a2215c2fc8d511ff21ea42c188788403201441141db814e08040ed8869044621420edc201014e08c411081da8403080405384bb046208ec25d80a1014e01fc0418081045e08d411e82531e0e3bec78282951ae6312406a849884a701fc040844310a2209c6c3870b0f7a1b3c424423d814e08f4221824590a20c5c413423d80fe020477d82651dfd08ee602844d1c1508d603f8081106e20942c48a9d102108be25d807b15d222b40a3846f24310806117823102ca029c1028200845f08bc118c8670b3a21a2117c0a704020884111c07f010601f4431885b1ae2358c2af4221810601f46b8859d0e6e3fe439f421184020594102c07f010601f40408d710e6e42b410288311082361c43c4205810601f46b887370ef242b42c4807f010216742bd91651069080642881db8b3a213a061c20101860c440ed4197a36a46dc80940c3810601f404086310c5e41440618cff032e342a061d05118d618bc31880a7046a001c12780c301ae2fda100c65d010601f4040820120a2439467f8dd7205a119427a42019036076c5f9830b0401080e03e808102ae162c7c6420180fa02043e287c903f720140fcc707031a055a0fbd0050375065e8db819683e719a482841db87f629f20ddc87b0b3a21d20dac10121ee07720d8c0a7114a38620d3c0f308ae165c452418583b609d20c1cfb704f9051e015923f2355050e31a8ffb0dfe0aac15f89d503da293a09fc453180e027c822413183aa2672095c54d0aaa24a207ec3950b9611da048c2ed03b9006607e8481150e02442c38018812303f42408a87012230c42bf801881fb024403880fd18ae161c09f40fd99d216946fe8c190b0216346734091828e318c0a1848d0cda04ac07e82230bea1dac3cd813118c62bb4048898a8287051c09580fd081607a41118071150e050c56a414789022a1c07e8223003103f607e8481090e051c5d1880d1801051e07e857f0c52006207ec0fd1832311c07ec0fd091a2b74336412b828e04ac45e859d0b49051e49b8223013e203410285a1230904ae49b80fd00e204ac09fc07122c630fa095c6290e66050c12c81e913e9024603887330286006434a860303d2045c0488c1281fb11440388ce913090246406856480b74344728404386e63f52007c4c90c12189c270812b0b12110c2ce85a70b5204fc0c28679203a1ea43d7876708fa0c7c3a690ad0d7a1cf40dd8d8500b6003c0a881790c0211ec6b8846308da0f4402183de801f132409585890886) (ReplayFast.packedGroup 6 0x17f42f9896d0c6a012437f8b0310c22d0a01fc031007e33941d285ff0bfa0a7c128911f0ad60a94349853301b611546e18199037e062465d8cc319be336c663819f00ba109c14080b6831317fc89b81f30312372c6ee81d31a2107ce6e38dd91a1a074e0e7828103ee30320c4cd91084e291493a818919e6270c1fc823c831301640cf818903e61e7467c828119f906260ba8117226a348c6928995031219ea0ccc03f053e0a9422a8dc30d26447c1288ce5074a06646ba8cbf1b6236b467b84e713861e74522927507ee0fe40764199807e0a9422a8134807f00c42a28019052217f432585db051a0bf45a685ff0be6114c01f8fa10b72269402481f51582030a09ac5ff0bfa04d416a881903ea282c62c41798032223a081c5fd045d00c600c80310bfa24c2079c071126100c600c803107320882018c03101e6040a02bc5ff0bfa015a081c10305320364196864b0c7e0af209ccb4f0b3a2d2a081c5ff0bae174c2fe912103a60a8411180090a8d03ce1d285ff0bfa031c06580ef01e603ac14d82311d56088c6d68cbf1aea33dc2a383970206473409c83f31b51040e67b8c0d0cfa428c32383ed0b620664860817502f234846ae8103127500c61d285ff0bfa08d407780f301d6115411d91cd07da00c4122825119c6270c68a42458bfa17fc4f8855505a908ee32485ff0bfa191c20e8e610c92191c20e85fd0bfe00c4128823b1b9230cc09c824519b6385c68683f501da1e72122c5ff0bfa110c5118555190904e62ff85fd027108f63ce89c307ee03b211dcce31c4a387462a8d14846b33ec0b785d70ba603640048220846317fc8119063040d08be00c8930844717fc2fe8db4844317f428041bf8bfe39d20d9c59b1935050653a8c92825f3aac6904073862e1ee2031c1bf00c62fcc4ba8073025e06cc0a08a44836701cc0d98e85156d06ce0d9812e80e701cc0318563073a1ff2039c073177e3a145d041b392ea05020d4c5551285018e00c8062834700e43308a61035206cc15381a2843b0c445634215853e3c72108c1f524d21c52107c56922b1081662f8c5c840700642804201840207ee0fd8b670406159c1ce88d48407080c172849a8407080c5b686271556275c5a9855d040a07ec7548b66840b1c545b242038afe2da2100c01916d507ee2cd8b688383162c0e041b1a07a1bec0d841f98e261f1c29841f78d9a087201cc4bd007202aa031cbd90b3a2f52003c00700c507ce003863883cb001c58a41e3800e29a20edc0070b5d06ee00386e283632cfc0fa9268834f40142b541a38b2a00e468e41978bf615742228cb681e303c43db845b0d3633b20c9c8d9037a245a0c5cbf31231061e6368be716fd06062458b24808707d402140ff81fe061c63f81811776368448f4187984a120462540ff81fe31d20c0cc2508fe312a07fcaf314362cfc2e285c9143607d407f41058b162f9a036c343053d011602280ef1ebd01160c38f7700ea011401687c10d3641d40c08f6f1da211d474f8f1500da067c2728cb91a360fb472f810504a210cc8a38e66830301d400e81810735061e03a801d1955060603a804520ea062c0ba80750f82006c83a842301ae3dbc74f8437087610cc7b88f771eea397c1a98ca90d0e1c3439183db1eaa093c17c82eb21063daa0abc1831491030e45e81f5193102ce51e89c8811f2b5c4fb808f1b4223fa047cc1d24ca2cfa041c99f0b3a268a040c4bf0cc245ac4f58cac80ff029c7e8407d8226023a03dc5fb24861ce2029c5fb0f2d00a62fc863480170acc8ab824f18ee00946b282de800f00640fb80070f9a07dc00381bb17e620fc41c847d1075001e003800b00f6014c014880880a701ec00580530f8901ee00381bb00fa02040ab86f10d7a355c04180b300f601fa059c1bb03da01fa041c7f917e61f0a03dc5fb00fa020403d407f948a2fcc08040078016001c03e80810fb61f8c2fc87dd0fb207b403dc2570b92080a029cbf30375002e029800700fe020c03e800b10c61fbc42b8d510eba1afc0cb400b8166002c03d805324ea217403f808300fa35443ae86bf1ad22912005c0530ff6014c005859d00fe020c42f84a310b1002e7fc800b0b3a064c436400b8eba1c2c7fc81bb0cba001c0f981f700fe02042ce88411b0e20c41848e5d109e002c42a407b800e01ea059c007016601ec3f740b383ee014c03f808300fa02cc4318843037a0604235885a8167014c3fd807f010602cc6ab86b90d7e3fe424f88170bf618d42bf885e8167014c0fb807f010601f4408883d093e1d7435f80b280a7014c061886910ae11f442d40c3830e014c41a83090376001c0f980c2830f014c00387ef00a601fc03e8857030e1c2435e81979ad2208a0c3c053040103562fb90ea816735a441c407b8b3a1f9a029c59d03ee014c003807f00fa02043f388311082361c38486bd0fe222f2029c1bb000e07cc184805300f602cc2ce8867018712dc1fd91a8816716743f3884f1aae1aec6c2407b83ee01ea029c1f700a601ee2ce884080a706ec25c800703e60c242cb91a90b3a1f9c4338029837a1c7c6ab400d81b2090490f400b8bf2341a003c1bb03ee030c00580070259002e005800700fe0204006805300fe02040c3880e801b183c006800701060204014831301663d3c3b182d703c6091c7ac402980fe020c01480b31e01)) (q (ReplayFast.packedGroup 6 0x64036898f002e01cc50c8c230042045c076896718e604ec1b581e9150a30dc28040178036006400b8bf315e101ce03680190afe31ea036c01b17e6005a00dc01b00af15fc48e401b91fe015c080801700ea246400c8931003622bc0f780630cba221408b80ed0eb20db4039401b910a01b447b809304a2049c45b80011a1e02bc05880c90196247400d801d04920f94706406d910a005c00c893100ea246412888b7024e164c25e858b020217ec32e807700da364c2a2840f01f101de00c80171c4e24c2036c00503d239dc312806d1a5501d607f86270a2a0126024810080e7077403088f6809301240d5407186e2018a035c5690c9d005e07f8075002e015c0358b1112c2003c5b7401780ea01ac00b8951154a2b8c00780fe802f01ac03a801712b603fc4828982802f01dc07f81bd0bf6189c0428071002e01ca038c1811665005e2bf8317160e01c45ae801680e301c463d4085837a02142be857f1662376c15583170b422c1c37c811703d2311452d8c1e810b17ec3138be680ef06f42fd858701fe2cd40398b3f139901d6035805716ee2914087807518ce03fc5f68a1280eb03fc2d08c690032245c3088c6d05ca35fa035c06b131a167407f406b81fe01ac02b8b7c80d703fc6bb80750bf6006403580ff0c4e015c03b808501120c4c04d8c7b0afe061a04dc005055a14fc121909b2332165457583090c62183c07182d902b2296c6f28345022237aa044c1bd0c4e0ce48ea87170afe3e0c9174085837a0cec38c81cd150501de07f862700ee2a0459f89ae80ef06f42fd80ff0c4e0ab403b85870f720c4c84d91990b3a31ec48e860f05ca0b6203bc5fb18e2073438c8cee80eb015c5568a45037a03fc31388bd0afe478452284d524a2363a035c0ff0c4e015c0358a45155a04142fc8ad680d7015c31385fb00ee01ac03a808516ee2de42b48063032e2762042c627020a16846048c6680ef2dfc0828c6c80eb162c2fd876b0e32015c03a833b073a064a03ac05716f207ec09e896701da07a41b5823f16a901ae02b8b3f02422762030c00501ed01760fa85ce80af401401fc019007d012659f8918807f03fc2ce8c7a8043263c5788c23022e047450c4017822e308a002c00500420f14324863f002e13e42ff85fd00920b542aa805c802f00141e18020800b0084002864b0c8e00fc70d8016807f47cc0104017804241d40108017007e051403180190c92192c2fe819500ea015c6ba8cf702fa39942d5403f8032005c01080050c9217fc32585fd0c8e01dc8488c3904fa223c0978021028a049a01ac3a700c5008601f8021000a17fc2fe809b0a66018401a8ccb1b9e36e45069087209219ec03583a5221e15cc6fb403580c2191c002864b0bfe00fc05b82071b4e006c04d80210bfa332c6e78db9141a02246fb857312e600d41d2853300ca19ec824907880c3008400285ff00c2081c0eb8a5304a2350402a8def199634046f483f70756270a030c09b0a6600fc01080050bfe192c2fe8647016e37bc6658d991b7200cc0e580b9010a37dc128827d02e2443c1db81ff072e19ec2a88517209230cc5078de9042e013c060839107da11f403040b9800a366401f8db91996008450685fd013614cc2ff8573074a086205bc005199636641128db880af17fc2fe8056810b00fc00287d3016e17f42ff80051b323aac2a88084816f0064111409b800a17fc2fe809a807f00142ff85fd007e026e2b585471bed00fe01f80050a7a37da02bc0191d5500fe00280210b6a37ba010c0051996015c010803f000a36646f4822b0a2e02162ff85fd105901e6038856080bf11d43ac40218776008402bc0490bfe17f41e08572809300146fb403f807e015c03c8313010a012400b85fd0bfe151c29985d30bb601c416f8c3300be11d466b4057810a044c02486490bfe192c2fe81311b9201c46198117032a015a03cc0850092005c2ff85fd00f2026c2a3853300bd026e1638cd2811300141148cca80f30214089814900f1021602485ff0bfa151c02485450bae174c2a180050bfe35246944079809217f40794049809200141e08df680eb0014694405f800a37a416485ff040e09440028d7d1b7203d433d867d2092428c83c8d451b9e294c68040498bfe10cc504839a807f015400285ff0c96191c1038a091a820e442068182802f378c002c03f002e17fc2fe80050ade04dc67180ef0063395403a4005806200fc00b85ff0bae174c2fe8543000a05c4671400581de01d403c801d000900fe00b803f23f6018c8b38048807f005c39886490c8e017c01f8bce80bf00c400b805f00c617fc1c48e5680930ee41d78e14807f1fdc20b4031802e47ea010c5ff0bfa05c200bc031002e0224010808520523f12018c03f009200c42ff853d034d0126024803f006217fc0d3404980620f1404d8533007e0e9402480c70196036c1188003199e08646cf40498206026c024864b007e18fc1a4814d0732336204dc03f05c2040a02eca0b13e1012601f81030c9618fc14882bc807f192431f816f007e0a3c6cb8031007e0a3c67285fd0a8a0e9432485ff0c96175431f8647223e0a94008869301b6094409a805d037e1a9c02a809b226202dc16280b90032012205bcd051c06333c5d58dfe80bb35d46cf8cbf1b5a33dc16482c500b230346a18da3216e066c0ed40498bfe) (ReplayFast.packedGroup 6 0x40e28a88e080f7154c031404b856a295a01cc163002d008602582310096008400b803903c605c403d8159044604dc33184b9020602bc18b819280f7012c09b804b02b2008400b84b70afa076c03d8193055a088c0818313213e14fc0b3824105522f1c0b483871a79040e0ef81151fea1d2445e824719020afc061c36b03d2040a03dc8bd02e200e40f1831703e6012c0ac81df192a1ef40e9860908fe3ffc5868062809701ec0dd81df009607cc45e814d01da07a41b581490186040e61b820280f7012c45e814d03da0522025c04b117a05c401c81e303260c5c09a404b8072008400b88bd03c608d403d40218096008411888bd046a05c401c81e303be00840dd8103062e064c1568155048e04ec0a441558626437c0a886590411040e01c81e303be17e411a8c51037500860ef802102b2040c1114115807240240f1410383a6080c4068106804300840c982ad0612077c2fc8171046a22f40828ff903a6132c8e0921b093900860ef85f90072078c0b88235062e00840f98115097e040c3d48635215a1bfc4d688bc820705c401c81e3062e056463c88bc8043077c0b8803903c60c5c0aa81031179006600c8020849f0064615424d8032460a024c019009104e600c81388497006453d40c38032030a041c019010502ce00c80b2828700640a1424980322532123c01917d1091600c8b2c848700641b7423f8032398211ec01912d9045600c811484770064225423580324852118c0192089089600c922884470064229422180321fb210cc01910f9083e00c8c1683ff00645f141fd80322b420fdc01916c507de00c894483e700644cf41ef80322aca0f5c01915bd078e00c8b8a83bf006461e41db803221da0e9c01918c1074600c8a228397006451a41bf803229ba0ddc019153d069e00c8aa2834b00645c741a38032302a0cfc019169d066e00c8c64833300646484197803231020c9c0191695062e00c8b2083130064594418780322c3a0c2c01912bd060e00c89d4830300644d1417d8032283a0b8c0191949056e00c895682af00644ef413f8032262209ec019140102ae00c897e8073006461e8019027a04fc646803902ae2d2c0ad899f194a17e44f98ff5015504fe00c813f02b704f4005804a807300640ac803908a504fe4cf8157169604fc65241598032301a0abc01912620ca409e830d05c21fa4025414d803230f44cf921512cd01f633787a91fea42b403e413f801e318209ec019117a2a7c09f813d1695052600c8a30828b00640e8851f009104fe00c8307065208bc1708c7d0c22140206ccffd01b104f60e08a30826f006409f4135803225b409f83cc8263006454f859d154504be00c8b23161d03862c9837f01c104864538016821f06cc0a040ffa0ea1c4c0ab40f387ee0002055d0271179024e256801681030ca418387e8804324fc4ab400b897e198416680210b2a02ac04f8a61012603fc040909101e612fc01080ab0bca1654297809f01fe0b34049866114c2020484881a3061e28cc1f5833f04ea0cac0058fed031d03fe010809f0b2a401407f8cc10aca140207fc021097e02ac16680ff10ca03ce135815a8043401401082cd061e12fc33080f3068e24c2083c47f00c504162fd87a88207045c38240778b2e12f403b40ff86221ba207bcb7316e901f643090f703d201f207ac78704090016002818481e7001413740e7800a28e2071c0050fa9036e0028558818300140ef40b9800a13ba05bc00506bd02c60028eac815f00144a940a5800a2aa204dc00519e1024e002859e811f00145fd4089800a3e7a042c005159d01fe002825c80ef00147ee4075800a17c2024cc9d0b3a326201fcbcf08664832010c005097e1984186859700c201fc7cf80a71a5e37c40528c6b0416334200bc03f200a005c01f802116ee2fcc46c40218042018c01f8017091207ea010c03f0042197c01f801716de07ec024847d16ed012601f9005002e1e1c84e8b7a804303fc00b803f0042401417289010b422dea010c0ff0c4e012200bcbb9004200fc650803f0042005c07f862712ca189c5f982e5167e161c19a87190f120cec19b85b701ce0c6418d86590b42169c0dd80030a3607f40f184d51eba26a472940738b0e015e2aa805d20c1014e2aa8106804303fc0f58017807e01d40108bf3115e0084039803f002e155c3188bf30c1e083c07f806300ee015c029847f164901de0398017013e35540108017007e03fc313860f0cba12fc2fd861b0a8a03e2039c073004301d45808077004202240428062811300fc6d08916810b005c04f802117e203fc31385fb14261574426402181fe02140318017013e115c2bb86270bf600fc04482e511ee06942c48020811303fc01f80890ac6167435840899eea15744fb847f1409021601f8da1010a23fa03bca7f14ce11f4539407580ea01dc2c580ff0c4e005c50a81ed1b1a2cbc18582ad00d901de03b8063007e36840478917010b11f4486407780ee15745098483140901de07f86270bf6290403b80ff0c4e094419a8017053e3d8418b812d011101de07f862704a200fc2a285690ac6018c03b8085062e0226087819713990216096801680ef1c7422285a118d101d601f8bf301fe01cc03a85630b42246a03ac64f007d01ce0c5803e80db07b42fd8bae804315746ce401b8882018a00bc0ff0c4e))) (q (q (ReplayFast.packedGroup 6 0x310c00880bd014601f409740a38042004405180ad0b3a069a056c021046e04ba008c0110271025e0ce8793031a39dc7c7825f02320a0c06f8097064e1c34343407d8c5a01f2008c0ad0021032608881da818f16542f58155164e0d72062cda703aa2e5201fc03f08ad030e802800d801a08d402480a913221dc401084fd025e40f40e5400d825e00340418235049a02f44b380c301d902f62bf802080ef072c03b813a8173162c2fd82350f2606340108d47014716740e5407780ee065a04ece9d1e0605ec767407f830a045c0c440238982056404e814d0c56310c3d48ff900fe028c04e8c4300fe1934008814d031208040cb83170045028e4fc8020813b05343158c430c6a1c8432680110982062c0fd876d0345008e33c85c1004501fe25f82250299008e7cd8020803f007c0b18011001a04b405680c70c9a1904062401f86160034008812d1f8e02b40638641055a489405e8f850f49004618582ad003e3f8411982ff06264764008824d0bf218ac0458c510c56162c3c9818d0191007e0a88023003e003403f809c803f05840af8151049a17e4008862b001a007c04e830b0c6202e40b98a8d0cc604dc10491a309860f44051802b017a0aa427840c983de351c0ab40b982a2008e0068631025a02e40108011049a119c2fc808b0616170c0fd802303f9027604e804a818f031c0af905e818b0314279409d813a02b40068598813b18c405c809c818b356c0ef40ad8c8200340a2408b801a04c203fd01701c101b617f82fd02a2058c11983d480470ab42fc862b0b163144036831305fe05441048659039500460b18010803f18c401180b902590046318814d0022022c06280cd019e0344011810901720bba008c00d061600442f585ed0bbe01fa008c04b029a007c0848193001a18c405c8011001a0454101401f8096036431880b906160534006801f002e29940c8842f01ce3f840a5923f019205a405640e786161fcc7f981691bea493200fc04b01b20534006830b0bde05747f0878f244a0f9c7628ff30092064400f852e81b30c2c0a6800d02ce005c08485ef02e23f843f98190813b0034008404b825a0036010812f01b20274189804b02c605440a7800b001a2dc40d2400d813a0034024858100960c4c0b1862b0799036600680490b020274189804b02c618ac0a7800b079a03da04ec2ad0a7e08cc120800d0092053c005804b02c6088c11d802102be054401185f70b8613f42fb8d8307a2096415481e08097427c69780d9001a012401084fd0986027402585ef060608cc0908781049a1d6c4fc82588097053c092800d0092008427e8223013a039c025812f046604843bc862b0209049625f830b085d039e18580e704050366697814f097e0c2c0c8835702260364046800d047e027402482ad0606008411984fd02421df43c087490e7a3f346af81fe8243049412c40d9829e0cc40058023001a090c1978f8509e102760a784bf061606440a7800b004612fc18580a1013a04840b3816d02ca03620b6c14f097e002c01180a10242059c04e8daa8243048400b815d028d053e0b680a98b3a0082006c0210b3a0084314800d013e04dc12c812f0bf61ebc3ad80a902a23e1c235819a815304dc010814f0c5204bc2fd86350e420694054833682970c2c7f08301036e3752006c14f00460c2c3188163029a052c489866302ca059c0c8809d0019053e0a7816323b1053e6e891d9013e008409b814f04b105b60cc815b832e11f40cd414f846605441ea414b829a058c18581090242005c04585eb06ce16540a38e8108c214ba08ac30b02c617bc096878f02ce27d40b6410982c605340dd410383a211f40be40f18206239203bc187022e060200cc22f200a05e40788661176a401400c822f0156044c17083210296053c68f8d27145d0066117900502f21984190822f01e240143308179176a006403b82e1045e044c0a58c2d1a3e2eb203bc22f01e240140598661176a0064124815b12de06140f68402803340140978019200a08bc0bb8077022e25bc2c485f913e6060200cc1171fea03c4802822f0cc204240f48019009216546608202821305e44308321030903c6117825b200a02cc0f181130212088417090050cc2053c0f58573022a19446ad80f109f10456330834f022a1c4c3e3864d21910426117825b022607dc0a5814f20ea2eb404381091a3e06b4183908d022907de170825a83d701140a740b3816607da0bbc22f03d605dc11786690bba044c2a590d50105096e802822f02f105de117866104b605dc5da8d2682ef08bc3348697200a05da12dc22f0cd2177483a869703d6152c0bbc6db02ee020a0f5d00502f106fe0f581bf03da04f2117c2cd200a08ba12cc59d034508961128199098a066a034c3a500d101961d2806480f30e9403c4063875e018a12bc3b300c509561d8806284a711140314247875a018a118c3b500c50876241806283e7122403141e38aba018a0efc49509bd076e24a847283a712548094017895e005a0ddc4b1002d064e259801682e30f8400b416987c6005a0b3c4d1002d0596269801682c7059400b415d88de005a0aac471002d053625d80168293130410e411f855a047a004c0d30011028e2c980a280970c2c025408f811e030209ac5490585047e758811e8013033c00441158cc2057206dc2b101b5) (ReplayFast.packedGroup 6 0x15fc4be402f805e01460289274806700bc93a803300a32f0c0054033801601440179275164617ec313807d006625ec03581e31b3901460268b22809f26ec005404d80ae01da023c07d12f500ce03e893c805f002c5918627001e0b940178313035600cc02582010bf62cfc62883cd120622ac2c4809f11e900be005800f05ca2c8c017803380fa2202017c04b00160b9430782010c4e06ac3e88b3f005e240c2b488fd0c36241432086370c8a077415782ff026a37940b18123019100be2fd81e300362cfc65b88f51206027c455402580160b9400740218b0e16dc9078788802f01f44a7400f8016008400b85690ace003c794802f004a00b60fa810e804b002c0108017004a159c0948b08804b003c794802f004a07d459140258016008400b801f8ad2159c087401780163dd400b839d0355005e025800f1e5208ac1138f5b1ca226a4001400f801600844808f5b0016012c010800f1eea15a45048cfb0745003e005800f010e008470285450c46183c1ce8fbb0356020c471812b003e19040b58293018e0abc03a400f8016003c1ce804b0b0a002c00b8021120200947a88fc3000600b4017c00b004201fc4808036805b012c02d8e4f1eb5009600b8021004a00b400183c500b500b600580170042240401640258016005c0108901004a000c016c02b0c3e1904322804b043d00ae307800a804b008400b8f29170219ec01283c51ca100960198068802f002c01085692046282489b8207002e051c01581c903ae3d4401283c500410096025825100423c0c7288f5b02de09ac1068e9d1ed20374017865b0cfe019200bc021001e3c0c0378055009a01447288f6d1d3a027476780dd0a39003e0058021020206ac00780170106094418480250ad2013c0fa8f2903b2082c023802d009a01447288e9d013a037404a86f500c9013e49680318b4224a2012c025002e00c47ba800f03560c241818fc30006089c7ad911d1e5100c67ba817f035600842f68083164e04aa00bc00f055a002c30680210ace187432187871e06007c041800f05d6426c00b85eb0a860b4477580fb0342410485a40258016003c01082b5004a18343c385670c3a020c00f86432136055400bc017032610e410d40258016003c15a8027004a0084702860f0116007c0aa80750a2615a4310400f9e0607740078f5b0096002c30782b11c0a05bc1068f6905b2036c51d82ed021a0a3c7a885110181003e045801f0096022c04181dd1e2600c44418891001e0c5c7ad81331ed1003e025887f001e236a018c311029a1f92010c00b009600843068ea90c3e1904322803120ea013c73c8082809f03fc1034031801600844158e510a7a000c0318f6d1d5214cc48489331e52016c02790931d3a412433d88be804300c40108e50806300c40778f5a8043018c80c8f6c803f008400f408b9c4e002a041c04b0b090206025821480ff280c508807f08fa289203fc00b17e606aa03dc07f00f649d452285fb01022ff4041801b14490206041804b170e027c54883ed010205d42fd863518a21c8419d9221002102062c585891522027c5fe407ba4ea2914643807100f608e47ea407f948a265c03e811700fe0c94643807104e501fe08b807f04e6022c1b581e90101022e4b380838c52323a040c00b02a6306c647407f8afe323a03ec04b001601fc100808101062fcc1729275037a01f46c08b3f043a36844808c350b4230ba03ec00b009608045f99275037a087400582e51b4224044fd89fd0b4201f2041c90b0b3a241a00dc1e30b12006a040c1010096002c1008bf305ca49d40de833b0e42360406a8adb1b422e3203fc00b15aa020403f92748103012c2fd820119de1c640e68c1480ff2fcc47e407d809608045708a0300ba42aa03bc59d13fd01b603881c280cf181c30482048097401400540498eee1d948248685042e02d403340398b3a136a014c59d190500860108abb124d00862658020804739040318f568043131c487401b8036367200fceb51ee5006606990068017002c097400d8f2619bc3b9874901f9002e00f800d001601fc00c8028801b003406180210032092a010c235004209440df801f031217ec00680bd09f5008601086290046006400585fb001a02f43c9818d007202cc0f691fd1ef500e673b81ed0205008e128801f001617ec05e807f0285006600680230406006400f800b017a030c0c28189030603b408e823d06d6012473b81e9186d008e11a800d004602046e882e1046602e43b04023801a0064011401f8bf602f431682ab003e18d437f82bb0016003400c824e803f02f4005862d0556056c00f847d0aea04fa00fc0ab001e083a005c00d003e002c0a74029817a1d64122401f801a02f401c804b003e022c11a801900da07b415f86ff00520932036c13d020e05f201cc0210b3a069c0e581c1033d008e62180bd028500462fd86350dfe218404b400d817a0044126800d025e17e401086290c6a1bfc041859d204e067a006c0210c520044006859d026201dc0c34011817a004405481a5032e068c2fc8023034e008411a8c51062600e40cf830b055a01b201cc023034e02b40e54023801a067c0c38759022625e40f48311004608f42fc8d071ff236cc39d8219032a063c04680a102a22a74010926f007201f402485951ada14bc1b5857907f901f60d481ca8023)) (q (ReplayFast.packedGroup 6 0xb400c80b7232201ba00ec027006200cc2c380210a8a07d429087750dfe00740fa82bf022637340018090803b007c01885870042151401381f50a421dd437f86f30b2200cc1f6806b0052081c15f8117006a007405b8064806b01ac12f8f0b03e6071a019c03100421514035803300e2009c3c88022806700842a2806b002a009c0168023008601a2018c00300c500560018031002a06ca018c0250b4213aa00fc01f004100560138015004500ae0168020804b0094010402780060402011c00303550086001805b0042249c485847d122900862ce890712462442006c07700c1000e0068002803f01e400140178012005c02680468027189c00d400180fa049c0098003012e026c014809d0356040400f8c9f01da1d640ee811d0612012c08f88f9000203ac0794013800601f4093809d1a56004c0d58101003e327c4b380ed037203c449680870061007e0808077097a02bc04681dd036a007c80587ad1259004e093820700263ae2007c10104a2003c0d58127005234ac09d401f809e01b2007c039222d002603e8980800b01c47ea40038006001403a8083005a007c0148022800b00cc001802b004200943b485450012189c651866f006e043c5918ff50421000e0028003006600d404580090866003c27185a103e100160158009006600d4033800506263ffc3dd8021004a151401b810f164630040fa81af08ea4312002c02b003e000c04d80d7004200cc01286450c6e190401f913d15de02c40024003806600ac01080270782000a013c03300560f140104003800600cc01a803f00120e8c02080368007003c01580210066009401a801f0c8618dc01f80030116002404b84dd11ae0e8c042802706c628241568093011e074c05f8e35051203944d0403b807a2c8a019c02b003e022c01d80328083454c5508025141100ee04d80950076003c89380b2807f00fc020809701363042020c03f008200ac00f86450c820084045808101890106015802101163f0c020802d006500fe015801f00421904322803f0a7a3f0a01fc27b04f20a3c844403b81360282004c0a9001200ec04d8097006a01fc012808b09ba00fc5848c971916161c59f805709c6381a01fc08b00fe00fc00a8a4515da11f4570403f811600ec01280548077022c03d8009012a094c0074009801201d4041802d003e008e03b8032801302a401d802500fe00fc01180d7078a0024550403f9f8600ac045801f006619143208025018a0112011c023007e1e34015808b00423c7405d8081804a00ca011c0a900460f1401d4055990e316c23e8c348077022c019402380fe2a848a98e41004600941e083bd1412003c7ab83a3087610dc7ae8f5909c600ea011c0ad004610cc26c4045840e02ec040403f9f861e340158b95003d00d60168082806700fc0198457001e095c02280550066115c00780351ead00ce01f907500661cc4564403380661f0201fc03f015702ac102859b178100fe03a801f0c86190401f80ac814303bc3899075014102ce01a82311c9902b600782311c8102ae083821d24e902a60158020814717ec00d404b8096046a005c0f9001502860258af4813b012c557409b809633ea04bc04b02dd025602589ca8123012c5eb408f80960832046c7830015021e3c3800a810720ac00540798c32002a03bc65d001501d6306800a80df012c4b1406b80960802034c04b16c10196025894880c7012c46e40498096237a017c563001500b62b3800a8053012c14f40258ad2002a010c6210015007e30f800a803b012c525401980962c4a006c2e50015002650483a280033b2c005800d001e000471682e506a90006006801904d6000400e8e3b01ba0194025800b003a00242b4800d1412159c7df8ec30032098476381cf04d6000467d82510cf619f436f90a304261dfc1658ed6801b3aec00680250012151469b801f03ea0084570401f8016007400f8008804b002c00e80090ace15a40168b22801b002c00e80090ace15a403f800d0b42289a006c00b003a00240178b230032159c00786190a8a34d469b8587001a16840128a1f08fa0812012c9ef1b9a01842dd401980960a7c76540098096002c00e80250f0e00a400c8edb00fe3b2c75b800902de137476c84e5009100960258ecb02de002c01280290c9e137202dc64f001500960148d39001e009404d83a2804b3b6401284791d4d00a60258cfb1d950066005864f004a3b6c00780191db21324765800900b61554014405b80b6002a00cc04b0032370c1528eca804b002c025800f004a2abc8ac8ecb00c6079c76c40639db600740348ecb001245042aa8c4d0a9a018a034c00b00b6003a031c0f5001501262aa8c86803b012400e405b85ca06aa02ac3cb0067032c893401d9d96012c76a80331db6018c716843f003a33ec1cd403380660126765804b19f6449a019c2471da9002602580090066142414f8cfb224e297a004c04b001600cc284860d0a66145476d817f1a72003c406829f19f616548cd8009174e048c0748269168a444c7168ec71c76012476182c5011e3b4c3f582e5018e03240488eae809308a40e7804900f100ce0258055006633ec1e740558016012c69c800f01de0a7c67d805505ca042a02aca5f0bda177c0424033809600cc0fc8595053d00ce0258edb1c5a095476a8cfb09b100be019802f00fa) (q (ReplayFast.packedGroup 4 0x60018005000200840178027002a01244978009001623ec006809f03ba199c6b5400b802a0004010802f125e189c01380a30045002600a892f0c4e009c01085450bf622cc2c5800f097e002a002c001004200bc0554001804e008c00085c5036234ca000c005003a008c00b800102ea009c00c85fb003600241038029002602ec54c8f0b0b16004462840138b3a000c49540098226373400188f8800b00740118001004e00642fd801b0276007c1888009180600140098597014e034c04b8098801316745ff800902922d0200fca990b3a2a5200ec027167e008a00bc001004e008c00b801d0b3a30c200ec027007a008a00bcc350b0e015c21e825300a1004e00f80e28013007c0524005803e0222000c0010012008a000c0030002009c2fd802311f2004c49640018002001400188888003001402381f30006011c0138117003200044904005803e001401380231a6210f400e8587002d00760fa80210a8a01c43c5400580421514013802303ea001493a825300e50026013801d007a002200ec02703ea00842a280048033008c00f80210062161c019806b002a009c00e8071005a00d405b805f003100d6010803100d60074038802d002a009c03781170239007600f8027006207d401085450b0e00cc03580150b2214843ba86ff003a) (ReplayFast.packedGroup 2 0x200ac0018005002a008c01d8140800b00540018c97000a008c001802703ea30ec00c8059004215142c3805d00ae1b6438c80e5045a0cdc19d8289033a13a42148007038a0792002c001004e005401580230006014c0a04003804a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30224 : (runProg 6 (evenMask 217) (s30224,get4 s30224 0) p30224).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H1_R1_H1_R1_H3_R1.H2 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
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
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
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
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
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
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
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
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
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
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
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
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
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
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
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
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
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
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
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
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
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
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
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
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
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
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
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
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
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
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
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
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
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
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2530 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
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
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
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
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2881 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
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
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3102 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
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
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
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
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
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
  have Z3606 := (m.bitC 30 0 (by decide))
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
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3898 := (m.poolC true [13] [2, 4] 0 1 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3979 := (m.poolC true [11, 19] [4] 0 0 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4000 := (m.poolC true [11, 31] [4] 0 1 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4035 := (m.poolC true [11, 52] [4] 0 0 (by decide))
  have Z4047 := (m.poolC true [11, 62] [4] 0 0 (by decide))
  have Z4051 := (m.poolC true [13, 19] [4] 0 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4113 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4147 := (m.poolC true [19, 37] [4] 0 0 (by decide))
  have Z4152 := (m.poolC true [19, 41] [4] 0 1 (by decide))
  have Z4156 := (m.poolC true [19, 42] [4] 0 1 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4175 := (m.poolC true [19, 52] [4] 0 0 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4305 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4473 := (m.poolC true [35, 41] [2] 0 0 (by decide))
  have Z4511 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4519 := (m.poolC true [37, 42] [4] 0 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4557 := (m.poolC true [41, 44] [2] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4685 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5878 := (m.poolC false [5] [57, 60] 0 1 (by decide))
  have Z5886 := (m.poolC false [10] [57, 60] 0 1 (by decide))
  have Z5890 := (m.poolC false [12] [57, 60] 0 1 (by decide))
  have Z5898 := (m.poolC false [17] [57, 60] 0 1 (by decide))
  have Z5910 := (m.poolC false [23] [57, 60] 0 1 (by decide))
  have Z5918 := (m.poolC false [30] [57, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [46] [57, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6107 := (m.poolC false [9, 12] [60] 0 0 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6111 := (m.poolC false [9, 15] [60] 0 0 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6127 := (m.poolC false [9, 23] [60] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 36] [57] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6149 := (m.poolC false [9, 39] [57] 0 0 (by decide))
  have Z6151 := (m.poolC false [9, 39] [60] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6213 := (m.poolC false [10, 39] [57] 0 0 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [57] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [57] 1 0 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6273 := (m.poolC false [12, 39] [57] 0 0 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6311 := (m.poolC false [15, 27] [60] 0 0 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6329 := (m.poolC false [15, 39] [57] 0 0 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6337 := (m.poolC false [15, 46] [57] 0 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6359 := (m.poolC false [17, 23] [60] 0 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6407 := (m.poolC false [18, 23] [60] 0 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [20, 39] [57] 1 0 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6482 := (m.poolC false [20, 46] [57] 1 0 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6521 := (m.poolC false [23, 46] [57] 0 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6527 := (m.poolC false [23, 51] [60] 0 0 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6559 := (m.poolC false [27, 46] [60] 0 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6677 := (m.poolC false [39, 46] [57] 0 0 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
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
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  intro h12 h24 h28 h30 h44 h46 h55 h56 h64 h80 h84 h90 h91 h99 h106 h107 h117 h120 h127
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := posOk (f:=f) (i:=55) ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mpr h55)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u99 := posOk (f:=f) (i:=99) ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mpr h99)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u27 := (R u91 Z1341 91)
  have u35 := (R u99 Z1765 99)
  have u108 := (R u44 Z2242 44)
  have u119 := (R u55 Z2825 55)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u67 := (R u99 (R u71 (R u65 Z127 65) 71) 99)
  have good : Claims4 f s30224 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z4199,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z897,(R (R Z5155 u84 84) u106 106),Z897,Z897⟩,⟨Z1951,Z5741,Z1951,Z1951⟩,⟨(R u57 Z3019 57),(R Z6548 u28 28),(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z4741 u12 12) u106 106),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u7 Z1141 7),Z5286,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u44 Z2245 44),Z5838,(R u44 Z2245 44),(R u44 Z2245 44)⟩,⟨Z3355,(R Z6922 u28 28),Z3355,Z3355⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4861 u12 12) u106 106),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1497,(R (R Z5404 u90 90) u117 117),Z1497,Z1497⟩,⟨(R u57 Z2518 57),(R Z6058 u24 24),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3589,(R Z7356 u28 28),Z3589,Z3589⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R (R Z5020 u106 106) u127 127),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨Z1750,(R Z5631 u127 127),Z1750,Z1750⟩,⟨(R u62 Z2777 62),(R (R Z6311 u28 28) u80 80),(R u62 Z2777 62),(R u62 Z2777 62)⟩,Z3808⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4307 u90 90),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u91 Z958 91),(R (R Z5174 u84 84) u117 117),(R u91 Z958 91),(R u91 Z958 91)⟩,⟨Z1976,(R (R Z5764 u106 106) u117 117),Z1976,Z1976⟩,⟨(R Z3121 u108 108),Z6677,(R Z3121 u108 108),(R Z3121 u108 108)⟩⟩,⟨⟨Z290,(R (R (R Z4764 u12 12) u84 84) u117 117),Z290,Z290⟩,⟨(R (R Z1231 u84 84) u120 120),(R (R Z5309 u117 117) u127 127),(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨(R Z2320 u46 46),(R (R Z5865 u117 117) u127 127),(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨Z3415,Z7003,Z3415,Z3415⟩⟩,⟨⟨Z477,(R Z4883 u12 12),Z477,Z477⟩,⟨(R Z1574 u27 27),Z5540,(R Z1574 u27 27),(R Z1574 u27 27)⟩,⟨Z2586,Z6114,Z2586,Z2586⟩,⟨Z3619,(R Z7514 u24 24),Z3619,Z3619⟩⟩,⟨⟨(R u7 Z716 7),(R (R Z5053 u117 117) u127 127),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R (R u99 (R Z1816 u67 67) 99) u107 107),(R Z5667 u106 106),(R (R u99 (R Z1816 u67 67) 99) u107 107),(R (R u99 (R Z1816 u67 67) 99) u107 107)⟩,⟨(R u56 (R u55 Z2830 55) 56),(R Z6364 u28 28),(R u56 (R u55 Z2830 55) 56),(R u56 (R u55 Z2830 55) 56)⟩,Z3862⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4455 u117 117),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1051,(R Z5201 u90 90),Z1051,Z1051⟩,⟨(R u56 Z2042 56),(R (R Z5788 u106 106) u127 127),(R u56 Z2042 56),(R u56 Z2042 56)⟩,⟨(R u126 Z3201 126),(R (R Z6829 u24 24) u28 28),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R u7 Z316 7),(R (R (R Z4798 u12 12) u90 90) u127 127),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u91 Z1369 91),(R (R Z5359 u90 90) u117 117),(R u91 Z1369 91),(R u91 Z1369 91)⟩,⟨(R u126 Z2394 126),Z5976,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3469,(R Z7097 u28 28),Z3469,Z3469⟩⟩,⟨⟨Z575,(R Z4915 u84 84),Z575,Z575⟩,⟨Z1641,(R Z5573 u117 117),Z1641,Z1641⟩,⟨(R u99 Z2659 99),(R Z6176 u80 80),(R u99 Z2659 99),(R u99 Z2659 99)⟩,⟨Z3689,(R Z7591 u28 28),Z3689,Z3689⟩⟩,⟨⟨(R Z779 u12 12),(R (R (R Z5079 u84 84) u90 90) u107 107),(R Z779 u12 12),(R Z779 u12 12)⟩,⟨(R u99 Z1850 99),(R Z5689 u117 117),(R u99 Z1850 99),(R u99 Z1850 99)⟩,⟨(R u57 Z2940 57),(R Z6412 u28 28),(R u57 Z2940 57),(R u57 Z2940 57)⟩,(R Z3976 u12 12)⟩⟩,⟨⟨⟨Z160,(R Z4636 u117 117),Z160,Z160⟩,⟨Z1103,(R Z5264 u117 117),Z1103,Z1103⟩,⟨(R Z2082 u120 120),(R (R Z5812 u107 107) u117 117),(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨(R u126 Z3306 126),Z6885,(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R u7 Z338 7),(R (R Z4834 u12 12) u117 117),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u91 Z1426 91),(R (R (R Z5381 u90 90) u106 106) u127 127),(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2454,Z6020,Z2454,Z2454⟩,⟨Z3519,(R Z7204 u24 24),Z3519,Z3519⟩⟩,⟨⟨Z631,Z4983,Z631,Z631⟩,⟨(R u99 (R u65 Z1698 65) 99),Z5603,(R u99 (R u65 Z1698 65) 99),(R u99 (R u65 Z1698 65) 99)⟩,⟨Z2690,Z6244,Z2690,Z2690⟩,⟨Z3752,(R Z7703 u24 24),Z3752,Z3752⟩⟩,⟨⟨(R u65 Z853 65),(R (R Z5128 u84 84) u106 106),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1899,(R (R Z5713 u106 106) u117 117),Z1899,Z1899⟩,⟨(R u121 Z2956 121),Z6488,(R u121 Z2956 121),(R u121 Z2956 121)⟩,Z4068⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z4227,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R Z913 u84 84),(R (R Z5159 u84 84) u107 107),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1957,(R (R Z5749 u117 117) u127 127),Z1957,Z1957⟩,⟨(R u57 Z3030 57),(R Z6560 u28 28),(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4745 u12 12),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u55 (R u7 Z1148 7) 55),Z5292,(R u55 (R u7 Z1148 7) 55),(R u55 (R u7 Z1148 7) 55)⟩,⟨(R u44 Z2253 44),(R Z5843 u117 117),(R u44 Z2253 44),(R u44 Z2253 44)⟩,⟨Z3373,(R Z6934 u80 80),Z3373,Z3373⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4866 u12 12) u106 106),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u126 Z1535 126),(R (R Z5411 u90 90) u127 127),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R u121 Z2535 121),Z6068,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3595,Z7389,Z3595,Z3595⟩⟩,⟨⟨Z696,(R Z5027 u107 107),Z696,Z696⟩,⟨(R Z1759 u106 106),Z5641,(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨(R u62 (R u56 Z2786 56) 62),(R Z6328 u80 80),(R u62 (R u56 Z2786 56) 62),(R u62 (R u56 Z2786 56) 62)⟩,Z3827⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4387 u107 107),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z980,(R Z5181 u84 84),Z980,Z980⟩,⟨(R u55 (R u7 Z1987 7) 55),(R (R Z5770 u106 106) u117 117),(R u55 (R u7 Z1987 7) 55),(R u55 (R u7 Z1987 7) 55)⟩,⟨(R u62 (R u57 Z3129 57) 62),(R Z6720 u24 24),(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨Z294,(R Z4773 u12 12),Z294,Z294⟩,⟨Z1235,(R (R Z5336 u90 90) u117 117),Z1235,Z1235⟩,⟨Z2336,Z5886,Z2336,Z2336⟩,⟨Z3425,(R Z7053 u80 80),Z3425,Z3425⟩⟩,⟨⟨(R (R Z490 u90 90) u106 106),(R Z4889 u12 12),(R (R Z490 u90 90) u106 106),(R (R Z490 u90 90) u106 106)⟩,⟨(R u91 Z1580 91),(R Z5549 u106 106),(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2607,(R Z6126 u24 24),Z2607,Z2607⟩,⟨Z3635,(R Z7526 u28 28),Z3635,Z3635⟩⟩,⟨⟨(R u7 Z723 7),(R Z5062 u84 84),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1830,(R Z5672 u107 107),Z1830,Z1830⟩,⟨(R u56 (R u55 Z2834 55) 56),Z6378,(R u56 (R u55 Z2834 55) 56),(R u56 (R u55 Z2834 55) 56)⟩,Z3873⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4519 u107 107),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z1072 u117 117),(R (R Z5207 u90 90) u127 127),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨Z2057,(R Z5794 u107 107),Z2057,Z2057⟩,⟨(R u126 Z3205 126),(R Z6834 u24 24),(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R u71 Z321 71),(R Z4821 u12 12),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u91 Z1375 91),(R (R Z5364 u90 90) u107 107),(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨Z2407,Z5984,Z2407,Z2407⟩,⟨Z3475,(R Z7122 u24 24),Z3475,Z3475⟩⟩,⟨⟨(R (R Z594 u80 80) u108 108),Z4924,(R (R Z594 u80 80) u108 108),(R (R Z594 u80 80) u108 108)⟩,⟨(R Z1655 u80 80),(R Z5580 u127 127),(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u56 Z2671 56),Z6188,(R u56 Z2671 56),(R u56 Z2671 56)⟩,⟨Z3710,(R (R Z7633 u24 24) u28 28),Z3710,Z3710⟩⟩,⟨⟨Z811,(R (R Z5086 u84 84) u90 90),Z811,Z811⟩,⟨Z1857,(R Z5694 u117 117),Z1857,Z1857⟩,⟨(R u57 Z2944 57),Z6432,(R u57 Z2944 57),(R u57 Z2944 57)⟩,(R Z3995 u12 12)⟩⟩,⟨⟨⟨(R Z165 u12 12),(R Z4671 u127 127),(R Z165 u12 12),(R Z165 u12 12)⟩,⟨Z1113,(R Z5270 u106 106),Z1113,Z1113⟩,⟨(R u57 Z2091 57),Z5818,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨Z3320,Z6889,Z3320,Z3320⟩⟩,⟨⟨(R u71 Z361 71),(R (R Z4840 u12 12) u107 107),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R (R Z1446 u84 84) u90 90),(R (R (R Z5386 u90 90) u107 107) u117 117),(R (R Z1446 u84 84) u90 90),(R (R Z1446 u84 84) u90 90)⟩,⟨(R u44 Z2472 44),Z6031,(R u44 Z2472 44),(R u44 Z2472 44)⟩,⟨Z3527,(R Z7246 u24 24),Z3527,Z3527⟩⟩,⟨⟨Z644,(R Z4992 u106 106),Z644,Z644⟩,⟨(R u65 Z1704 65),(R (R Z5613 u106 106) u117 117),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2706,Z6260,Z2706,Z2706⟩,⟨Z3762,(R Z7736 u28 28),Z3762,Z3762⟩⟩,⟨⟨Z864,(R Z5136 u84 84),Z864,Z864⟩,⟨(R Z1921 u117 117),(R Z5719 u107 107),(R Z1921 u117 117),(R Z1921 u117 117)⟩,⟨(R u121 Z2960 121),(R Z6502 u24 24),(R u121 Z2960 121),(R u121 Z2960 121)⟩,Z4113⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4263 u90 90),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z921,(R (R (R Z5164 u84 84) u107 107) u127 127),Z921,Z921⟩,⟨Z1966,(R (R Z5755 u106 106) u107 107),Z1966,Z1966⟩,⟨(R u121 (R u91 Z3059 91) 121),Z6592,(R u121 (R u91 Z3059 91) 121),(R u121 (R u91 Z3059 91) 121)⟩⟩,⟨⟨Z265,(R (R Z4750 u12 12) u127 127),Z265,Z265⟩,⟨(R u71 Z1163 71),(R Z5297 u127 127),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u44 (R Z2267 u12 12) 44),(R Z5852 u127 127),(R u44 (R Z2267 u12 12) 44),(R u44 (R Z2267 u12 12) 44)⟩,⟨Z3382,(R Z6972 u28 28),Z3382,Z3382⟩⟩,⟨⟨(R u65 Z431 65),(R (R (R Z4872 u12 12) u107 107) u117 117),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u126 Z1546 126),Z5513,(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R u121 Z2548 121),Z6090,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3610,(R (R Z7442 u24 24) u80 80),Z3610,Z3610⟩⟩,⟨⟨(R Z702 u80 80),(R Z5035 u127 127),(R Z702 u80 80),(R Z702 u80 80)⟩,⟨(R Z1763 u106 106),Z5655,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u62 Z2792 62),(R Z6338 u80 80),(R u62 Z2792 62),(R u62 Z2792 62)⟩,Z3831⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4407 u117 117),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R (R Z996 u24 24) u28 28),(R (R Z5188 u84 84) u117 117),(R (R Z996 u24 24) u28 28),(R (R Z996 u24 24) u28 28)⟩,⟨(R u71 Z2007 71),(R (R Z5775 u106 106) u117 117),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u126 (R u121 Z3157 121) 126),Z6761,(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨Z298,(R Z4778 u12 12),Z298,Z298⟩,⟨(R u121 (R u91 Z1277 91) 121),(R (R Z5348 u90 90) u117 117),(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨Z2345,Z5918,Z2345,Z2345⟩,⟨Z3441,(R Z7070 u80 80),Z3441,Z3441⟩⟩,⟨⟨(R (R Z514 u12 12) u27 27),(R (R Z4899 u12 12) u117 117),(R (R Z514 u12 12) u27 27),(R (R Z514 u12 12) u27 27)⟩,⟨(R u91 Z1591 91),(R Z5562 u117 117),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2612,Z6146,Z2612,Z2612⟩,⟨Z3663,Z7559,Z3663,Z3663⟩⟩,⟨⟨(R u71 Z746 71),(R Z5066 u84 84),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1834,(R Z5678 u107 107),Z1834,Z1834⟩,⟨(R u55 Z2851 55),Z6390,(R u55 Z2851 55),(R u55 Z2851 55)⟩,Z3877⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4551 u127 127),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1076,Z5241,Z1076,Z1076⟩,⟨Z2069,(R Z5800 u107 107),Z2069,Z2069⟩,⟨(R u126 Z3209 126),(R Z6843 u28 28),(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R u71 Z326 71),(R Z4826 u12 12),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u91 Z1384 91),(R Z5371 u90 90),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2429,(R Z5992 u28 28),Z2429,Z2429⟩,⟨Z3501,(R Z7135 u28 28),Z3501,Z3501⟩⟩,⟨⟨Z599,(R Z4944 u90 90),Z599,Z599⟩,⟨Z1659,Z5587,Z1659,Z1659⟩,⟨(R u56 Z2677 56),Z6212,(R u56 Z2677 56),(R u56 Z2677 56)⟩,⟨Z3726,(R Z7647 u28 28),Z3726,Z3726⟩⟩,⟨⟨(R u1 Z828 1),(R Z5110 u84 84),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨Z1871,Z5700,Z1871,Z1871⟩,⟨(R u57 Z2948 57),(R Z6452 u24 24),(R u57 Z2948 57),(R u57 Z2948 57)⟩,(R (R Z4012 u12 12) u106 106)⟩⟩,⟨⟨⟨(R (R Z188 u67 67) u84 84),Z4687,(R (R Z188 u67 67) u84 84),(R (R Z188 u67 67) u84 84)⟩,⟨Z1121,(R (R Z5276 u106 106) u127 127),Z1121,Z1121⟩,⟨(R u121 Z2128 121),(R Z5824 u117 117),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3325,Z6893,Z3325,Z3325⟩⟩,⟨⟨(R u71 Z367 71),(R (R Z4845 u12 12) u117 117),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R Z1470 u30 30),(R Z5395 u90 90),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R (R Z2502 u80 80) u108 108),Z6040,(R (R Z2502 u80 80) u108 108),(R (R Z2502 u80 80) u108 108)⟩,⟨Z3533,(R (R Z7297 u28 28) u80 80),Z3533,Z3533⟩⟩,⟨⟨Z650,(R Z5003 u107 107),Z650,Z650⟩,⟨Z1726,(R Z5618 u107 107),Z1726,Z1726⟩,⟨(R (R Z2717 u84 84) u120 120),Z6276,(R (R Z2717 u84 84) u120 120),(R (R Z2717 u84 84) u120 120)⟩,⟨Z3778,(R Z7757 u28 28),Z3778,Z3778⟩⟩,⟨⟨Z877,(R Z5146 u84 84),Z877,Z877⟩,⟨Z1927,Z5725,Z1927,Z1927⟩,⟨(R u121 Z2964 121),(R Z6516 u24 24),(R u121 Z2964 121),(R u121 Z2964 121)⟩,(R Z4123 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4288 u90 90),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z941 u27 27),(R Z5170 u84 84),(R Z941 u27 27),(R Z941 u27 27)⟩,⟨Z1972,(R (R (R Z5760 u106 106) u107 107) u127 127),Z1972,Z1972⟩,⟨Z3115,Z6656,Z3115,Z3115⟩⟩,⟨⟨Z270,(R (R (R Z4758 u12 12) u84 84) u106 106),Z270,Z270⟩,⟨Z1210,(R Z5302 u127 127),Z1210,Z1210⟩,⟨Z2313,(R Z5858 u117 117),Z2313,Z2313⟩,⟨Z3388,(R Z6990 u24 24),Z3388,Z3388⟩⟩,⟨⟨Z460,(R Z4877 u12 12),Z460,Z460⟩,⟨Z1562,Z5525,Z1562,Z1562⟩,⟨Z2581,Z6107,Z2581,Z2581⟩,⟨Z3615,(R Z7490 u24 24),Z3615,Z3615⟩⟩,⟨⟨(R u7 Z707 7),Z5045,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u99 Z1797 99),(R (R Z5663 u106 106) u107 107),(R u99 Z1797 99),(R u99 Z1797 99)⟩,⟨(R (R Z2821 u117 117) u120 120),(R Z6358 u24 24),(R (R Z2821 u117 117) u120 120),(R (R Z2821 u117 117) u120 120)⟩,Z3858⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4431 u106 106),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1044,(R Z5196 u90 90),Z1044,Z1044⟩,⟨(R u71 Z2018 71),(R Z5781 u106 106),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u126 Z3197 126),(R Z6795 u24 24),(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R u7 Z308 7),(R (R Z4793 u12 12) u90 90),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R (R Z1310 u28 28) u30 30),(R (R Z5354 u90 90) u107 107),(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨(R u126 Z2382 126),Z5968,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3451,(R Z7084 u24 24),Z3451,Z3451⟩⟩,⟨⟨(R u91 Z522 91),(R (R Z4905 u84 84) u90 90),(R u91 Z522 91),(R u91 Z522 91)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z5567,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2643,Z6152,Z2643,Z2643⟩,⟨Z3674,(R Z7583 u24 24),Z3674,Z3674⟩⟩,⟨⟨(R Z754 u80 80),(R (R Z5072 u84 84) u127 127),(R Z754 u80 80),(R Z754 u80 80)⟩,⟨(R u44 Z1838 44),(R Z5683 u117 117),(R u44 Z1838 44),(R u44 Z1838 44)⟩,⟨(R u57 Z2935 57),(R Z6406 u24 24),(R u57 Z2935 57),(R u57 Z2935 57)⟩,Z3881⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z4607 u107 107) u117 117),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R (R Z1098 u24 24) u30 30),Z5256,(R (R Z1098 u24 24) u30 30),(R (R Z1098 u24 24) u30 30)⟩,⟨Z2078,(R Z5805 u107 107),Z2078,Z2078⟩,⟨(R u55 Z3231 55),Z6861,(R u55 Z3231 55),(R u55 Z3231 55)⟩⟩,⟨⟨(R u71 (R Z333 u67 67) 71),(R Z4830 u12 12),(R u71 (R Z333 u67 67) 71),(R u71 (R Z333 u67 67) 71)⟩,⟨(R u91 Z1390 91),(R (R Z5375 u90 90) u106 106),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R (R Z2450 u107 107) u127 127),Z6008,(R (R Z2450 u107 107) u127 127),(R (R Z2450 u107 107) u127 127)⟩,⟨Z3509,Z7164,Z3509,Z3509⟩⟩,⟨⟨Z621,Z4968,Z621,Z621⟩,⟨(R u99 (R u65 Z1689 65) 99),(R Z5594 u117 117),(R u99 (R u65 Z1689 65) 99),(R u99 (R u65 Z1689 65) 99)⟩,⟨(R u56 Z2683 56),(R Z6234 u80 80),(R u56 Z2683 56),(R u56 Z2683 56)⟩,⟨Z3738,(R (R Z7691 u24 24) u28 28),Z3738,Z3738⟩⟩,⟨⟨(R u65 Z845 65),(R Z5119 u84 84),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1893,(R Z5707 u127 127),Z1893,Z1893⟩,⟨(R u121 Z2952 121),Z6474,(R u121 Z2952 121),(R u121 Z2952 121)⟩,(R Z4051 u84 84)⟩⟩,⟨⟨⟨(R (R Z192 u67 67) u84 84),(R (R Z4719 u117 117) u127 127),(R (R Z192 u67 67) u84 84),(R (R Z192 u67 67) u84 84)⟩,⟨Z1126,(R (R Z5281 u107 107) u117 117),Z1126,Z1126⟩,⟨(R u44 Z2196 44),(R Z5831 u127 127),(R u44 Z2196 44),(R u44 Z2196 44)⟩,⟨Z3341,Z6899,Z3341,Z3341⟩⟩,⟨⟨(R u1 Z392 1),(R Z4853 u12 12),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1487,(R (R Z5399 u90 90) u117 117),Z1487,Z1487⟩,⟨(R (R Z2506 u80 80) u108 108),Z6050,(R (R Z2506 u80 80) u108 108),(R (R Z2506 u80 80) u108 108)⟩,⟨Z3566,Z7334,Z3566,Z3566⟩⟩,⟨⟨Z654,(R Z5014 u106 106),Z654,Z654⟩,⟨Z1736,Z5626,Z1736,Z1736⟩,⟨(R u55 Z2735 55),(R Z6300 u80 80),(R u55 Z2735 55),(R u55 Z2735 55)⟩,⟨Z3800,Z7810,Z3800,Z3800⟩⟩,⟨⟨Z881,(R (R Z5150 u84 84) u106 106),Z881,Z881⟩,⟨Z1940,(R Z5734 u117 117),Z1940,Z1940⟩,⟨(R u62 (R u57 Z2971 57) 62),(R Z6527 u24 24),(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩,(R Z4163 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4203,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z909,(R (R (R Z5156 u84 84) u106 106) u127 127),Z909,Z909⟩,⟨Z1953,(R Z5742 u127 127),Z1953,Z1953⟩,⟨(R u57 Z3020 57),(R Z6550 u28 28),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z4742 u12 12) u107 107),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u7 Z1143 7),(R Z5288 u117 117),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u44 Z2247 44),(R Z5839 u117 117),(R u44 Z2247 44),(R u44 Z2247 44)⟩,⟨Z3357,Z6923,Z3357,Z3357⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4862 u12 12) u106 106),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1498,(R Z5406 u90 90),Z1498,Z1498⟩,⟨(R u57 Z2521 57),(R Z6060 u24 24),(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3591,(R Z7357 u28 28),Z3591,Z3591⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R Z5021 u107 107),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨Z1751,Z5632,Z1751,Z1751⟩,⟨(R u62 Z2780 62),(R (R Z6312 u28 28) u80 80),(R u62 Z2780 62),(R u62 Z2780 62)⟩,Z3809⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z4311 u90 90) u127 127),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R (R Z966 u67 67) u84 84),(R Z5176 u84 84),(R (R Z966 u67 67) u84 84),(R (R Z966 u67 67) u84 84)⟩,⟨Z1977,(R Z5766 u106 106),Z1977,Z1977⟩,⟨(R Z3123 u108 108),Z6680,(R Z3123 u108 108),(R Z3123 u108 108)⟩⟩,⟨⟨Z291,(R (R (R Z4767 u12 12) u84 84) u127 127),Z291,Z291⟩,⟨(R Z1232 u120 120),(R Z5312 u127 127),(R Z1232 u120 120),(R Z1232 u120 120)⟩,⟨Z2321,(R Z5868 u127 127),Z2321,Z2321⟩,⟨Z3417,Z7024,Z3417,Z3417⟩⟩,⟨⟨(R Z487 u90 90),(R (R Z4885 u12 12) u117 117),(R Z487 u90 90),(R Z487 u90 90)⟩,⟨Z1577,(R (R Z5542 u106 106) u107 107),Z1577,Z1577⟩,⟨Z2589,Z6118,Z2589,Z2589⟩,⟨Z3620,(R Z7517 u24 24),Z3620,Z3620⟩⟩,⟨⟨(R u7 Z719 7),(R Z5056 u127 127),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R (R u99 (R Z1817 u67 67) 99) u107 107),(R (R Z5668 u106 106) u117 117),(R (R u99 (R Z1817 u67 67) 99) u107 107),(R (R u99 (R Z1817 u67 67) 99) u107 107)⟩,⟨(R u56 (R u55 Z2831 55) 56),Z6366,(R u56 (R u55 Z2831 55) 56),(R u56 (R u55 Z2831 55) 56)⟩,Z3864⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4467 u127 127),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1054,(R Z5202 u90 90),Z1054,Z1054⟩,⟨(R u56 Z2044 56),(R Z5789 u107 107),(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨(R u126 Z3202 126),(R Z6830 u24 24),(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨(R u7 Z317 7),(R (R Z4816 u12 12) u106 106),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u91 Z1370 91),(R Z5361 u90 90),(R u91 Z1370 91),(R u91 Z1370 91)⟩,⟨Z2401,Z5978,Z2401,Z2401⟩,⟨Z3470,Z7102,Z3470,Z3470⟩⟩,⟨⟨Z580,(R Z4916 u84 84),Z580,Z580⟩,⟨Z1643,Z5575,Z1643,Z1643⟩,⟨(R Z2661 u119 119),Z6178,(R Z2661 u119 119),(R Z2661 u119 119)⟩,⟨Z3690,(R Z7592 u28 28),Z3690,Z3690⟩⟩,⟨⟨(R Z780 u12 12),(R (R Z5081 u84 84) u90 90),(R Z780 u12 12),(R Z780 u12 12)⟩,⟨(R u99 Z1851 99),Z5691,(R u99 Z1851 99),(R u99 Z1851 99)⟩,⟨(R u57 Z2941 57),Z6416,(R u57 Z2941 57),(R u57 Z2941 57)⟩,(R (R Z3979 u12 12) u84 84)⟩⟩,⟨⟨⟨(R Z162 u12 12),(R Z4647 u127 127),(R Z162 u12 12),(R Z162 u12 12)⟩,⟨Z1104,Z5266,Z1104,Z1104⟩,⟨Z2083,(R (R (R Z5813 u107 107) u117 117) u127 127),Z2083,Z2083⟩,⟨(R (R Z3315 u120 120) u127 127),(R Z6886 u80 80),(R (R Z3315 u120 120) u127 127),(R (R Z3315 u120 120) u127 127)⟩⟩,⟨⟨(R u7 Z339 7),(R (R Z4837 u12 12) u127 127),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u91 Z1427 91),(R (R Z5382 u90 90) u107 107),(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R u44 Z2459 44),Z6022,(R u44 Z2459 44),(R u44 Z2459 44)⟩,⟨Z3521,Z7213,Z3521,Z3521⟩⟩,⟨⟨Z632,Z4986,Z632,Z632⟩,⟨(R u99 (R u65 Z1700 65) 99),Z5606,(R u99 (R u65 Z1700 65) 99),(R u99 (R u65 Z1700 65) 99)⟩,⟨Z2694,Z6248,Z2694,Z2694⟩,⟨Z3754,(R Z7725 u24 24),Z3754,Z3754⟩⟩,⟨⟨(R u65 Z854 65),(R (R Z5129 u84 84) u107 107),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1902,(R Z5715 u106 106),Z1902,Z1902⟩,⟨(R u121 Z2957 121),(R (R Z6494 u24 24) u28 28),(R u121 Z2957 121),(R u121 Z2957 121)⟩,(R Z4083 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4231,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R (R Z914 u84 84) u90 90),(R (R Z5160 u84 84) u107 107),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z1962,(R Z5752 u127 127),Z1962,Z1962⟩,⟨(R u57 Z3032 57),Z6572,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4746 u12 12),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u55 (R u7 Z1149 7) 55),Z5293,(R u55 (R u7 Z1149 7) 55),(R u55 (R u7 Z1149 7) 55)⟩,⟨(R u44 Z2254 44),(R Z5846 u127 127),(R u44 Z2254 44),(R u44 Z2254 44)⟩,⟨Z3375,(R (R Z6936 u28 28) u80 80),Z3375,Z3375⟩⟩,⟨⟨(R u65 Z427 65),(R (R (R Z4867 u12 12) u106 106) u127 127),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u126 Z1536 126),(R (R Z5413 u90 90) u117 117),(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨(R u121 Z2541 121),Z6080,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3596,(R (R Z7400 u24 24) u80 80),Z3596,Z3596⟩⟩,⟨⟨(R Z699 u80 80),(R (R Z5028 u107 107) u127 127),(R Z699 u80 80),(R Z699 u80 80)⟩,⟨(R Z1760 u106 106),(R Z5648 u117 117),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u62 (R u56 Z2787 56) 62),(R Z6329 u80 80),(R u62 (R u56 Z2787 56) 62),(R u62 (R u56 Z2787 56) 62)⟩,Z3828⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u67 67),Z4392,(R (R u65 Z34 65) u67 67),(R (R u65 Z34 65) u67 67)⟩,⟨Z986,(R (R Z5182 u84 84) u127 127),Z986,Z986⟩,⟨(R u7 Z1992 7),(R Z5772 u106 106),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u62 (R u57 Z3130 57) 62),(R Z6737 u24 24),(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨Z295,(R (R Z4774 u12 12) u106 106),Z295,Z295⟩,⟨(R u57 Z1242 57),(R (R Z5342 u90 90) u106 106),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2339,Z5890,Z2339,Z2339⟩,⟨Z3427,Z7056,Z3427,Z3427⟩⟩,⟨⟨(R (R Z491 u90 90) u106 106),(R (R Z4890 u12 12) u117 117),(R (R Z491 u90 90) u106 106),(R (R Z491 u90 90) u106 106)⟩,⟨(R u91 Z1584 91),(R Z5552 u107 107),(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2608,(R Z6127 u24 24),Z2608,Z2608⟩,⟨Z3637,(R Z7528 u28 28),Z3637,Z3637⟩⟩,⟨⟨(R u7 Z725 7),(R (R Z5063 u84 84) u106 106),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1831,(R Z5673 u107 107),Z1831,Z1831⟩,⟨(R u55 Z2836 55),Z6380,(R u55 Z2836 55),(R u55 Z2836 55)⟩,Z3874⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4527,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z1073 u117 117),Z5222,(R Z1073 u117 117),(R Z1073 u117 117)⟩,⟨Z2058,(R (R Z5795 u107 107) u127 127),Z2058,Z2058⟩,⟨(R u126 Z3206 126),(R Z6837 u24 24),(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R u71 Z322 71),(R (R Z4822 u12 12) u117 117),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u91 Z1376 91),(R Z5366 u90 90),(R u91 Z1376 91),(R u91 Z1376 91)⟩,⟨Z2413,(R Z5986 u24 24),Z2413,Z2413⟩,⟨Z3495,(R Z7123 u24 24),Z3495,Z3495⟩⟩,⟨⟨(R (R Z595 u80 80) u108 108),Z4931,(R (R Z595 u80 80) u108 108),(R (R Z595 u80 80) u108 108)⟩,⟨(R Z1656 u80 80),(R Z5582 u117 117),(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨(R u56 Z2672 56),(R Z6192 u24 24),(R u56 Z2672 56),(R u56 Z2672 56)⟩,⟨Z3713,(R Z7637 u24 24),Z3713,Z3713⟩⟩,⟨⟨(R u1 Z814 1),(R (R (R Z5087 u84 84) u90 90) u127 127),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1860,Z5696,Z1860,Z1860⟩,⟨(R u57 Z2945 57),Z6438,(R u57 Z2945 57),(R u57 Z2945 57)⟩,(R Z3996 u12 12)⟩⟩,⟨⟨⟨(R Z166 u12 12),(R Z4672 u127 127),(R Z166 u12 12),(R Z166 u12 12)⟩,⟨Z1114,(R Z5271 u106 106),Z1114,Z1114⟩,⟨(R u57 Z2095 57),(R Z5819 u117 117),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3321,(R Z6890 u24 24),Z3321,Z3321⟩⟩,⟨⟨(R u71 Z363 71),(R Z4841 u12 12),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1447,(R (R Z5388 u90 90) u107 107),Z1447,Z1447⟩,⟨(R (R Z2478 u46 46) u64 64),Z6032,(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,⟨Z3528,(R Z7252 u28 28),Z3528,Z3528⟩⟩,⟨⟨Z646,Z4996,Z646,Z646⟩,⟨Z1712,(R Z5615 u106 106),Z1712,Z1712⟩,⟨(R (R Z2714 u84 84) u120 120),Z6264,(R (R Z2714 u84 84) u120 120),(R (R Z2714 u84 84) u120 120)⟩,⟨Z3763,(R Z7739 u28 28),Z3763,Z3763⟩⟩,⟨⟨Z866,(R (R Z5138 u84 84) u106 106),Z866,Z866⟩,⟨(R Z1923 u117 117),(R (R Z5721 u107 107) u117 117),(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨(R u121 Z2961 121),(R Z6504 u24 24),(R u121 Z2961 121),(R u121 Z2961 121)⟩,Z4115⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z4276 u90 90) u106 106),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z924,(R Z5165 u84 84),Z924,Z924⟩,⟨Z1968,(R (R Z5756 u106 106) u107 107),Z1968,Z1968⟩,⟨Z3071,Z6596,Z3071,Z3071⟩⟩,⟨⟨Z267,(R (R Z4751 u12 12) u84 84),Z267,Z267⟩,⟨(R u71 Z1167 71),Z5298,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u44 (R Z2268 u12 12) 44),(R Z5853 u117 117),(R u44 (R Z2268 u12 12) 44),(R u44 (R Z2268 u12 12) 44)⟩,⟨Z3384,Z6973,Z3384,Z3384⟩⟩,⟨⟨Z440,(R (R Z4874 u12 12) u107 107),Z440,Z440⟩,⟨Z1553,Z5516,Z1553,Z1553⟩,⟨(R Z2556 u117 117),Z6092,(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3611,(R (R Z7448 u28 28) u80 80),Z3611,Z3611⟩⟩,⟨⟨Z703,(R Z5038 u117 117),Z703,Z703⟩,⟨(R Z1764 u106 106),Z5658,(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨(R u126 Z2815 126),(R Z6340 u80 80),(R u126 Z2815 126),(R u126 Z2815 126)⟩,Z3833⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4408 u117 117),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1023,(R (R (R Z5189 u84 84) u117 117) u127 127),Z1023,Z1023⟩,⟨(R u99 (R u71 Z2010 71) 99),(R Z5777 u106 106),(R u99 (R u71 Z2010 71) 99),(R u99 (R u71 Z2010 71) 99)⟩,⟨(R u62 Z3181 62),(R Z6768 u24 24),(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨(R u7 Z302 7),(R Z4779 u12 12),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R u121 Z1279 121),(R Z5350 u90 90),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2346,Z5942,Z2346,Z2346⟩,⟨Z3443,(R (R Z7072 u28 28) u80 80),Z3443,Z3443⟩⟩,⟨⟨(R Z515 u12 12),(R (R (R Z4900 u12 12) u117 117) u127 127),(R Z515 u12 12),(R Z515 u12 12)⟩,⟨(R Z1603 u127 127),Z5564,(R Z1603 u127 127),(R Z1603 u127 127)⟩,⟨Z2613,Z6148,Z2613,Z2613⟩,⟨Z3665,(R Z7568 u28 28),Z3665,Z3665⟩⟩,⟨⟨(R u71 Z748 71),(R Z5067 u84 84),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u44 Z1835 44),(R (R Z5679 u107 107) u127 127),(R u44 Z1835 44),(R u44 Z1835 44)⟩,⟨(R u56 (R u55 Z2881 55) 56),Z6392,(R u56 (R u55 Z2881 55) 56),(R u56 (R u55 Z2881 55) 56)⟩,Z3878⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4557 u106 106),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1082,(R Z5243 u117 117),Z1082,Z1082⟩,⟨Z2071,(R (R Z5801 u107 107) u127 127),Z2071,Z2071⟩,⟨(R u126 Z3210 126),(R Z6845 u28 28),(R u126 Z3210 126),(R u126 Z3210 126)⟩⟩,⟨⟨(R u71 Z330 71),(R Z4827 u12 12),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u91 Z1386 91),(R (R Z5372 u90 90) u127 127),(R u91 Z1386 91),(R u91 Z1386 91)⟩,⟨Z2431,Z5994,Z2431,Z2431⟩,⟨Z3503,Z7140,Z3503,Z3503⟩⟩,⟨⟨Z606,(R Z4946 u90 90),Z606,Z606⟩,⟨(R u1 Z1666 1),(R Z5588 u106 106),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u56 Z2678 56),Z6213,(R u56 Z2678 56),(R u56 Z2678 56)⟩,⟨Z3729,(R Z7649 u28 28),Z3729,Z3729⟩⟩,⟨⟨(R u1 Z830 1),(R (R Z5111 u84 84) u117 117),(R u1 Z830 1),(R u1 Z830 1)⟩,⟨Z1876,(R Z5701 u127 127),Z1876,Z1876⟩,⟨(R u121 Z2949 121),(R Z6456 u28 28),(R u121 Z2949 121),(R u121 Z2949 121)⟩,(R Z4024 u12 12)⟩⟩,⟨⟨⟨(R Z189 u67 67),(R Z4691 u127 127),(R Z189 u67 67),(R Z189 u67 67)⟩,⟨Z1123,(R Z5277 u107 107),Z1123,Z1123⟩,⟨(R (R Z2131 u106 106) u107 107),Z5826,(R (R Z2131 u106 106) u107 107),(R (R Z2131 u106 106) u107 107)⟩,⟨Z3326,Z6895,Z3326,Z3326⟩⟩,⟨⟨(R u71 Z370 71),(R (R Z4848 u12 12) u127 127),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R Z1471 u30 30),(R (R Z5396 u90 90) u127 127),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R (R Z2503 u80 80) u108 108),(R Z6042 u80 80),(R (R Z2503 u80 80) u108 108),(R (R Z2503 u80 80) u108 108)⟩,⟨Z3534,Z7320,Z3534,Z3534⟩⟩,⟨⟨Z651,(R Z5008 u117 117),Z651,Z651⟩,⟨Z1729,(R (R Z5621 u107 107) u117 117),Z1729,Z1729⟩,⟨(R (R Z2718 u84 84) u120 120),Z6284,(R (R Z2718 u84 84) u120 120),(R (R Z2718 u84 84) u120 120)⟩,⟨Z3780,(R Z7760 u28 28),Z3780,Z3780⟩⟩,⟨⟨Z878,(R (R Z5147 u84 84) u127 127),Z878,Z878⟩,⟨Z1928,(R Z5728 u117 117),Z1928,Z1928⟩,⟨Z2965,(R Z6521 u24 24),Z2965,Z2965⟩,(R Z4147 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4299 u90 90) u117 117),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z942 u27 27),(R (R Z5171 u84 84) u127 127),(R Z942 u27 27),(R Z942 u27 27)⟩,⟨Z1973,(R Z5761 u106 106),Z1973,Z1973⟩,⟨(R Z3118 u108 108),Z6664,(R Z3118 u108 108),(R Z3118 u108 108)⟩⟩,⟨⟨Z286,(R (R (R Z4759 u12 12) u84 84) u107 107),Z286,Z286⟩,⟨Z1222,(R Z5303 u117 117),Z1222,Z1222⟩,⟨(R Z2316 u46 46),(R (R Z5859 u117 117) u127 127),(R Z2316 u46 46),(R Z2316 u46 46)⟩,⟨Z3390,(R Z6995 u28 28),Z3390,Z3390⟩⟩,⟨⟨(R Z462 u12 12),(R Z4878 u12 12),(R Z462 u12 12),(R Z462 u12 12)⟩,⟨Z1563,Z5526,Z1563,Z1563⟩,⟨Z2582,Z6108,Z2582,Z2582⟩,⟨Z3616,(R Z7491 u28 28),Z3616,Z3616⟩⟩,⟨⟨(R u7 Z710 7),(R Z5046 u127 127),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R (R u99 (R Z1813 u67 67) 99) u107 107),(R Z5664 u106 106),(R (R u99 (R Z1813 u67 67) 99) u107 107),(R (R u99 (R Z1813 u67 67) 99) u107 107)⟩,⟨(R u56 (R u55 Z2826 55) 56),(R Z6359 u24 24),(R u56 (R u55 Z2826 55) 56),(R u56 (R u55 Z2826 55) 56)⟩,Z3859⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4435 u107 107),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1046,(R Z5197 u90 90),Z1046,Z1046⟩,⟨(R u99 (R u71 Z2021 71) 99),(R (R Z5782 u106 106) u127 127),(R u99 (R u71 Z2021 71) 99),(R u99 (R u71 Z2021 71) 99)⟩,⟨(R u126 Z3198 126),(R Z6796 u28 28),(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R u7 Z309 7),(R (R Z4794 u12 12) u90 90),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R (R Z1311 u28 28) u30 30),(R Z5355 u90 90),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨(R u126 Z2384 126),(R Z5970 u80 80),(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3455,Z7090,Z3455,Z3455⟩⟩,⟨⟨(R u91 Z525 91),(R Z4909 u84 84),(R u91 Z525 91),(R u91 Z525 91)⟩,⟨(R (R (R (R Z1632 u24 24) u28 28) u30 30) u64 64),(R Z5568 u117 117),(R (R (R (R Z1632 u24 24) u28 28) u30 30) u64 64),(R (R (R (R Z1632 u24 24) u28 28) u30 30) u64 64)⟩,⟨(R u99 Z2647 99),Z6160,(R u99 Z2647 99),(R u99 Z2647 99)⟩,⟨Z3675,(R Z7586 u24 24),Z3675,Z3675⟩⟩,⟨⟨Z773,(R (R Z5075 u84 84) u90 90),Z773,Z773⟩,⟨(R u99 Z1845 99),(R Z5686 u127 127),(R u99 Z1845 99),(R u99 Z1845 99)⟩,⟨(R u57 Z2936 57),(R Z6407 u24 24),(R u57 Z2936 57),(R u57 Z2936 57)⟩,Z3882⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z4619 u107 107) u127 127),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R (R Z1100 u24 24) u30 30),(R Z5258 u106 106),(R (R Z1100 u24 24) u30 30),(R (R Z1100 u24 24) u30 30)⟩,⟨(R Z2079 u120 120),(R (R Z5806 u107 107) u127 127),(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨(R Z3234 u64 64),Z6875,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨Z334,(R Z4831 u12 12),Z334,Z334⟩,⟨(R u91 Z1391 91),(R (R Z5376 u90 90) u106 106),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R Z2451 u127 127),Z6010,(R Z2451 u127 127),(R Z2451 u127 127)⟩,⟨Z3512,Z7165,Z3512,Z3512⟩⟩,⟨⟨Z623,Z4971,Z623,Z623⟩,⟨(R u65 Z1692 65),(R Z5598 u106 106),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u56 Z2684 56),(R Z6236 u80 80),(R u56 Z2684 56),(R u56 Z2684 56)⟩,⟨Z3739,(R (R Z7692 u24 24) u28 28),Z3739,Z3739⟩⟩,⟨⟨(R u65 Z847 65),(R Z5121 u84 84),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1894,(R Z5710 u106 106),Z1894,Z1894⟩,⟨(R u121 Z2953 121),Z6476,(R u121 Z2953 121),(R u121 Z2953 121)⟩,Z4055⟩⟩,⟨⟨⟨Z194,(R Z4731 u127 127),Z194,Z194⟩,⟨Z1127,(R Z5283 u107 107),Z1127,Z1127⟩,⟨(R Z2215 u35 35),(R Z5833 u117 117),(R Z2215 u35 35),(R Z2215 u35 35)⟩,⟨Z3351,Z6905,Z3351,Z3351⟩⟩,⟨⟨(R u1 Z398 1),(R Z4854 u12 12),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1490,(R Z5401 u90 90),Z1490,Z1490⟩,⟨(R u57 Z2509 57),Z6052,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3568,Z7338,Z3568,Z3568⟩⟩,⟨⟨Z657,(R Z5015 u106 106),Z657,Z657⟩,⟨Z1738,Z5627,Z1738,Z1738⟩,⟨Z2744,(R Z6304 u80 80),Z2744,Z2744⟩,Z3801⟩,⟨⟨Z882,(R (R Z5151 u84 84) u106 106),Z882,Z882⟩,⟨(R Z1948 u46 46),Z5736,(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R u62 (R u57 Z2972 57) 62),(R Z6528 u24 24),(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩,(R (R Z4175 u84 84) u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4211,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R (R Z911 u84 84) u90 90),(R (R Z5157 u84 84) u107 107),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1954,Z5745,Z1954,Z1954⟩,⟨(R u57 Z3021 57),(R Z6552 u28 28),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4743 u12 12),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u55 (R u7 Z1145 7) 55),Z5290,(R u55 (R u7 Z1145 7) 55),(R u55 (R u7 Z1145 7) 55)⟩,⟨(R u44 Z2248 44),Z5841,(R u44 Z2248 44),(R u44 Z2248 44)⟩,⟨Z3359,Z6926,Z3359,Z3359⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4863 u12 12) u106 106),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1499,(R (R Z5407 u90 90) u127 127),Z1499,Z1499⟩,⟨(R u57 Z2522 57),(R Z6062 u28 28),(R u57 Z2522 57),(R u57 Z2522 57)⟩,⟨Z3593,Z7365,Z3593,Z3593⟩⟩,⟨⟨Z683,(R Z5022 u107 107),Z683,Z683⟩,⟨Z1754,(R Z5634 u117 117),Z1754,Z1754⟩,⟨(R u62 Z2781 62),(R Z6316 u80 80),(R u62 Z2781 62),(R u62 Z2781 62)⟩,Z3823⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4371,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z973,(R (R Z5177 u84 84) u127 127),Z973,Z973⟩,⟨(R u7 Z1981 7),(R (R Z5767 u106 106) u127 127),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z3124,Z6682,Z3124,Z3124⟩⟩,⟨⟨Z292,(R (R Z4768 u12 12) u90 90),Z292,Z292⟩,⟨(R (R Z1233 u84 84) u120 120),(R Z5332 u90 90),(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨Z2325,(R (R Z5871 u117 117) u127 127),Z2325,Z2325⟩,⟨Z3420,Z7028,Z3420,Z3420⟩⟩,⟨⟨(R Z488 u106 106),(R Z4887 u12 12),(R Z488 u106 106),(R Z488 u106 106)⟩,⟨(R Z1578 u27 27),(R Z5543 u106 106),(R Z1578 u27 27),(R Z1578 u27 27)⟩,⟨Z2602,Z6122,Z2602,Z2602⟩,⟨Z3632,(R Z7520 u24 24),Z3632,Z3632⟩⟩,⟨⟨(R u7 Z720 7),(R Z5060 u84 84),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1818,(R Z5670 u106 106),Z1818,Z1818⟩,⟨(R u56 (R u55 Z2832 55) 56),Z6368,(R u56 (R u55 Z2832 55) 56),(R u56 (R u55 Z2832 55) 56)⟩,Z3866⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4473 u106 106),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1060,(R (R Z5204 u90 90) u117 117),Z1060,Z1060⟩,⟨(R u56 Z2047 56),(R Z5790 u107 107),(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨(R u126 Z3203 126),(R Z6831 u24 24),(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R u71 Z318 71),(R (R Z4817 u12 12) u107 107),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u91 Z1372 91),(R (R Z5362 u90 90) u127 127),(R u91 Z1372 91),(R u91 Z1372 91)⟩,⟨Z2402,Z5980,Z2402,Z2402⟩,⟨Z3471,(R Z7107 u24 24),Z3471,Z3471⟩⟩,⟨⟨Z586,(R Z4919 u84 84),Z586,Z586⟩,⟨Z1650,(R Z5576 u127 127),Z1650,Z1650⟩,⟨Z2666,Z6180,Z2666,Z2666⟩,⟨Z3691,(R Z7594 u28 28),Z3691,Z3691⟩⟩,⟨⟨(R Z783 u12 12),(R (R Z5082 u84 84) u90 90),(R Z783 u12 12),(R Z783 u12 12)⟩,⟨(R u99 Z1854 99),(R Z5692 u127 127),(R u99 Z1854 99),(R u99 Z1854 99)⟩,⟨(R u57 Z2942 57),Z6428,(R u57 Z2942 57),(R u57 Z2942 57)⟩,(R Z3983 u12 12)⟩⟩,⟨⟨⟨(R Z163 u12 12),(R Z4648 u127 127),(R Z163 u12 12),(R Z163 u12 12)⟩,⟨Z1105,(R (R Z5268 u106 106) u107 107),Z1105,Z1105⟩,⟨(R u57 Z2086 57),(R (R Z5816 u107 107) u127 127),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z3318,Z6887,Z3318,Z3318⟩⟩,⟨⟨(R u7 Z341 7),(R Z4838 u12 12),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u91 Z1430 91),(R (R Z5383 u90 90) u107 107),(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨(R u44 Z2461 44),Z6024,(R u44 Z2461 44),(R u44 Z2461 44)⟩,⟨Z3522,(R Z7216 u24 24),Z3522,Z3522⟩⟩,⟨⟨Z635,(R Z4987 u117 117),Z635,Z635⟩,⟨(R u99 (R u65 Z1701 65) 99),(R Z5611 u106 106),(R u99 (R u65 Z1701 65) 99),(R u99 (R u65 Z1701 65) 99)⟩,⟨Z2695,(R Z6252 u24 24),Z2695,Z2695⟩,⟨Z3756,(R Z7730 u24 24),Z3756,Z3756⟩⟩,⟨⟨(R u65 Z856 65),(R Z5131 u84 84),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1919,(R (R Z5716 u106 106) u127 127),Z1919,Z1919⟩,⟨(R u121 Z2958 121),(R (R Z6496 u24 24) u28 28),(R u121 Z2958 121),(R u121 Z2958 121)⟩,Z4092⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4239 u117 117),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R (R Z916 u84 84) u90 90),(R (R (R Z5161 u84 84) u107 107) u117 117),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z1963,(R (R Z5753 u106 106) u107 107),Z1963,Z1963⟩,⟨(R u121 Z3046 121),Z6580,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z247,(R (R Z4747 u12 12) u117 117),Z247,Z247⟩,⟨(R u71 Z1158 71),(R Z5294 u117 117),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u44 Z2256 44),(R Z5848 u117 117),(R u44 Z2256 44),(R u44 Z2256 44)⟩,⟨Z3376,Z6957,Z3376,Z3376⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4868 u12 12) u107 107),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u126 Z1541 126),(R (R (R Z5414 u90 90) u117 117) u127 127),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R u121 Z2542 121),Z6082,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3606,(R Z7409 u80 80),Z3606,Z3606⟩⟩,⟨⟨(R Z700 u80 80),(R Z5032 u117 117),(R Z700 u80 80),(R Z700 u80 80)⟩,⟨Z1761,(R (R Z5649 u117 117) u127 127),Z1761,Z1761⟩,⟨(R u62 Z2789 62),(R Z6332 u80 80),(R u62 Z2789 62),(R u62 Z2789 62)⟩,Z3829⟩⟩,⟨⟨⟨Z35,Z4396,Z35,Z35⟩,⟨(R (R Z992 u24 24) u28 28),(R (R Z5183 u84 84) u117 117),(R (R Z992 u24 24) u28 28),(R (R Z992 u24 24) u28 28)⟩,⟨(R u55 (R u7 Z1993 7) 55),(R (R Z5773 u106 106) u127 127),(R u55 (R u7 Z1993 7) 55),(R u55 (R u7 Z1993 7) 55)⟩,⟨(R u62 (R u57 Z3131 57) 62),Z6743,(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨Z296,(R (R Z4775 u12 12) u107 107),Z296,Z296⟩,⟨(R u121 (R u91 Z1274 91) 121),(R Z5344 u90 90),(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨Z2342,Z5898,Z2342,Z2342⟩,⟨Z3428,(R Z7058 u28 28),Z3428,Z3428⟩⟩,⟨⟨(R (R Z492 u90 90) u106 106),(R (R Z4893 u12 12) u127 127),(R (R Z492 u90 90) u106 106),(R (R Z492 u90 90) u106 106)⟩,⟨(R u91 Z1585 91),(R Z5557 u107 107),(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2610,Z6136,Z2610,Z2610⟩,⟨Z3641,(R Z7529 u28 28),Z3641,Z3641⟩⟩,⟨⟨(R u71 Z742 71),(R (R Z5064 u84 84) u107 107),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u44 Z1832 44),(R Z5674 u107 107),(R u44 Z1832 44),(R u44 Z1832 44)⟩,⟨(R u55 Z2839 55),Z6382,(R u55 Z2839 55),(R u55 Z2839 55)⟩,Z3875⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4531,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z1074 u117 117),(R Z5231 u117 117),(R Z1074 u117 117),(R Z1074 u117 117)⟩,⟨Z2061,(R Z5796 u107 107),Z2061,Z2061⟩,⟨(R u126 Z3207 126),(R Z6840 u28 28),(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R u71 Z324 71),(R Z4824 u12 12),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u91 Z1377 91),(R Z5367 u90 90),(R u91 Z1377 91),(R u91 Z1377 91)⟩,⟨Z2423,(R Z5988 u24 24),Z2423,Z2423⟩,⟨Z3498,(R Z7126 u24 24),Z3498,Z3498⟩⟩,⟨⟨(R (R Z597 u80 80) u108 108),Z4935,(R (R Z597 u80 80) u108 108),(R (R Z597 u80 80) u108 108)⟩,⟨(R Z1657 u80 80),(R (R Z5583 u117 117) u127 127),(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨(R u56 Z2673 56),(R Z6196 u28 28),(R u56 Z2673 56),(R u56 Z2673 56)⟩,⟨Z3718,(R Z7641 u24 24),Z3718,Z3718⟩⟩,⟨⟨(R u1 Z817 1),(R Z5107 u84 84),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1863,(R Z5697 u127 127),Z1863,Z1863⟩,⟨(R u57 Z2946 57),Z6440,(R u57 Z2946 57),(R u57 Z2946 57)⟩,(R Z3999 u12 12)⟩⟩,⟨⟨⟨Z178,(R Z4679 u117 117),Z178,Z178⟩,⟨Z1118,(R (R Z5273 u106 106) u117 117),Z1118,Z1118⟩,⟨(R u57 Z2097 57),Z5821,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨Z3322,(R Z6891 u28 28),Z3322,Z3322⟩⟩,⟨⟨(R u71 Z364 71),(R Z4842 u12 12),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1461,(R (R (R Z5389 u90 90) u107 107) u127 127),Z1461,Z1461⟩,⟨Z2482,Z6036,Z2482,Z2482⟩,⟨Z3530,Z7284,Z3530,Z3530⟩⟩,⟨⟨Z647,Z5000,Z647,Z647⟩,⟨Z1723,(R (R Z5616 u106 106) u127 127),Z1723,Z1723⟩,⟨(R (R Z2715 u84 84) u120 120),Z6272,(R (R Z2715 u84 84) u120 120),(R (R Z2715 u84 84) u120 120)⟩,⟨Z3769,(R Z7743 u28 28),Z3769,Z3769⟩⟩,⟨⟨Z875,(R (R Z5139 u84 84) u107 107),Z875,Z875⟩,⟨Z1924,(R Z5723 u107 107),Z1924,Z1924⟩,⟨(R u121 Z2962 121),(R Z6512 u24 24),(R u121 Z2962 121),(R u121 Z2962 121)⟩,Z4116⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4280 u90 90) u107 107),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z938 u27 27),(R Z5166 u84 84),(R Z938 u27 27),(R Z938 u27 27)⟩,⟨Z1969,(R (R (R Z5757 u106 106) u107 107) u117 117),Z1969,Z1969⟩,⟨(R (R Z3093 u28 28) u64 64),Z6622,(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩⟩,⟨⟨Z268,(R (R (R Z4752 u12 12) u84 84) u90 90),Z268,Z268⟩,⟨(R u71 Z1169 71),(R Z5299 u117 117),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2295,Z5855,Z2295,Z2295⟩,⟨Z3385,Z6976,Z3385,Z3385⟩⟩,⟨⟨Z450,(R (R (R Z4875 u12 12) u107 107) u127 127),Z450,Z450⟩,⟨Z1556,(R Z5517 u117 117),Z1556,Z1556⟩,⟨Z2560,Z6094,Z2560,Z2560⟩,⟨Z3613,(R (R Z7451 u28 28) u80 80),Z3613,Z3613⟩⟩,⟨⟨(R Z704 u80 80),Z5040,(R Z704 u80 80),(R Z704 u80 80)⟩,⟨(R u99 Z1792 99),Z5661,(R u99 Z1792 99),(R u99 Z1792 99)⟩,⟨(R u126 Z2816 126),Z6352,(R u126 Z2816 126),(R u126 Z2816 126)⟩,Z3841⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4419 u127 127),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1027,(R (R Z5192 u84 84) u127 127),Z1027,Z1027⟩,⟨(R u71 Z2012 71),(R (R Z5778 u106 106) u127 127),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64),(R Z6769 u28 28),(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64),(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64)⟩⟩,⟨⟨(R u7 Z305 7),(R Z4782 u12 12),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u121 Z1280 121),(R Z5352 u90 90),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2347,Z5956,Z2347,Z2347⟩,⟨Z3445,(R Z7076 u80 80),Z3445,Z3445⟩⟩,⟨⟨(R (R Z518 u12 12) u27 27),(R (R Z4903 u12 12) u127 127),(R (R Z518 u12 12) u27 27),(R (R Z518 u12 12) u27 27)⟩,⟨Z1606,(R Z5565 u127 127),Z1606,Z1606⟩,⟨(R u55 Z2620 55),Z6149,(R u55 Z2620 55),(R u55 Z2620 55)⟩,⟨Z3670,(R (R Z7578 u24 24) u28 28),Z3670,Z3670⟩⟩,⟨⟨(R u71 Z749 71),(R (R Z5069 u84 84) u117 117),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u44 Z1836 44),Z5680,(R u44 Z1836 44),(R u44 Z1836 44)⟩,⟨(R u56 (R u55 Z2884 55) 56),Z6394,(R u56 (R u55 Z2884 55) 56),(R u56 (R u55 Z2884 55) 56)⟩,Z3879⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4575 u106 106) u117 117),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1083,(R Z5248 u106 106),Z1083,Z1083⟩,⟨Z2074,(R Z5802 u107 107),Z2074,Z2074⟩,⟨(R u55 Z3228 55),(R Z6846 u28 28),(R u55 Z3228 55),(R u55 Z3228 55)⟩⟩,⟨⟨(R u71 Z331 71),(R (R Z4828 u12 12) u106 106),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u91 Z1388 91),(R (R (R Z5373 u90 90) u106 106) u107 107),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R (R Z2448 u107 107) u127 127),Z5996,(R (R Z2448 u107 107) u127 127),(R (R Z2448 u107 107) u127 127)⟩,⟨Z3505,Z7147,Z3505,Z3505⟩⟩,⟨⟨Z609,(R (R Z4948 u90 90) u117 117),Z609,Z609⟩,⟨(R u1 Z1677 1),Z5590,(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨(R u56 Z2679 56),Z6216,(R u56 Z2679 56),(R u56 Z2679 56)⟩,⟨Z3733,(R Z7650 u28 28),Z3733,Z3733⟩⟩,⟨⟨(R u65 Z840 65),(R Z5113 u84 84),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1879,(R Z5703 u117 117),Z1879,Z1879⟩,⟨(R u121 Z2950 121),Z6460,(R u121 Z2950 121),(R u121 Z2950 121)⟩,(R (R Z4035 u12 12) u117 117)⟩⟩,⟨⟨⟨(R (R Z190 u67 67) u84 84),(R Z4715 u117 117),(R (R Z190 u67 67) u84 84),(R (R Z190 u67 67) u84 84)⟩,⟨Z1124,(R Z5278 u107 107),Z1124,Z1124⟩,⟨(R u44 Z2151 44),(R Z5827 u127 127),(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨Z3333,Z6896,Z3333,Z3333⟩⟩,⟨⟨Z387,(R (R Z4849 u12 12) u106 106),Z387,Z387⟩,⟨(R Z1472 u30 30),(R Z5397 u90 90),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨(R Z2504 u80 80),(R Z6044 u80 80),(R Z2504 u80 80),(R Z2504 u80 80)⟩,⟨Z3563,(R Z7322 u28 28),Z3563,Z3563⟩⟩,⟨⟨Z652,Z5010,Z652,Z652⟩,⟨Z1734,(R (R Z5624 u107 107) u127 127),Z1734,Z1734⟩,⟨Z2729,(R Z6294 u80 80),Z2729,Z2729⟩,⟨Z3783,(R Z7761 u28 28),Z3783,Z3783⟩⟩,⟨⟨Z879,(R (R (R Z5148 u84 84) u106 106) u107 107),Z879,Z879⟩,⟨Z1931,Z5730,Z1931,Z1931⟩,⟨(R u62 (R u57 Z2966 57) 62),(R Z6524 u24 24),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩,(R (R Z4152 u84 84) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4300 u90 90) u117 117),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z943 u27 27),(R Z5172 u84 84),(R Z943 u27 27),(R Z943 u27 27)⟩,⟨Z1974,(R Z5762 u106 106),Z1974,Z1974⟩,⟨Z3119,Z6666,Z3119,Z3119⟩⟩,⟨⟨Z287,(R (R Z4761 u12 12) u84 84),Z287,Z287⟩,⟨(R Z1229 u84 84),(R Z5306 u127 127),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R Z2318 u46 46),(R Z5862 u127 127),(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨Z3412,(R Z6996 u28 28),Z3412,Z3412⟩⟩,⟨⟨(R Z464 u12 12),(R (R Z4879 u12 12) u117 117),(R Z464 u12 12),(R Z464 u12 12)⟩,⟨Z1568,(R Z5528 u117 117),Z1568,Z1568⟩,⟨Z2584,(R Z6111 u80 80),Z2584,Z2584⟩,⟨Z3617,(R (R Z7512 u24 24) u28 28),Z3617,Z3617⟩⟩,⟨⟨(R u7 Z713 7),Z5049,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u99 (R Z1814 u67 67) 99),(R Z5665 u106 106),(R u99 (R Z1814 u67 67) 99),(R u99 (R Z1814 u67 67) 99)⟩,⟨(R u56 (R u55 Z2827 55) 56),(R Z6360 u24 24),(R u56 (R u55 Z2827 55) 56),(R u56 (R u55 Z2827 55) 56)⟩,Z3860⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4439,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1047,(R (R Z5198 u90 90) u106 106),Z1047,Z1047⟩,⟨Z2030,(R (R Z5784 u106 106) u117 117),Z2030,Z2030⟩,⟨(R u126 Z3199 126),(R Z6807 u24 24),(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨(R u7 Z314 7),(R (R (R Z4795 u12 12) u90 90) u117 117),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R Z1312 u28 28),(R Z5356 u90 90),(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨(R u126 Z2388 126),(R Z5972 u80 80),(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3456,Z7093,Z3456,Z3456⟩⟩,⟨⟨(R (R Z541 u67 67) u107 107),(R (R Z4911 u84 84) u106 106),(R (R Z541 u67 67) u107 107),(R (R Z541 u67 67) u107 107)⟩,⟨Z1634,Z5570,Z1634,Z1634⟩,⟨(R u99 Z2649 99),Z6162,(R u99 Z2649 99),(R u99 Z2649 99)⟩,⟨Z3677,(R Z7588 u28 28),Z3677,Z3677⟩⟩,⟨⟨Z774,(R (R Z5076 u84 84) u90 90),Z774,Z774⟩,⟨(R u99 Z1847 99),Z5687,(R u99 Z1847 99),(R u99 Z1847 99)⟩,⟨(R u57 Z2938 57),(R Z6408 u24 24),(R u57 Z2938 57),(R u57 Z2938 57)⟩,Z3886⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4623,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z1101 u30 30),(R Z5259 u107 107),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R Z2080 u120 120),(R (R Z5807 u107 107) u117 117),(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨(R u126 Z3302 126),Z6876,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R u7 Z335 7),(R Z4832 u12 12),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u91 Z1392 91),(R (R (R Z5378 u90 90) u106 106) u117 117),(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R (R Z2452 u107 107) u127 127),Z6012,(R (R Z2452 u107 107) u127 127),(R (R Z2452 u107 107) u127 127)⟩,⟨Z3515,Z7176,Z3515,Z3515⟩⟩,⟨⟨Z625,(R Z4975 u117 117),Z625,Z625⟩,⟨(R u65 Z1694 65),Z5600,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u56 Z2685 56),Z6238,(R u56 Z2685 56),(R u56 Z2685 56)⟩,⟨Z3741,(R (R Z7694 u24 24) u28 28),Z3741,Z3741⟩⟩,⟨⟨(R u65 Z849 65),(R (R Z5123 u84 84) u117 117),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1895,(R Z5711 u106 106),Z1895,Z1895⟩,⟨(R u121 Z2954 121),Z6482,(R u121 Z2954 121),(R u121 Z2954 121)⟩,(R Z4059 u90 90)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4732 u127 127),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1128,(R (R Z5284 u107 107) u127 127),Z1128,Z1128⟩,⟨(R u44 Z2243 44),(R (R Z5834 u117 117) u127 127),(R u44 Z2243 44),(R u44 Z2243 44)⟩,⟨Z3352,Z6912,Z3352,Z3352⟩⟩,⟨⟨(R u1 Z401 1),(R (R (R Z4859 u12 12) u106 106) u107 107),(R u1 Z401 1),(R u1 Z401 1)⟩,⟨Z1495,(R (R Z5402 u90 90) u127 127),Z1495,Z1495⟩,⟨(R u57 Z2512 57),Z6054,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3569,Z7340,Z3569,Z3569⟩⟩,⟨⟨Z663,(R (R Z5017 u106 106) u117 117),Z663,Z663⟩,⟨Z1741,(R Z5628 u117 117),Z1741,Z1741⟩,⟨Z2772,(R (R Z6306 u24 24) u80 80),Z2772,Z2772⟩,Z3805⟩,⟨⟨Z884,(R (R Z5152 u84 84) u106 106),Z884,Z884⟩,⟨(R Z1949 u46 46),(R Z5737 u127 127),(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z6536 u28 28),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩,(R (R Z4176 u84 84) u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4219 u107 107),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R (R Z912 u84 84) u90 90),(R (R Z5158 u84 84) u107 107),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z1955,(R Z5748 u117 117),Z1955,Z1955⟩,⟨(R u57 Z3029 57),(R Z6559 u28 28),(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4744 u12 12),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u7 Z1146 7),(R Z5291 u127 127),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u44 Z2250 44),(R Z5842 u127 127),(R u44 Z2250 44),(R u44 Z2250 44)⟩,⟨Z3372,Z6929,Z3372,Z3372⟩⟩,⟨⟨(R u65 Z422 65),(R (R (R Z4864 u12 12) u106 106) u117 117),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u126 Z1530 126),(R (R Z5408 u90 90) u117 117),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨Z2530,(R Z6064 u28 28),Z2530,Z2530⟩,⟨Z3594,Z7383,Z3594,Z3594⟩⟩,⟨⟨Z695,(R Z5023 u107 107),Z695,Z695⟩,⟨Z1757,(R Z5637 u127 127),Z1757,Z1757⟩,⟨(R u62 (R u56 Z2783 56) 62),(R Z6320 u80 80),(R u62 (R u56 Z2783 56) 62),(R u62 (R u56 Z2783 56) 62)⟩,Z3825⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4379,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z974,(R Z5178 u84 84),Z974,Z974⟩,⟨(R u7 Z1986 7),(R Z5768 u106 106),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u62 (R u57 Z3125 57) 62),Z6713,(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩⟩,⟨⟨Z293,(R Z4772 u12 12),Z293,Z293⟩,⟨(R (R Z1234 u84 84) u120 120),(R Z5333 u90 90),(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,⟨Z2334,Z5878,Z2334,Z2334⟩,⟨Z3422,Z7048,Z3422,Z3422⟩⟩,⟨⟨(R (R Z489 u90 90) u106 106),(R (R Z4888 u12 12) u127 127),(R (R Z489 u90 90) u106 106),(R (R Z489 u90 90) u106 106)⟩,⟨(R Z1579 u27 27),(R Z5544 u106 106),(R Z1579 u27 27),(R Z1579 u27 27)⟩,⟨Z2605,Z6124,Z2605,Z2605⟩,⟨Z3633,(R Z7522 u28 28),Z3633,Z3633⟩⟩,⟨⟨(R u7 Z722 7),(R Z5061 u84 84),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u44 Z1829 44),(R (R Z5671 u106 106) u127 127),(R u44 Z1829 44),(R u44 Z1829 44)⟩,⟨(R u56 (R u55 Z2833 55) 56),Z6370,(R u56 (R u55 Z2833 55) 56),(R u56 (R u55 Z2833 55) 56)⟩,Z3868⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4511 u127 127),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1070,(R Z5206 u90 90),Z1070,Z1070⟩,⟨Z2052,(R (R Z5792 u107 107) u117 117),Z2052,Z2052⟩,⟨(R u126 Z3204 126),(R Z6833 u24 24),(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u71 Z320 71),(R Z4819 u12 12),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u91 Z1373 91),(R (R Z5363 u90 90) u106 106),(R u91 Z1373 91),(R u91 Z1373 91)⟩,⟨Z2404,Z5982,Z2404,Z2404⟩,⟨Z3472,Z7113,Z3472,Z3472⟩⟩,⟨⟨(R Z593 u80 80),(R Z4921 u90 90),(R Z593 u80 80),(R Z593 u80 80)⟩,⟨(R Z1653 u80 80),(R Z5577 u117 117),(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨(R u56 Z2667 56),Z6184,(R u56 Z2667 56),(R u56 Z2667 56)⟩,⟨Z3696,(R Z7595 u28 28),Z3696,Z3696⟩⟩,⟨⟨(R Z784 u12 12),(R (R (R Z5084 u84 84) u90 90) u117 117),(R Z784 u12 12),(R Z784 u12 12)⟩,⟨Z1856,Z5693,Z1856,Z1856⟩,⟨(R u57 Z2943 57),Z6430,(R u57 Z2943 57),(R u57 Z2943 57)⟩,(R (R Z3988 u12 12) u90 90)⟩⟩,⟨⟨⟨Z164,(R Z4659 u117 117),Z164,Z164⟩,⟨Z1108,(R Z5269 u106 106),Z1108,Z1108⟩,⟨(R u57 Z2089 57),Z5817,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3319,Z6888,Z3319,Z3319⟩⟩,⟨⟨(R u7 Z343 7),(R (R Z4839 u12 12) u106 106),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1439,(R (R Z5384 u90 90) u107 107),Z1439,Z1439⟩,⟨Z2463,Z6030,Z2463,Z2463⟩,⟨Z3524,(R Z7217 u28 28),Z3524,Z3524⟩⟩,⟨⟨Z641,Z4989,Z641,Z641⟩,⟨(R u65 Z1703 65),(R Z5612 u106 106),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2700,(R Z6256 u28 28),Z2700,Z2700⟩,⟨Z3759,(R Z7735 u28 28),Z3759,Z3759⟩⟩,⟨⟨Z859,(R Z5132 u84 84),Z859,Z859⟩,⟨(R Z1920 u117 117),(R Z5718 u107 107),(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R u121 Z2959 121),(R Z6500 u24 24),(R u121 Z2959 121),(R u121 Z2959 121)⟩,(R Z4107 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4251 u127 127),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z917,(R (R Z5163 u84 84) u107 107),Z917,Z917⟩,⟨Z1965,(R (R Z5754 u106 106) u107 107),Z1965,Z1965⟩,⟨(R u121 (R u91 Z3048 91) 121),Z6584,(R u121 (R u91 Z3048 91) 121),(R u121 (R u91 Z3048 91) 121)⟩⟩,⟨⟨Z264,(R Z4749 u12 12),Z264,Z264⟩,⟨(R u71 Z1161 71),Z5296,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u44 Z2259 44),(R (R Z5849 u117 117) u127 127),(R u44 Z2259 44),(R u44 Z2259 44)⟩,⟨Z3380,(R Z6961 u28 28),Z3380,Z3380⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4869 u12 12) u107 107),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u126 Z1542 126),(R (R Z5417 u90 90) u127 127),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R u121 Z2547 121),Z6084,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3609,(R (R Z7413 u28 28) u80 80),Z3609,Z3609⟩⟩,⟨⟨(R Z701 u80 80),Z5034,(R Z701 u80 80),(R Z701 u80 80)⟩,⟨(R Z1762 u106 106),(R Z5652 u127 127),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u62 Z2790 62),(R Z6337 u80 80),(R u62 Z2790 62),(R u62 Z2790 62)⟩,Z3830⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4405 u117 117),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R (R Z995 u24 24) u28 28),(R Z5185 u84 84),(R (R Z995 u24 24) u28 28),(R (R Z995 u24 24) u28 28)⟩,⟨(R u55 (R u7 Z1997 7) 55),(R Z5774 u106 106),(R u55 (R u7 Z1997 7) 55),(R u55 (R u7 Z1997 7) 55)⟩,⟨(R u126 (R u121 Z3156 121) 126),(R Z6753 u24 24),(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨Z297,(R Z4776 u12 12),Z297,Z297⟩,⟨(R u121 (R u91 Z1276 91) 121),(R Z5346 u90 90),(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨Z2344,(R Z5910 u24 24),Z2344,Z2344⟩,⟨Z3430,Z7063,Z3430,Z3430⟩⟩,⟨⟨Z493,(R (R Z4897 u12 12) u127 127),Z493,Z493⟩,⟨(R u91 Z1590 91),Z5560,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2611,Z6138,Z2611,Z2611⟩,⟨Z3661,Z7555,Z3661,Z3661⟩⟩,⟨⟨(R u71 Z745 71),(R Z5065 u84 84),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u44 Z1833 44),(R (R Z5676 u107 107) u117 117),(R u44 Z1833 44),(R u44 Z1833 44)⟩,⟨(R u55 Z2842 55),Z6384,(R u55 Z2842 55),(R u55 Z2842 55)⟩,Z3876⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4539 u117 117),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z1075 u117 117),Z5233,(R Z1075 u117 117),(R Z1075 u117 117)⟩,⟨Z2067,(R (R Z5798 u107 107) u117 117),Z2067,Z2067⟩,⟨(R u126 Z3208 126),(R Z6842 u28 28),(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R u71 Z325 71),(R (R Z4825 u12 12) u127 127),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u91 Z1379 91),(R (R Z5369 u90 90) u117 117),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2425,(R Z5990 u28 28),Z2425,Z2425⟩,⟨Z3500,(R Z7132 u28 28),Z3500,Z3500⟩⟩,⟨⟨(R (R Z598 u80 80) u108 108),(R (R Z4942 u90 90) u106 106),(R (R Z598 u80 80) u108 108),(R (R Z598 u80 80) u108 108)⟩,⟨(R Z1658 u80 80),(R Z5586 u127 127),(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨Z2675,Z6200,Z2675,Z2675⟩,⟨Z3725,(R Z7646 u28 28),Z3725,Z3725⟩⟩,⟨⟨(R u1 Z823 1),(R Z5108 u84 84),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R Z1870 u108 108),(R Z5698 u117 117),(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨(R u57 Z2947 57),(R Z6450 u24 24),(R u57 Z2947 57),(R u57 Z2947 57)⟩,(R Z4000 u12 12)⟩⟩,⟨⟨⟨Z182,Z4685,Z182,Z182⟩,⟨Z1119,(R Z5275 u106 106),Z1119,Z1119⟩,⟨(R u121 Z2126 121),(R Z5822 u127 127),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3323,Z6892,Z3323,Z3323⟩⟩,⟨⟨(R u71 Z366 71),(R Z4843 u12 12),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1464,(R (R Z5393 u90 90) u117 117),Z1464,Z1464⟩,⟨Z2488,Z6038,Z2488,Z2488⟩,⟨Z3531,(R Z7295 u80 80),Z3531,Z3531⟩⟩,⟨⟨Z649,(R Z5002 u106 106),Z649,Z649⟩,⟨Z1724,(R Z5617 u107 107),Z1724,Z1724⟩,⟨(R Z2716 u84 84),Z6273,(R Z2716 u84 84),(R Z2716 u84 84)⟩,⟨Z3776,(R Z7746 u28 28),Z3776,Z3776⟩⟩,⟨⟨Z876,(R Z5143 u84 84),Z876,Z876⟩,⟨Z1925,(R (R Z5724 u107 107) u127 127),Z1925,Z1925⟩,⟨(R u121 Z2963 121),(R Z6514 u24 24),(R u121 Z2963 121),(R u121 Z2963 121)⟩,(R Z4119 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4283 u90 90),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z940,(R (R Z5168 u84 84) u117 117),Z940,Z940⟩,⟨Z1971,(R (R Z5759 u106 106) u107 107),Z1971,Z1971⟩,⟨Z3102,Z6654,Z3102,Z3102⟩⟩,⟨⟨Z269,(R (R Z4756 u12 12) u84 84),Z269,Z269⟩,⟨(R u71 Z1172 71),Z5301,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2310,(R Z5856 u127 127),Z2310,Z2310⟩,⟨Z3386,Z6979,Z3386,Z3386⟩⟩,⟨⟨Z459,(R Z4876 u12 12),Z459,Z459⟩,⟨Z1557,(R Z5522 u106 106),Z1557,Z1557⟩,⟨Z2576,Z6104,Z2576,Z2576⟩,⟨Z3614,(R Z7481 u80 80),Z3614,Z3614⟩⟩,⟨⟨Z705,(R Z5041 u127 127),Z705,Z705⟩,⟨(R u99 Z1794 99),(R Z5662 u127 127),(R u99 Z1794 99),(R u99 Z1794 99)⟩,⟨(R u126 Z2818 126),Z6356,(R u126 Z2818 126),(R u126 Z2818 126)⟩,Z3854⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4427,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1032,(R Z5195 u90 90),Z1032,Z1032⟩,⟨(R u99 (R u71 Z2016 71) 99),(R (R Z5779 u106 106) u117 117),(R u99 (R u71 Z2016 71) 99),(R u99 (R u71 Z2016 71) 99)⟩,⟨(R u126 Z3195 126),Z6776,(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨(R u7 Z306 7),(R (R Z4791 u12 12) u90 90),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1296,(R (R Z5353 u90 90) u106 106),Z1296,Z1296⟩,⟨(R u126 Z2377 126),Z5964,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3446,(R Z7077 u80 80),Z3446,Z3446⟩⟩,⟨⟨(R Z519 u27 27),(R Z4904 u84 84),(R Z519 u27 27),(R Z519 u27 27)⟩,⟨(R (R (R (R Z1628 u24 24) u28 28) u30 30) u64 64),Z5566,(R (R (R (R Z1628 u24 24) u28 28) u30 30) u64 64),(R (R (R (R Z1628 u24 24) u28 28) u30 30) u64 64)⟩,⟨(R u99 Z2642 99),Z6151,(R u99 Z2642 99),(R u99 Z2642 99)⟩,⟨Z3671,(R Z7579 u24 24),Z3671,Z3671⟩⟩,⟨⟨(R u71 Z751 71),(R Z5071 u84 84),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1837,Z5681,Z1837,Z1837⟩,⟨(R (R u56 (R Z2904 u24 24) 56) u64 64),Z6404,(R (R u56 (R Z2904 u24 24) 56) u64 64),(R (R u56 (R Z2904 u24 24) 56) u64 64)⟩,Z3880⟩⟩,⟨⟨⟨Z87,(R (R Z4587 u106 106) u127 127),Z87,Z87⟩,⟨(R (R Z1097 u24 24) u30 30),Z5251,(R (R Z1097 u24 24) u30 30),(R (R Z1097 u24 24) u30 30)⟩,⟨(R Z2077 u120 120),(R (R Z5803 u107 107) u117 117),(R Z2077 u120 120),(R Z2077 u120 120)⟩,⟨(R u55 Z3229 55),Z6858,(R u55 Z3229 55),(R u55 Z3229 55)⟩⟩,⟨⟨(R u71 Z332 71),(R (R Z4829 u12 12) u107 107),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u91 Z1389 91),(R (R Z5374 u90 90) u106 106),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R Z2449 u107 107),Z5998,(R Z2449 u107 107),(R Z2449 u107 107)⟩,⟨Z3506,Z7158,Z3506,Z3506⟩⟩,⟨⟨Z620,(R Z4950 u90 90),Z620,Z620⟩,⟨(R u1 Z1678 1),Z5592,(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨Z2681,Z6224,Z2681,Z2681⟩,⟨Z3735,(R (R Z7689 u24 24) u28 28),Z3735,Z3735⟩⟩,⟨⟨(R u65 Z843 65),(R (R Z5117 u84 84) u106 106),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1888,(R (R Z5704 u117 117) u127 127),Z1888,Z1888⟩,⟨(R u121 Z2951 121),Z6472,(R u121 Z2951 121),(R u121 Z2951 121)⟩,(R (R Z4047 u12 12) u127 127)⟩⟩,⟨⟨⟨(R (R Z191 u67 67) u84 84),(R Z4716 u117 117),(R (R Z191 u67 67) u84 84),(R (R Z191 u67 67) u84 84)⟩,⟨Z1125,(R Z5279 u107 107),Z1125,Z1125⟩,⟨(R Z2161 u46 46),(R Z5828 u117 117),(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨Z3335,Z6898,Z3335,Z3335⟩⟩,⟨⟨(R u1 Z389 1),(R Z4851 u12 12),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1485,(R Z5398 u90 90),Z1485,Z1485⟩,⟨(R (R Z2505 u80 80) u108 108),Z6046,(R (R Z2505 u80 80) u108 108),(R (R Z2505 u80 80) u108 108)⟩,⟨Z3564,(R Z7333 u28 28),Z3564,Z3564⟩⟩,⟨⟨Z653,(R (R Z5012 u106 106) u107 107),Z653,Z653⟩,⟨Z1735,Z5625,Z1735,Z1735⟩,⟨(R u55 Z2731 55),(R Z6296 u80 80),(R u55 Z2731 55),(R u55 Z2731 55)⟩,⟨Z3793,(R Z7766 u28 28),Z3793,Z3793⟩⟩,⟨⟨Z880,(R (R Z5149 u84 84) u106 106),Z880,Z880⟩,⟨Z1937,(R Z5731 u127 127),Z1937,Z1937⟩,⟨(R u62 (R u57 Z2970 57) 62),(R Z6526 u24 24),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩,(R (R Z4156 u84 84) u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4305 u90 90),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u91 Z954 91),(R Z5173 u84 84),(R u91 Z954 91),(R u91 Z954 91)⟩,⟨Z1975,(R Z5763 u106 106),Z1975,Z1975⟩,⟨(R Z3120 u108 108),Z6668,(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨Z288,(R (R Z4762 u12 12) u84 84),Z288,Z288⟩,⟨(R (R Z1230 u84 84) u120 120),(R Z5308 u117 117),(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,⟨(R Z2319 u46 46),(R Z5864 u117 117),(R Z2319 u46 46),(R Z2319 u46 46)⟩,⟨Z3413,(R Z6999 u28 28),Z3413,Z3413⟩⟩,⟨⟨Z467,(R (R Z4882 u12 12) u127 127),Z467,Z467⟩,⟨Z1569,(R Z5538 u117 117),Z1569,Z1569⟩,⟨Z2585,(R Z6112 u80 80),Z2585,Z2585⟩,⟨Z3618,(R Z7513 u24 24),Z3618,Z3618⟩⟩,⟨⟨(R u7 Z714 7),(R Z5052 u117 117),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R (R u99 (R Z1815 u67 67) 99) u107 107),(R Z5666 u106 106),(R (R u99 (R Z1815 u67 67) 99) u107 107),(R (R u99 (R Z1815 u67 67) 99) u107 107)⟩,⟨(R u56 (R u55 Z2828 55) 56),(R Z6362 u28 28),(R u56 (R u55 Z2828 55) 56),(R u56 (R u55 Z2828 55) 56)⟩,Z3861⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4443,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1049,(R (R Z5199 u90 90) u107 107),Z1049,Z1049⟩,⟨Z2041,(R (R (R Z5785 u106 106) u117 117) u127 127),Z2041,Z2041⟩,⟨(R u126 Z3200 126),(R Z6808 u28 28),(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨(R u7 Z315 7),(R (R Z4797 u12 12) u90 90),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R (R Z1314 u28 28) u30 30),(R Z5357 u90 90),(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨(R u126 Z2390 126),Z5974,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3458,(R Z7096 u24 24),Z3458,Z3458⟩⟩,⟨⟨Z574,(R (R Z4912 u84 84) u107 107),Z574,Z574⟩,⟨Z1637,(R Z5571 u127 127),Z1637,Z1637⟩,⟨(R u99 Z2655 99),Z6172,(R u99 Z2655 99),(R u99 Z2655 99)⟩,⟨Z3679,(R Z7589 u28 28),Z3679,Z3679⟩⟩,⟨⟨Z778,(R (R (R Z5078 u84 84) u90 90) u106 106),Z778,Z778⟩,⟨(R u99 Z1848 99),Z5688,(R u99 Z1848 99),(R u99 Z1848 99)⟩,⟨(R u57 Z2939 57),(R Z6410 u28 28),(R u57 Z2939 57),(R u57 Z2939 57)⟩,Z3898⟩⟩,⟨⟨⟨Z141,(R Z4635 u117 117),Z141,Z141⟩,⟨(R (R Z1102 u24 24) u30 30),Z5261,(R (R Z1102 u24 24) u30 30),(R (R Z1102 u24 24) u30 30)⟩,⟨(R Z2081 u120 120),(R (R Z5810 u107 107) u127 127),(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨(R u126 Z3303 126),Z6884,(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R u7 Z336 7),(R Z4833 u12 12),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u91 Z1393 91),(R (R Z5380 u90 90) u106 106),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R (R Z2453 u107 107) u127 127),Z6018,(R (R Z2453 u107 107) u127 127),(R (R Z2453 u107 107) u127 127)⟩,⟨Z3517,Z7183,Z3517,Z3517⟩⟩,⟨⟨Z628,Z4977,Z628,Z628⟩,⟨(R u65 Z1695 65),Z5602,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2686,Z6240,Z2686,Z2686⟩,⟨Z3750,(R (R Z7695 u24 24) u28 28),Z3750,Z3750⟩⟩,⟨⟨(R u65 Z851 65),(R Z5125 u84 84),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1897,(R Z5712 u106 106),Z1897,Z1897⟩,⟨(R u121 Z2955 121),Z6484,(R u121 Z2955 121),(R u121 Z2955 121)⟩,(R Z4060 u90 90)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4738 u12 12),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1129,Z5285,Z1129,Z1129⟩,⟨(R u44 Z2244 44),(R Z5837 u127 127),(R u44 Z2244 44),(R u44 Z2244 44)⟩,⟨Z3353,Z6920,Z3353,Z3353⟩⟩,⟨⟨(R u1 Z402 1),(R (R Z4860 u12 12) u106 106),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨Z1496,(R Z5403 u90 90),Z1496,Z1496⟩,⟨(R u57 Z2516 57),Z6056,(R u57 Z2516 57),(R u57 Z2516 57)⟩,⟨Z3570,(R Z7348 u24 24),Z3570,Z3570⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R Z5019 u106 106),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨Z1744,Z5630,Z1744,Z1744⟩,⟨(R u62 (R u56 Z2774 56) 62),(R (R Z6308 u24 24) u80 80),(R u62 (R u56 Z2774 56) 62),(R u62 (R u56 Z2774 56) 62)⟩,Z3806⟩,⟨⟨Z887,(R (R (R Z5153 u84 84) u106 106) u117 117),Z887,Z887⟩,⟨(R Z1950 u46 46),(R Z5739 u117 117),(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z6538 u28 28),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩,(R (R Z4187 u84 84) u127 127)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30224 ok30224)
