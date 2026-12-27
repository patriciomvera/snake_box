import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
private def s30616 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 126456722931776) (lf 155653) (lf 155653)) (node (lf 3154468903) (lf 999907975236206600) (lf 3154468903) (lf 3154468903)) (node (lf 123709085556881) (lf 7674638261661448142890) (lf 123709085556881) (lf 123709085556881)) (lf 3178773)) (node (node (lf 3288604689) (lf 1130514567077117972) (lf 3288604689) (lf 3288604689)) (node (lf 105015642841255) (lf 8191029990041315360788) (lf 105015642841255) (lf 105015642841255)) (lf 6510338139) (lf 3244369)) (node (node (lf 18143888187405) (lf 1130507971483648042) (lf 18143888187405) (lf 18143888187405)) (node (lf 35738356162593) (lf 6493992586751244533782) (lf 35738356162593) (lf 35738356162593)) (lf 135805726941383) (lf 109962706092076)) (node (node (lf 3691372583) (lf 1071938082556772360) (lf 3691372583) (lf 3691372583)) (node (lf 128107668971721) (lf 127557308121120) (lf 128107668971721) (lf 128107668971721)) (lf 16712130791) (lf 8486421093999130017820))) (node (node (node (lf 1409359877) (lf 125358956118106) (lf 1409359877) (lf 1409359877)) (node (lf 1450033) (lf 6272559594774731063308) (lf 1450033) (lf 1450033)) (node (lf 14564352149) (lf 8191291214212866113584) (lf 14564352149) (lf 14564352149)) (lf 3277089)) (node (node (lf 12013707411) (lf 138004279771158) (lf 12013707411) (lf 12013707411)) (node (lf 1531963) (lf 101165002129428) (lf 1531963) (lf 1531963)) (lf 53332555735073) (lf 3424613)) (node (node (lf 6375612447) (lf 138001461477438) (lf 6375612447) (lf 6375612447)) (node (lf 1597507) (lf 1044949472826228758) (lf 1597507) (lf 1597507)) (lf 136355080093896) (lf 126456320278586)) (node (node (lf 3288637449) (lf 909811792090447880) (lf 3288637449) (lf 3288637449)) (node (lf 1679437) (lf 7969786163542802956324) (lf 1679437) (lf 1679437)) (lf 141303956054201) (lf 102266124582956))) (node (node (node (lf 9887652997286160605188) (lf 138001460477960) (lf 9887652997286160605188) (lf 9887652997286160605188)) (node (lf 1466419) (lf 7674539165976971395084) (lf 1466419) (lf 1466419)) (node (lf 6510288969) (lf 936859785516154954) (lf 6510288969) (lf 6510288969)) (lf 3522861)) (node (node (lf 100615985488019) (lf 137999849668640) (lf 100615985488019) (lf 100615985488019)) (node (lf 9224227823600260169882) (lf 7305676346494193844244) (lf 9224227823600260169882) (lf 9224227823600260169882)) (lf 15504023779) (lf 3252619)) (node (node (lf 10625756950164884652048) (lf 138004280164422) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 1876169) (lf 7674638252865355120666) (lf 1876169) (lf 1876169)) (lf 7449927759) (lf 126458467762266)) (node (node (lf 26941055131685) (lf 891802890870751240) (lf 26941055131685) (lf 26941055131685)) (node (lf 1695823) (lf 8191291207615796346916) (lf 1695823) (lf 1695823)) (lf 140754267504828) (lf 8486340043499488362550))) (node (node (node (lf 1216014783430770704) (lf 138001058463756) (lf 1216014783430770704) (lf 1216014783430770704)) (node (lf 34638307680295) (lf 1044928581433901068) (lf 34638307680295) (lf 34638307680295)) (node (lf 12765570287955625001034) (lf 1044957172897398858) (lf 12765570287955625001034) (lf 12765570287955625001034)) (lf 3506497)) (node (node (lf 102815008792731) (lf 1130514568150859812) (lf 102815008792731) (lf 102815008792731)) (node (lf 11732417495893667069982) (lf 1044943975133790228) (lf 11732417495893667069982) (lf 11732417495893667069982)) (lf 61029808365639) (lf 3539325)) (node (node (lf 15235113123) (lf 76967961526280) (lf 15235113123) (lf 15235113123)) (node (lf 1646665) (lf 101166210138144) (lf 1646665) (lf 1646665)) (lf 2023635) (lf 8264961085922410414108)) (node (node (lf 130304007577765) (lf 891809487940616200) (lf 130304007577765) (lf 130304007577765)) (node (lf 14966972619) (lf 936849888703545382) (lf 14966972619) (lf 14966972619)) (lf 3178761) (lf 8043645209526441345082)))) (node (node (node (node (lf 548883) (lf 112163608428616) (lf 548883) (lf 548883)) (node (lf 7449468967) (lf 972891874627551240) (lf 7449468967) (lf 7449468967)) (node (lf 941365585509941392) (lf 855785096081817648) (lf 941365585509941392) (lf 941365585509941392)) (lf 3211543)) (node (node (lf 14027202705) (lf 1130488178931875862) (lf 14027202705) (lf 14027202705)) (node (lf 135802505322663) (lf 6272586620770541846548) (lf 135802505322663) (lf 135802505322663)) (lf 1008928926708908190) (lf 3359067)) (node (node (lf 103914386186389) (lf 1130522265135022122) (lf 103914386186389) (lf 103914386186389)) (node (lf 106115691421873) (lf 7969732112650693017622) (lf 106115691421873) (lf 106115691421873)) (lf 9076870068535266394310) (lf 1409068)) (node (node (lf 100617059360931) (lf 792716001010696200) (lf 100617059360931) (lf 100617059360931)) (node (lf 50032947060803) (lf 7305658340891777351716) (lf 50032947060803) (lf 50032947060803)) (lf 206716307161176) (lf 119857237147676))) (node (node (node (lf 2483200005) (lf 126458870415456) (lf 2483200005) (lf 2483200005)) (node (lf 4362477613) (lf 7305577262904345001996) (lf 4362477613) (lf 4362477613)) (node (lf 5973368855) (lf 1044957171152568368) (lf 5973368855) (lf 5973368855)) (lf 3227943)) (node (node (lf 14161207443) (lf 1130494776270176282) (lf 14161207443) (lf 14161207443)) (node (lf 32439015923739) (lf 127553281196052) (lf 32439015923739) (lf 32439015923739)) (lf 12986944727638820388896) (lf 3457383)) (node (node (lf 4228112407) (lf 138003206307928) (lf 4228112407) (lf 4228112407)) (node (lf 1663171) (lf 747682203089240090) (lf 1663171) (lf 1663171)) (lf 7449698347) (lf 126456722931776)) (node (node (lf 25841543503907) (lf 1071941381091704840) (lf 25841543503907) (lf 25841543503907)) (node (lf 51132727140365) (lf 891813892295540772) (lf 51132727140365) (lf 51132727140365)) (lf 1153058410315055288) (lf 8486403088396713525292))) (node (node (node (lf 95118293082253) (lf 138003205521416) (lf 95118293082253) (lf 95118293082253)) (node (lf 3959873587) (lf 855760899175350284) (lf 3959873587) (lf 3959873587)) (node (lf 1549304248956297288) (lf 999917876880851032) (lf 1549304248956297288) (lf 1549304248956297288)) (lf 3473717)) (node (node (lf 12215107735) (lf 138001460477984) (lf 12215107735) (lf 12215107735)) (node (lf 12953559213) (lf 8191147083631627206676) (lf 12953559213) (lf 12953559213)) (lf 15504007331) (lf 3449251)) (node (node (lf 1335331) (lf 1130525565817438282) (lf 1335331) (lf 1335331)) (node (lf 1876101) (lf 936849887898239002) (lf 1876101) (lf 1876101)) (lf 131407076245678) (lf 1835104)) (node (node (lf 1351106279510458404) (lf 999889283538255880) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 7449747535) (lf 1044953871812329508) (lf 7449747535) (lf 7449747535)) (lf 141303889002688) (lf 7527172402059630149686))) (node (node (node (lf 1433759) (lf 1130517865075179532) (lf 1433759) (lf 1433759)) (node (lf 65425170161687) (lf 972878683977744396) (lf 65425170161687) (lf 65425170161687)) (node (lf 122610245066907) (lf 1044957173836922968) (lf 122610245066907) (lf 122610245066907)) (lf 3211591)) (node (node (lf 120409073885339) (lf 1130496976098770982) (lf 120409073885339) (lf 120409073885339)) (node (lf 106115691405471) (lf 7969930269934786052116) (lf 106115691405471) (lf 106115691405471)) (lf 131407277777123) (lf 102265050841116)) (node (node (lf 6778363941) (lf 81366008102920) (lf 6778363941) (lf 6778363941)) (node (lf 48933703852041) (lf 1071953475719790624) (lf 48933703852041) (lf 48933703852041)) (lf 2056371) (lf 8264979100320919928860)) (node (node (lf 130303739076749) (lf 127555160375304) (lf 130303739076749) (lf 130303739076749)) (node (lf 16040845519) (lf 1071957877524906022) (lf 16040845519) (lf 16040845519)) (lf 3326217) (lf 8265060181606887161914)))) (node (node (node (node (lf 1335429) (lf 136352864600136) (lf 1335429) (lf 1335429)) (node (lf 12819243183) (lf 127557845057544) (lf 12819243183) (lf 12819243183)) (node (lf 745555) (lf 972878686393663536) (lf 745555) (lf 745555)) (lf 3326231)) (node (node (lf 1812111379) (lf 1130496975025029142) (lf 1812111379) (lf 1812111379)) (node (lf 9076653869361651925142) (lf 7305604288900155785236) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 122610177917086) (lf 3277151)) (node (node (lf 103364630364308) (lf 138001058758704) (lf 103364630364308) (lf 103364630364308)) (node (lf 106115557171377) (lf 7674593214670058078230) (lf 106115557171377) (lf 106115557171377)) (lf 9076870068535266164902) (lf 125356540198966)) (node (node (lf 100067236438178) (lf 127553415331848) (lf 100067236438178) (lf 100067236438178)) (node (lf 12175256455500821782594) (lf 7453250307880231714852) (lf 12175256455500821782594) (lf 12175256455500821782594)) (lf 141303956300009) (lf 7379517379178834346028))) (node (node (node (lf 11074183301) (lf 137998775795720) (lf 11074183301) (lf 11074183301)) (node (lf 106114751783085) (lf 8191020978444014092300) (lf 106114751783085) (lf 106114751783085)) (node (lf 6376022087) (lf 972881985465417790) (lf 6376022087) (lf 6376022087)) (lf 3522857)) (node (node (lf 1220629) (lf 1130507970409906202) (lf 1220629) (lf 1220629)) (node (lf 105015911276715) (lf 8191093040436098662420) (lf 105015911276715) (lf 105015911276715)) (lf 1153045214564909264) (lf 3441009)) (node (node (lf 12819095707) (lf 1130514569895690302) (lf 12819095707) (lf 12819095707)) (node (lf 14161600707) (lf 936833390257373210) (lf 14161600707) (lf 14161600707)) (lf 15906676941) (lf 123158724870216)) (node (node (lf 10994520702001000833058) (lf 12348293128) (lf 10994520702001000833058) (lf 10994520702001000833058)) (node (lf 114912724082829) (lf 127555698196516) (lf 114912724082829) (lf 114912724082829)) (lf 2056379) (lf 112161729380396))) (node (node (node (lf 918820095555379332) (lf 1130484879725854732) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 12550824099) (lf 7453223273088327909388) (lf 12550824099) (lf 12550824099)) (node (lf 136904298930377) (lf 1044946177512521798) (lf 136904298930377) (lf 136904298930377)) (lf 3440955)) (node (node (lf 50029725442067) (lf 138003608223776) (lf 50029725442067) (lf 50029725442067)) (node (lf 1564735) (lf 972878684514615316) (lf 1564735) (lf 1564735)) (lf 23891583012) (lf 3187075)) (node (node (lf 11208532131) (lf 138004280246352) (lf 11208532131) (lf 11208532131)) (node (lf 5302198343) (lf 1044953871141240858) (lf 5302198343) (lf 5302198343)) (lf 7449747505) (lf 1884262)) (node (node (lf 97318390292621) (lf 891803990382395400) (lf 97318390292621) (lf 97318390292621)) (node (lf 6375989319) (lf 828759099599880230) (lf 6375989319) (lf 6375989319)) (lf 3219847) (lf 112162400469046))) (node (node (node (lf 1187857) (lf 1130488178797658132) (lf 1187857) (lf 1187857)) (node (lf 101717107957927) (lf 1071984264059142156) (lf 101717107957927) (lf 101717107957927)) (lf 1126020317460381850) (lf 3457353)) (node (node (lf 981871590655615122) (lf 1130512369261789222) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 105015911309471) (lf 1044957169273520148) (lf 105015911309471) (lf 105015911309471)) (lf 131407277777095) (lf 119857237147676)) (node (node (lf 94569074278532) (lf 792714901499052040) (lf 94569074278532) (lf 94569074278532)) (node (lf 14564270279) (lf 15570763808) (lf 14564270279) (lf 14564270279)) (lf 1126035161941164210) (lf 105563585773596)) (node (node (lf 8707709976289488486540) (lf 114361557975048) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 5436448841) (lf 7969930279830390702118) (lf 5436448841) (lf 5436448841)) (lf 3260685) (lf 123157785346106)))) (node (node (node (node (lf 1597603) (lf 123158993305676) (lf 1597603) (lf 1597603)) (node (lf 16040452267) (lf 5682263784414951669772) (lf 16040452267) (lf 16040452267)) (node (lf 1728659) (lf 7674701315354766327856) (lf 1728659) (lf 1728659)) (lf 3277083)) (node (node (lf 3422773267) (lf 1130512368188047382) (lf 3422773267) (lf 3422773267)) (node (lf 136902151184567) (lf 8191048004439824875540) (lf 136902151184567) (lf 136902151184567)) (lf 53332690018385) (lf 3490145)) (node (node (lf 1302559) (lf 1130517867491098672) (lf 1302559) (lf 1302559)) (node (lf 1153027620231151800) (lf 8191147084731138834454) (lf 1153027620231151800) (lf 1153027620231151800)) (lf 136904835915977) (lf 112162668904506)) (node (node (lf 1035927981531652258) (lf 792718200033984520) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 113263389532354) (lf 828759099465662500) (lf 113263389532354) (lf 113263389532354)) (lf 136905775456441) (lf 100067101294636))) (node (node (node (lf 1188989885118226436) (lf 137999849668616) (lf 1188989885118226436) (lf 1188989885118226436)) (node (lf 97318457409680) (lf 6125012663782550487052) (lf 97318457409680) (lf 97318457409680)) (node (lf 7986733079) (lf 936857586492899398) (lf 7986733079) (lf 7986733079)) (lf 3309867)) (node (node (lf 85771907383428) (lf 1130525562596212762) (lf 85771907383428) (lf 85771907383428)) (node (lf 9224227824150620029098) (lf 7674593213570546450452) (lf 9224227824150620029098) (lf 9224227824150620029098)) (lf 1859683) (lf 3359091)) (node (node (lf 14966841503) (lf 1130534361105285182) (lf 14966841503) (lf 14966841503)) (node (lf 1646787) (lf 7969732114849716273178) (lf 1646787) (lf 1646787)) (lf 909415) (lf 125358016593996)) (node (node (lf 102266259734699) (lf 15569518600) (lf 102266259734699) (lf 102266259734699)) (node (lf 14027432077) (lf 1044943976207532068) (lf 14027432077) (lf 14027432077)) (lf 2056381) (lf 8486529189186280128556))) (node (node (node (lf 647185) (lf 1130493675819008012) (lf 647185) (lf 647185)) (node (lf 20669939732) (lf 1044925282898968588) (lf 20669939732) (lf 20669939732)) (node (lf 51133398212635) (lf 1044953874094030918) (lf 51133398212635) (lf 51133398212635)) (lf 3350935)) (node (node (lf 10404224882845128286226) (lf 1130500274499485732) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 35738356211743) (lf 1044939577087213588) (lf 35738356211743) (lf 35738356211743)) (lf 15638241445) (lf 3416479)) (node (node (lf 11476983971) (lf 1130534363252768862) (lf 11476983971) (lf 11476983971)) (node (lf 1035941177416278210) (lf 101166075904032) (lf 1035941177416278210) (lf 1035941177416278210)) (lf 974899) (lf 8264916049926136627228)) (node (node (lf 130303739125925) (lf 792726996127137800) (lf 130303739125925) (lf 130303739125925)) (node (lf 14027448519) (lf 1044931881713664038) (lf 14027448519) (lf 14027448519)) (lf 3350935) (lf 8486529194683838267446))) (node (node (node (lf 5435957261) (lf 1130496974890811412) (lf 5435957261) (lf 5435957261)) (node (lf 135802505339063) (lf 7305586274501646270484) (lf 135802505339063) (lf 135802505339063)) (lf 6510321741) (lf 3391821)) (node (node (lf 1286173) (lf 138004279902246) (lf 1286173) (lf 1286173)) (node (lf 864796144299262110) (lf 7969687076654419230742) (lf 864796144299262110) (lf 864796144299262110)) (lf 128108608413863) (lf 136349911810076)) (node (node (lf 1026915284114751620) (lf 936830091722391560) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 128107668906183) (lf 936859778536783904) (lf 128107668906183) (lf 128107668906183)) (lf 8121147447) (lf 9150485866255372320796)) (node (node (lf 3288719403) (lf 130854232637448) (lf 3288719403) (lf 3288719403)) (node (lf 101553310987325458780586000) (lf 1044957170481479718) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (lf 3244303) (lf 8043699256020504772672))))) (node (node (node (node (node (lf 286725) (lf 8043699260418551283784) (lf 286725) (lf 286725)) (node (lf 4228243499) (lf 127556636950536) (lf 4228243499) (lf 4228243499)) (node (lf 123709085524113) (lf 7969786166841337839658) (lf 123709085524113) (lf 123709085524113)) (lf 3195157)) (node (node (lf 5436088337) (lf 1130517865612050452) (lf 5436088337) (lf 5436088337)) (node (lf 105015642841239) (lf 1044917586854330388) (lf 105015642841239) (lf 105015642841239)) (lf 12913153249393756454942) (lf 3342673)) (node (node (lf 51129505521685) (lf 1130512369530224682) (lf 51129505521685) (lf 51129505521685)) (node (lf 175926223028272) (lf 828752501456273430) (lf 175926223028272) (lf 175926223028272)) (lf 135805726941351) (lf 123156845821996)) (node (node (lf 6912598055) (lf 693636807732150280) (lf 6912598055) (lf 6912598055)) (node (lf 1044953874766045382) (lf 127557845057568) (lf 1044953874766045382) (lf 1044953874766045382)) (lf 16712130743) (lf 112160655638556))) (node (node (node (lf 2483101701) (lf 126458467762266) (lf 2483101701) (lf 2483101701)) (node (lf 4362477615) (lf 6493920523659648335884) (lf 4362477615) (lf 4362477615)) (node (lf 1728661) (lf 1044949474571059248) (lf 1728661) (lf 1728661)) (lf 3293473)) (node (node (lf 14161191059) (lf 1130534358420930582) (lf 14161191059) (lf 14161191059)) (node (lf 34638576115755) (lf 855765297221861396) (lf 34638576115755) (lf 34638576115755)) (lf 53332287299617) (lf 3457381)) (node (node (lf 2080595991) (lf 138001998348358) (lf 2080595991) (lf 2080595991)) (node (lf 5033746499) (lf 1044953870872805398) (lf 5033746499) (lf 5033746499)) (lf 136355080077512) (lf 1523770)) (node (node (lf 162730942447652) (lf 936833390257324040) (lf 162730942447652) (lf 162730942447652)) (node (lf 51132727140427) (lf 8191147092427720228900) (lf 51132727140427) (lf 51132727140427)) (lf 136904835801273) (lf 7527136367765052981292))) (node (node (node (lf 9887797112474236461060) (lf 138001997414408) (lf 9887797112474236461060) (lf 9887797112474236461060)) (node (lf 450611) (lf 738667307118886924) (lf 450611) (lf 450611)) (node (lf 8120967257) (lf 972891881070067792) (lf 8120967257) (lf 8120967257)) (lf 3375413)) (node (node (lf 100066162565266) (lf 138000118136864) (lf 100066162565266) (lf 100066162565266)) (node (lf 12953559227) (lf 7305703368091958116372) (lf 12953559227) (lf 12953559227)) (lf 15369789635) (lf 3375481)) (node (node (lf 87046201075363972919820304) (lf 1130534361642156102) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 1646725) (lf 7969786158045244817434) (lf 1646725) (lf 1646725)) (lf 7449927727) (lf 1785946)) (node (node (lf 26941055131661) (lf 909817289648668680) (lf 26941055131661) (lf 26941055131661)) (node (lf 5436465227) (lf 1044949473765752868) (lf 5436465227) (lf 5436465227)) (lf 17249018081) (lf 102266795671606))) (node (node (node (lf 1302673) (lf 1130507969470382092) (lf 1302673) (lf 1302673)) (node (lf 34638307680279) (lf 7969786150348663422988) (lf 34638307680279) (lf 34638307680279)) (node (lf 12765570287955625000986) (lf 8191327260602071187536) (lf 12765570287955625000986) (lf 12765570287955625000986)) (lf 3522881)) (node (node (lf 120407194837147) (lf 1130517866685792292) (lf 120407194837147) (lf 120407194837147)) (node (lf 11732412989545260630046) (lf 7969903248337021779988) (lf 11732412989545260630046) (lf 11732412989545260630046)) (lf 61029808136231) (lf 3383707)) (node (node (lf 8338730055520019054755) (lf 127552744161288) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 48933703852103) (lf 127554489204768) (lf 48933703852103) (lf 48933703852103)) (lf 2023603) (lf 100066027552796)) (node (node (lf 103915728511117) (lf 909823886718533640) (lf 103915728511117) (lf 103915728511117)) (node (lf 16040714443) (lf 972878685722574886) (lf 16040714443) (lf 16040714443)) (lf 3211529) (lf 105565599039546)))) (node (node (node (node (lf 548899) (lf 8486511190180933402696) (lf 548899) (lf 548899)) (node (lf 7449600047) (lf 999913472794427400) (lf 7449600047) (lf 7449600047)) (node (lf 1008921229322190992) (lf 891813893100847152) (lf 1008921229322190992) (lf 1008921229322190992)) (lf 3227927)) (node (node (lf 114361021636748) (lf 137998775877654) (lf 114361021636748) (lf 114361021636748)) (node (lf 135802505322647) (lf 6493947549655459119124) (lf 135802505322647) (lf 135802505322647)) (lf 123160269373598) (lf 3440987)) (node (node (lf 103914386186381) (lf 1130525563669954602) (lf 103914386186381) (lf 103914386186381)) (node (lf 106115691389105) (lf 1044925283570057238) (lf 106115691389105) (lf 106115691389105)) (lf 9076870068535266394278) (lf 109963377180726)) (node (node (lf 127005338427555) (lf 101165136265224) (lf 127005338427555) (lf 127005338427555)) (node (lf 5167996995) (lf 7674593222366639472676) (lf 5167996995) (lf 5167996995)) (lf 25233924214) (lf 123155772080156))) (node (node (node (lf 10000375941) (lf 126459138850916) (lf 10000375941) (lf 10000375941)) (node (lf 401453) (lf 7453151215494289850380) (lf 401453) (lf 401453)) (node (lf 6376071239) (lf 1071984266475061296) (lf 6376071239) (lf 6376071239)) (lf 3260711)) (node (node (lf 12013756563) (lf 1130496975293464602) (lf 12013756563) (lf 12013756563)) (node (lf 1414164371814629418) (lf 6125057704176870785044) (lf 1414164371814629418) (lf 1414164371814629418)) (lf 123710025179345) (lf 3391851)) (node (node (lf 6375596055) (lf 138003608961118) (lf 6375596055) (lf 6375596055)) (node (lf 1728707) (lf 101165404782618) (lf 1728707) (lf 1728707)) (lf 6644391979) (lf 1572928)) (node (node (lf 3154485291) (lf 90162369658888) (lf 3154485291) (lf 3154485291)) (node (lf 1495245659191222346) (lf 936849888569327652) (lf 1495245659191222346) (lf 1495245659191222346)) (lf 1121531562716496056) (lf 109962706092076))) (node (node (node (lf 95118293049477) (lf 138003608223752) (lf 95118293049477) (lf 95118293049477)) (node (lf 12550856883) (lf 891789696731185164) (lf 12550856883) (lf 12550856883)) (node (lf 15101272265) (lf 127557845844056) (lf 15101272265) (lf 15101272265)) (lf 3522869)) (node (node (lf 100066162565266) (lf 138001997414432) (lf 100066162565266) (lf 100066162565266)) (node (lf 12953559197) (lf 1044931880505704468) (lf 12953559197) (lf 12953559197)) (lf 1876069) (lf 3473785)) (node (node (lf 2617548835) (lf 138004280197194) (lf 2617548835) (lf 2617548835)) (node (lf 1026932878649868420) (lf 972878684917268506) (lf 1026932878649868420) (lf 1026932878649868420)) (lf 16040706222) (lf 126459138850916)) (node (node (lf 1351104630041640972) (lf 127554354970632) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 5302214727) (lf 1044957170347261988) (lf 5302214727) (lf 5302214727)) (lf 3162371) (lf 8265042165009354391606))) (node (node (node (lf 1695903) (lf 1130525561656688652) (lf 1695903) (lf 1695903)) (node (lf 11437512784544503578662) (lf 127555697999884) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 122610245001371) (lf 1071984269159415896) (lf 122610245001371) (lf 122610245001371)) (lf 3227975)) (node (node (lf 120409073901723) (lf 1130500274633703462) (lf 120409073901723) (lf 120409073901723)) (node (lf 106115691372719) (lf 8191291198819703324692) (lf 106115691372719) (lf 106115691372719)) (lf 128108608643271) (lf 105563585773596)) (node (node (lf 827429) (lf 738671705165299720) (lf 827429) (lf 827429)) (node (lf 1477229061658452038) (lf 108863999754272) (lf 1477229061658452038) (lf 1477229061658452038)) (lf 1859795) (lf 102265050841116)) (node (node (lf 6936768500368374268044) (lf 104465953177608) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 8781650092566125297862) (lf 7674737338654227218470) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 3178765) (lf 112162668904506)))) (node (node (node (node (lf 1597573) (lf 8265123241897275113548) (lf 1597573) (lf 1597573)) (node (lf 16040468655) (lf 127558247759880) (lf 16040468655) (lf 16040468655)) (node (lf 679955) (lf 999900284157935664) (lf 679955) (lf 679955)) (lf 3162395)) (node (node (lf 3422724115) (lf 1130500273559961622) (lf 3422724115) (lf 3422724115)) (node (lf 9076626847213796245654) (lf 7453178241490100633620) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 1843297) (lf 3318163)) (node (node (lf 103364630364300) (lf 1130507971886301232) (lf 103364630364300) (lf 103364630364300)) (node (lf 141300197695665) (lf 828759098526138390) (lf 141300197695665) (lf 141300197695665)) (lf 9076870067985174806694) (lf 126456051843126)) (node (node (lf 126455515504802) (lf 84664543035400) (lf 126455515504802) (lf 126455515504802)) (node (lf 120410416455883) (lf 7674611236765148987428) (lf 120410416455883) (lf 120410416455883)) (lf 141303956299993) (lf 8264961094718503436332))) (node (node (node (lf 1220741) (lf 137999044263944) (lf 1220741) (lf 1220741)) (node (lf 106114751766673) (lf 1044916486805815308) (lf 106114751766673) (lf 106114751766673)) (node (lf 5570617367) (lf 999903583229689918) (lf 5570617367) (lf 5570617367)) (lf 3195179)) (node (node (lf 1243008891726479364) (lf 1130512368456482842) (lf 1243008891726479364) (lf 1243008891726479364)) (node (lf 105015911276699) (lf 1044925283435839508) (lf 105015911276699) (lf 105015911276699)) (lf 140752589668568) (lf 3457393)) (node (node (lf 14966579355) (lf 1130517868430622782) (lf 14966579355) (lf 14966579355)) (node (lf 15235342531) (lf 127553683849242) (lf 15235342531) (lf 15235342531)) (lf 15906676909) (lf 125357748158536)) (node (node (lf 102815948431523) (lf 108856349032456) (lf 102815948431523) (lf 102815948431523)) (node (lf 15906480331) (lf 1071957877390688292) (lf 15906480331) (lf 15906480331)) (lf 3113052) (lf 119858310889516))) (node (node (node (lf 918828891648401540) (lf 1130485979237498892) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 12550824083) (lf 7674584201973245181964) (lf 12550824083) (lf 12550824083)) (node (lf 136354476007624) (lf 8191291226307494019142) (lf 136354476007624) (lf 136354476007624)) (lf 3244351)) (node (node (lf 50031738724379) (lf 138004682096672) (lf 50031738724379) (lf 50031738724379)) (node (lf 35738356244535) (lf 7453340371076686266388) (lf 35738356244535) (lf 35738356244535)) (lf 15638241507) (lf 3219847)) (node (node (lf 11476967587) (lf 1130534362313244752) (lf 11476967587) (lf 11476967587)) (node (lf 6912811079) (lf 1044957169676173338) (lf 6912811079) (lf 6912811079)) (lf 24696963152) (lf 2031736)) (node (node (lf 130304007577771) (lf 936839987327189000) (lf 130304007577771) (lf 130304007577771)) (node (lf 7449731143) (lf 7305703377987562766374) (lf 7449731143) (lf 7449731143)) (lf 3227907) (lf 119858981978166))) (node (node (node (lf 1140957193) (lf 137998641659924) (lf 1140957193) (lf 1140957193)) (node (lf 101717107957911) (lf 5682272796012252938260) (lf 101717107957911) (lf 101717107957911)) (lf 6510321755) (lf 3490121)) (node (node (lf 981886983952629915) (lf 1130514568285077542) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 7084410014100092207262) (lf 828747003898052630) (lf 7084410014100092207262) (lf 7084410014100092207262)) (lf 131407277777063) (lf 123155772080156)) (node (node (lf 125355869642914) (lf 855765297221763080) (lf 125355869642914) (lf 125355869642914)) (node (lf 15638012103) (lf 936857579513495584) (lf 15638012103) (lf 15638012103)) (lf 2023543) (lf 7527172387765978988572)) (node (node (lf 8707709974640019669132) (lf 118759604551688) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 6510223437) (lf 8191291208715307974694) (lf 6510223437) (lf 6510223437)) (lf 3293453) (lf 125356808634426)))) (node (node (node (node (lf 106663500726404) (lf 125358016593996) (lf 106663500726404) (lf 106663500726404)) (node (lf 12819226791) (lf 666609712812425228) (lf 12819226791) (lf 12819226791)) (node (lf 14698569923) (lf 8191246178216592326704) (lf 14698569923) (lf 14698569923)) (lf 3178785)) (node (node (lf 5570256915) (lf 1130514567211335702) (lf 5570256915) (lf 5570256915)) (node (lf 12886417590) (lf 1044919785877618708) (lf 12886417590) (lf 12886417590)) (lf 53332690018337) (lf 3514795)) (node (node (lf 2214846491) (lf 1130525564072607792) (lf 2214846491) (lf 2214846491)) (node (lf 1153027620231151792) (lf 855785094336987158) (lf 1153027620231151792) (lf 1153027620231151792)) (lf 136904835899593) (lf 119859250413626)) (node (node (lf 3288653861) (lf 101165404733448) (lf 3288653861) (lf 3288653861)) (node (lf 119860593524939) (lf 7305703376888051138596) (lf 119860593524939) (lf 119860593524939)) (lf 136905775325369) (lf 7084387488397454164012))) (node (node (node (lf 1155085) (lf 138000118136840) (lf 1155085) (lf 1155085)) (node (lf 864788446912544912) (lf 828747003226963980) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 7986536471) (lf 972886383511928902) (lf 7986536471) (lf 7986536471)) (lf 3391789)) (node (node (lf 1237015) (lf 138004279803930) (lf 1237015) (lf 1237015)) (node (lf 9224227824150620029082) (lf 1044926382947483668) (lf 9224227824150620029082) (lf 9224227824150620029082)) (lf 6913040483) (lf 3424627)) (node (node (lf 999903581552459926) (lf 1130514570432561222) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 1679555) (lf 828753601236353050) (lf 1679555) (lf 1679555)) (lf 909391) (lf 136353133035596)) (node (node (lf 102266125508770) (lf 765702099425329160) (lf 102266125508770) (lf 102266125508770)) (node (lf 130306155323533) (lf 8781541981979301953572) (lf 130306155323533) (lf 130306155323533)) (lf 2105581) (lf 126455380754476))) (node (node (node (lf 385055) (lf 1130494775330652172) (lf 385055) (lf 385055)) (node (lf 169328146415636) (lf 828753600296828940) (lf 169328146415636) (lf 169328146415636)) (node (lf 52232909905947) (lf 1044957172628963398) (lf 52232909905947) (lf 52232909905947)) (lf 3408193)) (node (node (lf 10404368998033204142098) (lf 138001058660388) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 34638576148527) (lf 7453376399873705295892) (lf 34638576148527) (lf 34638576148527)) (lf 15906676901) (lf 3441021)) (node (node (lf 12013854883) (lf 138004683096174) (lf 12013854883) (lf 12013854883)) (node (lf 126457260597442) (lf 999889283538255904) (lf 126457260597442) (lf 126457260597442)) (lf 1666396739890462770) (lf 94568469331996)) (node (node (lf 103915460059277) (lf 101166478606344) (lf 103915460059277) (lf 103915460059277)) (node (lf 14966989007) (lf 855785095410728998) (lf 14966989007) (lf 14966989007)) (lf 3449251) (lf 125356540198966))) (node (node (node (lf 2214731785) (lf 1130500273425743892) (lf 2214731785) (lf 2214731785)) (node (lf 101717107859607) (lf 7453160227091591118868) (lf 101717107859607) (lf 101717107859607)) (lf 6510321693) (lf 3457357)) (node (node (lf 18143888236565) (lf 1130534359494672422) (lf 18143888236565) (lf 18143888236565)) (node (lf 864796144030826654) (lf 1044919786011836438) (lf 864796144030826654) (lf 864796144030826654)) (lf 131407143526599) (lf 1277980)) (node (node (lf 125355869642884) (lf 972858889278226440) (lf 125355869642884) (lf 125355869642884)) (node (lf 14564335817) (lf 127556905418784) (lf 14564335817) (lf 14564335817)) (lf 974951) (lf 109961632350236)) (node (node (lf 3288719399) (lf 127556100014088) (lf 3288719399) (lf 3288719399)) (node (lf 123709085573325) (lf 1071984265803972646) (lf 123709085573325) (lf 123709085573325)) (lf 3260687) (lf 112163071557696))))) (node (node (node (node (node (lf 548869) (lf 8265060189303468556360) (lf 548869) (lf 548869)) (node (lf 7449468971) (lf 936859778536783880) (lf 7449468971) (lf 7449468971)) (node (lf 1008921229322191048) (lf 1044931881982099498) (lf 1008921229322191048) (lf 1008921229322191048)) (lf 3227925)) (node (node (lf 11879456909) (lf 1130525562193559572) (lf 11879456909) (lf 11879456909)) (node (lf 100617327796375) (lf 6051225691885624573972) (lf 100617327796375) (lf 100617327796375)) (lf 123710025195727) (lf 3490135)) (node (node (lf 51129505521677) (lf 1130514568553513002) (lf 51129505521677) (lf 51129505521677)) (node (lf 175926222913568) (lf 7305649325995941199894) (lf 175926222913568) (lf 175926222913568)) (lf 131407143297191) (lf 125355869110316)) (node (node (lf 6912663591) (lf 738672804676943880) (lf 6912663591) (lf 6912663591)) (node (lf 1663051) (lf 127558247759904) (lf 1663051) (lf 1663051)) (lf 16577781943) (lf 8265123215508996046876))) (node (node (node (lf 1409392645) (lf 8486529217773582450784) (lf 1409392645) (lf 1409392645)) (node (lf 401455) (lf 828743704692031500) (lf 401455) (lf 401455)) (node (lf 1777813) (lf 8191327243009885143088) (lf 1777813) (lf 1777813)) (lf 3326241)) (node (node (lf 10403111059) (lf 137999044313114) (lf 10403111059) (lf 10403111059)) (node (lf 34638576115739) (lf 891794094777696276) (lf 34638576115739) (lf 34638576115739)) (lf 12986944728738600517712) (lf 3539301)) (node (node (lf 4228112411) (lf 138002266783818) (lf 4228112411) (lf 4228112411)) (node (lf 6644359235) (lf 1044957169407737878) (lf 6644359235) (lf 6644359235)) (lf 7449894987) (lf 112163071557696)) (node (node (lf 162730942431240) (lf 972862187813158920) (lf 162730942431240) (lf 162730942431240)) (node (lf 44535388921869) (lf 1044931881579446308) (lf 44535388921869) (lf 44535388921869)) (lf 1153058410315186392) (lf 8265006130714777223212))) (node (node (node (lf 9887797121270329483268) (lf 138002265882632) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 483379) (lf 747674506507845644) (lf 483379) (lf 483379)) (node (lf 8120901705) (lf 999913478834339920) (lf 8120901705) (lf 8120901705)) (lf 3391797)) (node (node (lf 10604437650) (lf 138000520839200) (lf 10604437650) (lf 10604437650)) (node (lf 12685107373) (lf 7674638249566820237332) (lf 12685107373) (lf 12685107373)) (lf 15369789603) (lf 3408249)) (node (node (lf 10625756967207516225552) (lf 1130517869235929162) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 1876173) (lf 855785094605422618) (lf 1876173) (lf 1876173)) (lf 16040902862) (lf 125359358771296)) (node (node (lf 24741897609229) (lf 936838887815544840) (lf 24741897609229) (lf 24741897609229)) (node (lf 5436465223) (lf 8781587017975575740452) (lf 5436465223) (lf 5436465223)) (lf 17249018049) (lf 7379562420672666271798))) (node (node (node (lf 1433745) (lf 1130512367516958732) (lf 1433745) (lf 1433745)) (node (lf 34638307581975) (lf 1044931879968833548) (lf 34638307581975) (lf 34638307581975)) (node (lf 12765570287955624935450) (lf 1044953874765119568) (lf 12765570287955624935450) (lf 12765570287955624935450)) (lf 3547567)) (node (node (lf 102814874558611) (lf 1130525563267301412) (lf 102814874558611) (lf 102814874558611)) (node (lf 106115691405495) (lf 8191264177221939052564) (lf 106115691405495) (lf 106115691405495)) (lf 13208400242012121219142) (lf 94568469331996)) (node (node (lf 1351717) (lf 675621309442588680) (lf 1351717) (lf 1351717)) (node (lf 44535120453641) (lf 127554757672992) (lf 44535120453641) (lf 44535120453641)) (lf 2056419) (lf 7527109337371195686940)) (node (node (lf 130304007577741) (lf 936845484885409800) (lf 130304007577741) (lf 130304007577741)) (node (lf 14966972615) (lf 999900283486847014) (lf 14966972615) (lf 14966972615)) (lf 3227913) (lf 109963645616186)))) (node (node (node (node (lf 1161964990027153412) (lf 123158724870216) (lf 1161964990027153412) (lf 1161964990027153412)) (node (lf 11879702699) (lf 127557308121096) (lf 11879702699) (lf 11879702699)) (node (lf 1008921229322158224) (lf 909828291610361904) (lf 1008921229322158224) (lf 1008921229322158224)) (lf 3277079)) (node (node (lf 1204243) (lf 1130493676490096662) (lf 1204243) (lf 1204243)) (node (lf 7010591510958326464662) (lf 828747003763834900) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 1008928926708908190) (lf 3162463)) (node (node (lf 103914386137229) (lf 138004279935018) (lf 103914386137229) (lf 103914386137229)) (node (lf 141300197744825) (lf 6494001593950499291158) (lf 141300197744825) (lf 141300197744825)) (lf 8781695141208057757862) (lf 119858981978166)) (node (node (lf 127005875298467) (lf 855766396733407240) (lf 127005875298467) (lf 127005875298467)) (node (lf 6107537483) (lf 7969741127546529169444) (lf 6107537483) (lf 6107537483)) (lf 206716307161176) (lf 125354795368476))) (node (node (node (lf 11074117765) (lf 137998104625160) (lf 11074117765) (lf 11074117765)) (node (lf 4362477613) (lf 7674512144379207122956) (lf 4362477613) (lf 4362477613)) (node (lf 6376071191) (lf 891817192172601406) (lf 6376071191) (lf 6376071191)) (lf 3309863)) (node (node (lf 14161240211) (lf 1130500273828397082) (lf 14161240211) (lf 14161240211)) (node (lf 1414164371814629402) (lf 6493992585651732906004) (lf 1414164371814629402) (lf 1414164371814629402)) (lf 141302345490641) (lf 3285391)) (node (node (lf 6375858207) (lf 138004682702958) (lf 6375858207) (lf 6375858207)) (node (lf 1859779) (lf 855768595756744730) (lf 1859779) (lf 1859779)) (lf 199018987405386) (lf 112163608428616)) (node (node (lf 3959791659) (lf 91262015504392) (lf 3959791659) (lf 3959791659)) (node (lf 1495245659191222284) (lf 972878685588357156) (lf 1495245659191222284) (lf 1495245659191222284)) (lf 1153058409375531192) (lf 8043699245025388494892))) (node (node (node (lf 112711552966797) (lf 16846225416) (lf 112711552966797) (lf 112711552966797)) (node (lf 12282388643) (lf 936825693675978764) (lf 12282388643) (lf 12282388643)) (node (lf 16711950553) (lf 1071975470918910040) (lf 16711950553) (lf 16711950553)) (lf 3359031)) (node (node (lf 1269787) (lf 138002265882656) (lf 1269787) (lf 1269787)) (node (lf 12684992669) (lf 891813891221798932) (lf 12684992669) (lf 12684992669)) (lf 23891583074) (lf 3506553)) (node (node (lf 2885984291) (lf 1130534361910591562) (lf 2885984291) (lf 2885984291)) (node (lf 1630279) (lf 7969849208440028119066) (lf 1630279) (lf 1630279)) (lf 131407076245678) (lf 136354743648356)) (node (node (lf 1351106279510409228) (lf 792724797103849480) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 6375989323) (lf 1071984265669754916) (lf 6375989323) (lf 6375989323)) (lf 3187075) (lf 109963377180726))) (node (node (node (lf 1695919) (lf 1130534357749841932) (lf 1695919) (lf 1695919)) (node (lf 11437512784544503578646) (lf 1044949472155140108) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 1126021967331868874) (lf 1071984269562069086) (lf 1126021967331868874) (lf 1126021967331868874)) (lf 3260743)) (node (node (lf 120409073868947) (lf 138001058676774) (lf 120409073868947) (lf 120409073868947)) (node (lf 106115691372703) (lf 1044949472692011028) (lf 106115691372703) (lf 106115691372703)) (lf 128108608643239) (lf 109961632350236)) (node (node (lf 6778363941) (lf 747678904554258440) (lf 6778363941) (lf 6778363941)) (node (lf 1477229061658451976) (lf 114361557975072) (lf 1477229061658451976) (lf 1477229061658451976)) (lf 1859763) (lf 7527136358968959959068)) (node (node (lf 8707709976289488486564) (lf 108863999754248) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 1712209) (lf 8191246172719034187814) (lf 1712209) (lf 1712209)) (lf 3195149) (lf 8265123232001670463546)))) (node (node (node (node (lf 1335443) (lf 8486484170782192386124) (lf 1335443) (lf 1335443)) (node (lf 11745452199) (lf 130857453862920) (lf 11745452199) (lf 11745452199)) (node (lf 1794259) (lf 127555698294832) (lf 1794259) (lf 1794259)) (lf 3195163)) (node (node (lf 5570207763) (lf 138001058545686) (lf 5570207763) (lf 5570207763)) (node (lf 9076653869361651826838) (lf 7674539170375017906196) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 53332690051153) (lf 3408225)) (node (node (lf 846763051944411276) (lf 1130512369932877872) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 869299194305118384) (lf 7305703369191469744150) (lf 869299194305118384) (lf 869299194305118384)) (lf 136904835916005) (lf 1490998)) (node (node (lf 126456052375714) (lf 738675003700232200) (lf 126456052375714) (lf 126456052375714)) (node (lf 120410416439491) (lf 7969759141945038684196) (lf 120410416439491) (lf 120410416439491)) (lf 141303956299961) (lf 8412535047308448284716))) (node (node (node (lf 1351813) (lf 16844587016) (lf 1351813) (lf 1351813)) (node (lf 864788446912544912) (lf 8781316788803793485836) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 7986733127) (lf 1071961177267748926) (lf 7986733127) (lf 7986733127)) (lf 3244331)) (node (node (lf 10537312403) (lf 1130514567479771162) (lf 10537312403) (lf 10537312403)) (node (lf 105015911211163) (lf 6494001592850987663380) (lf 105015911211163) (lf 105015911211163)) (lf 140752589668560) (lf 3482023)) (node (node (lf 12819095703) (lf 1130522266477199422) (lf 12819095703) (lf 12819095703)) (node (lf 14161633475) (lf 7305649328194964455450) (lf 14161633475) (lf 14161633475)) (lf 15906480301) (lf 1638472)) (node (node (lf 837765199746654370) (lf 114354578259976) (lf 837765199746654370) (lf 837765199746654370)) (node (lf 13758980237) (lf 7674737337554715590692) (lf 13758980237) (lf 13758980237)) (lf 2105595) (lf 8486511174787770613804))) (node (node (node (lf 918828892453732493) (lf 1130488178260787212) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 837769598262853778) (lf 7969732107153134878732) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 1794139) (lf 1044949476047454278) (lf 1794139) (lf 1794139)) (lf 3277119)) (node (node (lf 50031738740763) (lf 1130494776941264932) (lf 50031738740763) (lf 50031738740763)) (node (lf 35738356244527) (lf 7969849205141493235732) (lf 35738356244527) (lf 35738356244527)) (lf 15906676963) (lf 3375485)) (node (node (lf 12013838499) (lf 1130534362850115672) (lf 12013838499) (lf 12013838499)) (node (lf 12027736546106405347394) (lf 747687700647411744) (lf 12027736546106405347394) (lf 12027736546106405347394)) (lf 24696963120) (lf 7527046286976412385308)) (node (node (lf 103915460059301) (lf 972868784883023880) (lf 103915460059301) (lf 103915460059301)) (node (lf 7449862223) (lf 7674638259462424887334) (lf 7449862223) (lf 7449862223)) (lf 3252619) (lf 8486511180285328752694))) (node (node (node (lf 2214731789) (lf 1130493676355878932) (lf 2214731789) (lf 2214731789)) (node (lf 105015777091751) (lf 675621310113693716) (lf 105015777091751) (lf 105015777091751)) (lf 6241869901) (lf 3195211)) (node (node (lf 981886983818403986) (lf 1130517866820010022) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 864796144299327662) (lf 7010456384819777716246) (lf 864796144299327662) (lf 864796144299327662)) (lf 135805324288199) (lf 125354795368476)) (node (node (lf 1026915284114751620) (lf 891794094777597960) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 119311039013063) (lf 972886377069330464) (lf 119311039013063) (lf 119311039013063)) (lf 8121147495) (lf 8043681221830785957916)) (node (node (lf 8707709976289488437388) (lf 122058139484168) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 6510223433) (lf 1044949473899970598) (lf 6510223433) (lf 6510223433)) (lf 3162383) (lf 126456320278586)))) (node (node (node (node (lf 1089541) (lf 126457528238156) (lf 1089541) (lf 1089541)) (node (lf 16040452263) (lf 6051198665889813790732) (lf 16040452263) (lf 16040452263)) (node (lf 14698569875) (lf 1044943977012838448) (lf 14698569875) (lf 14698569875)) (lf 3211553)) (node (node (lf 10134659219) (lf 1130517865746268182) (lf 10134659219) (lf 10134659219)) (node (lf 16644513974) (lf 738671705165398036) (lf 16644513974) (lf 16644513974)) (lf 53332689952801) (lf 3375461)) (node (node (lf 2214846487) (lf 138004279984176) (lf 2214846487) (lf 2214846487)) (node (lf 1153027620231119024) (lf 936849887629803542) (lf 1153027620231119024) (lf 1153027620231119024)) (lf 136355080093924) (lf 123157785346106)) (node (node (lf 2617548809) (lf 855768595756695560) (lf 2617548809) (lf 2617548809)) (node (lf 119860459299010) (lf 7453277329477995986980) (lf 119860459299010) (lf 119860459299010)) (lf 141303956185305) (lf 7379535393577343860780))) (node (node (node (lf 24740957888517) (lf 138000520839176) (lf 24740957888517) (lf 24740957888517)) (node (lf 105564995960976) (lf 7010456379322219577356) (lf 105564995960976) (lf 105564995960976)) (node (lf 12618104422856315781142) (lf 999907981276201030) (lf 12618104422856315781142) (lf 12618104422856315781142)) (lf 3440941)) (node (node (lf 2080563219) (lf 1130534358689366042) (lf 2080563219) (lf 2080563219)) (node (lf 9224227824150619963546) (lf 6494019607249497178132) (lf 9224227824150619963546) (lf 9224227824150619963546)) (lf 827491) (lf 3473779)) (node (node (lf 53330676293661) (lf 1130517868967493702) (lf 53330676293661) (lf 53330676293661)) (node (lf 1876163) (lf 7305658335394219212826) (lf 1876163) (lf 1876163)) (lf 7449927759) (lf 1671244)) (node (node (lf 102266259726498) (lf 792723697592205320) (lf 102266259726498) (lf 102266259726498)) (node (lf 15906480269) (lf 1044946175230820388) (lf 15906480269) (lf 15906480269)) (lf 2105533) (lf 136350985551916))) (node (node (node (lf 647199) (lf 1130496974353940492) (lf 647199) (lf 647199)) (node (lf 20669825044) (lf 1044926382410612748) (lf 20669825044) (lf 20669825044)) (node (lf 52232909840411) (lf 1071984267951456326) (lf 52232909840411) (lf 52232909840411)) (lf 3440961)) (node (node (lf 10404369013426501156891) (lf 1130507971080994852) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 96111964126363120197550110) (lf 7674737328758622568468) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (lf 1062977070778040484) (lf 3473789)) (node (node (lf 15235080355) (lf 666609712007053320) (lf 15235080355) (lf 15235080355)) (node (lf 126457663258823) (lf 127554354970656) (lf 126457663258823) (lf 126457663258823)) (lf 2056439) (lf 7527091322972686172188)) (node (node (lf 130303739125901) (lf 127554757672968) (lf 130303739125901) (lf 130303739125901)) (node (lf 16040730831) (lf 891813892429758502) (lf 16040730831) (lf 16040730831)) (lf 3482023) (lf 126456051843126))) (node (node (node (lf 3288473609) (lf 1130507970007253012) (lf 3288473609) (lf 3288473609)) (node (lf 135802102669479) (lf 7674521155976508391444) (lf 135802102669479) (lf 135802102669479)) (lf 6241755165) (lf 3178833)) (node (node (lf 18143888236557) (lf 1130500274902138922) (lf 18143888236557) (lf 18143888236557)) (node (lf 860289795624386718) (lf 127553415413782) (lf 860289795624386718) (lf 860289795624386718)) (lf 131407143526567) (lf 102266124582956)) (node (node (lf 1368103) (lf 999880487445102600) (lf 1368103) (lf 1368103)) (node (lf 15638077641) (lf 972891874627551264) (lf 15638077641) (lf 15638077641)) (lf 7986798647) (lf 8043699236229295472668)) (node (node (lf 4228259887) (lf 936857579513495560) (lf 4228259887) (lf 4228259887)) (node (lf 123709085573321) (lf 828759099868315690) (lf 123709085573321) (lf 123709085573321)) (lf 3293455) (lf 119859653066816))))) (node (node (node (node (node (lf 286739) (lf 8486421118188385828936) (lf 286739) (lf 286739)) (node (lf 4228243495) (lf 127556905418760) (lf 4228243495) (lf 4228243495)) (node (lf 8265082710607389065360) (lf 1044957170749915178) (lf 8265082710607389065360) (lf 8265082710607389065360)) (lf 3162391)) (node (node (lf 14026940557) (lf 1130534358286712852) (lf 14026940557) (lf 14026940557)) (node (lf 105015642742935) (lf 6125012668180596998164) (lf 105015642742935) (lf 105015642742935)) (lf 123160269373646) (lf 3277145)) (node (node (lf 86322065875085) (lf 1130517867088445482) (lf 86322065875085) (lf 86322065875085)) (node (lf 106115691421881) (lf 7674584207470803320854) (lf 106115691421881) (lf 106115691421881)) (lf 135805189808295) (lf 136350985551916)) (node (node (lf 10847144912193109418018) (lf 747680004065902600) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 50033081294923) (lf 828753601907441700) (lf 50033081294923) (lf 50033081294923)) (lf 2039929) (lf 8486484144393913319452))) (node (node (node (lf 2483134469) (lf 125359358771296) (lf 2483134469) (lf 2483134469)) (node (lf 4362477615) (lf 7010429357724455305228) (lf 4362477615) (lf 4362477615)) (node (lf 14497235092) (lf 1044953872617635888) (lf 14497235092) (lf 14497235092)) (lf 3211559)) (node (node (lf 12013723795) (lf 1130493676758532122) (lf 12013723795) (lf 12013723795)) (node (lf 34638576050203) (lf 936830091722489876) (lf 34638576050203) (lf 34638576050203)) (lf 12986944728738600452128) (lf 3359079)) (node (node (lf 6375596059) (lf 138002669437008) (lf 6375596059) (lf 6375596059)) (node (lf 1630403) (lf 738675003700281370) (lf 1630403) (lf 1630403)) (lf 7449894955) (lf 125357211287616)) (node (node (lf 1400875) (lf 127553683800072) (lf 1400875) (lf 1400875)) (node (lf 51132458688525) (lf 855785095276511268) (lf 51132458688525) (lf 51132458688525)) (lf 1153058410315186360) (lf 105564659515436))) (node (node (node (lf 9887797121271134814221) (lf 138002668584968) (lf 9887797121271134814221) (lf 9887797121271134814221)) (node (lf 417811) (lf 101164465258508) (lf 417811) (lf 417811)) (node (lf 66526963769417) (lf 127557308973136) (lf 66526963769417) (lf 66526963769417)) (lf 3424565)) (node (node (lf 12215050386) (lf 16845832224) (lf 12215050386) (lf 12215050386)) (node (lf 12685107357) (lf 7969786154746709934100) (lf 12685107357) (lf 12685107357)) (lf 15504007363) (lf 3424633)) (node (node (lf 10625756967207516209168) (lf 1130522267282505802) (lf 10625756967207516209168) (lf 10625756967207516209168)) (node (lf 1679493) (lf 891813891624452122) (lf 1679493) (lf 1679493)) (lf 16040902830) (lf 126458870415456)) (node (node (lf 26941055082509) (lf 972867685371379720) (lf 26941055082509) (lf 26941055082509)) (node (lf 6376005711) (lf 8191327236412815376420) (lf 6376005711) (lf 6376005711)) (lf 17248821441) (lf 105565330604086))) (node (node (node (lf 1695889) (lf 1130514566540247052) (lf 1695889) (lf 1695889)) (node (lf 65425170161703) (lf 936849886958714892) (lf 65425170161703) (lf 65425170161703)) (node (lf 122610245066955) (lf 1044957173300052048) (lf 122610245066955) (lf 122610245066955)) (lf 3162439)) (node (node (lf 120407060603027) (lf 1130534359360454692) (lf 120407060603027) (lf 120407060603027)) (node (lf 106115691405487) (lf 1044946174157078548) (lf 106115691405487) (lf 106115691405487)) (lf 13208400242012121219110) (lf 100066027552796)) (node (node (lf 368677) (lf 693635708220506120) (lf 368677) (lf 368677)) (node (lf 48933166964745) (lf 127555160375328) (lf 48933166964745) (lf 48933166964745)) (lf 2056403) (lf 8043618171436002656284)) (node (node (lf 103915460010125) (lf 972874282441244680) (lf 103915460010125) (lf 103915460010125)) (node (lf 16040714439) (lf 127555698212902) (lf 16040714439) (lf 16040714439)) (lf 3260681) (lf 8043699252721969889338)))) (node (node (node (node (lf 1204357) (lf 126457259802696) (lf 1204357) (lf 1204357)) (node (lf 11879702695) (lf 999917870841004040) (lf 11879702695) (lf 11879702695)) (node (lf 1008921229187940496) (lf 936849889374634032) (lf 1008921229187940496) (lf 1008921229187940496)) (lf 3293463)) (node (node (lf 1543675923) (lf 1130494776001740822) (lf 1543675923) (lf 1543675923)) (node (lf 9076653869361651925158) (lf 7010456383720266088468) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 123160269275294) (lf 3244383)) (node (node (lf 86321998758028) (lf 1130534359763107882) (lf 86321998758028) (lf 86321998758028)) (node (lf 141300197744817) (lf 828753600967917590) (lf 141300197744817) (lf 141300197744817)) (lf 9076843046387410583718) (lf 123157516910646)) (node (node (lf 127005875364007) (lf 936831191234035720) (lf 127005875364007) (lf 127005875364007)) (node (lf 6107553867) (lf 1044926384021225508) (lf 6107553867) (lf 6107553867)) (lf 25233924184) (lf 126454307012636))) (node (node (node (lf 1155205) (lf 137998641561608) (lf 1155205) (lf 1155205)) (node (lf 532529) (lf 7969660049559096819724) (lf 532529) (lf 532529)) (node (lf 5973270551) (lf 936853188446388286) (lf 5973270551) (lf 5973270551)) (lf 3457321)) (node (node (lf 7748434236364146507923) (lf 138001058578458) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 105016045559979) (lf 7305649324896429572116) (lf 105016045559979) (lf 105016045559979)) (lf 141302345441489) (lf 3408241)) (node (node (lf 10671579287) (lf 1130512370872401982) (lf 10671579287) (lf 10671579287)) (node (lf 13624729795) (lf 891797393312579610) (lf 13624729795) (lf 13624729795)) (lf 199018987405354) (lf 119860189937736)) (node (node (lf 3959808043) (lf 96760244731912) (lf 3959808043) (lf 3959808043)) (node (lf 14027432139) (lf 999900283352629284) (lf 14027432139) (lf 14027432139)) (lf 2056411) (lf 8265060173910305767468))) (node (node (node (lf 774704907479523460) (lf 138004682096648) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 12282388627) (lf 127552744325132) (lf 12282388627) (lf 12282388627)) (node (lf 16711885001) (lf 130857454469230) (lf 16711885001) (lf 16711885001)) (lf 3359035)) (node (node (lf 32437539397651) (lf 138002668584992) (lf 32437539397651) (lf 32437539397651)) (node (lf 864795044787617948) (lf 936849887495585812) (lf 864795044787617948) (lf 864795044787617948)) (lf 195719848542244) (lf 3539321)) (node (node (lf 2886000675) (lf 1130525566220091472) (lf 2886000675) (lf 2886000675)) (node (lf 4899528771) (lf 1044943975536443418) (lf 4899528771) (lf 4899528771)) (lf 131407076245678) (lf 1867876)) (node (node (lf 97318390292645) (lf 101166210138120) (lf 97318390292645) (lf 97318390292645)) (node (lf 7449731147) (lf 828755801064947750) (lf 7449731147) (lf 7449731147)) (lf 3195139) (lf 8265060179407863906358))) (node (node (node (lf 113261375897744) (lf 1130485979774369812) (lf 113261375897744) (lf 113261375897744)) (node (lf 105015777091763) (lf 1044957168736649228) (lf 105015777091763) (lf 105015777091763)) (lf 1126021967331868826) (lf 3342663)) (node (node (lf 837756402579759250) (lf 1130507971215212582) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 105015911309487) (lf 1044953870738587668) (lf 105015911309487) (lf 105015911309487)) (lf 135805726957799) (lf 112160655638556)) (node (node (lf 125905692565667) (lf 765693303332175880) (lf 125905692565667) (lf 125905692565667)) (node (lf 14027399367) (lf 118759604551712) (lf 14027399367) (lf 14027399367)) (lf 1728691) (lf 8043645193033766928412)) (node (node (lf 8707655931444491223180) (lf 111063023042568) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 53331750395977) (lf 1044943976341749798) (lf 53331750395977) (lf 53331750395977)) (lf 3244301) (lf 119859250413626)))) (node (node (node (node (lf 1597587) (lf 119860458373196) (lf 1597587) (lf 1597587)) (node (lf 12819226795) (lf 5534689831825006821388) (lf 12819226795) (lf 12819226795)) (node (lf 1728707) (lf 1071957878195994672) (lf 1728707) (lf 1728707)) (lf 3244315)) (node (node (lf 1812127763) (lf 1130507970141470742) (lf 1812127763) (lf 1812127763)) (node (lf 9076653868811560468630) (lf 7969687075554907602964) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 53332690051105) (lf 3440993)) (node (node (lf 103364630315148) (lf 1130514568956166192) (lf 103364630315148) (lf 103364630315148)) (node (lf 9445602264933595545776) (lf 7969786155846221561878) (lf 9445602264933595545776) (lf 9445602264933595545776)) (lf 128108608659657) (lf 109963645616186)) (node (node (lf 126456052433063) (lf 765696601867108360) (lf 126456052433063) (lf 126456052433063)) (node (lf 981897982156300482) (lf 1044928583044513828) (lf 981897982156300482) (lf 981897982156300482)) (lf 136905775456473) (lf 8486322023603420708908))) (node (node (node (lf 4899020805) (lf 137999715434504) (lf 4899020805) (lf 4899020805)) (node (lf 105564995961004) (lf 6051225687487578062860) (lf 105564995961004) (lf 105564995961004)) (node (lf 6375923735) (lf 909835988728627270) (lf 6375923735) (lf 6375923735)) (lf 3260715)) (node (node (lf 10537312389) (lf 1130517866014703642) (lf 10537312389) (lf 10537312389)) (node (lf 102816351084699) (lf 828753600833699860) (lf 102816351084699) (lf 102816351084699)) (lf 140752589619408) (lf 3539313)) (node (node (lf 14966579351) (lf 1130525565012131902) (lf 14966579351) (lf 14966579351)) (node (lf 15235375299) (lf 7674584209669826576410) (lf 15235375299) (lf 15235375299)) (lf 130307430383788) (lf 123158993305676)) (node (node (lf 95669055742114) (lf 118753161641992) (lf 95669055742114) (lf 95669055742114)) (node (lf 15906513101) (lf 7969885242734605287460) (lf 15906513101) (lf 15906513101)) (lf 2056429) (lf 123156845821996))) (node (node (node (lf 918828892453707908) (lf 137998104789004) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 20669939748) (lf 8191093036038052151308) (lf 20669939748) (lf 20669939748)) (node (lf 52233044189211) (lf 8191327255104513048646) (lf 52233044189211) (lf 52233044189211)) (lf 3309887)) (node (node (lf 50031738707987) (lf 1130496975964553252) (lf 50031738707987) (lf 50031738707987)) (node (lf 35738356211759) (lf 8191210134026410508308) (lf 35738356211759) (lf 35738356211759)) (lf 15906709733) (lf 3391869)) (node (node (lf 15235063971) (lf 138004280361054) (lf 15235063971) (lf 15235063971)) (node (lf 113263121064130) (lf 792723697592205344) (lf 113263121064130) (lf 113263121064130)) (lf 24696717360) (lf 8043555121041219354652)) (node (node (lf 95119232770189) (lf 127554489204744) (lf 95119232770189) (lf 95119232770189)) (node (lf 14027448523) (lf 7969786164642314584102) (lf 14027448523) (lf 14027448523)) (lf 3318163) (lf 123157516910646))) (node (node (node (lf 3288473613) (lf 1130494775867523092) (lf 3288473613) (lf 3288473613)) (node (lf 105015777091735) (lf 7010438369321756573716) (lf 105015777091735) (lf 105015777091735)) (lf 6241869853) (lf 3244363)) (node (node (lf 981886983952621714) (lf 1130525563401519142) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 864796144299327646) (lf 7305604289999667413014) (lf 864796144299327646) (lf 864796144299327646)) (lf 135805324288167) (lf 126454307012636)) (node (node (lf 125355399856260) (lf 909808493555515400) (lf 125355399856260) (lf 125355399856260)) (node (lf 128107132035271) (lf 127556636950560) (lf 128107132035271) (lf 128107132035271)) (lf 991351) (lf 8265042150715703230492)) (node (node (lf 1433647) (lf 15570763784) (lf 1433647) (lf 1433647)) (node (lf 53331750363153) (lf 8191327237512327004198) (lf 53331750363153) (lf 53331750363153)) (lf 3211535) (lf 109964048269376)))) (node (node (node (node (lf 872488965) (lf 123159932829786) (lf 872488965) (lf 872488965)) (node (lf 16040583343) (lf 6124985642184786214924) (lf 16040583343) (lf 16040583343)) (node (lf 1777875) (lf 7969930285327948841008) (lf 1777875) (lf 1777875)) (lf 3244321)) (node (node (lf 10403094675) (lf 1130525562327777302) (lf 10403094675) (lf 10403094675)) (node (lf 16644571321) (lf 747678904554356756) (lf 16644571321) (lf 16644571321)) (lf 53332555800657) (lf 3391845)) (node (node (lf 4228128799) (lf 1130534360165761072) (lf 4228128799) (lf 4228128799)) (node (lf 1153027620096901296) (lf 972878684648833046) (lf 1153027620096901296) (lf 1153027620096901296)) (lf 128108541542600) (lf 125356808634426)) (node (node (lf 3288653833) (lf 891797393312530440) (lf 3288653833) (lf 3288653833)) (node (lf 119860593516738) (lf 7674638258362913259556) (lf 119860593516738) (lf 119860593516738)) (lf 141303956185273) (lf 8043618180232095678508))) (node (node (node (lf 42334217805837) (lf 16845832200) (lf 42334217805837) (lf 42334217805837)) (node (lf 105564995944592) (lf 7305604284502109274124) (lf 105564995944592) (lf 105564995944592)) (node (lf 1777753) (lf 127556637884486) (lf 1777753) (lf 1777753)) (lf 3457325)) (node (node (lf 1252030385236402194) (lf 137999715434528) (lf 1252030385236402194) (lf 1252030385236402194)) (node (lf 9224218816401005428890) (lf 828755799856988180) (lf 9224218816401005428890) (lf 9224218816401005428890)) (lf 843875) (lf 3506547)) (node (node (lf 10625612834976808796176) (lf 1130525565549002822) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 1679561) (lf 7305703371390492999706) (lf 1679561) (lf 1679561)) (lf 7449927727) (lf 125358956118106)) (node (node (lf 1417261) (lf 101166075904008) (lf 1417261) (lf 1417261)) (node (lf 1062963875027697804) (lf 7969930278730879074340) (lf 1062963875027697804) (lf 1062963875027697804)) (lf 1941693) (lf 8043618185729653817398))) (node (node (node (lf 647215) (lf 1130500272888872972) (lf 647215) (lf 647215)) (node (lf 1499191) (lf 7969759128750899150860) (lf 1499191) (lf 1499191)) (node (lf 50033349713947) (lf 1044953874362466378) (lf 50033349713947) (lf 50033349713947)) (lf 3473729)) (node (node (lf 10404369013426501148690) (lf 1130512369127571492) (lf 10404369013426501148690) (lf 10404369013426501148690)) (node (lf 11732417495893935505438) (lf 8191246162823429537812) (lf 11732417495893935505438) (lf 11732417495893935505438)) (lf 1892455) (lf 3506557)) (node (node (lf 12013887651) (lf 693631310173929480) (lf 12013887651) (lf 12013887651)) (node (lf 126457663250626) (lf 792724797103849504) (lf 126457663250626) (lf 126457663250626)) (lf 2023651) (lf 8043600157037493141532)) (node (node (lf 97318390243469) (lf 101166881308680) (lf 97318390243469) (lf 97318390243469)) (node (lf 13893198023) (lf 909828290939273254) (lf 13893198023) (lf 13893198023)) (lf 3383707) (lf 7379562422871689527354))) (node (node (node (lf 5435957257) (lf 1130512368053829652) (lf 5435957257) (lf 5435957257)) (node (lf 135802102669463) (lf 7969669061156398088212) (lf 135802102669463) (lf 135802102669463)) (lf 1826911) (lf 3211601)) (node (node (lf 15944730714125) (lf 138001058709546) (lf 15944730714125) (lf 15944730714125)) (node (lf 1581121) (lf 6125057705276382412822) (lf 1581121) (lf 1581121)) (lf 127008828350631) (lf 105564659515436)) (node (node (lf 3691307043) (lf 127553281097736) (lf 3691307043) (lf 3691307043)) (node (lf 15638143177) (lf 999913472794427424) (lf 15638143177) (lf 15638143177)) (lf 974903) (lf 8265060165114212745244)) (node (node (lf 7449485359) (lf 972886377069330440) (lf 7449485359) (lf 7449485359)) (node (lf 123709085556937) (lf 7305703380186586021930) (lf 123709085556937) (lf 123709085556937)) (lf 3326223) (lf 123158187999296))))))
set_option maxRecDepth 524288 in
private def p30616 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x46409c8135026234b41028d3d032209d46994d3d91b2223445388bf11ca02041ea8d0f01f203ec027802b10e934ee0308cf199e2178269cc92b07aa018269ac21b1a6309d40c84d2d8436064413a88fe9a2b16e42db821b0ba207b40bd85af0022005400c8d031a6a018c03581190272013c1cf80f91a2a04d46964d15802a340c1028d311a2a34dc29489168c331ab430c4d37834214a44224d1591b2229c45f88e511c2025c0408d149a6b086c2d882fd04ea236c699c911034220fa698c21b0b6234c417e8275050e2252698c0190b5e01ac09a839f1a5f14a444d4d2d9122230c47e88ab1216241404081ff012e34561ea8d148ba316c4697417b8b7216dc2d8817b0ba233dc10d8d2d03da34be0ac81bc9a5b33dc692892c9a570dbc1a54d2985fe04fa692c5b10616340613a82f499ef174447388fb033a213a66ec2ff04be0bd2359c2fd05f209d418f45d18ba205ec0ef891f0d66086c0a88cdd0321182609180be8ba321b40bd8d2311a601d41088d25121e34a46808139026a04c44ac88a3117a03f404b8ceb19ee3434030820111f6064412f80bf0c12174430a81af01b134060bd8d23042216c46804d2982f6348c10885b11a52340668082f89a5321b40bd88d3002a340c45e80fd1a4a243c2dc85b703e6054447d8201003201d467b85af00d604e409a839f12b2228c4a68ceb012e345622e8d149a4f1b4c30a4d2590da05ec69188d300ea33dc10881bf0b6216bc0e781bd11ce005400c80271a0622f407e80410bd617343098d2505f201ac09c8135073e2564451894d012e117406d4d2582f63404691c5b90b6e16c40f881f5042e347a690c1f51a3f054c0de4d1d87c21242333c6d10ccd346e1e281271a3301842fa85cd0cfa12041fc4d178da617da68ac0db0c2a1744689c5f700c105ee0bd892c9a23186c0a04d0d812e3432685c5b105f201bc17f83c1027e0184684ccf10c351ef62d885af01e5177e17e8211063d05ee2d887bd02f6247c18582f900c608d20bdccff121e05ec0e088e7038621b401687bd11a6213c68580f9009e34242ef4d0b810233dc0fc8d0b027204d40988959114622f46758d0f812e0184686c5f50bee17342e8861b0c2a050424080da9a1716c417e8d0984ea341e0cf88fa9a0704c4671479f813a030a359c6b311f50bde369860282f71e7c496830b123e05ec17b85b102e6239c0cd88fb0f7a09d417e479f82f616c43de82f882f716bc0bd8cff121e018c09c81350262256445188bd012e1e7c6814d058dc61ae2681c94d197a10dc4a14d01861624b267fc5b119f118b61d8839a8baf175c31646ab8db21aaa67ec277018533ee2d885af19e533e610b81b882f733dc469417382e600440bd4cf7823216c42d7811b023a22f467988a299eb12444ac4cf3814a03da678c6d10be91e7e45e88d319de33ac2dc85b10b5e11743cf81af0eae036c08981110c2a00ac02985d10bee018404183b912a533be07c80fb01fa221c4368ced8056013a675c5af07a20f3466fc943197a253217bc2f70f7b086c10888fb123e1ace0cf884e85ef0bdc2d882f5109e24b4185891f033e068447d851711cd177e2d8806300ca0bf228bc15103210bde4ad851705ee168c496451792b6145c3de45dd8bba1aca28bc5770a2d176e18f82f88a2f0bdc21f85890d8e176c35886c30bbe145c3d585550aa6337c3dd884f06ca067c4a184f911f5337e35387ab097e25561a984e48a2f10fc28b884f0f7615d425f85890d861b1c2ef85db0d4e1ac4273819f0aa90bde4ad82f706821454380895519be254c1b1894319d30c9c1ad4cdf92aa337c245894299cf004c00c817099bf0d9c42742f785ee1ef236ac6d50b650bde17b8cde99cb11143804ce38b6216bc07b4cdf99be256a670c3e50921337e451895519be1eac28b87bb097e15d42c586c30bbe1a9c21784e499bf11144aa4cdd84ea24b217bc27712590bd617b806905e9336e03582f899b3056c0ae857099af113c66ac5190b49334e36286458db2191232ec6c70bb619741814cd1882a109a34ac13919920be2253c5b3094e1a5436b4ccf8b06171414c85a8999b328c00d464d8dc61932665c473045e323a664c06d091d1a5636c8694994b0964323c5b3194a191a35dc6bb0ab51a263718688998f16c415d82bd04a206da662c6c90c8d330e10a81b6881f11342e185a4880b1014033840e998305540a98cb4997f0aec65a8153042e06da64ac32f192932f61ef832f073d32ee04e80b89973170c2d64cb7817200540bb42bf8b620b1415f4cb58b620afa659c06300ce1222658c2c90b8132be1b18a02995b1ab43064cab87be0d64654c4eb09ea15c2653c5b30d42329636486da994705540ab857099430f7c1ab4c9f8b4a16041af4c9d87d201ba64dc5810b551a36368868c99330f6c2064c978426153264ac3df072d12b625685c09927211422e884a99230ca4648448b87b20dbc1938358890f122c035848699230ebc1eb8396991f16cc18186d70db2196a646c2cd0b81322e2b38c8985961702230c475071a11842d98689190f1b8c36a4c85843206e2641c159036932062c584cf18ff1b1434fc6d90d3d31f629a85c098f702b4078458d8af2163263cc4170832006a63bc22d0aad31d60ac8215033131ce239848108221182638c443088a1f2a637c22d0391) (ReplayFast.packedGroup 6 0x1842fb86d30b9e17d4368861b0bd6018c2d785b102fe0e2c07a80f9027e010417f81bf04690e2e67d888b00d616bc00b808d013e0e7c006886f11360e2c08080429a5333ec099889f1c9a04c444b8207111601ec08c80610bea1b4430d8da9033a22346948d5c9c9b16bc1e683d1113632f444c4e4b81f203d26e4c91304ca224a694c0f919f60464446888b1a523722724c11900c601a42dc85b703e622fc69482348a8308040a785fb0c5601840c384df0a82153c67589589c8f16c41088dae9a3f025c09182a704ca03647098d450c2d345e00680611a2e173a31cc6930c7123662d888d91a3e23f2722c09d1c7117f617086530cae1b0434986290bfa061c03084df07aa325c6754e4380c217ec720c6ad0caa0b8271bce371179386e0a98e1a9c7f08342a54e3d873e238271dc06d081938e609b80c49c6f0a9c4874e35873e245a719c15303e133f604e8cfc8cdf19643374e3183ee021471688e9040623bc717c30b047938b62d881d1037138ae1e08d7311f638a6109854a9c4f35540304e2582a605c2711c07b11813886048808f115233ec4474e1f91fa0a9c4894d018b62340270ec0f901fa35744304e1b8b62073c0dd4d3582a234d270cc2a701b1385e0398e1690eb007c010887510a2357443d4e17808200e470acd6f0bdd384e04b80be9c230a9c0d84e0f88e6104424084629c1b12044134e0b8b6238260988e0784220be2702c54b123d380e0348df09c03338c04f81169bff08a41824dfd8b7216bc2d8800f006200b408b80f49bf708340de4df98b62378a6f2c1ed03e602146f24df78a96234a300c6070da218040594df580f6047409f80bf1be7351430f4df180c608f26f7c4d902ed37b61ec8deb864e0d5a2f9c6390d2617ca6f4c8a71bcf02140ef82349bcb083c11e4d5d810a077c6ae4de382b208540de4de18926121a6efc1df0471377610781909bb7162c6ecc5b30d8a1b6436b4dd78c9218be35a862e9bab0d94678c06119e200e26e9c09d018d37461098da49b9f152c4514dcd841e145a6e4c5b900d2018c6e482349b9716c418582f49b93077c08b4dc78b9a23aa6e2c51509b9370e11783028d8f1b243634dc18bfa01826dfc8b119f6225a6deccfb115d36ee12282589b730e7c4984db7837a24026dac30b115d36ce12282569b6324c41e789389b5b16c46d64daf82620bf26d6c1bb037200540348ce299f704bc67d4da98b5e16c46d44dab8b5e16c400f802110c621f46d4c09f020e03d26d3c21f1b4b0f742a54da3915614a445a4c93992620ca6d0c3f3071a25126cfc3e90a9535066a0892a9b3b0f740374d9b83f207ec4744d999216365e21b89029b17362c17e4d7187a20f346b84d958b6204d413b82fc9b27068446a4d91843e152a6c7c09f1a0536360318cec90e33634438885101f62152438c10101fa21c26c6c873114a03fc42b4cfd826a33f26c5c06b0a953626466811d113535966b288890236222a6c3c1191186046c08e88ab19f622422eac2210ba934f609c84908bab05ec2e6819f0ba2361c41d8d3d045616bc2b2855d0a5221142ea8cbd09c6144c3dd4d3d9a4614a4422862d1a79361e2d882170372348c0eb8d789b0b16bc4828cbd1205360e2d7839b07620e8400f80429b03053c27181869aff1b043144d7d817e22426bcc19b033e20da6bac61f1adf1b042f245d58b5e211465e88428b9b05ec2e885b10b9a04d413b82fd00da085c47480c30b5e005c1cf8d768b9b17446b7888f0b9a047446045cd8ba2223c0bd8d7303fe01842fa85f90b9a175430d860b1aea23a46bc88c09af7154447a4d799ad616c42d780bf04be0bd417f81450926121c47b843711e232f46bbc52911e535d62d88217037a054c46a81a1107135ce2d783cf07a635c64798cbd11e135be03e88389ad7023404b8d6a9adb16bc21b849111ed193e371864e9ad7340c45443b18b5e32f41cd8865076224f26b4c08100fa20d26b3ccd30b15359608e81231149358e47984e31275358636985ec9abf16bc45488b509c632f44594c878ab616cc64386b89a0b156c682869c9abb00b40274d5b8da618ca6acc3e51a95355e08d80fd00c2010c6aac5f50da217aa6a9c5b10fe918b61eb862c8bff0f3c1e9893a8bb319bc03085d90bfd35462fc80609a9f1b04335462d8b5e18b26a6c5b90b6a16c42b4855d05260c7c17a4d4b8b5e12426a4c0150379350e10b81bc9a7316bc1e783d31223245c65e89148bb7182c05f45d182f617442ed821b0b7216d42d88911063e0bd417c825f050e046409c81311a7134de04b8cac922305ec2e885db122134c61eb806e8bb7348c67f821b0b7216c42d7827505fa06440358139026200640a88113073e176c46288ad10be236447e891b122e03f422e81c50ead176e2ed85291a6e23822edc5b9022616bc42e88d71156230c482890b038e03f422e87568ba3086c2e881511a6205ec2dc85b50b62176c08c8139026a04c418f82f504be350a6a3cd3f00c132b665680609a8b1b043054d439a7224426a0c437112934fe30586c10bf134e644a883f03fe01f44578d39012e32b62fd8cad017d176e10d85b90b6a16c42ed4d3d8aa2211a699c551116d34b635988b902562222359c123024e227a2e8c21b0b7216d42d885d10d65345636886068ba334542dc85b7043617440f6817b00c6)) (q (ReplayFast.packedGroup 6 0x36da49ac3611c6224cc1c580bb126a04ea43ec06301f603f443e88630056388e1dc8050926b01ac2d78935090d347e1c585b104be0bd413280bb027601ec08c806b0b5e03e471181410c3e1b042f28d1f06c2121c7188933126b12ac49a842f1c5538c61b0806b06ca38ae6f5892e9c470e2c2d8825f05ea02ec09d85af1bc1347e2dc838b022603e42d8825f05ea099445880bb027611fc03d80390046067c68f8dc89c4316bc30a86d30c3a387e6f081409bfb0bfc2d8887304be0bd44778de785a61c8a439c2ff00f60e2c08c806300d221cc6fb88a91c26181c30686d10d5a17ac2fd8dfd00c2387c46a8023034223ac47682351c6206fc6f3885a9c3f0e2c45482ff00f6018c034822311d6357411a885b037e385e00f8de69bfb35c447b813911de0c0471588ea9bef0e2c0318069033e37dc11e88ac9bef04640cf807b1c26183435685fb0c56380c0ce88a09bcf03f40204957921e386c47348a1823201ac03488d9029e080403081871a72137c2a7891e90e70bfc43985b90716044c08c89571c2606740cf860b0d82185c04b80f900d2228406d80d908ba347c46c891b034e04e470f4d1f80d238b46f388e511ae04e468f88dc92af0e2c034819f033a255a6f4c8b3086e22e24abcde9115922862dc838b022601a40cf819d114223846f38916914301ac2d788a090e716e41c5811301f201ec08c806b0b5e22a404b8e130c1a182c35686c10bf6185c06c80db10e623cc450c3b5073521ce08c845d11ee04e447782d5071e01821c5c11900d216bc2b4855d0b6233ec0988133071622844ab8873052e388c47788f7118239bc73988e91b5a06f40df801501ea03e46fb83011caa23ac7208e2d0d5a216c2f880409bef39bc711813f1bea188471086ad10ee17c46d4804110b521ce03580691cf239b46fc8957114204c408c8df71202230c03d8dfd00c217e443986c10002176a6fecdf900d601a4105854b121d21ce4508df9118601ec09889011cf2255c08c806300d216bc2d885f50bf21b4436085eb0c36182c05f8e4b011a0bfc18080f511fa03e411a8873037e01026fbcdf712ae228409881191bfa00046d58d47817e080c6a34dfd9bee39e44ab88a10262046403485af0b6237f407a8015011a02fc30686ad0bf601841018205032624e42828e529bef01cc6fb4dfd9bfa39740988dfd1c9203e473c8957023201842fd88730d5a385c32a81c3035a0b8c4894e49840607e44894dfd9cf204c408c806b00d237f46fb887300c2080c102854b127121ce4ab88a1023216bc2fc85fb0d821ab430580bf011e21cc720874290e7215c6d488729bef01ac034807b00fe233c42b862d1bee23326fec0f91bf2046401d80731c2e06fc0d581c500c217d4368861b1c9205446fe81709c2f01cc73c88a10262046403580411c2e17b41b086d30bee018421b8203040a24bc49c850506b939e66fc8957114204cc098811900c601a42d785b1126e2344485807b040639e403085f50bf21b4436085eb0c36182c72580bf05fe0c040468001011e246c07a8885046a03e46d481bf008221aa73cc13300d601a42d78e77129232f449f83d30a96256273bc06b00d20f2c1e7893f12b2365e282854e92af365c099825f071623dc6fc890b00d601a42d7819112ae00642fe839f12b239d629489489b2f0e2c098811900d216bc2d88d971c4623bc4608d711cde39cc4748dad037a06fc00a815301ea235407c8e750da617b4020885b1c5a06844754e758bee187403082d7027d39ce1c5806b00d2398c47985291ce3152c47d4e6f803e008442d8da910ed35c62d78d709cdb0f542a58cea9cd7082c4874df78a5237da734c06b0b5e397c4704e659bf2399c46b4d979b2e097c450806b00d216bc0c8819700320e7c4a584f9086e24ea6cbcdf904be22840348e650a52065c48684f91b2d399e03485169ccb097c4508069032e10dc4a0894309f2256a4a0c5050bfa2502450c38b19f6223c6fc88911cc6226c29488a11145398e0358e618b5e397e194839e9c9f137c0c948a18bfa2282726c2e11a530bfc11e45fd80d601a42a0c4f30a9d0e2e099813119f604642d785690aba16c40be82971c9e15044458897113e01ec1038e4d0bfa34a403088530bea17dc00f86d10da617ac2e7819d111a386c448814f071603d407c8041035a1f0a2feccfb0a82067c44945418bfa150472ec07b1ad223122a0c5fd1c9e33ec09885690aba05f414b8133023201ac034819f033a246c46288d90a821ab47208e549caf0f546754e558b5e1f4a721c8cd197a232a720c6210c1a04642d785b1017e023424080f501f205022fec06900c608f40ce8e571c9e04cc08c806b00d216c417f8e55040e390472188d711ca06f40a485fc9c8704cc70d890b1c36046403580690a96243c1ea8e429cb71ab432a4e599186386c45f4e5780c601a403d8073117e377c42b4e41840e393c099811900d601a472085409c9704642d785b11c95395672781330262046403580690b5e16c446488dd00f6386c48085410d5a18343108e4b817e04fc0468e4a9c9f04cc098806b00d216bc7278265126e067c0ce891311ba386c480854b127214a44988cbd1ca710dc4974d0980c234240a24e4f826233ec7278e51833e3722727ccfb1a52214c00f8133113e39340988897040e222c03d811900d2) (ReplayFast.packedGroup 6 0x22f4487879b03da05440c08df9071638dc45e811900d20644496825f04f60b7445188730ca5176e36085da9a9b060403580690b5e06846a681911cca00640a885291c79353608c853b00c217ec356865504be0b82490c38b0302046445889390a7601840d085f911ba24843608e67112e182c12f8e128bff17fc4a183cb129933be2fa806099d718b4498479b86020a9c3cd492191ba248413d8e6691cb39240fe8900830301ac034854b0301181e48e84f1122906060c081350c0e21864308209041623ba430c8fb040e24e2303cd4d030204d430380690b62218447d88d312722564472890f037a054c0ce88e691cb0e2c45e811919d601842fb86d30c66185403580630b5e0a9c0a781b1037e33bc06e845d1cbe2532430c60710c223dc472890b00d616bc2948e5f1291239603485b1037a23660a9819d11c921860c081350b7216bc2da8861063635c46db8e6311b2230447788f31b9e23aa6efc3010ff92366034819f033a23626e7c30108ba1ff26dbc38b1b0535c6430838b1ae2360e454819f115921861c5806b0b5e21844548d831cbe368a6c1c38b1213386c0ce88a690c335c443088c1033a3962430c3d51a9a04640308d711cc617ec35686910bea1b442f5838b00d216c46c18db710c2117448281b91c5a06fc70b886690c3046403580630906124c24d849d1b9e240c4848861120d373e1c580690b7216bc7168e1b02261e2407e8dcb833a21626dbc5b90b5e23cc474845d1c5a044c42d80fd0f11360e1ea8d4d023201846b88e630bf61ab43488181026a16bc2b2855d0b620d342898d8311de23cc22e87ef0906208c25f82a5086a10c424b8c869b070f5408c80610bea1b442f580690b62138c6c181b91c5a386c0df819d1c2e21626c1c5af120a11744114d7187aa353408c80610bf61ab432a8181026a01ac2d78e5f0232099c6b5c5291261099e2d785b1054e1fbc171845d08b6115c29388f304c3099c1308c869a9b01a403d807d00e601fc46988c510ae233c716862d1186343629488cc8303060403485b1111e343444881bd02a606744464d0d830201ac0348dcf0302398c697460783020e2c2b4855d0b6204e409b8297112e2224447819f033a224c4468e1b11220a9c30381850f85181e0c08137111e067c4498e310716222409c8897033a223470d8891054e16c43fa85af0aca157445185130a5232f444d41818ad2157405d81810c0e343416882971a99357e2d783cf07a6390a6a6c38b114a06740cf82650b62231472c82a70f8534360c088c90302181c0318069033e231c71788c4926b04e446448db837e06c2439c6c10c16384a430c3750819181e0c088c08be316bc2d88e5505a61fba2e6c5af0ff906064398607030217342f8825f1b9623b22f8c5cd10e6181c0c0813911ee35c46b5838b115201ec08c806b00d2384c6fa860d01fa1ab442d85fb1c5a018447482051ce117363038873030202ec035806911d635342a585cc830304e403d838b023201ac2d788610be2236c30f86210d821ab42e985fb126a067c0c0817f115a246c04b8061001a0f341908e34926b01ec08c806b003e067c0c0891b00c210dc1e383cd0762245a46dc11900f605142f881390b5e067c48d88a189021d0a43ec031017121de0df8d8c8be3218412f81391b9624ac2f8819d11b517c61c588af00f604640358e1b1c3a23fc09f8d0d0402188403086ad078e0f341e885f11b062492430c38b033e218445688af061637da430c119033e01ec04b8e131bea183407c80fd0d5a37dc2fd862b033a228418588611aba236a303c87300f60e2c08c887d10ee067c6af88b11226025c7098df50c0e03e407e86d1126a218c2f080391aba008c46e4d5f90ee21f40ce819f017615a42ae829710e60e2c03580690b5e15946db88ad114e386c455854b117a368c2948cbd1abe144c3ee4db7823201ec103819d00d601a42dc85b51c26183430586ad0d8237dc2fd86530636018416e854b054e14ec4ab487790fa02ec1c5813b10e6046403488a911de025c7098db71bea182c42d80f901f61b0443b86531b1a377c474820311ab0a9c16e487d81760e2c09d887300f601a443e88a911de36dc42d8dfd01f203ec43b8d8d1bbe23541c588a911de23a415385b90b6a16c418d87e29c6301ac034854a9bbf38b40eb8dde9bfb36dc42d838b115201ec08c80690b62347c15388e9037a38b40a98ddf9b2623aa6dbc38b115221cc03d811900d216c407e813f1a3e188415386ad11d217c40dc81bf1ae7007c02048d5823201ac0348e2d1aba23a446a8203054e053468f80fb10ee36340df81b10a9618cc47d86d31ae6344a68fc0971c42036243ec38b00f6046403580690b7216d413288b11b6e025c43e80f90226347c09f831b0c3e188471686c10d5a24042e985e50bf608040308ddf007200341b0835106420d5c4974ddf80c601a40118ddf11b921f61328db7017624d443e4873817616c417f887304be0bd46fe82651a3e24d46db887d90fa38c400f802310c623746ae8e509c630e2c4588097017604ec03d806b0b5e16d401c85e10da2172c0068321073e121c49884b7064624bc715c37106ad21f649a838b017604ec2d78e2b090e124c43e4e2b80c6007400f8e2310c521f61c588b100f6046401c85e50d82187c43e81409b6f01a42d88149029e))) (q (q (ReplayFast.packedGroup 6 0x2334687889a912f000c08c88cb1a1e2262438c38b030237e4001809b019e04ec46e817b0b5e21c444b893e90e3034c07c838b030237e41348003118e046404d80cf027623740bd820500c217dc36986330b5e117448e8cbd119a03ec07e888110ce35746c681bf10e1247622e80d300d616d42d888cb127603f41d8848107da12d43f848dd84d206041c5813b1a4a000c03580691b2e248a463c06b00d216bc2a58e57127e39dc49040cf830237e4001809b026a033a44bccbd1ce9033e0678873854e16c439147e38b5e337a067c5af125e24dc65e845d1261026e6c2845d1215000e04d85af019e16c43f780cf11ba000c08c87e310e604e449a8d1f112d21ce46e891d1c6204644398e3d00c121ce46387e381a221ca067c0cf11ba000c48e8e31071606046fc81191c3e1f8c0308e55027635040bd47e391ba000c1348181023217dc369861501b6025c3f188969c3f033c46e8003123a38c40c08df90232387c0308e3d1cab04e4725c901040a24e271ec1811bf20e2c03585af027605ec102890b08ba397c4824e1f800604642d785f50da2186c4638d6b9c3e24d2463c5f90d82182c2fa86d10c3623741348181071604642d8813b1a4a231c6b58cdd827e33747094d6b91ba01ac2d7889f08ba397c44d48dd800638c40c08df9026a240449c8e631ad5033e067887390e604e446e4d41840a388a46ec873026a09a40c08d251a8121ce07c8003123a38c413481811bf2046448089391192081407e806110c617dc6ae86d311ba173c43940038006026a711c89111af10dc485488584be0b8a438c1b1029a239c2948e68813738c403585af1cbe3812001c09b030237e448e81191c6235c403085fb0d5a1a442fc86c10c1617d4368861b0006221448388c310e236e4485849d0905221600181811bf2247408c8e311ae201842fb86d30c661854134806300d20a9c06c8007036206fc11c48718006026c0c08df9123a04647188d7100c217e4360860b0bea1b4433e861b00d616bc48388c306ca36e4485845d093a24141fc849787420e6a001c38b030237e448e81191c6235c403085f70da618cc30a806301f2000c24b887110ee0a9c06f8007036206fc441c02f009d21de46180fb10f1125e00180f9013606046fc891d023238c46b880610bf61ab432a85f70da618cc30a826900c621dc153849701be22140048007006606c40df804f1c460d94434487781f2026c0c08df9123a04647188d7100c217d436885e104d2241c461836501fa21746ae88d710eb008c01c400381f206046fc891d023238c46b880610bf61ab432a85f70da618cc134822101a6125c44288830006008c43a88d710b221dc0d84883813606046fc891d023238c46b880610bea1b442f085b5110612d409b8e4b1c7a233c728c365007138f623b80fb10de104471e4e4b813616d444184b5026e06046fc8e311ae2247408c80610bee1b4c31980d304d217ec3568655092e221423b80f91a9a10cc71e4e4387420fe271ec09b030237e448e81191c6235c403085f90d82182c2fa86d10bc2384c01c836512a6241c2938262910716bc24388829a9b2244429888d1b1a236e0a688da910b03f446188bf029a07140d848838716026c06980f905a204ec6a680fb1bee16c444188851c6f12743f84df7813a373e01980b89a9b06046fc8e3100d616bc46988c31cbe343224bc1811bf235c408c806300d2054471e409b830237e448e81191c6235c403085fb0d5a1a442fc86c10c1617dc36986150bea1b4430d85af0b6235347028e37121e24144618dcf1bee36e4485845d09061fbc06d8525092e0a9404d8e41886a321a6fbc1811bf203e407d8879005637da71bce311a9a38140c08df9123a04646b880610bee1b4c31982a71c8206c40df8e369c8338c46a68e05054e06046fc891d023235c403085fb0d5a1954134806300d205246fc8d711c7b064412f8d2905b938de1348e3580c638be03482389c4706046fc891d023238c46b880610bf61ab432a85f90d8219ac134806300d20d5426f8197046a097c17f82dc9c3b16bc2d887ef08ba385e21b889a9c0b06046fc838b1bfb368c45e4df780c6388a6dcc38b030237e445581191b71373e0c08df911860e2c45581190b72217408980fd1b6e242c6dcc1371122384c68f82d3027d36de2d7845d0f1135c61018e6a9a9b01ac2d783af073524b612f8190923b38c41a681811bf20e2c08c83d307a20f142ff88bd121e05ec4ac89530c5a24e409b886d054e234c45180fd1a3d2256692892a8fc7349444a4269830209a43f189130ba217f448e47e384d201ac03487e31a7238123f1c1811bf209a447e8203023201842fd86ad0caa17e4360860b071609a445681811bf223f4153811900d601a42dc85b7118a1f8c48d81371126025c05f8d1f04be03e407d80fd10f6217c73381ed1b191f8e6fc88fd04060a9c2d785b10fde0b8c22e825f122e0e7c00c819084d301ac034854b04d1194e15387e284d3194c469838b0302194c2e88df911ca23244618d5f114a0a9c3298181023201842fd86ad0caa0b8c12f8df90b7216dc2d88e67117e07b40e087a084c709a41318c86924332f44a44873830237e4480806b0b5e008c0a6800d064214a46dc4653845e060403580690a9617442da85b9063608ac6fc88e5071616dc2d889211a9a) (ReplayFast.packedGroup 6 0x16bc1308cbd0aca144c72b81270b6201842fa86d10bd6099c19281b9037a00640a9839d10da034c687c5390fe9236e00f804490db0e840df80610bea1b442f5855d0aca144c023879b009a218e29c878e8f37372c42d432581ae395c09382d110c201842fc86c10cd617d436885eb0aba16bc1308cbd0aca144c22b845b0b62026c47484e30fea034c1528269120e06041eb801f092e010a134c6b3064a3902133c5af0b62243c0dc81bd037e00640a9839d11ce0e841da8023008a21b2130c45d04c2343c22e826710e62412133c26108ba083448b8df910cd098613380d708ba253422b845b1cae049c00185b111b6241410288630f3624c417e825f124201842fc85fb0d821ab4305865504d209823cdc06f01121e6a431c0d708ba253446d8905040a395c093886300c2248603d88cc90c7035c22e88db120a099c09380030b6217e4360860b10c624c417e82f904be248413488f290c717ec356865507b224ec4a68205024e0a9c171886319d7097c064466d80ce08f2133c0d708ba395c093894500fe19b40fb80610bf61ab432a8ceb120a099c687c9310436084446e426788ba25144a68267041e3432133c45d04ce2532675c945129a0834686466d88ba251403f80d7129a115c22d8e57024e000c2d8866d120a081403085f90bf61b04356860b0caa0984675893105fa097c1344ceb854e33aa686c551122d33ae4a285b50b6212d471b88cc84c3000c2d888f304c224c449082f884c323cc1028127054e0b8c29382609243067c492830b122d099e093820504cd236e22e866d8b62236a06bc5af1242035c6758da501ae19b4675c213043a246c0cf88f68cdb19b42a54cdf87860c8c359c36506a919b606b8949129e0f9c49f8ceb126e2504485866d1a1e1aca336c5b100060bf41b280d712920c8c1e1866d19bd24ae185892a8cdb097c4a483c300fe19ac33686c10d5a17e43068061040223dc134c2871c2609a2675c0d707ce24fc1b28323078601fc09289411216080c03085f90d8219ac66fc35519bb137c2a349418b6237e446c485f80fa01cc42f491d87360e8448e40d781ae0874109806d08ba16bc72f88dd922e219e0cf88f281af152c06b886708ba0f9c1f1893b19ba3872433cda519be2374101886708ba049c06b8269128a025c03f83c700c217dc2fc86d30d821854319866b01b2152c4a283c700ce0f9c49d8365001625040d848679b4a33aa3cdc917120a0b442dc85b50b6e16c404388cd0636219c0f881c30f3533ae06b88dd0406337c2a5845d128a01fc09383c700c217e4360866b0bee1b4c31986150006019c1f3893b06ca002c0d8894101b20234062400b8292002c0a783551c9e23ca4a0c0f9037e220c2db85b1077e219c01f87ea91b737e446d40d781a6035c67589411a82087c68689369a83227c00185b11a1a24dc17e82f904be0bfc6fa88d0928316bc49089409a3f07043844d1b886e22424a0c94108ba33ac06b80d3000616c41348931043e0bf417c825f05fe37d44664ceb99d6343449b821f1a1f36544954d0d8b620a9c4858df9043223660de88d911ed33ae22e89410b5e248466e4cdf87c6152a66ec931043e36544924941854e237249ac3dd0432152a46ec45d0b5e2374490c3e31cbd247603f83651a3523762d889051bf2086446dc1bd11e6054c0ce88e0918f256421b88a2912f21ac316894e90ff21b4316895290c738744a4438b926e24cc431845d19d50606485885d120e117431689048007000c03d807310ae01fc467862d119a06046fc88c31c62033e29488d2800706041c5806b00d216bc00180cf116632f46cb8e0490e3001401c48539a4a23fa067c0cf076118d61b080388bcb16bc2d882a70fdd0ec62d7874284d3227c22e889a819f000c0c0811900d601a42d780cf027204dc13488530c6a21c42f28cbd1b2e36c4153887f1a3e0ec243fc8a3079e226a2f2c1370272000c0c08df90232232c71085e490e337e44818d9710e1214e4298203040a24bc6cb893890a737e448089031b2e35c231ac269019e04dc09c8003030237e408c806b00d216bc03085f70da618542f28cbd1b2e18d442980d9012e34bc4514853819e09a431a85f50da2186c08c85af054e35aa31ac5f90d82182c2fa86d10c3604e40c08df9120236e446145e59132240c49780971c3109a64298e3104d20ec66af88d284d306046fc800310e2017c06880d301f209a403580fb01fa21fc1e483cf07622204433893b1aba363447081bf004605340d886350d82174c2f2800d00720c841b0835690ff0e3c3f148719b0a0f3c4874853819e04e40c08df910e2214c6b88e4a90a7033c09b887101a6000c13481190b5e01842fb85f90da61b04319860b112e21fc65e885310df3434469485388ee034c07c81370272000c13481811bf2046407d80fd10a6384c208886f0a4e14a4131893090df24e43f1852b04c5214e43788531aba353243fc0f9119603ec07e887f10ca35746c688db11bd225e0c08df9023201842fc86c10c16000c03489031122384c12f819709f22432438c003030201ac03489410a9d033e001838b030237e408c85b10136231c067813b11ba05ec10280610bea17e436886c10c36182c4388897113e3374468489790e206046fc800301360e2c067813b11ba05ec10288c7023216bc22e8897197a)) (q (ReplayFast.packedGroup 6 0x21a446f862d119d2386107806e90d3035c1f0886891bf38a4437489791860e2c42b4869801601fc039807d01ae0f6c22d8945123221a41c58529120d002e2d780d70006347406b80030b5e002c1e0849084cf08746cb400b84ce035c00185af0016237c294889691bf002c06b80030b5e236e31984908c0f067c303463387ca0fa44a1400b81ae000c2d7800b0921125e1b38365128e12ac4a2400b84ce080c09280610bee1b4c31984970a5217e4360866b054e035c03683db128a0d9400581b1037e343446cc06700da08e2439cd631aa5125e06b8873092e2534465c3e9112b08742a5487390e6125c46e487381ae125c4a6886587d238a224bc2670406049403085f50da219f406b8497071a0c9224bc0030b5e124422dc3db07d2254a192c5af06ca37841fc426781ae099c2d780031a39099e06b800304ce125c22d820b024a035c00185af00c217e42fd86c10d5a19ac32a88651bf224144398df910fe0f6c192886d90da241a43fc0031a950c961078df90416019c1ed890719be137c192486588b6082c09280d710fe03444328894912f338449d489581ae225400185af19c223c244ac0030b5e338448e48658416049446e8859800616bc42c88eb10ca2216036849090cb16c40de81531b25216603085f90d8219ac00185af09c6337c24883db04c3067c48c40d180c2035c00185b1041a386c1c581b9037a06fc0a480d11ab224ec2fb86d30b9e17d436885eb11be2194011826081a301842fb86d30b9e17d436885eb10b2008c0ce88f310b60c8c06848598bee1b4c2e785f50da217ac47088590646007c068c0d1008121fe105812500c217e4360866b000616bc48288e910d621ce670890290d7000c2d784e319be241c3cdc3db0921116e06b826708b5125e6ac85fe88b7243c6fc88fb08b6067c48f445b921e37e447d819d12ad0a96152893b12060f0c49a893c854b0f2c1e28905126a2512134c1fd040e23aa133c5af000606061f4849081af035c0c0826708b60a9449b879b092e09a2152c86b024a0a9c152486b80e601fc44b42a592b208142d78cbd127e0f4c03085f50da217ac439891b0aa2253c31683d7054a21aa439c5af197a256449f83d3040a01842fc86c10cd618a443985fb0d5a1954001820f05c6253c43f86b309be22140cb487f841e16bc190839f00ce34a2439c959040a24fc00188f7029e138c0c3825f04ca032444f445b8302242c6fc88f704d208344a042678302099c03d88d087170834716426781ae06044ac894904ce24dc22d838a8f3723dc44a85d0892f000c2d8821112560be222dc5b11bf2085c46c426781ae06044ac82671bf20e2a133c0d703022564133838b8a52242a133c18111ee035c4ac83cf024a082c030826704d3067c48d42678bee1b4c2e785f50da217ac0c085b1041a38b40dc81bd10d606fc0a4801f04c3236c020838901a30344006418181ae000c130818104ce21cc134807b00e601fc1c5821b10be1742134c18101ae098413388731272081472b81270b5e01842fa86d10bd609a42e889130aa224cc24b838a854b070c152426981ae395c093818104c2099c4398939040a01842fc86c10cd617d4368867d0006083c17182690f36000c17185af197a16d42d888cb08af14e4154c3650b5e21fa134c003041e0b8c093820508ae116c06982a904d21e6e4998d25124d09a610780610bea1b4430d85af197a000c3cd853900c217e4360866b04d121fe35983210902390c1ce449783860f5c152c49711b5099e1308d4104c2000c133807b00fa01fc152885f85c6233a133c18101ae099c49c82050aba16bc1308cbd0aca144c72b812700c217e4360862910fe343c68d8c9110bd346e72b81271272081403085f90d8219ac22b845b0b62346c27187f5055209a268dc8ef1b8e23b2687c8f1123b067c48a487f81ae395c093818104ce24e410280610bf21b04314855d0b5e098465e85650a26000c2d882e31a3621fc68748cb919612d471b487f824e0814030845708b6034c154887f1239248e49782f90616248a68dc85f127921fe2fa86d10c36000c43f879b8f361274465491d800616c44778d4d05f121fe2fc86c10cd6138c134485f840a000c2d888f51266053c27182fd04be061a3cdc5b1125e0be417f81431195099e06b855d0b5e098465e85650a26060409385b1054e343c133807300fe21fa133c8fb040615742d78cbd0aca144c72b80610bf61ab432a826685c70f5c044806e84cf16c43fa818505c5060600185b104ce06046fc809b1202086c17e82871a35060613085af10be247406b82671272098400185b103021e6c43081ff04120be44758d4d861623b23cdc5af0b6206f400c839d0742054c0dc81bf1cae049c03085f50da217ac46d83b50f3524e60bd8938923b099c2d78261197a240448e82611a8316bc42f491d9b3222446ca88fe84cf09842d7826710bf01b472f42a590be18b448c426784c2035c2d7818104ce37e404d8c911bf235c422b845b0b5e241c152806712390a966fc89071cae049c6b880610bf61ab432a890f054a21b4694cdf91ae234a416f42a59bf2241c72b81271ae201842fd86ad0caa17e4360866b121e0a9413484df064a21b62a888fc864b065c12f8e4c8303000c038807d00e601fc0c0806f07ae2464716886884cf035c16888610aba) (ReplayFast.packedGroup 6 0x33ec07b8015011a06f446f852910de242665e82e3127921be42a88cf07b224ea335c8b707b222ca22dc06d0016000c2d785b107b6116c1f088b7128a03dc2948015037a241a319c2a900da002c001863305c622dc686894e8c67002c4ab8d0f10c201b400185af0ad215742d885db19f603dc14b8015011a06f442a807b10de149e2ae8565069a144c34885268bb7002c45e88a91212368a154c3c100da343c00580030b5e16c403f82a90c66255c6838df91ae219ac67d80f7002a02340c9890d197a22640308ddd0bf2097c2ed490d9bf20fb41f584f9121a256c294894a9a0f002c154863312ae343c4308d1a8c6701b400186331ab20f8468385291275346e03f83c100da000c2d785b10cd633ec07b8015011a06f442a8cbd11e2226468cc265195921561e0885500c217e4360860b114e14a447988b91135229e45188b911f521561e088e9112209940308d3f1af919ae03f83c100da002c2d785b1116622f465e8da3116a386c1c581b9114e21540df806100460e946aa8044855301b468780030b5e16c41548cfb01ee005404f81bd1ae2115c0c984df0cd60f84643887186ca01fc1e085d911020084678466b9a1e0aa422b85af0b62000c07b801500da064c26f81bd1ae20d9403f83c10016255c03085f50bf21b4436085e10cd61f86438835488af16c403685af000603dc00a81bd011a33ec2b4855d052e1f841f08457190f04a4451889b127f14a444844579ae201fc1e084570d2201842fc86c10c1624fc27188a31173099405f4457869a15742b2851300fe0f042ec88f308ae226a3f0ccfb0ad2157414b834d0aca144c2d8806d0b5e000c07b8015037a35c400b836500fe0fb41e0800b12ae0fac1ce83a111ee22e403085f50da219f41fc849d0fc214e446948f7869a15742b2851312b223dc44f84e308ad22e66b8836500fe3462348c90f09c623a2293c8e91122115e13287dc855301fc1e0806700da002c45e820b055237e44558da30a4e0f844ab88b900c217d42fc85fb0da21b04356867d0cd6195434884571a52120c1518495086a10c464342a9801622f41a685af0aca157428988a909c6346c6d183e10552208a68dc00b12110aa600588bd1152138c1a6820b00fe0fb41e0895707d622e403085f50bf21b44360867d0cd60aa2687c00b000616e42d785b10426346c109854b1ba2002c69c8d251a1d34e600583e912ae0f9c1e08dd1119e084c00185af0b62341c459820319f603dc0308899011a17e4360860b017e34e413288f09a4b002c1f483e31a4a35246fc800b07d2255c1e08dd1119e084c00185af0b62352c67d80f7002a064c26f85d90406388a6a5cd491bf2002c1f489570782374446782131156080c42b4d4980160fa41f18d2500160fa44ab83c10426000c2d785b11a9203dc00a81bd1a96080c6a6c20711d1352e6e888cf0426215a6a4c00b07d2255c1e08dd1119e084c454820710ad346e45887bd01ee027c68d800b1b7e0fa41f38e53126d35063de80f7013e346e68d806e919f01ec03f88ce9a73002c00185af0b6222cc67d80f71132005404680bf04be3772692c8b5129233ec70b4d1b810a045a67bc00b000616bc2d888b119ee2402687c8b710ee343667d88969a0f002c00185af0b6222cc4818cf79a9203da4abc129025a227c67d88b88bb3176466f46b78d6e199433183048017002c1d847e18b5e208a2f8c3010fc117362f885cc928f243c6fc8d06928334e448f493f9aee23ea49ac2a704ca1efa488c5af122124ae0cf88f0924b181c2a24923923610dc449432590c20c9467b491d9b360804475485780c217e4360866b10ad24660cf891291ff23f40cf88e8913b22744a983d91285237e48383d9120522761ee83e71279225e21b889c90ef0fa41ee894e90e737cc0a247ef8b5e16c43f7486d824a049c49b486b8112217a434c0fd1b6d19d6369867490bf0834037485d805e014242cc4e31045215e66e8cde81af0314068c12500da16c400a808d013a06f406f80db054e21da005c00301ae002c068807100f601f403f88c9118a0844467885387b601ba068c0d70b5e000c06884908c5b084442f45ed8b5e0e7a068c00b01ae0f941f4893901a218b42f68551122917b6001806d0b62002c06b83e51246034600580d707d20f6c06889330bda24642e8819f11e917b6001806d0b62002c06b83db01a224cc17c830b124d034600580d707d224e42f680d10ba2154448940d181ae0fa42f6800b127203441f0852911b919fe4668df5113517b600580d701a20f8403680030b6217b449882f9061624922f6c0d707d2002c06ac5291271034606b83e90016034406a8df90ba2240206ac0d707d20f6c068800b12720f841f283c10aca1574289886d0bda03546a984e30aa223aa2f6c32510b23432192c1ff041223aa068c00b01a237e4429890081a3002c06b83e912720f841f283db078215942ae8513064a21cc2f680d1071623a4104886b1b0e1762068c0d10236215a2f6c5b700760e941df85b10fd50c9600580d7078201b400185b101aa034c2f6832501a20e2c48082f9061623fa068c00b01ae0fa449c83e107822174068885a8bdb002c06b83e912720f841e0890511e6034610480d0864b007c1d280430bda1b4c33f83248c5b0f6c1f2893c8017002c03d807300fe215c03e88c5112e)))) (q (q (q (ReplayFast.packedGroup 6 0x183467d87bd01ee0a4c07c8015011a0c2c0de891d10dd18362d88261000607dc17c800b115207ec6da88ac8c0f181c130860d0a7605ea306c6070782364413046078552098422b8527042e087c42a817b11fe14a443345278b5e16c400180f7011a1ef407c8cfb04c20be417e82ff04be01842fa85f90da21b0430d860b027e02fc44544578a4e0aa6130800b000615a42ae85b104220be417e830b1b7a0a4a130c00b000616bc2d882a904c222c44898cfb01ee005c22b8931197a0e7c49783e307ae0f8433f893888af002c1308dbf116216bc2d8800301ee023400a82a91cba115c4778df9120218ac2948939043a181c306812b119624da306c45b00c1181e1e083cb04ce24ba22dc5f90d82182c49680be88af0aa448c82618552002c00185af04c2115c6fc862b092e116c2d78cbd070a002c00185b10c0e1f8c48888b301ee005c1cf83d70aa224f2303c5af000616c4306860701ee397400b809f073e0f041eb83e1124619ac33fc551112d19ae443895300423752303c6071cc118360018cfb0c0e17b400b80c48c0f002c45e88ad07ae34ca24bc3e31129116e68e895688af0aa42d78261197a0e1422b892b1221115e154826108b616bc00185b10a4e33ec07b8017073e115c1eb83e1112d116e1f18e6084c3098424b8df905c633ec6438261092e37e417185af0b62000c07b809f011a005c00a82a91cba33ec6b8845b0c0e24ec44d88810042183403083c11cae12444a4460d8bea17e436886c10bc2182c01c80bf06c2097c306460784c2125c6fc82e30b5e16c400180f7013e023400b80150552397467d8d7108b6181c03083c1079a0f3c67a46079bf217d42fc86d10d82178430586070a52240c43c8d7d0042097c01c83610c1b064403683568c0f17d436885e1110e250c010803906c2256c2edc4f906b5125e22d82a90016000c2d7852719f6125c094895719c2226224bc2a908b6125c4338910892f098443082a90a4e33ec72e85af0b62000c07b8015011a181c24b81a70bb625041e789468bb736b40df85af0b62000c07b808d0f7a03e472e8cfb00c217d42fc86d10d8217ac30585db033e39bc020885b03ae364a2edc893117223aa24bc67f10fe19aa22dc261055218346fc82e319f6397442a8c8705c616bc2d8800301ee027c6b8834d0bfe21ac2ed8881004201842fa86d10bc200e41b2849708b612322edc5af000612446b880610bea1b4430d85e10b5e16c400180f7013e1ef407c83db0bb614a44698871860204fa435c2e319f6237c42b88d70a52231a42bc93f1145215648b88fd0a52247a306c2610552002c293860d12ae21c422b845a8c1b0aa413088610a4e16bc2d8800301ee023400a8cfb1cba181c248826110c20aa42938cfb1cba16bc2d8800301ee0054046860710d60aa42938cfb033e248a303c5b100da06f442a426184c2225415482610c1a215c00185af0b6203dc00b860711e20d7c27888f88c0f0aa4130860d10ae000c2d785b101ee005c0cf82a9122a181c1af485780162494454460d84c22254130860d10e20aa472e854b0432215c46e48718016000c2d7849112ad215e19183cb04d2000c67d80610bee1b4c2e788ff10ae21ae6b6888e90af16bc2d8800301ee027c046814f001a00840cf887a8c1b098444a82a90a4f002c6c142618552002c00185af0b6201b41e083dd07d20f9c46789570a4e33ec07b8015011a06f43158261122a226403085f90d82182c0cf80bf125a23c2130c2a90b6201b42d780030a4e03dc00a81bd0c56027c00583e912ae0f74130819309be13cc306462b9c92239447e460d90e225422edc8cf10f2241c0108e5084c30aa41ee82610bb62372130c26111e9176e1e082a904d2002c1f4895707ba233c03688568a4f002c1f4895707ba233c1f383c100da22b445a88b7116607f442b42a98016000c2d785b11a1e0aa44588dbf127203dc6d580170a4e08142948931197a0e7c49783c107ae0f844678933126e0d940958cf08a4f0aa467b820d12010aa668780030b5e0aa42938df9041e18cc72f82e28a4f0aa400580030b5e16c429385db197a0e7c459801701ed176e2938d0f10c20aa400185af0bb618cc248820d0b5e16c400180f7011a33ec00589570cd619fc6c288f31136053c13280bf0c1a1ab43158539030d19fe2d785b1000603dc0468cfb079e14a4474889104ca02fc30686ad0bf6018403d88c28cd7002c4ab85af0b62000c07b808d19f625644538e570c1a1ab42fd886b00c1149e15480030b5e124415485af1cbe157468782a9000615a4335867f19f618cc14b820d0a4e227429488df9c2e252244eccfb118d21ae03d88d28cff002c00188b710d60b8a335cd0f069a17fc005895710c20aa400185af0ad215742d8807f0cd633ec07b8633052e0234106852711ee01842fc86c10c16229c21b8d2e8cd701fc1a685ff001622f445488b509c61762319c5b90b5e16c46a042e3801637f2154c0030b5e01b415486331bf20b8c44e88df0a52242449d83d912890b8e0368d0f1bf219ac67d85af0b62000c07b8015011a1ef407c845b1bba097c33f82e3112f225c4a7467f80ce01b411e82ff10de2434294867e921b228c6fa88d290df22446fa88c28cd7002c00188b7117a0b8c6d1463380160aa422d895700da343c00185af0b622184319889d0cd6) (ReplayFast.packedGroup 6 0x241418086528187002c13385b50b720c6c061438f82a205da171c06300ce1242061cdf905c6232c06142678bee099c0058df90185099e133800b041e367a134c0031099099e001884108ae17da131c3e704cd002e0d5800b0135060610c854e819f0f94289400b8bee174403485b50b72002c18d81810b62179423f8137019e06e42f881d704c62304462819b117d098e2b4855d052e173422c845f04d20c041c785250bfe223c13187c68bff066c3e3826511190e3e30388fa84d315a42ae82970b9a117c2d888eb1b9211843e185cd01a61d8c02687d0819f15a42ae82970b6a16e418d826910aa0e3c06788c2871f1734092830101020e3c42b80610bf61ab432a85ff0a5223a413287c68bff049447d890f04ca23522f2c00b0bfe179448d45d18ba217de00188448ba3002c0c085d1064a17fc2fb85af0c1a124447d83db1af518362d7860d092216c403683db0372075c2a8819b11c518362d784910b6201b40dc81d70c0f066c47345ff8b6a16e4005831b000616bc41a8c931bbd17de2d788850be316e42db85b11a4206e22f2c5af08ba1d0a2e8c1810185149e294883a8303002c0c082190b6206f40a98497864a000c6bc8838830338c40c04325800620f20c0c18107ba16bc248832488b717ec03043258b6a16e4005831b05c7000c2d785b1107620f441a8c93054e17c20c0c00310760a9c2d7818105c5002e0018833000621040018845064a21842dc85690aba002c14b845b1c360e2c08980030b5e20e4418884f106a20dc4168265079e009c07e80751aae0e343af445b864a030a005c00b026e115e00185b91926212c41a85e510760e2c089886910590c96718800a85c716d425a80030b5e16c4649884b108e20d424e87ec8187000c061883a835f000c427400b801606ae00188328017002c04dc0031081002e04d85b1001608340dc81bf0716386c09281af0552000c0d5884485530224130c3d900dd06ae001884f079e06aa0d7c125013617fc2d8800b041a06e40df838b1c3609840d782a58112214a130c09b0aba159428980030b5e20e442788431926216204dc00b1c7e0f9c001884101363744005820d0b6206e40df838b1c36069c15281af800621140d5c0031072211c41b882d040e009c1d2807901ab389c022400b8016026c6fe812512620354480409b813622c4432895681372194436400b8006002c0d58dfd013606bc42085690aba0a5c2d882a704c223cc44d82650f8509861a685690aba0a5c13088570a52099447d4261854e16bc2d887bf08ba14a446d8958835f000c420855d03561594289809b1bfa15a400582970b620a9c0d788f3113625346b182650f8106be04d81ab0187000c061409b835637f42b4855d00160a5c2d7890111d2224413281af069a33842d7809b0fa506be2b2855d1206144c34887dc8357000c419800b01ae21942b4855d052e000c2d785b1107220c44208c931269002e06b800b00062114061c529109d002e6e880c3035622dc4528083001638a20d5ce291ba2035c06183e9001606ac13081af11a2020c43b4261928a020c46641af854e11743f741ab9266020c464417b800620d4041884681af000c41d40c38186080c10088ee81873534480400b87d20f0403085f70bf217ec36986c10d5a185431486550016030c03380d1842608f2061c3e90006035c12f88330006210400180c31926034206bc2ff02f6235406b88a882f723bc06bc213029e33740c3400b8bee1b4c30a8901120a22ac485845d01ad000e2d8800304c2002c0d7821b05f20bf417f825f050e05ec1548d6503560f8431942a982f606bc192826082f709840d780030b62086c17e827505f216e42da831f05c609840d780030b62086c17e828704be0be417f8df90c660aa40d583e902f50b8e13081af000616c410d82fd050e37e40058d2d11960b8a0d7c261000616bc2d881af08ae03dc00b839f00da0f8417c82fd05fe097c0d541af84c2000c2d785b108ae03dc00a8d4308ae33ec13081af02f60aa60058d870a5236220d7c261000616bc2d8821f05f20bf417f825f030206ae2d785b1000603dc04687bd01f233ec00581ab1bea04ac46841ab9116048444f400b84c2002c0d781ab05520c9624b85d08553098400581af0356000c2d8821b05fa0a1c12f82f905fe37e42d782a90f7a03dc22d863301f202341f1886f040a05ea154c003001609840d7866b035506be130800300f601fc3168e5c8357002c00185af0b620aa422b80f7002e0e7c03683c107c60c94293400b84c2000c2d785b10c0e37e410d82f905fa0bfc12f82870016233c490860d0f7a03dc72e80f9011a3744437852902f5002e1308607000616c410d82fd050e09d417c8df90b7216d433f831f0b5e16c4005800301ee02343de80f904c2363c17e825f05f20bfc2dc85b50c6621bc08b8205035e06ac0bd871b0dfa37441f4804d096a1c646d0871c8017002c171854b11120fa41f38de88cff098430380030b62086c17e827505f216e42da867f063e116e2d785b1000603dc04680150f7a03e4130821b05fa0a1c31980670782342c030845b111519fe1308607000619ae2d8821b05fa09d400588ae8c0f09842b4855d0c0e183467d8e5d1c16391c18582928c1b01ec00588a48c0f098400185af0ad215742d8860703ee0be417e82ff04be)) (q (ReplayFast.packedGroup 6 0x246626789178cd6192248ac24304b1244e54e80fd1439191e3238db292231b14487c6451b6524362bc8dda921714cc0bb4909871a14b2482ca73142e03f453a44e989d215c2481c66b09991ab63568903154603fc52446ad920a2cb2136c245194909262bc824904b21ab41364907820203ec5204905951e040451e490381f603f45134901842a05640c948ff841e23da327c02f00a50aae0d686d50c9e0aaa47ec5b511f7057c0b0857091f307e46e048f782a2064a47ac8a3059a0142479c48f00c6102a478c14b0b95214e193885291df0f3433248eb810a074402948e98262239e15a80ee91cb11bc64848e387ce0d7246fc20d0471237663f858a91b712f426748d78aaa23562ee86ca91a707040d848d1803e0e9402140d98246025c06c46538d0a194a467c21700dd233610d81909197023c04b8a18919300d400d48c7898e23162c28570918704bc05280ca91530f7c45448c182620ad410b82f2907f0be4159883e917f079411fc08500a508de11f8065046d22f6172824b057122ee026811691730c7c45bc833096d22d625d84ce8d3b196434e48b38b8a1702458c09f01dd22be10b82fa915b113466848ab87d21532454c32f06b1229e1d78404914b18cc2ee85569147021c02946518ca233146dd489f81d211ba261c4c50986006a44ec41508d9226e0748899882a11ba44bc2c50b81225616185c09127054c0db48919bb21622447c217056a36ba446c3cf0cc9222e007817091130c9c715462b89ce19fc3154887827e20c40204885806205da440c02500ea21fc2f5c45f1a2a17aa43fc10100810b760fe830105b921ee0fe83011b820c7416e454987ba152243cc12f014a03ba43bc46918f521be03380650a9521b6108823890d713641a5837f084d21a607780f3015a11b2433c23910cb01b42044861826a031242dc0890471216622a84888a030f6c24744fb89f614042b8485788aa1242199c333066215c20f7c1e503dd2156044823c90a70dcc1ac484f81fa04fa426c3c70cc9212e09a806e9093136429148478d32211600a80b890870c442e048419a2a344241fc2f905f60b1c41b4601811e180241ec4730c5908d610982349077084c11c48398112102241bc24b196920d6185821104790ba6174806e9067084409c82a48fdf04e43f748319ac21872417c3e90db520b61f2835e8fdf087c64e47ed87ca0d723f1c3270f830f941ab47bf81fe02ca3dec34b003205da3afc3d906ad1c761b983568e3713c41af471987b2101a37ec4d90b46148a371c06500c60be20f3c1e903ce1702186c30d0b811b8600c834a8dbf199468846dd998205c236dc21f0a991b6634181408daf0c9c1af46d380c60bf2368cca302f11b262e9864283df0eec02941eb83de16fc0f546b9843e0be2341c6b90c3d156e341855a8d8304d406446bf89b205ca35ec0870772014a35dc5ef0d731814059432d865a0cac2b846b5805a07a41de80528d67087c17d46ad8c9a190a14ac09d01890a361468563052917661e585d88d530cbc65546a7806232da351c5b1197d117e08e845e8d430f14359469b8006324a34cc03102e11a4e1b48cae8d231b2435d46878d921a8231fc6d90c7d19e636c86788c771b6431d400d8d820032302c6c10c0919963688cee8b971b442e546638cca198a325c6650c95190633286408c63199431846858d361a62341c69b0d0919ce34d86728cff1ad4354467b8d6a19ea338c6b50ce119ae35a86a28ba71b8c2e946598dc61a9a32bc6590d05195635686868c431ab431045cf8da6173a2d9c6e10b65194e36f85b28c7f1b5c2d946338dba16ca316c6db0b65156e35f855a8c571af42ad45d38d72156a006c5d30019173e2e7800c8b97172c0064629854e049410182dc8c13025c30445d18236174230ac58119ad0aee2d882ba88df16bc23744718b5e11c2236c5af08d90b062d882c0857b16c415e42b98b620ae2309c32f19411836001884a8c17000c42446078006211a301c003108517fe00188368bf7000c41845f9800620ba2fac003105917c62f186d30c0602ca2f2c5310b81174604880fb01b1173632486b50c7d153e032854c8a4f04941328e12863b1a4c32b4315863a16f418a45258186002c2d88211061637c417c409b8da2184a005c00b0185018603b81c7004e0102005c0031082000c422809b0a4a37e431585b50b720c6c0058cfb000620f46b48831106a04a41808527105e023c2a7813310960f3403085f50bf21b44360861b0c16051405f825f090217322a7c0030b5e1ef407c813f0c421ab42fd806107820f34248884a8a4f000c41d883d0b7216dc6d4882d03e2070c3d34525801633ec2b4855d052e16d42dc809b06360a6a22fc08f017d115e0f98267810a08f204dc09b000621141338457109d116609982a488af000c6fc852687170bfc170426784ce09a20bdc5b11bf5030e001883e8137026c0058cfb0ad2157414b80c281ab05ac64040c399f6000c2d78839108a20d44188207023e0994061884f079e14a441d8dad1c360e2c0df8837105a01d401380d5071a1f4a061c0030b62084c6e8884702f60f0c03085f90d8218a406181870292053c0de883a8187084c66e400b801637e40618dfd043a151c27988ba84cf083c27985468187000c42085b50b72099c18d800b1bf216c40618917119a) (ReplayFast.packedGroup 6 0x330c735c2750571396672c8470915f32d445782ba9cd308b42aa4e678a7220a23d2c22f0f4939961f083989cc708740c848c589822312730c5b30c96095c2ac88909cbf08ac0e4426b848615e41354df3897e14e46f94e5d9ca20ae2297c4bf0a7214ba72cc3e1091d395e16381109cab394415d4e53888a1cc2728c25104a6006a727c4c502c535e623c8d788e1b383c386446189021182663c087081931ce10681b687570b1c1d58415113603a4406c47107c2331c247467b8b620944262857087570eac1a28e210e860d1436a868918e60e3439e46338a2a16aa1d5c81f068a0d047108819101a18cc1c6867b07e20eaa726c5770b15392e2b0841f0b492526172824b129139260b382568d631ac4363858a9c8f0634721c50f0a1639061f38356998f01a409c8cc69c53160c12582c71c5136866d0863c9c7f059c6f04e3d8af22242714c2bb057203840728e289c6f16c400d82511aad38b62e288949bd322f41728de89c570ca41ce4e2999862522713c585099215c2711ccc305713886710847308f2205a710c81908ea207a70fcbe1033e27c263fcc7f0b1138766688e1b865217ce019834a808b17cc0224e19922a02c46684e179c2e206423e878a9c2f11e423d87829c2716c412585830ae138466628de08cbb19742c54e0b84960b0246ec8dd1281329e65389409c0b192c2ac82569bfb28a46fcc437146137d612588bd05ca160c14c8cc3051d37ce1a984450b121b2c33f84e48ba7090c2be85d2922f245c12e4df1849625862c282928b1b25842c649578b62255a6f4ccc31aed37861218256866f0cd419b4d1b9a3616ca6efc2c304960b9415d4dd987c6144a12dc91704b537561eb83989ba316c412588c69b970cbc1ef83989b93092c17882b892c3090c4b04dc7888a1cca6dfc5810a2536f609e87449b7331e42138329016a006a6dbc329003536d616488b29b63027c05c4daf8486096a6d6c5c30b8105860b0815309b936ae09780a501e136a628a84c11b4526c62d189b09b4716042844da1998a09726cfc64304ad366e00981769b3308cc0fa4d978a26142c28c83569b2b37642c7493988fa24e2435c03510d5210603d88409a5302046944d9380f60502479c3db11e5176603f85d88f7f02443df4953824e254a43fc02510fd36361018e109b0308146c04d6982b635a26afc0351abd151e1078546891b04cc2464d89826635026a5c0851a9534860128d2094eb029453a46b382721aca47ac08711e907be04381ee9b0f16bc2d880f5002e03cc035839f0262002a234c13308d121de0998876990708546414d8586520e626c1c06500ce06dc00c83989afb0fa410c806e9af70f944444d7987e612926bbc24b051d35c60b584ce9adb083c0cb4d6b802a003c0bb4d6984e206526b2c1510329358e2b6850e9a17155c46a858e98b3021c02a494d829e2532407c539101d1a8e65a81cf0d451a4e62c8a0d0d26284262ccd0b18b111a605684689abf073c26c815302e9356609988b09aaf15c41968d558992006a6a9c2fd05f60b0c65a4d2589e22922661c1591985075626c803502ea148c0ea81d90b3a17025c4cb89033e3492420c123108218222a3c4f3032d12361f0846b091915162a2806d0a8d353610781929a9707444414d29820234a2329c4d70a4512a632984a89a9312ac42c4d4188d603c269fc40d1a7312bc2e048f9836218e447c4887820201d44434661860a12a434286609a6715842b782969a5f0ebc2044d2d99a23242694c1c7008122360ff888c9a4b06745cd4d21820201d402147bf804a1efa68fc0b30c0a185a68ec561084d292e012807514953376365858e90870fc44bc43138626210a339c5a319b90dae339836a9a37192c12e42598b16334c12c4d118b8e12ca687c365188534361b48c389a170d9c1b28c649a0f05b467dc25d19ef245c2684cf586222152678c11d028926ee0e181c7137527660e289d899df347c06b4ce1833a2eaa66ec3610a45316662a836918b1335e26084dc995732ac4eb46738ce61b32597c4d911091446322825c8a1b14442af850c949704046584a3f947e2cbc07f8a4a947f040407d8a3e997f135c2e04993868a148a4b4c32307212586362864504ad257e4af896912ba03f44b3495f92be258407f899292bf040407d895e996f135c1a54cb18d76010a497c583053224ba5e9c22f06092bfe2178afe97132e240d08bd293cf066c0ce89e6995f245c12b48978b62225a655c19b13d1328616688ba8d2f331434b4c9d941a2fd40ce8bc29927067c0ce8b98990f06745064c818982143a63dc19f18150b7608f82dc965b15ac2b781629547092c550c2c5057529d609780c494930f9c1ac4a4196ce067c5b14a3d842a256e0e982388a9f019c2a7446988d203da4acccd90321255e16385c092a7117406f4337866e15c24a8c0a1002202e24a7c3290066006a4a6c201030d252e019834b084a0e0a4a4c0c5052d22f616188bc928f1a7c26648958b6222524a2c5c71961250e2c1851f0b49250625e84cc927f15642c5493d8b7e16ec18d493b8d5e155a49cc03f126f18cc33d83ac8a5b14e425f852c926b00bc02b4933979e2f7c2948be892631604497c5c50b4d24ae3168cc504ad249622685a8924705a4268492187e2154a48fc2cb022524765508a8d01fa289248dc5330b81))) (q (q (ReplayFast.packedGroup 6 0x1c2a3a6c3070e0332ec57a4655807a171c07e8105084a12cc07c88951ab206ac4a28033020215dc32a87011332070c0e389971c4a2652380c1ab0e011cce19183cb06a9195632a879c8e030c4c4cd46559ace36ea01ec5c701fa041421284b301f222546ac81ab128a0bfc249803c8893007c01c403d884a00cc07e80f900ea02e400a809d06561eac3808449068a00f432a81790e66179c0b6803913290cae03a89a515f2007c08e8d75028904163a68427089610fc0828d9506552046031806b08111d3603a810101fa03e401d85c705fe124c20f8419096621dc4b3801f0072179c3108cf1028a241408c80c486571c1c08080fd01f2171c408844d199e12cc2138ecd065621dc3af8a9114e610bc54b473b87ae3612383c5c7096e112c2268ed51022171c25b844b089a109439d85bf096a35ec08080fd01f200ec76981330e0e14cc29a8ed08e0f171c25b844d1daa04143838345194e1d3239dc1010bf2171c44a85c1128a2a32383c73b007e1c1a72dc36514f12a362e384b7096a35ec54680f9007604cc079846b077e3b223d5c7ab007e2022546c10101fa01d401d82ff15222a5454683c506220c1c54586ad03fa047c22d8e5b1d460b8276ac5c7096e10fc76a4ed19da203bc763c00f1d8d3b560828d949da72a4454a836512cd3b4609985c70a6614d4769834b002e3b42769c1330b8e003c768c0f1090a3a6c04582e906353b3e09980ee9d9b04dc0644ecb806a006c19e81789d931c2401f873c9d8b023c7624ec7802e0d2a5a0c019002e2d02762c11d02020094341c683028921ce08e8873017d3b0e2e184b69b8b13046e24ec182b208540c84ebf832e01a40644ebd87be0cbc1af43a98752073275dc72b0e9204f437d4eb9842619b464b4eb788e211bc1948e64969708740cb4a6994d22dbc568c10101fa2b446ac8b4a9d6b08842ab4179806a05e21b5c36b0b113ace2718c3e9d6314d411b4eaf99b20652756c4f910a53a3e010809101f601ec06d8e8f007139e66b4835f1cf2006413e81949d570dbc3f14ea98122046c06d4ea7893604846c945eb8bd6348221ecbe304ca30c2209c08f082610f2707c2c70575034e0698e0e855b09141564ea580f604fc6bacd7500713a8e12f829c9d4315b42af82929d3f273c27189ec9a5300946944e9d8b8e12d243fc07510fd298e2998a629a0716c468141d586fa075243dc11f10f53a6e119823100dd3a6623a862c9d2f11d44484e9583ea07cc11881bc9b3301246cc4e93805e00cc0874e9184f215c2747cd270bc5140e28185709d1b0b2c08b4e5782720be2601c5850a1d2e762c28c791c512e5620a841901ed2e4672b801a94c713140b784dc82c305840de41c997b606744f541ad835a07222fac32519fe17d252fc5bd022d29465288b9d03862e4252aca551806298c0e28ba094ab29540e081c714bd295652a81c317293a2e192800b19de17fa744c20d037138062e08e01022539d60318e7499ff33fc38481c301ad222e00a888a9b1f044c08b8d03013e363c0198e879b6e002a677ccf919dd340e00c80150b5e03dc681806b1d0b17b40054335866a0e5a430c29310c20a3a741c9f31822067c5f14e818436064a73ec41d01ce39f473fce6508e139f623780e70035395e05a80e51cad394e2c28e2999ee15c2649c021007131be63789bf19262e1a221c4431ca5388e0b38db29c230a4c6fac0a90ae133de1268df48d7b00bc35e4c6f99ee31ba6fac24f0035368610e81929aef2f944fa819f182535565f18bad033a27ca67bc1a10336273a66ec9f7182a332e0cf8be6995f31e400d80b5084d31de02683be98df2f4464989de9683095419649558142028c2b84947854e2d02288c5110d5d0ba617382e892070f941c148f9884a045a41bc57911b90eae25e816b0755207e0748470901b3044621855118991ff6032806305f51f4e2c2850a8f6714e44aa47a78b02170c2288cd487f710041fd806e8397072c3d346d582da096e12d88da8da30cec00d46c9898e35521d5c3ab099d072e0e580d5897a15dc06a41cb83961d4a232c68908c9190601a86d0875719ac66e422d83f223e20e5c22d03960eac41343038496388c6bb422d901a08b46fa84bd0396207c32087b6845b072c40686c91c520b443ff87b7045a12f418189470cb51b263db881f097a19063eb816d048610442bf86c91bc1072e1d5874f039637d4406864108e61ecc65787d28d23240c3244641897a18b434884110c821c52348c7b30fa605b47084641848615fc34841cb901a0eac0e586411042118440d4641839620343fe8c770c8211843d8464188e60b1c2d986d50c82192c344846102da383c6378de1019a069c41b87d098ef20343a147fd8ff611843fe44a987e612a20e5c1cb019a203463b84730e8531de36a86891c1e1d0a0e5c3ab0e9e072c72b80b10482203419f8ca508e61ff463b87b28397072c3d3c3ab0e9d072e16382bb196a044c01d8e5701620b440d3880d03961ecc66587a6839705b46d081ca913f05ac67b480d882a03a4163880d113d33de67b8de098ef05b439783f518ee1abc73dc69f11b532be121816d0d6f32bc46d457d8d6e155a273c4bf0afa14e40c284e688c310442304e7986660d7a73bc21d12b137ce2bb8df29ceb01ac2034e73845e342a738c3d7073539be1158d0a9cdb) (ReplayFast.packedGroup 6 0x2a0c04b80db08aa324438384ab12fe25be1b38aee911b00f40d5836100763a3438088990ca632443838788909711744bb470795e211745734701895604dc21384190189194e17f8075007a124c08d81430c3a358430d85f90b8e12cc44c844d1922194c4be8ad715ca007c1e580410cca06fc082465385fe01d408d81430c3617e41e8866503ee194c4b982070416080c4b6898112de056427981928ca7324417f80750236050c30d868d0c3a358400f8041037e0414569862388ba120a082c1f703fa081c10186230ca60c6c55a81051579188e42d831483570d846f685f900ea171c17f849312ce2a4400f8367152e2a6c2558a9902420f440a1861d0c3635843328041037e26343608a8f0c46081c1018319150e2a24082c2c3190500f62e380f901fa0404383803d06c21c046f6884b020a195454b8367152104164258707007a0d843808ded035603e407e81050202171c20f84ab111a2a4454c8a9b0d82263621b8a728d8304d436080c504ee0a1c141828b05d6003c00b8e1107f6134c1a5490582420474540488d81f203f4082810110d729d41b08ded120a2654098888d08da0ebc1eb8329069a21ac4c6499595e210dc570498d931a10dc56181a1155d263656481a115612416098836115062234236873b875e1cea446c0f301e222540078017076e32da425c707007a0d843808ded01f203f408085c712ea259c53a89650caa12ac3cec43712f91c2e22a80f08e0306ac07c80fd020a00f41b087070b8e0bfc21284b307b60d3438082c3112a0b9c18f86738656027c6e7432b99fa0d841db83db006601d42498673023a051430d870b1bd60caa385c3b707b6266439d854b134222344d447018b8e1c1c01e80f901fa06ac21284b31ab21c041838eab0e16266a0bcc4d902f11c2e07e870b06ce2d1a380c5c7084a12cc07c8d590e0e00f41b080fd020a06ac1ed834d0066170418f83b719fa19cc6f6832b133e10bc4d2432b80660d84195870106ce135c3ce834b00322cba195cb3f0656067c69a8b3c8ce70d8416f8327196e2bea1a6c309017506ae01e87070b8e06ac18c82c3069a109425980f9084a00cc1b08ded017203e46ac80fd013a0b7c5a380f9007610bc534434d8e0e06ac18a80890b8e0c64164803d06c2040407e807500760bfc2498ded069a259c3568a9106ce047c54b81450956186c54c83d10cca07dc11c434d81f2171c1a68655896621dc213434d94ea1c1c01e83611bda04040d585c706320b0c164831501f20bfc20f84ab1d120d3432a80ef01ea11b41d788108cab0d8403a8493001e005c1a583af10d204640a2861b159a19541a8866504062afa32acad7086e29da1a6c0f90e0e00f41b081ab062a171c18c82c309560d141a6881110d10d3604483d7081106ae07c80fd020a00f41b087070b8e124c1a684b3083e109432a867306220c4c0d583b700da01ac1eb846d10d203c400a800f002e02ac1a582b90a6606da339c5c7069a12cc2498707007a107c21283611bda195407c810105fe0c6c161867315b22b8408f807515e22b2c1e8874d83fa3422339c74d0ce51eae138827d0f3f13b42b8474d868a0d84408873b10d1195607c80fd020a040403a803b1532239435686551525194e32983128cab048417f81450c3623bc311c1fd040e080c5458a871512022451e8312869b00f41b08707020203f407c84ab069a109c6f688771522259c1b38a96869b171c383803d06c203e407e810507b606ac18d82c31ab203e42e38707007a0d8407e810507b606ac18d8033059216fc25582ff092619543a6834d0172222c26e86230982122a1a6c49305fe03e407e803d0e0e12ac2e38361020a0f6c0d586550e9a0d34383803d06c203f426c833d0ebe0caa1a6c033069a1c0426c862301711e764d28b4303422ce2311c09d0c451d3601983610e2f0d2c00b80b88cab00cc2e38707007a0d8407c80fd020a0f6c0d5831b05920bfc19d83450caa02e2380cb5106ce269a32ac4ab06c2124c00a809d02f21d7c311c07505be04740a28621065610bc1a88b4d168607f422d432b933e2cd40d08b3e85bf260c57c836715ed06ae18880ba820b361c0d540bb8b820edc41c403d807a16fc38385c7020a1094259842301fa02ec16f831b063e33f4311832b06fa2bea195c139076e0f6c248832b1c3a11c2311c105006603e46d842df892601d40828033084a02ec383803d076e16fc2e384b307b603f407c808908120ce416f84490bce36c417f8621028a047c311830b0e01188e32a8af285bf171c259849305be0c2c6d8899a85bf0bfc31182df1ab232ec4c142df85420b7c0998e548c4726744c680a501710b7e08f81450c460c7416f81f7054902ee3838105084a00cc07c82ff092636c405d432b8a661eaa05dc11d017603f403a832b028a187c6b78449085e267c124c36f1bd900f638385c7020a1094259803301fa03e403a82ff092622546ac81ab0b8200f41b7871706560924678861f1ade1124217899e8e2f03e465d4655826e0bfc3108145023e1e7c5a282eb1095092617f80fd01f201d44c184490bce18840a2811f0e9a2bca01ec03d0b8e01d407e8105084a12cc07c88951ab206ac4a285c10e0e00cc08082ff0926195422485e70c42051408c811f023a1d341248b448e1703e456842498f561c5c1fd824905d6)) (q (ReplayFast.packedGroup 6 0x1d22370c585052d196632c86428db3086c4ac46c1851e0a4c09a8e1101891ac62388d5908d91a0e2b885130ca733643294673938a0d9c5da465580221b82329c21b05020642311c53309b917e61f885568aff10e465589ca887310e40cf819d174910e65c781a117b10e9e1d38bbb07922ed21d3c3c507a62f121c8c07d03f2116a1c6c5bf02250e2600c8011058e39721c3c15111090d462d785c0869b023c08e86d8865700b445142fd9d0a0ca4005410587d2364205dc2fd01760412051c09f014611ba17ec10102090ba608080fb14710b9e10c81bc85bf0f641ae41ab976230540cd8be6835306a45144147828e287a0d4caa501fa2a420a3ca8701fa2a7a082ca4701f628ea05dc0ff165502663588556812f05ac0b3879480c301d40808d211062051a023c19f14b900f61db8536804f06a42e38099084a12dc25983db007a01d401d82ff0926051c30f861d0c3635bc6b082df069a0d441c382e9017622546ac802700c2011c00583251a4633fa023c0970176171c4a28075007a02640d482ff0926051c30f861d1ac20b7c1a68351070e0ba421284b709660f6c30d8d6f112a35640138061084611c4019884700ea011c08283a10355041601d8104808f011c0208757003e0e344e141ab8086007c4dd89bc820b1bc43728a51071a1bba06cc197032609f466c4097817625142e3809905d2225401980b9002a06ea030c5c7084a12dc044889509660f6c0588409068a1ba437a824504b5009e44a802700860e8441c8027008206fc030832b01b204144cc89e313c2320c04b832311e2273206cc1c5037e059401d81ab190629541b38bfe81770ba41c38351069a0b7c17f8493007a01d40a3861d1ac2349c0d485c70132109425b84b307b616dc2df83b701760c7c18d838905420b94173839105fa018419580d90ce50cae58b898906ce2c5217ec3b700660a84693842505fa223c19580d9161226141b38b04872300cc26d87bc85fb00ec0f583910696135c17e875a872300ec0f5833d0a6d0e262e38425096612dc2118d5908e20e2217ec03b05fa29521c4c3b707b60b8c20442fd93960d9c5dc42e98b8e026421284b3016a00ec48f84b7069a0f6c165813319c602ec700893d076e00cc174853308120d2c032801905fa07ac15a81bc85fb006448542e98b8e026421284b3016a00ec48f84b7069a0f6c165813319c602ec700893d063e108c16f82fd103e0b8c17442fd876e0f6c17e806508110bf61db82fd0a6e09e413784d50ae10e1e1a685c7013210946f684b686a31cd41a6c2ff092600f403a81470c3e35bc0d485c70132109425b836106fa0dbc2248991142210bc50142df8b8e0264212873b096d0aae6518884835711240ce8b8906ce2f5a0d4c0990b8e10940a1ce4509650416013806113b2010206dc3e108d60e6a04cc075007a00ec7468099004a124c17f8ec5020a050c2e381470df2187c30e86051ac202cc3df8041012606a422580db0dd906a625b84b30caa1c044c141438b8e0bfc249844d199e12cc32a8ecd1306046c0488682820b124c17f807501323b14012803b1d1a00f42e381470c3e18746b786051ac2112405987bf00820d8404980db0df211347618ccf096619546f68ecd05bd036e22285770b12334c7244099807a171c04c84b70896113406d81050b8e12d425b8d7b00763a3400f81ab00ea0bfc24981430c3a35840d480408357046c08e8ed314ea396c53e41a98b8e12d425b8d7b087e1be42bb85890d8a1a7c32289230dea06a426b8aed06ca2b820d4c8951b761ba2082c03d0132171c25b844b089a036c4bf803b1d1a210c4c986ee81b700ec746877a813300ec746803d0b8e026406d801f020a06a408d8121120a29d454c41a98b8e01d401e803b1d1a026406d801f020a12cc225844d0ef210fc17f83ed0926050c30e8d611cde0102082c2ff020a171c25587010caa29cc08d8ea4820b047475240db81b612ac380897b12ea0dbc37640db896625f4225841f1bda25d421b896514ea259c44c88e510961dd204cc03b1d1a00f42e38493013229d432a843f089a107c25580db120a04143ce8964820b036c00f807505fe050c30e861b1ac201040df8a7506c237b42fc807506a221ac33281a9086e26540828ad6835329dc0828a8281b729d41b08ded07da29e456f86f908720daa04cc3611bda01d401d8e8d007a0bfc24981ab0236050c30f861d0c36349c6b0868d013225d400f80430082036c44c8adf19222b6c1e6862281b706fc1d0811b09560f6c380842719a229e419a80d9012e2b6c37882a107120e1c0068665029206a40fb81b51581026617f8075007a124c0d5811b028618746b086751a4e194c168834d013212ac380897a813322644be8c9107a225dc191845d01b603741c8800101320e9c1558040869b194c17f8075007a124c0d5811b0286186c346861d1ac2349c1b085f900763a342e3801f00860d342598899089a32442bf88410d8204d438380c5011a036a420c11b150229ec1e886228aff0d9c08d80971082036c2bf8e970df10d3603a803d05fe124c0a1861d1ac2007c020836706c217e42e384ab07b60d341158ac68ca70bfc03a803d092606ac08d81430c3a349c30d8361111a25cc32984ab19a232444bd836715aa2b8c53f83cb01b2210416d866492f725ec217896492e7) (q (ReplayFast.packedGroup 6 0x6fc0ba8a1d02d21fca31bc00d011a18dc6ad86191a26037c1e983cf08aa28a465e8a2a932706f455081b68a07264c281450789fe141c2b8492382320322351c0150325140e00a8190801b00340fb8015032200342818a3504162952281c00d03ee005449144fd89fa140a2a5c49114610abe5508cc3058100360fb8a1f041228d42a58a1f040228840fb8015037a082451a83e314560f9c514832307d228c41008a2103f6288c1038a27011a005c00782a11ca20ad41578a1912a6185c3518a1d02960034011895c94f300644bbc35b0ebf0dcc519466f86ee1d7a28ec51d146518461e483d3145a098e1548a28801304a41ba86110bb617846b786671a2a02fc0048a79146a098c51483c50d4226ec26f89768bb70dd4428832d00720d841b28a290bb628ca308c12906ea00140008023017e28743088d4511fe19bc26f86a11452141451a8a798792082c6a849a98bc21994328ca270252285c0928650927b0464062491389e23af238ec2131b391bf603d80388c531cec515460f8c1e048450d460f840a0f4c30783751b82175c08c8437142e18a450f893d0191183e08c8851086e285c06280c9049e02a44d488c51ad628721eac4df07aa287c1078d6d047a08e416489130a66147414c8a2487ab137c2718a3507d2325a08cca33023228a4035838b864e1c721bac07f12b905761bc8a328233046450b8137146205742158a2f06fe28ca0aec15d143e25741ba819d143a289437e8a3286eb046450b8137146210ac517411986ea28b41e2815d143e046450d8083086e28c409c8133144e232c1038d1886eb2574519837d06ea37b4514437586ea289c09c8a31026a10dc50b43759466057450f811900d6018c034820706ea285c09b8a31143601ec3078a2314f20f5430d838a87ab0464477866514560f541e88a3514520ddc1978d2494f30bfc42a460f82ba149e0cf8a1e87170514249849b081a0e04517437582ba287c035806300d221441c58527143204cc0cf8a31033a288c2168437144a287442d8cf5145e28a40f083751a7d0e2e0ae8a1f04ca081c08c80690c1e0c740cf8a230716215253bc8fb037929ce1d78e7494d301f44ae4a55931a289a520c4f903250576034895d148223dc0cb8a1d1352285c512827502b92906519895d0232018c03484f309f213dc51a8a2907a6290450b8135025e289c50c8a1b041601ec6898d5b14aa06447608149144236340df822b0472288a52ac851031a26a414280c111922872520ca3309f228ec518813902bb057450d4a3b886e28a2491ca3b032517f61ba861282bb28cc4ae807b144e046403488510bfa097c28b81911d82065c50e815d02b6288427c84f709e615c45148a3507a626ec6b788750cd30d9c20f8a2e8bfb28cc4ae807b144e01ac4288a250bfa28d43348a2909f239e2334c11904160f4c21b8a310266232c65645cf92ba145c0d08a1c839f073c11c40bd82a2287450b8923043610dc51881390292137c2e78669145602f451680890342288a334c18d02b2056c10d813905c611ac6a945cf943a285c21b8a31029201bc1ed83e1145a28ac4ae80bd8646008c66f85d90cd202f42e7492382b228840a88a1d0032081451a8a410fde28c421b8a290a0a248a520c205146a07e45118a3b1481032e09a80ca939b07f41058a23146a02241ee88e08c53083c47f81971352287216ec3010cca186c6e0831d04be09ec16e8629142e0a8450c8cad12ca02344e64a51823a047c523ca17148b0a1c5134a43814e37d2520c089145a29044ae819d143e01945228a291486064a522ca1b12ba04740448a2d00e20d9421b8875146217846b7866513760814513882f1469290e00c806706bd29061e183c5147f28ac75e8a288d670c2c3594a3d886e267251dc4f3146528e65168a1186ee28ca4f1c1cf046d276615089cd81f203ba4e1c11f03fa19924ddc2031aa1260e1ee898293530674512827b143d232619688c88ca329d450c41278256049c3288a16934b1544511454782b2054416281f30a6a07ac510818b0032151c51680891baa01bc51583dd133f14a451a454782b2005450d81bf144206341508149078a020c2a38a35040a267a2a3c15902a207ac0c68547146526861858a24933f06c46ad8d13023a26760658a169333154451a49978aa228b24cac36512b9264e13d8a24931b09d451249838956123a4c0c19f12b925f63098a2a92f70b1c08b497792022882328c8c314310ab632882ac89df077c35e44e989de13a24bac3731a4901261668049022d2476251849916b502ee05d891c92e720043fa82d30fb9259e38a8de70e55259603d813e857f0b1415f493d84be3602491c3e706bd244e48088ff03e5198623d866092172ec45f3819d13ed0afe15f81310571011e532804712c5241652089b891e302ac07744a988f212a2472c44b084d228628b81ea911f16f430a488d8a6a3232284c5630ada1422435c9131509212e5218b2701fe2a72423c5331289118e2088462908703fc52241a9947e06a2420c5631ac520c607e8140903f11f431f47bf88e23b3c236479d98fe25023cac2c50f2a06cc72e4795803603b472a439387261214236476988f211f43b4478d83e61de604280508e0f05ac3c647018af2359c6f046f981d2377a266cd0509991bc61dc885c8ddf04e425946e99142) (ReplayFast.packedGroup 6 0x2684513812d1b820c740c282e084c7046406f8a3509c6098a151c4df1466083c47f89011ada0a8c516885504720b240f985330a3e14741c08cce8547137c51989011442151451a82a31452257430783d514610a8e1078168845b33640c941cf944628740bfc20d039d04ae0778a18824f28d41f18a2b07d228c44ca832302920dd41e0800d023205f40a88159143a28840fc81c1024e35441168d4f06aa14ac51e8435086210dc3158a1705462912093c127025604b45234169946629e45204009944a05a4511820f14a201ec12f811904f6002450b8a2d02fe351c4658459055237f20bfc08902320f0447041698406294403d800d023206845128a33143a0b740a883c1006a36dc7568a2b079628a20aecd6d011228b40a7ca250013097c13d827504fa09c450b8009144d037e0a7895d01be288c51983dd0a4e01942a0414f81be288c1ee8119033208740374125864e25d206fca3307ba2144044821306fa1024512808910aa0c4c29a82388193003449e40ad824223ba02ec0890e39016608c805904260a9202cca1b12ba288c056805900ba0f040cf8a1f0192289c18080df04be049424984ab10e605142a680010c3e14142798d6f145225bc37e41258782046424740df92ba02b42e740c992ba067c50f83c10232123c2558a2f105e14142178a28815b0874293400d8232005c0ae8a2901be286400683c107a60f441e583c5146a28c45158a2d08d60e5c246814f07f500360928a3102ba28a40648a17023210bc517800d06ea29a40b48a2d144601b42558213041a122451a82a7144100360648a170c6e02b450f839f144e003410887f2801b02b450f82c1144a097c1cf8a2701be286400681191a26356c0bf898114460c2c46082f314420a840d881bf046d0e7e0648a17015a287c006808d1a310b06064839f142d02b60928a31015a0854510821d146a0a9c036811909210a9e06f8a1908d614a451540ad81be28640568017001e005442881910326394c2768a3282d30464038837500de0f6c51641258192285c0ae8a3a81bf037c1538a2281bf037c51a8125143e032450b812302ba28a4006808d0232084c0b482c100de022451683c5144a10dc6568a3104be09943598a268583037c51a80c9142e057451483e91bf10a9e09281999302287a06fc125143e032450b819901be288c53484fb12ba09943908a2681bf0664036815d1452049450f80c9142e048c0468119041a08445108a27054e099421b842f1b0213ec5188a2f0c4e0dd46938a2d1a92037a0ccc199024a287c3f980c9142e049450f84fb144a099451382c102321e7a27dc15d14520f4c0648a1702460e7e006808d19590b060ae8a2907a6032450b8123001a023412f8cad0333057451480c9142e0464038837500de28b41ed8df8824b0054160812514d235345114125819a0b040cc8015073e085410d820f1442289c51181250a950e7e16086a28333057451480c9002a04641e083d307a228d4518821d033201bc12780af083a0b8a160c0150582086c4c68190858313ec51984ed002e003c00a88510582288c5ce8ddc8583289c51984f3146a0b040ae8a2907a6152c510839f0542378a2a5c2a7073f21ec50d42c182ba28a451a83d30192285c091800d011a005c00a811904be0b045118a6903223b04689806d1442349c15380df08aa0e7c51589530a95248e05580ad0a0d18de08e8a1a82bb032450b815d0c6e287c5128265144e257412f81190e422604511879f86160bea390c211033e288a31bc63709f228ca31bc01706be032450b83e51462005c216835b06e228ba0aec0c9142e005c31b83e5146210b4517872102ba0d6a390c63707ca28c40648a17078204ac1ec8a2d06ea00346e085d709be257451984f9143e25340ce8a21033e28746af8a228c6f005c3af83568583083c00a892c824b097c0ca40c98192049451a814f843a287c10987f2824b049405480a7001a214431b82c112ba28cc0a78ca91451053e1e9814f1a250b06064879f1446083c50f80a514320844513820d14420a9c05382c1124628a4271872092470324036801706bd18de0528a1901921e7c5118211144e083451082a7024a01b404680171a4e037c29486368f3f260450f8a2504f6248a281c4f70f3d04960528125143109de22a839e824b046c50d40c98232049403780c9144e140c50f89811446289413b830b0ff913ee4ae814f80f6286a092c0670192289c2818a1f1302288c4d0823c8193029450c80a7011a005416880c9024a186427d83e907c628c45158953054e053a27dc0c90152029c42884fb09d228ca31bc455073e28aa27dc54d019104960648169014a286409280a9014e0034428845b0c6e0f141e18a29145613ec75e4637802e029c05480c9014a2864092800d0a06287c0b4845b023218dc5188a2d054a1fce4c08a228c6f21441e383d1145213ec51c8a4882d30464038837500de0f7451640c9814a0b440538015023228d4064807106ea01bc51683d7145614a40a7c9931441032651a80c9014a286400681250a06287c0a78dc10bae005c0b484e312ee28a20b4c2d10a06287c05380a5002a04644c98a2119d625320a7c3d3079e28fa064c119029e1614064414f946a029450c812505a2140c50f80a9014e003c00a88510ae213044c98a210582053c15386371b1a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1c743b847218fd211ec3b2471d85a61d8a38dcc2f1812154461a46b7848a05ac35b4203840e080c5e747198ac615a42b78a768197029c06546f18ada158c2b4856f11f6378c173850a8afb046c2be41c7849e071a36dc11b1d1d1ace09c89828c4f005431346a385963662308c5b10c2119a61e58968846b022411a45f59a4617d2330c0730891194607d8ea88c7304bc6794637810e1bc20eac15303a918ae1648e948c5316046cb4627801e39f2308c5b91b1d183e2d88e8a8c1316c467745eb849a389a2edc6131bda0efa1b7c36f0e31173e0188ccc8afb01d441841c3838635ca2a9c02f06520ed41a5430f8262233a184c309061e170210cc219112512c622685c30961152e05b80b50d91151e10d81968a830c9c695452b8aea2242293c13d0cc114760e5853512ad13ee2c08da91902335c10e851689131b5c1c1445980c6123a21ac18d02c510c6226842681531134062809d0152109a0aec5c7059622e40ae43e391ae162a1eac73b11390f3e29a889687930f7420643c1899206f21cfc91711690e2e1488293043608b21c0c4d70a3d0dd62268cb8866711e41f988a4863b04f42be42e1822e043c1638b9485bb2acc5ae8a5916162ef45e183a50bd50b061c08404855304740a042a7848a1ada152c4f3169503d607780f5026611b2151c33306ad09f62e3889484c70b4c3fb4261822600ac0884239806200b408a418183021b6c15c421580560142109cebb16dd08360b5891904b90826104820d135e06745af420d8342066c4d6420996ae26ac0cf8b5484030fcc2a941fb97f62f340ce8a14839f073c5ae8bcb093a2f0a0e7c1cf03f606745b1849d17f107ee4dc849d1425073e6438bf4838f377c45e82e5014a240414b41c5859a04420e0c017002602e2004c00914ca29640e08a60833316ec2df8316830f319c2a88c2882d315842b7829082bb171c1658318829f14d4204412d87ca02f2093c5390aa504660d0836c81931a7c4a040bd8272123a02fc087009d016629a8c76804715b42af828e801b0b2c18d4009801230140e28ba48013071c0e18b96800f020c4264005810a074446f4001800225740028a1f03f6081c100819d1446289c5108a1d144a0c2c4f140058002017c4ae8119000a289c0fe89cd144628b40a780228003000402c80090116001c515800d024d001e0648a17079e0f34003405980020034514800900ce019408c80890c2228b451a83c314560cbc38d8a32801b032450b83c507a60f445168007946a01645184001800e000450f8005931a0324004806512ba06440cb8a3309f202f451440018192285c004807100ce25740cf8a23146602245168a1b023a19946a885e11a9e00340028001195a0614350838b14510036004807100ce257401c836906ca28bc4448a28800f032450b800900e2019c4ae8a27025204b45118089145a003450f8265000e28ca006c12d14460034513802392ba373450e8023001205740648a17011228b409480711bba3b04519815b144213dc4dd8d6f0bb504b6006895d0342067c0968a1d02a2287a096c00900ca25740cf8191143d0036513812d143e097c0648a170252002403886651aa2186c6a281690192285c094800900e225740068119145a022450d8a230c120c0443d8a1913b225920b4c00907da05a4045417f82a223220b4c14f12b904b612f80c9142e289c094800900e2019c4ae819f1466288c0448a2d000f19946a88cad0bc235fc00080070072061c1b284df04c504ae1b08612824f28a4508861281bf0f5c10440d189563262004c00903320024068821d146a265c31480d1042a288410e899e81a30024534895d023221440688a2d1a6228ac0938a2907960c8c0d08a3301be28745128a3511ee34d428b827b04e209f40ff84df09da289c50b8571025235446a7866906a9049e0688a2d02320982068ca3300120344279899881a304ac5148009044204644d28193024e01ba004ca23146600240688a1f041e04ae27c816881a303445168a230232073c09583c902fd04ae511812d0256288410080d1145a0dd41068d511afe253412f81cf001a046403782110426289a106ca25144620d432841cf82562884511800907be0f9c4cf8a2a825725740ce81ce81a3288c08c8a3300120f6442f8a2106ee037c51a852912f90026519800901a204ac1be8409076e0a8a095ca3301a200240958a2b04130df4697412b81a2037c51a823d041a14a451040d1945228b41e283750012003408c88e1143e04ac1048a21047a03441088a35144e19444dd8d7f1b02097c109c2651339082608c885e8257002408c88e1143e28a4095817f946a084c037412b878a25741b28375025a08240ce8a1d144a0c2c50d8a27023e05fc51089a91376353c3f04009945201b411c83c100da25740068119037e0a942df823d03a607845108a1d029a067450f8a250616286c08b8a2700f6047c00482031b8235b46ee86390a8e363409542a580da08f4151c85106262892096c12d01a228d41518a1f09c628a426f875f19d104b61518a1f09be28cc096883b047228d403684e304c7214c514412d946604b413183731451098e1518a1f09be098a096c2a3143e08c426f812d1452098e2718545146904b626f82a3143e098c5168119115201bc1f2812d07ce28d2096ca3114560f0c1ba82ff0412) (ReplayFast.packedGroup 6 0x343c4f948c797ba0d945f048819bba233418d486790ce279c4e3819f1741219e5eb88e1171920de4e38bbf06ca2eda40bcba906ca2eaa29dc817033e14ea40bcbfd1102305a27ac4f50545205610f8d8a8003008400f80008ff301ec0a245f58bea0c5a3f3c3db0965011e4828027008d1eb604488668f3b31b4603852918c11e160138b708edf1dbc4f8836313d91dbe1b38d0c8edb26e44d889b68ecf16bc48d47658eca205c23b87828ecb11d423e87888eaf20543c0472f88f211d423e87848e4b1c9423e84750ead1c963aa84770f591bb6376847d08ea1d9a376c7e708ee1d92316c62d0ff211dc3b646c3882a3ada32ec47708ea1dfa326c8c70d92394a316c47d08ea1dba29dc9ef13f214a44ed4305882a39fc44c426b8a7609ac3168445060918b629d857711ba1c4229dc53b0af209ac2c586c50d8e19141a0843f122a02c41a28cd1088a1cb474c872e8a7709ac29d833f106e371a29dc5790b161b1432286c7087e20dc39c89151d3202c4668873e8757111439642d9888a1bb216bc16b1bc109ae16c826b05ae0d143e842d785b20b5c1358e7307e20c161a087cc85b309ac1d587da85af1f1c135c65d0f3a15e42c486c50e4a15e42c486cf0cc61b0c32686cb0bba1b1432286c704d618b4117830502062452135c57917a609ac448822f1ce6128404182d905ae14ec2aa47258dd6207c392465d8f3a15e42c486c50c8a1cac32e8e3f0e1119762bc85890d8a191473983410e6a0fc44d0873c84d715e46f0865d033609aa3cec79d0e9d14ee29d86de949b07cc6fd81f48f3b15e43ce4a4989422f4a523c47b1b2914b623b84750f050e8e29683a3024d1df663c81b316591c961a2872485d30ba43be49e38dea36f439341c380e6070a3e9c5c7096d1c6626487d28c4f005c313428385621c62065c283019505ee2dc85b703ea05ec0f944fb8a2a13ea4e1c0811385001e09080068f6715ec3d948b18ac21dc2358c6b1073201ac45889e2948b0b9c2864a43884615c2520ce8d013e247a51fc74508f61bd2029c06300a528f62dd85bd03d908fe0ef823e9087031c6e98419084d0ba6239877e828f051c174884316511ede3d884790f6d28ee3f884790fd51d763ae847b08fa1f3a51ccdcb12951d763ae84790ec128de16680e5022128d666c8e4294671ac46684a318ef611f44044a2f867a32ba0c9c901032528b674d82c9063528ae0168031022d28a62608c81064e390a50fc33d143d289e2e38c888837106c23648b7863222dc2594a2580da0d7a511c06510b9064e0c9820f03d92886032806d08150c36183830c943f13041a48b9c943b0d1420243c990de0f2240ac47708fa20524e2c09d013e271250dc6f7027a1d1a35cc1310d7128462b68a1094330d242614a118abe0a4c5088290942f083c06c4a1190d63a0202bc0570115279619c8cae82eb0064009817482d305a411649e391320f8435840538596038c1308053123d1ac620a86b093b316bc20a8570878322ec00d4217842e0f02177c2ef05e201ba4eac3271c81274e247813308e122562b5854b084d07c60f6889503e122ee0198426900f0f641514395827201ba1c9c48508da0e4c74e83951ba9200e53a82968fcb0634601477390061dcc3ba47df844202623e2c3f3100d0136166804d0225105e45d841685a7171c006415d82ba3442131c2d30f8a0b4c13187de85a71f9416987cc939b07c46518894837723ec0dd49c5855e0a5a402cdab052d028e0518dce900711dc23e88028ee711d43b940af815e0d1c00d47778eee11f423d88048eef1ddc23c877290cb0194432452b88fa14aa4ddc117135f00bc45f486d90da0c624d6c55113f1262e5898b030342262a20bc427082e26ae1a589a9805e045a4d2c0f7123d129e24084a6934324540588ca0933f2d041a5499d805e0d2a4c1c2cd1305115e22b81ec933329d40884997918604423b8c56b0ade1dc202ac08500a9265640884b4931b14d46da45d382d612ec12185d31b3d260e29a804d03e52606043840892fb148426e492189a615c23e9c18d0fa523562c488d5124125de52180c48f6712fc3d94259848602c412c497598762f8c2718c4c92e3171c165831e92df2f1c507819d17ed25a64e989c5033627924b2c5c70897112c1be84b692bb2ad44b8819d1559254e0ce8b0c9293103c2268d1c927b2d744dc819d16c524b629c8e68872f11541cb49198a6632322bac5750a720f8a48bc2cd0a6636b2488c121028110f621e8b1e91df16042d448e1834227522b4c879014a230c09789488a1f15b42b185690ade143c73b85088e33085c38c48d79732168c5d045cf92aa108c2e7486b898a054426e484b909621aa465c8cb01fe03f455348cb800203ec52648818a523032425c84b020203ec51b4467970229b44408aec866b119c1f0833491930b1415c48c1885e10b460d441d8b5e15c420dc41d0836006a45ccc0b085e2c4a454c85500da1fa244ac02d02ed06a61a981a888b3019c22c487b89561012159c131056623c2439c7cb06a61f523b5c06300d6103238ec71d0ed5217e25d8d7090a724442c4485185860ae2426ce39052d20ee6278eb317cd20d667b8e9090630bd461747f7846e303a1c7c035071d1fce0fc8d508fd3022420647e19bae06923cfc4691ab2109a3b8c2a30a251d7e0ab81768e3b)) (q (ReplayFast.packedGroup 6 0x161c290878484ff171c0cc80550b0e0c2c18888d90f5a148417e84b70b1a36142c385210132097c1a4833d084a107c26a870919ee15c413f816705b90a262bb828906d50bb624783991139066604c819909820c1c16582ed0a6607b40fa804b053a0cf46f18cf70b0a276424b86c10b0a0c3452186e10c7207121d6c94505a60eb46a184251a06071221acde305ce144a176c3070132066413781cb03770d2419e8585098233dc4ec8e2b0c1e06ea137c2cb0b0a13044b882d304de0b94176827519f210d42db8a47118a2e5413043078132066426083070a660b240f681f508fb2174017833d088e378c2c2806710de0d5c28944478b6206cc5ce4307860e19e21b6c5bf063d0c1e04c8199060e171c1c5893506da16e42fa436d813213040ddc1bb083a287a183c5c701320664260838b0b0a0c1c2df831b04de27646ca86ed0e4a15dc0b38852860f130419e8349086a0c1c1b644358b8e17043b48e2b0c1d0db62e3831b0b720db220ec24d086906ee2c28cc3037232140dd806d0ee10e2e2c2824b05ca22f46ef8cc30ad21b820ccc58703320b2c1c5853303ea012c19e853305961484531858d195e171c229438b8332161c04c8279080a14842a2833d08a60d6c6358693101d09e616585c712e20b4c13782e504f209d467c85210b1a16dc1a484d5148d066604c858703320c0e29982c903da11f429982c9083a07d2144c7510a561cf20ccc0990aee15e42c383030a4209a43ab8099082a3adc19e88790692111c67b819907160a240d545798b0e14842bc84050ce229a233cce171b2919c6229862b99d21a4a2bcc5870a4215e42df85b90586137449a856b0abe06ec00487088af315e404c85870a42171c2c685b7082a0cf426a8349106a0c6a2c7c2e50635163626e85650b8115e62bb87651bb513de715800a883b10742af84c58a42188a181c2c305ca0c0c0cc855f12f911f62908a631445111e50884dc883b22f40d98533038e0b0c172824b03262014017841c87df29044d2428f86120c4c147436b8f1e1dec3c183f106a60daa1b6c30d19ee16145ce8e53002a063420f884d1a210a7629982cb0b620a7204cc0990e290a7619e8349053a06cc0f683091cb90a76657801b084a28da12cc349145d026604c829d0af238846ed40998af2026421f825919a1026604c83490c4e130c20a85af053a09ac16585790b0e162436286cb0cf219c41f785330c460d0419e84050a42006c3a4844710120db427b8cd8888f0fcc23c875887df16342bc87b71bb50a7604c826b0b0e171c14e815d087e030c2c689190e110eb65138d110fa60f6c204837d04d1046629984c50986012c315409986821dd404c8c71013210fc3ba85790b161b1408c83ad088e1ddc31f43ad8af2162c36286450efe24540588cd10f0d04662bc858b0d8a191404c843f0eea243470c872e813311f4299826b05920d243c68ec10eea10142c786cb0ce2026408c87cf0f920db61fa836d1a1606840cf8b8a823315e43ba8e17112102662c786c50cf211f4299826b05921dd404c875d023229a42c786cb0bba1b1433c83ef1d6a0eb208cc7cb07e21d5204cc77501321ddc71e40998b1e1b1436586710c8a15e46f083f1023202623acc7df07591d566858221075b07d401d83ac88fb1dd43aa8759044211f422387770ec223844524761888e1ddc486447d8eea10143aa875900aa11f43c987cf0ec21f2c0b383f1007e294a23ec5790b161b143228e3f08f91d563ba87548eb31dd43aa8a6b08fb11f42238777121a1e4223ec7590f261ebc23e890c94d7161c1158167053a2e623aac58f0d8a19145358a6d0eaa3652536c7590f261ebc23e8e3c8eab1d742bc875494d7059c71f875d1cc11e163c28a6a94372eb44f981a118211dd61a08587053a09ac2e387750592030c48d477594f210fc13585c70eea1eb425b477594f209ac21f8587053a29dc3ba8cd109ae09f453647758eea286a53ccd950df611f439e458d82ce163253bcbb1182a06844fb4a6d83821ac250dc8d5121a11143e447758eea243422287cc8eeb11f423a877491ab11143b94775888a1dd23c3ca1b0c7d1d5e2c486c711221dcc3c38df30ead1e1e23e8e9911aa14e43c34a698eee36520c4c9010312115a402c8051541288e3158a23037924b63d887fb125a2072530c9011cd51da62e38350839307245d347218ed21c8220ec4c30839291e2b8816318f12916510885493c3316425b426584ca27ea4e8cb8913a2066c4f040f1857e03c24b9cd6d001908fe016823e863b08bc18e4755948e224423c875487c708ac1f1490380d603ba39bc90309111cb639b872c8e3b378c52242b985720bec34ec2b9026232d2131c89d0dd106a638e8263035225ca272c53913cd133e25d84e50d3a133a4f3c9e710511e363c681ec94ab170c2d44a1b88ee204e23d88128e1f1104387472994361ca2410ce0d1041294629c882a940f396423749e78902208a4edca7703d514ee29d89328fd323643f448e191c21f224e3c5b105a60c9440a85d4936f12dc25989b1811226861ed840892db083c4ac496b807e07320a3c14712bd241622e8a0691df061437b48cd92d6066c4b6472d8e5a0fcc3984147909606740a34265932209944eb476f8ede233239bc3f507e21cda470c3f30f95231e46389ce91bb171447748cd9876) (ReplayFast.packedGroup 6 0xd842fa421987a62fa44e78b61010e296c0448bd1091a1dc45f182190ecd1dc61b38be7024a2f72359c1210d662f945f183671d562f72246c73b09191d8607c80fd1676027c6a0448d97be12342fec24917b912362468be30bc2199c1e98be916c202245e883cb0e66270c21584df17b620bc5f2448d891a2f7c3b88760891b02245e8808714b62d844e783d317d21acc10c8ab70bfa12323b8cb6107a62fa4359807101122f440438a5b139e086455b85e70c42178403180ad03fa07e45ed8bcf0ee204fc07c80fd1676027c47347718112089c5e842198bc635840808d2910fe070c5c381bf04322f3a359c121023e2f943598bda891b2f742f3862107a62fa45b0808714b602245e8807100c61dc41e583d117be12ac359848d17b62cec180884e8ee317844e18bdb0d662f9421b8295161d1da633089ce8ebb0ad45e743d381122f440ff89cf010e296c00f8b6100e209245ee83d30eba2f8c1b386fd0bc2199408d811d0ecb2cec53a8b0e8ebb09245ee83d301122f440ff89cf010e296c5b0807106f61d946898d6118de05d601a8ccb09b21d740ba81bf10fe1d9e2128ab68ecb2d84090876197ca12ac22c475d869610941d08d21156d1d664358e628eaf186c03e84a30d9f08bc0a241cd8452059c36281cd0d9d091e09b8500839b18ec3228663039a392412e8dff048e292a3aac5810b491cbe559897f033a2aea168c2d11cb91c5e0b38e5e8ddb0ebc64884050caa3b1c4a788ac8da701ec36f405580aa1022358cbf1183e067c504419b8336219a2fbc73d07e61d221cac3db072906be008884481af11542434017945605c2009c0130b62005c00c80d7102a3a1a06bc1af0b620064358800b0bee350c29480d68d63004c00b80191b6d18ce2c086328d4716cc7028dda892f160424b4693898214542c08e430a2e01b410e83571b5119fe11481ac8cf308ac0d646738b62287a2e6c06d111106b60b381ad0b9a388a338c42b086e2c8a000c365000119b641b867306d20d8c4e0403f853615bc2b0803e8cbb0a6c2c1829e8003000401c465987963542006c5c50019189e28a8622875716c41d541b9839606e2304c9ef13ea11744cd44e789ce196448a432b805a23d419581e9095917d627888e28bbf05942c7c345001d14962928c248b1b08ac11786fe8a4b230458c842b1629066e292858d0b1e066c4e8842f130d163e4e0842f130916365c481a1033e2bfa292c525085e2c044a989888b1701b4336457991de1b9a2b4cbcb142606745fc452b9d8235b40f5452593a22e6a290c58314a913366f58c3a898b1cd41a987508887158422140cf87d2033a1e8cbdd07a22f9224bc5150b4d0b660d982d88923232c59888cb120e2a52233c467164111f61a48c78882f328c20b44538b06111a1b5c36b0bfd111e2e18924849b15bc126824f1176109c4f280b882d3160c0b4828c888b0a544cc436d8b760db2221c56b0ade1b0220ec3471721106e19d8347195d105e47d878c85d31cbc17443fd923a2f021d6c415140d0ba6174829d10250eae125864c871306cc1c443a3831a21821c5c5df06310dae304832486a315742e0431b8032366a186c13313290c1e06a874e8607090c26642ed884e22ec38b42e98e5e0ba216cc4c908390a76239865c851f16d42d78487096e0ffc738800b07fa34f2057c33b015d0a26166841684f316fc4dd425384a62712091c1231a6d028e0518cd0813331cc72e405580ca1b4c18d400f8b0e0264007805506920cf467b858509820a7c061827884ff0b343b342798d82063450f41c79b6e106a02ac34100a906f671c84b280ab15dc2c586c50d961b1c355867f0bba01540cc889104f206f202ac58700aa071c1a486270986131213cc3a31d32208a137c24b10060aea0e3c00f0b0e148411b829f14ed06260c4819283771f9c25b40558682071c00785770b161b2c2ee843f04de376c46a8055125a14cc0dd426f8aee162c365867f0d8a207c6ed8a310f661e3a0e3c341051106f640e87b3101106ee20a82c506920cf475b878d056a1e520ccc4450e6905860368cda82332e244e889c0807f063414b400f8682003c21f803f08861f4c4d88d1080ab28cc66883290d6100fe007803f00aa110c29982cb03da1a8c14e83ac80ab003c04c8587088609bc13c403f8132161c01f8533059207b40fa8303098211f201fc00f0886026402a81bb001e10fc67282d9075600fc2e389e10b0e15142908a6514e2154449c40558b8e0b0c2c74053884e22ec6d8400f80aa0b2c0cc80990b0e06f4007829d06920cf402981d1023200540e341198232006c311841d0a41014e299823103e609fc2908160801f161c02a81bd0332014c00780850c9d003e71a81cb123e03dc00a800f002e071e2298cae80a72364029833d05d906f60cc80550b8e0b2c0de8533128a1d9c715800b0616030a0dec19911b21eb474e81c705c606f20e3c05503321eb42e384b705960d241a888bf084a3a3202ac199013201540e3823310ba09fe29982c903e613042c28349067a111c67b8de313b238ac292828e838f026402a84c103320e2c744841d038e030c50f41c78616236417e8a1e837b38bc2484055833202642c380550a660b2411982310a4221741a4862314c607cc2af81bd038e130a02ac58700aa101453485210ce1015613f819900aa))) (q (q (ReplayFast.packedGroup 6 0x7c69641759a42296a0afc08110e1043622a8c908087007c55b813702662c3c5b08b3b01f60aa200fc42517c605d44e7801f04922f8200fc10d14b6010c193801f074a2f7c1ef83d2803f10945f183690cc217a432b85e70c4201cc00f80dd09260fe41e383c317ca2f7c6c4815f167504362128be3003e016c67682150c6e0ed45f089cf00fe0da408686811ade21d45c38d5d03ae3374092853a821b007c31b8be100b608542128be301ba124c03f836901f9010e1938321013a2c3c21281d517c5007e00f8a5b16c2041c59d811b021a00ac07c80dd008609244e78bdd092623b403d81410c3e18846b78181170e21d40d0836717a22f8c0f78d3883031af41dc88ed09de075c1958bd1179e0f441c84043803e296c5b081071676046c07c80dd09262f8404181410c3e18946b7865700862f741e286df139e231c43a80fd044a2e1c11f8bd08087273c00f8a5b16c2041c59d811b01ba124c07c8be10106050431286570c3e35bc086805b11da010c43a8b870d6a36b407e823f19ba0dcc42440fd87420ed410c83f8808703f45f0401f81ba03e424989cf16c2007c5f0804301fb0da40c0404380e6198407e85e717ca1884488401f803e2cec5b089cf01ba010c0c0c42517c5010e03980f90926016c1248bdd06ce19842f185e71ac218840a08ea7023e2f945ed83db061e20cc5e781c317a1007e5b089cf003e01cc01d80dd01f2124c02d80cd0afa044c30f861d0b7a35bc6b0866100860d841d08181084a26842594181896e12d46bd88c682bf15f45b040fd8106007c33085e30bce3584310804311a215f41d080fc81bb03745f0842517c606040da815f0e61075621681d482bf057c5ee832701ba2f842128be3030212640eac7c117c906d61b489ce82bf10940af8be283032f9c2128be306e605d65ee815f885610bc5f28e45161d037606e805b06de2f742128be308562f941ed840a81bb03745ee833b0cde2f9a06ec42517c60374215824717c903762128be3085e2c3a06dc53f17d101c61bf8be680b7037452d89cf010a2f4406d8be516c205d45f0807102be2f3c02d81d718dd057e090849d078e0e4431086ce80b7037452d808517a2036c5f28b61024205d45f0849d078e016c038806502be06d41588bdb06021d3206ec0db17ca2d840ba8be1093a076a06dc0db139d032e08f811d17b6032c58740db96c205d45f0806700c60754587811d01ba2f8c251842f17ba0c9c1ab8373030217842f385e90c42195c6c9828317be036c08082d4850705d45f08071078619f433240dd80b62d846bd8bdd01ba02145e881d5161e04740ba8be1078a01c401783791ade1fcc5e782e705062f6a1bcc05b18de06040aa8dee85cf2d846bd8bdd01ba02145e8817517c20f140ea8b0f023a0c044e1861b06f21fe20eac05b014e38e20c0c9cf03aa198406dca5b010a337202dc0db14b605d45f0808517a20b9c0ba8be108922f741e280db14b606045f189cf16c202145e8805b08d604145ed446b823e270c3ab444980ce0c9c1e9c35706430dcc5f340db81b62d8210cc3c317bd036e4e7801f03022f8c02d81d502ea2f8425186fd0bc6179c2f48d610c42195c2be8b3b04320e841d280da843307540ba8be100e2018c690804307f22adc1e1821885ab1d8455b418188920c845ee805b16c2037652d89cf003e05d45f083c503aa01c40c0808b0bde185c30f86770d02088433085e101ba0fe42be83a1074a03f659d80db81b62f7a06ec17517c20f140388493094232cc22a83d3074a2f7c2358b3b01fa046c09f80dd0cca0b5464743d380e2018c69080430cd20f4a224c1d500e2273c224803900421d9a224c5e100b60c845b0808517a205d45f08bdd078a23b42a88be917ce270c5ed882f083e13a2190c05b00ce23b41908be686f3124c22c432186f213d43f6405b80b62f940ba8be1093a2d8202dcbe500b6296c0ba8be103b70f1c0ea8071139e076c5ef83a507f2060434041db96c204844e7817517c20f1c0ea807100ce0604340868f07f2120c1d08455073506060ea8d6f0cc1016e02d8bdd17ca05d45f0808517a206040ed82e78aa22fa20edcbe517be2d84090808517a2273c0ba8be105ce2f3c0fc81db0bb10b9e042806518de075c449418182ea2f841e381d500e206041fc83a100ce36120edc4df0a9d06065b0817517c21a046a785f5010a2f444e7817517c2019c0ff81f917d22f3c1da83991b06006419081db05ce1a8426f818080b72f94224848d17be016c52d80850a462f4202dcbe50892273c2468bdf00b605d45f083c703aa01c435985e10bd21a3432b83f90742325422a84828d670754330448d82ea2f841e381d50cfa1a046b7848d17a202143b48a5a8cfb07540ba8be100e20fe41d28a5b010a2f44246c1ff091911260ba8be10892296c0428bd10aa212322fac0070cf9148e0ba8be10aa22fa44898be6889311245b0448d97d204945f3444982ea2f845f2800703aa01c42f08449139d07560ba8be100ce0d840ea8be306c637ac5ee43d3956e08663b08bde83ab0754033888883ab231c0bac07111da02240438bd114b62d844e7801f07a62fa410c81a100722e1c1b086b30ee2332c741848d17ba05d426c81d51ac2148c5e786ed03f22f7c1e58d12891b0f4c5f4808917a2273c0438a5b0432332c00f80710072) (ReplayFast.packedGroup 6 0x33844f84203845604f637286ff027a1c0a0ffcdb30fe105360fc814d11a507f62c08cd483ef169432e85ac83df12ec34882d683b73314363893f04ad075e07081b083ab0d1428f41c18066070405c85f309a625520e8c6971b65071e15287588387359429541458b8e05120dac4c90fc906c6260862683030cbc1ef85ed0d5105d645b831e82bf271c4b8414f8ace22c20a4c27114c105160318a2c81c30cf43494039889a34443e983db059609f401c80e901c21e6a0a0c4bf121104be40b89be825739b413741258b1620e2090c22b02ce1f84724411b82d6096a089cacf0b462ba207ec22f0bf103ee324866b12821d3a071c7d3144e07bc16940db8596038c1c54055882a16bc2e38c890fa60b2c1c983b7136e0152068c7450e3e1ce423c8646819716c41638dad039502fe28a8754815b296452e819d12c5029660b8bb3034227e204acc1d17de067c501409385de382a021c16b0085020e19d83c080ff0dcc1f540779ba6265a01cc11304c2021c01c407580ea01dc5b3402b8056027c08380b880f314e43ee407193f2067c60b405b9d3e27e2027c37319d1010e0b38704803f30ac50a81a11799001e2df85bb10da0db2002cb610003010c0028be1093a020c03c8bdf079a048400f8ab700e2001c6a88d130dbe186c6ad80f901f6040c0a28b3b017e00140008a5b00b600bc0278be100f2010c23f832701262c3c216807f17c62fa4444855100d62f4464788691a96078c168409380b600140008a5b005e013c0df80a51b5621e400d879505420ad40a481b1179d01c60388093161e025405f89d517d207fc0568bd0817f00144638d6f000a2f84041801f156e324c4e74095800a000452d802f00862f8424e8083024211fc03c801f156e016c30f8141028a03e407d8227009e2cec5e881d103be02946d581c7165a11b2049c09517a2024c056c1f7000a000452d802f00b623b4105820517b62f3c47581d1077a0c2411d4095800a2f842a8809397d201fe0218be7024a10dc5ee407180e20c845ee4071808601c42158be280730eec0a788a2800b010c04a809300f22f7c02183cd0242273c03f8b3b025e001422a863900721204369409b8a3a101201cc05b03ee01bc1ee8be9041608143ae8bda800b09245ee807f1676001403c8bdf0072273c03d83610126010c1e681210da6344c24986750cd20e842024005814a04bc00f805b03ee01bc1ee8be903fe082c1028bd117b62f3c42a88e90596001408b407f939e01ec00f8ab7012601e45ef8043079a048422e86510c32026c22d861b03ee04fc17f822310aa2f4201cc07f167602fc09789cf00f22f7c021801f156e016c010807b0072178433380ad03ee01bc1ee83d917d22f742a18732817f010c04acb0f086e17f203fc04300f22f7c00f8ab708ba01fa049c01f156e03e4080863714b5010e03c8bdf17ca010c1e583c317ba3aac5f04043812a2fa40498be300861dc44e74043812a2fa40658bdb023e024c5f18be5003e2adc02d89cf004201ec37e80db0bc6179c0fe82031ac218845e88d7d017e010c52d84a303a21af45f040bf823e007c55b8101000221fc0af813f037e2f4417f8234812b032c5ed811f003e2adc10580bf14b6009403a809501b6273a04ac09317c62f941b089cf06ce025205fc09317ca016c47680fd06c202fc5f083db0d7a18dc1dc80d081fb032c5ed820b023e007c55b89cf004201ec06dcd3b0df90346166814f095a101a065cbe5019604e402d83db119e01e43f789328197024c5f18be500f22f7c00f8ab700b62f8400080830946296c3f78be9139e00841b486fd0bd21544017865717a203f44758529179d02fe5f1836106c602563f18bdc81272f946bd8093118e2f94038805b01a1024e5f28071003e2adc02d89cf004201ec01c85e31ac2024c1ed84ab080e0e841dc81748127007c55b8be5139e008403d80390bc2026c68a807917be35ec5ee83cb01262c3c047811d017e199406d813302722cec5ed82db0ba1024e5f2800114b600bc6bd8bdd00f22f7c1e58323003e2adc4e7802100f600e42f0866706aa15ec21f805b11da04dc06d811b0196047c59d8bdb014a230c3f7828b17d20cb4270801b0292172c04980950ab6104a06dc07917be0f2c191866706aa016c33281f700de0fa406d4001803e2adc080800081bf274c243407f8db6273a03cc01f156e01e452d80df0256000203cc079003e2adc02d83b5005e014407c89cf004206041b0837b00fe2f820c0c02f00b60ed4028864f00f223b42a9891903022f841eb84af080d060602d83b5005e014400f8ab7139e008407c8079036a2f741b2807f80fe00e42f182f703a901e60c0807917c906060e18a5b076a0cd400f84268123024407d8d1f0ba101e61c2818117c2273c03f807883872d8400f8ab702020604000407997c62f7c0e18bdf07be01e20e1cbe301be2f8424c89cf06d20f1c00f8ab7004200e42f4865707f20e84668839a825704045b040df80b6037c5f3407988562f72000c01f156e070c5f0801f156e00940008be300f204ac4e785f10cc104ae1b1812b17b901e65f08079003e2adc0128bdf074a32c2000cbe100f2007c55b8025139e00045ef86bb11a100064e78be100f2007c55b8025007606d45ee85f100010756059801f156e070e04780910ec906d61b886128303)) (q (ReplayFast.packedGroup 6 0x397439180fb1b75034639182a701a1003600980270b8a16942c0800d00c31cd4202862a801b333c02380970b8a16942c08e4b084e02d445d833900c2003402385c51c9622ec16585a506a2157c2b18097004e004c66780e30112102c46c8caf03a6058a030c0470b8a0b2c2d283510b02157c2b1855d012e01fc6678489070601b4033801b00c2058c4ad857e812f011c16585c5012e136c26c83510b4903c65058bf3033e308204bc07f063605cc0238ccf059601dc00985c5006a05dc1a58157012e16641b9826f0b9e079c08b40978b8a0c6c0098035069607f40bb8153008e059466782cb00ee009c2d28e4b0ae6109c04b80a391e61cda04bc545012e0e743ce89e70ce2208429c84ce812f22741ea8a38808f025c0b28047014600d407984d91ad605cc0bb82c9055205540a980f1198103ce04b85c50b4a392c2ae8427035e1a9c34c84db1b69025e013801300fe011c051809706220c2c099834301e602c405c80a1013e0aec174826d0e4503ce66785c50026025c071813306861de402380a301e60d0401386fb028e033437482e902ea1a2c0c8814f0c9219ac231873f10be1d020c8c027199e1c343eb4175998a1a1c0a7871110be1c4a0a7c2d704750516112878a826703cc66785c50026025c0718047014633a40138ccf047e1ba439a824308821d1c1a9818517d903ce66785c50026025c07180470146009c0fe84050dd21cb45e08a0b033a2fca071cd6d1bba02fc0fe8654812f01fc02380a3004e004c2e28ccf048e025c0698ec100c2038c2cc80f3017e07f420286550322019442e81eb00860ad2079cccf0b8a01fc0698061004e004c757819702f2108c032806901e6217437485250df6257c0d0884a81c7171466785a51c9616040ca81af084d0186030858109f2169204bc247008e028c013857f10ce025c0cd824906e61ba439a89c906d22f0204bc57f10ce011c01385c5199e082404b816b01c6210c0cd8ce9017e1d12071c341104d025e220849b09461cd40b581fd06820df43a58711030a2fca02ac0970f81014e1b987c0808f00e400986c3004e121a01cc87700a5009e2e284b30072009c66788430026171425b81bb1bd609bc4db840900ca011c0438145108e041417685610b4a147c0a78ec11141011e2e284b7004e06ec009840900ca333c42180391bd626dc02380bf032e066c445887d02ea2522023c5c5096e009c0dd8013081200e4176841505c500e601380130b8a1f4c0dd80391302247a01cc0271a2204cc3e98ccf007201543cd40278b8a12cc25b8341004e05cc1478db503c21e9c6678d6500260cac4b28046804f1714225828b0b8a12dc20184b3051e333c03f82830f4e004c2d28561084e0d0c168819b004e0c2c071821485a303740d78194804f24f401380ac854b05ac3a7428b8b8a092425b4061832e01b473c40138b8a333c0308283054a263414583ff04de034c00987c0856b19b439a42a5854a0d141db8e2d0563010c154c74f054e1c8a152c0610517171425b42839d9a12ca137c60b0bf610bc30142619d8235b40f6423f8dd225ba069c60d0c1610b42fd409787ca20b428c8c9e80c30d1404b80610d4e0cfc2e28ccf0e6a034c0b580430e220b24137823e81a71cd40d7842300fe17fc6678dd30b8a020c05080d30cda0edc189819b032208660328e3a81a733a42c08ca90b49018619f833b0742171417f8cd1084e159c7258345131a05cc0698e2d0e6a010c28f83bd023619b41ab87c109f22364374821910ce08241fe806114ad034e2138567131a0d1466880970e46010c6d986490c8619ac34484d10dea1d14069873e812f17141658097084e045c1de8c8a812f0d1419f809704c21cd4137c441113e1d12130c0970162171428e82cb068a08fc0218daf0c921c8c33584d10cf21c1204bc0b10b8a0b2c1a2833f199e090c11f809704ba192433588db0e21090e3878734847f182c63e423b8e721d14230873e82f331d46b4854710a105d626c851e82bb136c0b9412187ea1f1206ec54712e500362bf8547001901fe03f823b09ce037208dc3b708090376667871480ff01fc0ae823b0b8a16b446e8ccf0242146c1be817301ba05d43dc87970486046a0bac16702ea341c3ec4175848632945d6849f1755048603f815d0b8a16b446e8ccf19d2147c26c81750faa202c09087b482eb17142d688dd0a3e0e042e288dd00fe08ec2d4855d199e05e43d487cd048608ac652833302e905e62e285ad09b201fc46e84410f76059c5d641218486059c0908ba906ce2eb20bac47b19120d143c040dd8faa20943da82430da901fe2e282c90b52157448d85c50b5a237428f83430a8a01fc2d4855d059231f46c28ccf047e05742b084271b6a037c23689e701ba05dc0a981e10a75037606e80db975e06744fa407f8b8a16a42ae82c918fa16b466788dd02ba01ac28f834300fe33441d68db101d2036a03fc4871c56147c2a2837d00fd05762e2815d059205d20aec5c50b5215842d6843102ba00cc05c801502f22374667819518de112c25b81d50f59096e1cc87be84af08ac4b54247999e210a11fc5471ada0c5a11dc5c50b5202c468e42359c0607aa0ccc65d081d035606a874f06820662113c4751035089624087888077045c01d89368433257446681a1033e2aaa067c6c9019d082e0d08ba8840b) (ReplayFast.packedGroup 6 0x6ee25981bb10ad05be074815f02ea05bc6c241dd83ba0e3215ec2c7196a0af409c883e85cb0b9462042f7813e1c2a042c0c301090bbe4e58bc304722ee2042c31f0b8202140f2800685d7284c48289a685d32e04173cb77047226e2172cc4508ba2d220e3c581190236a4260850f038e16dc2dd8e4b0ae10b8e0218cfb13c50b6e39d869a85b30d0450e42d381d2109a168c0e303310a3e11c8c4684ff0f6c42c418981d20622135c34f0e69090e1fb873484770d8c39a423986ca1cd2112c3670e6900de01b873484030fd439a41ff86d21cd20edc3530e6907362208734835b11541ce40f788aa03da0d3c46f0e8505d6238874281d703ac3a1416f890a1d0a0b2c24302dd053e2ae8224828b0f5c0a74053864e014a099c473094d04be260858501a9049e5b585a316e90416315873481fb05cc39a8043025d03ee651802681cf039c3a140ed91361d0a007c00f0ea500ee1f9803a81d310543a140d58b62092c2b84017845e1f1a007c30703b6005c183858f02ca03a472686c50c8a003c31f83451b6628ea007c30701da163c0b2800f03b603a437c834501aa393436686850d96177436286ab034e041410084e51af103b60ed800f060e03ec07e88bd1bbe03b42c7803502a60cf400d40fd9c9a1b140748307068a163c06a857702ca214c390863e81f7076c72686cd0d0a1b1435580e9060e03542c78165068a069c08281451af1003e2c380e9060e172407d80fd068a14cc00781651c9a1b14487863f112e1c8207ec5330b0e172472686c50c8a1b1c13f83450e86003c0b28957107a07fa07dc0e9060e16341a28e4d0d8a18fc007816504d61edc0e681ac81d30a3c1838175002e0c1c07d85af01d2211c0ba8e4d0d9617740078165034e0d0439a80fd07e2049c40040e982ea0c1c0078165035a03a4099858d039b3934362863b0d96177435183a90aad03a618380fb02ea06b472686c50c8a003c0b2881f1b661d6c07487a0826705d472686c50c8a03ec183800f02ca36cc7248559002e04cc07482390fe904ce0ba80fb060e003c01a81331c4a22f20d6c00f02ca005c0d34175860e003c0b281750e021f420bac0fb060e16bc1358847001e05940d680d50aee1624362863b0c8a37843b181750f3106b607d83070b5e09ac423800f02ca03a406a857710a61c043e140fb860e003c0b28743035a073413580fb0a5a1a8a0e6c307001e059400b81a704761d0a0d3ce4d0d8a1aac322881d1b6615d429787eb045e069c45e87fa835b1d0c0ed8e4d035a1b1c74c87b0835b0c1c0078e4d0d8e1d0c74c81cd035a1fea11cc53907c503a607482c704721b7213ec0b111c9077e02581168323159c221418988da1d0a0afc8990e85050601a87bc820b399c0a040fb8b8e06242998847068a09fc13e82d101f6064416981df12e20c940af85d505d60412169c189108e159431182d305af003416ac5a301850b4e0c48345001e1d4a168c341031104160828da51d39062618380e30ea505be29982c5049605bc0d98e4f117a062215ac41105690aee19685f2856b1b9c37a85d30ded06c60e083fb096d038628a81b114c619cc07042a98536326a14fc5db07b2331a0a2c743028a11dc35141db860e076c38a428f868a0c1a145c5830b4d0a2619e834919ed0a0e228852081930324117893a84df05ac137427982720bea137c22f1cf6329c32d86af1492155a136c0e90e8506462e3827f03222462130c2371731096e3968e1f181d0096012811d110d095e62f8c6908ba2d42099c41519ce222c0998903060905063a18829028220620ccc19906e9091e4808de4847711d435141db8bbe1c02095ce3112ed005e1a2834103b613042c2824b0b1e05944ec823b037e04ac72680170d96177435187730c5a08ac2fc81cc8477076c2d884c10b0a092c2b8823b048611f211dc1db09821614125858f02ca27640958345048e005e2c78587058e0a7c11d818d002d091e39286a2825704ac6f4424382de0b620edce4d0d8a19142c7816500e904ae12582e5058604aa0d6c1650d46076c31e874304561c5c23a81a7117a06b43f5423f87d202f211dc5850982092c2d886c0844b159417e8dd9001508561a38c7883db058400541e79bd601ac06241d39aca09820c8c34509ed05d60b3825682c7125c2dd8dc482ab27fc2d18a02829f0ebc1cc4001926224bc2e282c9063e35b45b88001029e061438a414f92621d420a3c9d71406138c50a413399ce222c12d40fb8b8e247c18683ee80eb36cc3914047808e01d452740f38b7e0ef447c40e3889a003206ec4f31b41034e6dd872281a30c9c2f940978ede1cd2040c9cd03d901fe71981f4808f01ec04089e8804f00d40bb40138712072a006c047199e0b2c03b85c5001a004c05f84d7009e09bc6444013999e009c2e28047002607f406e4013999e009c2e28013008e0b2c32a8880804f011c07180130b8a02fc0fe88951d8e009c202807f001a166404b82cb01a216c4069856f117638dc19382b501c6171405f82a481a7290c19689aa81a3011c07180130b8a02fc0fe88951d8e195403f800d0b32333c1658077004e09544ec80d11912121c06940d19d8e195412a85b701a2290c144804281c701fc0068599012e011c66782cb00ee004c2e2804f04de066c644830b09ae09e41c080b1016e108c19c89e511f6)))) (q (q (q (ReplayFast.packedGroup 6 0x400740bb801e02ec000c2c9001a030c4598007089e0e0400040bb8176001e0078007126102ee007800d0176113c07182d90a3e05cc0218bb08177003c006841f089e030c0a58597000e147c269833d069215c467b800f001a113c0a580070a3e13642cb80c3083e3abc637800f001a113c061814b0b2e107c0038eaf000a147c2698571070238b4212801f1c6a23c405d85788297003c006844f1262051e6748232825334c40c44121801e003422780e30809045612d8c668157003c2e28cd9110101de757857e803f003c165800d003e22cc16a800f0596007c13488b2803f003c0068425083e0b2c22780e30b6e0b5c49782f50b3601dc00f8533098228a40e38111039615c466c892304a9007e00780770252003422782cb05ea166c16b85b7084a107c07180fb023604841de8347022a051c07380ab0afe13f400f80d704b6061a0a3c33b0da21b2451a4121801e00342278ec7083e16dc17a859b01f601dc09482d7125e14dc090814700da25642bf4147801e0034227841f0b6e0bd42cd807705ae24bc2128deb0a1e355c025897a824319544cf804b03d6276c2e6871c80ef003c006844f01c6046c007800d05ea166c20f85b705ae24bc7578129024201dc0a384db0871051e007812100ee003417a859b083e16dc16b892f1d5e04a407d84388253003c006842505960b02090c00f001a0bd42cd841f0b6e0b5c4978eaf089e0c2c079857f09b6050203bc00f001a0bd42cd841f0b6e0b5c4978eaf089e33a41658077084a038c21f85c502423abc0aa830f11f6275c4bf899104ca28344fd8027011e21cc1e28129040e272c1218029029609ac68b412199d201dc2db85e50a8a051c1328a0d02421f52187c15513ae26441328a0d13f6277443983c50252081c1218dc10bae076c4a6415582aa003a17ac00f001a113c16b893119d2038c08d823285af003c003800d089e0e02160c11701e626ba15ac26d1c1d0a4e16282c7027909de00785810a2a28a212dc4810e910946117872a847f27ac618822519d230b211ac9eb174e06846044233851e30fa115c72d0b1a308a101cc3f19ba22a4147419b801e05cc0cd4133801e0034101800f001a08ac11787a50f460fcc09941f18086346a0d4c00f0337003411b819a82f70d0420240af98a6318c1128a0a807f003c2e1844d01c605ec2598ec3007207c410b81bb026e02bc1628637068a08cc2b08423042a16a401f800f128606a435682b48467003c1a28431035e009c0078431068e02e405081af089a038c76185c3096600e410b81bb015e18dc03489930469085e00780e902ea0d1437641f1801e11342e184b3007208340b7417b801e11342e1817b068a246c10683b082f7003c22685c303e2085c2b3843105da06bc188888502f5085e007840f0b86113463e81c105a6083600785c31d8620440dd41f1801e170c22685610aba31f417641d183a212920f6c6130311078e00583e11d09078606b8c44831709440748ca281a701a466440af8dde06ea042c2fb01ce006a003c0e30a32001c069800d058226343f485a30b0214540b98315083e03bc6374007801a168c2e28425000e0b2c0424007801a02bc28c85150b46038c00385bf0592220c07e84f91112176c0c54007801a107c057851901a6168c07185c50b020c6418f88b301de001c0f0800518fa1cb41024085810a045a0c5c8d904b502be006842500ce146428a800d0b4617140578deb06320b2407e40af8b8a02bc161800d0b46019c28c85151bd60c7c11980fc815f1454069800d0b46160420f80af13e203bc0028e1f033a303c5d5823302e503be3298502815f019c28c858101a6038c00685a30a2a37ac0578ec7131a03f2057c0671bd6018c06280af01de012407e40af80ce37ac20f818b02be05d411f86830ada13240578d848317019c6f5806310b20c3c194827681a70b5c06185b10a32034c30981ed1bd5034e2d1860b0aca145428c85810c0608ec30386ed001634046d38512814f14542c0898d02a615c428185bd058a0b3425c8027014e168c21380b1013a0a6c14b8217031607ac18880d2836308945b9418b8a3202c42d182cd058a16f428a85811c0608440d880d282ff1db44da823b1365034e069820d0c9628fc2d940a78b020b142de85a9084a029c149818a82a70cec1a3898d0a6a145428c85810b8236b42cf859d02a6109c0bf801b014235ac654850318de22a404b417f802a23ec6518d57130625420a9c5350b8216742cf898d1b5a0d1c2c0856f083208540bf81530efa0e8c0c5c2f512ce07220a9c2150a32054c032806d1bd6103404b415382a603a406b84190ade16041d180c705720bd44b38b1b186210b4619417f82fe05640c5845682a307c40a88a3c814f16f42c085a9083e16f42c085a914ea0b3419d82c9089a14542dc8347062e009c00d80a70a0631bc0f180bb0de61bac13786f4862f00542f580c686230ee425b42e585ca0c3e3048239187a2d1c22e8c36853f0a7c202428f851e27da186c56d0ac6142c1f3884085f70bec0ba40ff94ce2d2407f8ace84a300541288cc102a61a743854309973e0c1e0ff89bc860b281422e8a0a860307fc4f642ad8e46259c156418196fe2de422e8b30829f0cec19f808319ee355c0c6860f06d606040a7403b88f23294058803a85fb06b417dce65034d) (ReplayFast.packedGroup 6 0x2ec3a4840500a2035c01240518402318c2408024804f0004154800e804b0094028802681330064030ce510366232202ac06b00ce01b41ed812880a3000400780e900c2039c04c8339067e22ec16983b100a20dcc2a08ec31d7601542dd85bd01c6160420b86a7003624f4050850681c720b40714055801e0ce40fe805501c73af40c440518002003c04c805102ba3aea028c00f0132018407382d300a2170c0a1844b17062ddc2178afc80a303a403080e7013222ec1698001001e0ce419f86a70172027c0af845901a623cc028823d129607ac104851912010266000800f01d2018407388bb05a60ec401d82ed0d4e02e40d7803f01421d2475d80bb0132029c07140e7801e0004227844d1d761d2421f80e9076200ec04c858101f6038c2d181270eda2d6411c8707063a1caa071c00105ce26e45ae81a10e0e149c3954099813213145bb40998132003a030c001001e0d04030843f089a3aec01d82d905d2145404cc4c5024d0186000834107620b4c01d8061007e02ec109403b8fc607b2013c001001e009c1a082370b1a00941d8803b035e1a64030816319d2131460540618002003c1a0829b0cba06bc21283450382287c0cc80608077003c0008027068200940748431068a1d2475d80bb01c5009e012803b004e0b4c07488bb06720cfc04c408580021634130404b9792272c1128bb88077009401382d301d222ec17680b9013e05d41d7800102e6010c2c682370612040a013c00f0002113475d804302e62d642d18b5c804b003c012802701d200ec21881cb056100ee007800105a6113c074843107620d1419e82d90b1a08dc01d859b05360a242b882fb01ce286201dc72d181d009601380e9007600941a2833d0692298c0424025801e000416981070b42164c2dd82cd076203a422780fb1942297c48586551d8e012c2a9819302ea0094326818f04da1bc422b4107801e0ec407482d3089e10c4646811b020e16042cd8146820f003c00083b1111a323448c82d3089e169c0a0829b00a6012c45f834b0afe09c41964053859a045a01dc00f059a0ec401382d3089e16742cb8919111a3b1c28f81df001e03a421882cd07621d246ab824100761cf2013c053084a003c00080cf03ee03a4067814b02420b3405b85bb02de106c4f28db9004e03442028175020e0414136871c82df003c00085bb003205bc2c085830cba074c66e858b192e0d7c41d875082df16ec07483b101f605ba0a5ca6304b1033e00780e902420b3406785bb0b22052c12c84d902df23f4083414b81d2048416683b1016e03ec08388fb083627946578db901a2147c15d84c702ea0adc21a41078002115c0f980d30056069a067c00f000203a409083b1016a02dc0588919191a223406d80cf13ca0ce417d80cd020e052c2c182ac8297003c0008a7501d20ec42d482ab11f6336414d81eb049a382414b40cf801e03a41d883810be6386c2c08d571682062406f85a904e2033a090c001001e0b341d880e90b86113448b81991b5a22340b7826d020e3b0c22589b710ca0e042f985810636276a029c001001e02c409085c3089a01dc0cc8053029505760cc85c30895052e00780010e561c241148d0702ce1d3c1a080bf09b208dc2628b9a824300040e5872b0e1219fc3914103800205cc021858d046e2e82076c44d001d038e254873c81b7000413680ed01a6077415e40c78cbe19246538bd302d6040c12e40bb839a1d22056cc5d18d6089450a40ab888e003a04cc0b9013e0bea03bc00f0b8612ca02ec23b0231003606b825b01b5001e1c683bb08090006007800d0002168c1348006804b355c00d83270a1d001e007800d00020a64227800700ba075c16485c518fa3b1c063859b083e03ec6da85a300ee06fc21280e305fe02644ac857f03ca1cb449e80ad0e5e00945904099801e00340008299089e001c02e81d70592166c20f80fb0b4608c4055857e80ef003c02e800d089e00042d180e301310176007800d089e038c05d8219001e000400682990b46001c05d8249038e05cc134859b083e2564286807700ba15fa05dc00f000e003400085a30b360a64071801f801e113c20f801f0c2622246bd818900da096c306812112b215a200fc00f038e02ea003c00f001a113c00085a301c6001c00f809984d2046c6da401f801e001c164800d089e00042d1859b0532107c2e2826918fa3abc48d81410afe003c00680010532001c16485c5089e168c674826918fa246c2cd81410a8a107c7578db5084a007c0f282e90e5e02b40fd810110c5001e0038e35001e003420f80010b36001c2d1829900d2065c134814a80ef003c006844f01c61daa003c00f001a113c07180771c5a046c007800d089e0004716815d058633a42d1859b083e05e41858007067a0d2433d809882f3003c0008e2d02ba0a640bc800f000200342d1857e82ab23ec0db4077801e000414c800d0b46166c20f82691d5e01dc0a5c57f0243222c6518eca80ef003c000800d0b36107c22785a300ee0484134801f126a10940718313029613542b886fb0e5a23c4248414b801e003422780010b4633a405d4077801e000414c800d0b46166c20f834502e6052c1db8269062601da0a5c00f001a113c00085a319d20d1405dc173000f010c1774001801e003405d801f000224d41a28637089e052c003851e8003)) (q (ReplayFast.packedGroup 6 0x8342024097880207e2045c02700ca018c090803d80de081c11f4027812e028429a802703ee044c01e83bd0115028601381130ca9025e04b818d0022006467b8063002a028406286e08143025c0c6801900ce005400886c903ae019c6c8409780ce00641ab80a10286019c03180e900de02cc055809710ae16f412d8089010e01fc1328c12814f05fc0ff8239024d0286013814300ce019400c81ed1d0a336447d8ca3014201bc05940a18b7a058c144810118dd009e0338019004e0d5c0da409d815e020e0418a010476283a041c1ff0472315a02ec0a700ba219a028c1af05a5003e02480210c0e0974131809d051601bc1398167084617ac00784e90142020c02840a78d620464112896880a3000c139826300a1003e01080490006181c145806f04ba098c04e827302ce108c3d585eb006602fc068833b001e13ac5ce400f84e6008402480030c0e0974145806f04c6027405f80d1084617ac01981670362071c2b6854b0172003c05340d1857603442b68271038d0a66138850685170124010800304ba098c04e827302ce181c145851e836326d40d88b7c8517059c211806f0066134c19e8e2884e71094024426381da07e208ac5310a3d0276001802102c6006c5068c65044a31543f181150075000e0018049028207e419f809d04c6263a04ec6070042374c04e8273052a29d471c825d00d6268c0af8305066e0e5a131c14105160a6475e86d707ca098c5054299820e2832145c28b14110a4e0108bc301ce2efa147c26500862e7a145c42f13f90006000829284f3000413c42518002094200bc001002d08ae000822a8407000410140a780020b8a007c0a7001d054e0a9800e824f049c00742898002115a0bfc17f001d0386070800e85070a2c007427585a2003a065c0cb001d09ae000872882c300040b0426780021ae205fc0bf001d0496000812484cb00042c6413d800204f2130c6ed001d0976000865c84b3000413342558002162a129c0011c050936229800e848f18cc0074245800222a2121c521001d05a60b4800e84830004522423d80020ae211bc00113c508c60008e5684532524007422391ae003a109c0011c0d083e27d800e841312c400740a98152003a103c00112cd08160008eb883fb103c00741fb80023aea0fccec3001d07de0008eb083e7000437141ed80021ff20f2ce4b001d078600088ae83bb384c00741d78c52003a0e3cdbf001d06ce6d1800e833f36b4007419d9286003a0ccc615001d064e0008694830f32e400741799936003a0bbc001059d05be2d6800e82cf169400741638b3e003a0aec5c3001d055e2cc800e8297165400741478b06003a0a1c581001d0506227800e827f00043fd412980020be2091c0010479048600082f2823b000439541138a2a003a083c519001d0406000823681ff146c00740e78b46003a071c5a7001d03762d5800e816716a4007407d8002200203dc0010ffd01062ce800e8037168400740038092000c03e801b193a0004010865d0682108c155401b80fa01ec00180490042308c06e801b111e003a00dc07d009201ec61180410042000c13a8271001e00041078267046e06342c1803308460cb400d88c50a0e35ac129894b1d62293203ec00f00f60124010851b0a3201f402080b3070e24046b4827501c62e7c6008c19008623240f587230056251a071c00301bb108c50b40b380022f547018295001e2c4401085a317e210bc1b98bea811f0c6c1af407d833a01ec288855680f7067c024807b001e0d040108387110a055c18d800317ea16642e7407b801e01f402481a117862e2c28c8901172607e419c800f0a3200842cc844f0006108c45d8eaf19b201cc1b9825f04f6037404f8b07074e048c59b407399b2006a037c00105350126576804906e62b740078049089e109c20c8ae9085e10ac53e8e3915d501260078aed0226012456e822512f10126674800115da25e427c8ab91bd6162c0cf8ac48083000414d8020805b17cc1694021801e00840168bab188e146c152402d801e00840168519089e326a016c02d14ea003c0108c470a360c6c58e8041009210b46214049801e113c0104041801e0084622882d187210bc07340318002091a016c00f0042012407181bf058a311c28d874f02d62eac6608177003a00b401889f114ce03fc03980411c2a18d2024c021009201ec090800f00020084024807b0b06038c5b6806f1d7501ee141800e80df003c0e2844f019e16aa024c00112ce20c2010c02118860124674800f0042310c4938581193618cc2d480e30b7a27c41128c39064e13e40028205006a054c1a54049987208944f84021801e00040248107187211345b6802101f2076c3944021884a01240838c39025200840e280e28043003c024810718722db4094842513e2040403d8acf004201bc2ce892714ea042c58e85c109ae023c08e82c10aa602cc6078c410c0a196430f8223027d04065b6807b159e008453381010252043c08b8a75058e2c74391808f069a09140598a4b0c0a11e42f7804102ce24aa094c1db0ded01be0248107051e30e2024cc47001e000420f8581089a109421f89270a2a038c07d89f1175608140d0816b000a303c39387451c06162c107852700de012437a412184b60782083c00f0c2611343f682631889039e2278c4281c700042c687f680a3) (ReplayFast.packedGroup 6 0x186009814100330d1400c405b821e069c2a982e480a30bac11c801f98a2316c22e8b4e802f005c00f8748809f0504009401f809e007c00b80130282004c100802101861014122821900a20104089888d006101464fb8cdd182a068428b8bb0803f007c027c017004e013c63a85471ada35940ca8235068a056c10388c90061013e0098141004e0cec1ad81d50405007e00980170282050c00f8277009e004c061814104ee050c0138051083e03ea028c01318de242c0918101008208441e782070391013e00980c30282019c013833b06ae080c020841f01f631bc12281010042029c1e7803d811608da01ac4250025007e00980c30286005c0a08027068a007c02084f309f200d420f80fd0db225b41e782070e3500d60098041048a00c41e787230d6e1d3a00fc0170026009c1a28ec10286050407185bb0b7a007c1228064806305cc02182651731007e00b8027068a030c0a180e30b7a16ec76080170026107c00f896d0101009e0098141003310143968020802f03b4009c017002600f41028255003203740a38d6d0ea21b5c41d4019802e00f407f8027003201f4415826f1051006600b80270032004c1108031004e005c07f8827067e01841f9881a806305ac45a86a50cd61a7c33186310d5e068c0d285570aaa060c03b853d194e031c5e98dc3093e047c3694027802e03fc009803d02ba090c0598d6d0ac2001401381850fb605ac13e839e8033005c62580ff007a00c41218019004f20ac44f87dc8033004c00b803d0062090c6b6820504aa01cc4ba40178026006400b8187004e00840ea8124804f005c0c38019009d005e3a48017002500660098143016605743a48017848a080401040138026050c0bc81070166057401a4013802e01f400c822f1822009c0098c0a804f08944ef40198032005c03e80ff1056032413783ed03f220a200cc01700fa061c414803504de0d04415401780a201b400b816f01ba16ec2af81470032137436b8d650a8a20ea00cc01701ba051c0b785bd0b76015c0e98cdc802f006400b854500b5006600c80ff002e0144036808f18dd0066038801780a201b403c80171822065400c835f1d7e22e200bc051043601b403c819500323a146b2890104ca005c51e81c3004e03fc75f8d6500a2087450d80a51316294421485d2804f01b428f89191436009c31b802080f324040a38243016600d42de85bb01fe01960a8805680a30194028819711ee051c12180dd04ca2e6402180ff006901de03d83f3067e04fa038c005030a00d4121801703b633a460540658a8a3a0c66e800500e2016c032837300270b7c00940658aa2122c010405b800a016c0384061804209042028a21007a1524030805700a20014032837700e201dc02dc05b09c631ea03bc82b019201f2032c241080a00f4510806100ae014466e4061807a03fc06e8147032e337202bc17300860212028c901032e23dc0a38a3d016500f60838178806b00d401e8021009e041201ec03105be10141a2851f187e08944fb4035828602cc2dd8179006200d4278829f0042004c0ff89ac806b050c05985bd02f2091c0618031006a01fc010876b0a0200f44f6820b181500f6112842b13e900d618d80350696054c0b940318062091c01e8e83071e286a01ec03102f2041c12a8245004201442664031925200c4624845901a6015c0918c4d101a11640698501072a04dc0b48197087a01e2018c0610062095401e806500420cfc120406587da019407f848880cb20a424a8ca7105500f612a8245007a0082018c0311d06286c62588f7009e0194036840d004100c62a28e831436312c6b280ff028e02cc2dd803080c315140308c3b12ea31346258077006216ec0598a51028e07bc03c4031989a00c405981471aca29440b58bac80ef03fc0ed40318b7a2404081803111fe0542030cc4b00c2051c05985bb0b7a01dc1ae835f00e603fc18d803102050186625806100e601de12a83d9101901ce1ae835f01fe0c6c6aa4061832a065c00c8a2480af034c455404f80a2013c1808c3a80a308ec11c89f2807b009c4f9823906ba30ea013c1ff04760d744f64013804207fc4ef4011807a0064008807700c2394403180270196004c70785bb0111009e008802700ee00f400c8061010e018c02b815d03760142013c0270a3e01ca03bc073004e147c01e81ed02ca004400a84c3010e00f4033806303ba03a442b807700af072c1a2840500ad02260dd826c810f009c039803d0022147c080816503da026203fc1ff047627b2039c02700ca0064008803d1ca2018c00a8073020a10140ae822903fa12cc0dd814704f20ad405c4073868a009c01e806700c6195408280970112021c1d783b7091e062403985bd00fe02540a380dd02e605242bf409580320044728806300ca00540f0823d03721c2a039c0270032195408283af00c6019c04b848f03120224008803d1ca20d6400a819d013607b438582af05d6095c1128094807b009c039806700ca153400c81f306b2018c00a80c5007a02b4528808b8d6e1c8a01ec03d003200440a38cf702ce0a5c2dd886a80e7004400c808b19ee051c0318015015e057405484b303e606ec0f1829701d201ca057c02703aa004400c808b19ee051c00a8655098602bc1d88a4305a502be0338019004e0d64202806310b202ae12d809c8143))) (q (q (ReplayFast.packedGroup 6 0x22ec0a38013068a053c0ce4023828e00ac0e04017802e00340a380250ace15bc40380310036004c01180d7041a00fc015c177076e1702011c0310016004c2598748802f003401280310036004c01184b3002d008e20c801301ae0f6c42b81391c720834699841b031a0d140ce401f8062006c0128013003e11a45ca84b30ed5007e0188013084e22ec086801f0056027c6d8861101ee17041db88108037003401283b101d20104018803505a6391401d801b005a05d43cf8109019e067c0118381000a066a016c0e9006222ec1d8814706520ebc67b892100590106006800b028e00de0fe8748804b002c012403581d200c445d82d30762004c0af81891b62042419480230b820ecc016402584c61d22010cc67142608e462d40178e92002e24980210062009406b800b006a005c5c240358926096a00bc49303f5002e012800b021a002c006802101f2124c01280d70062097c01a8a75002e096c5098b25170a2bc401b860108bd005e05a8016806b004c249800b004a035c34d8007059a00d435e810e806b10940104007800e170200bc76b01ed002e0108425002e00d400680210926009406b8031064e0d6c1ab8e410e3201ac0b0800b008207147498171083e016c0e7404194ea03dc491824f0dc1005e01080310926004c134801712320d14080822a802f00840068031083e109413480350926009406b8147002603ec00b81cf009e0cb4020802f02160d2c07985c0802f035c12d80168083051c13480fb04be043c0258a7505b900d6010802508e6124c1c28425065200d406680410aa6012c03a825b08ca190a025c053008501061a281ac806b0ca420f8425021e0ed417e40218926004c01083ed048a0734305803501d20b4c45d801b0236057c2e081091b6100d624980d708e61c8c12d8a0f184a06840e84021892602ec0068013028e059c305804100da019c0358161009600d405f8021024613e4275886712ee34cc07d404b801a01043058013028e059c07482d3016200ec00780a7093a128404e83e102ea007c3cf8023019e07c2020c60b0082004c0a38167092603a416988bb016200ec00780a7093a020c05e80d301be39141948cf7052e001402b40419bd6008624980d7004100d624980d719d2008200fc09f021203d200dc3db0a0229cc06f4013801a0474038815d00ca0cfc00d833b00820d142da8035068e108c67b80fb0096193404f8073003e034c06b84590246085c1178012803f108c00f806e80e716d40208deb0a0e09542bf401f80ca0cfc020801b068a0084130801e809700d4020801b00ca0d142da833f00e2108c07d85bb0b7a05746748105048a0ee402581f5008501c60ae8065067e006c19d8041068a0b4c21380d7042a15ac20c807119d204143b5826107720b84385801e80e3010401a8e4680df019419f801b067622ec67b8041068a16d401a815f0312027c1308d5702090196032815d0bee032408e40658e9e16d4020815d00360d0419e817b00ca390408281b5143d01962da804102ba006c1a0817b020a1c6450f406182d61c8c15382270c8d00163d5800480b70a6400240598292001202bc0d90009014613d8004809f09c4002404182c6001201ec157000900d60a580048063039c002401b80360012013c1470019008e0028163197d008610480aa803f095c1758225003d0066080826500860a3c1838222802f01446334013984e308c0ff89e8801b01bc002c017049a004c0a080190042005c02b800514ea05f41438aa30e460a946d986490c5e09440d1400580e6005c00280210186051c53a80fb001a31bc0af825504a6123a010c02300ca005c0a38021004e0a346f889611d4204a410982b3043e144c0968030804f009c0328017031a00d419d84ed01860d1c5ce40358046005c0618147002601845b88237083e05ac07d8bb08043008c0328013006a00840a0806b0ed637ac1194021802e051c0098113020e13b427c876b0042107c05380d5007900d6032825300d2005c1468df1046204c4018cd7704b6057a011c035002e030c032805b009e00c4011876b0082016427682830b7a1112011c017028e01c403580c100ee008c0f3851280ef004c00b80c3028e0a141518233083e140a038c0c30082016427684ff0465016600b814712ed010600b814700e100c6027805b006a01940618013006201040898057111a009a018c017028e0a44146818f050614242dd8613053e009c1df8059068a0964018405b8026016c0a083c880b7005c01a814700b6008c14680c30255016e032801309e6016a038c02312ed016e2828141046500d6009814100ca005c0098035080a08643b58071025216ec020805b031a01dc2b58079053e06ca03cc3c9006901de00b8dd10839016e032803500e216f410c876b0252005c03c8df0806b005c0618065002600d414182330b7a016c03b807912c20c344444079826a111203bc2810a0d016e00b8035050616f411980c300ca051c009856b0ade01cc198818d054610845ce816103be072a01ac013083e019401a8017028e030c077807702c2044c00981931112016c53a82671d42071a03bc017058e26646f840738322005a038c40504321dac28e812880cb004c0a08ce900e20194265851f046501c600980650996005c0a382190186107c28f824501f608b40d540658e9e) (ReplayFast.packedGroup 5 0x2d9401480450299004600980030016050c2128166801f001c1638011022202d400780068023001c072800f801e092c006400f8026002c001814302ce001c16380050b6210944d48d568017002c00182748017003c674800f0016000c00880d704b60082008c00f080a0e843b5800b002e003c005876b04fe001c009809b00060b6413081fb0021005e13f80070026026c00182f70e16023431b825b14de2e145258af080232e145bd845d1665003e00181410026009c0b3400b8006003c0c48ebd0016050419c81450705002e0078189114e000c00781891d7a0ba400581fa801f002c001800f07ca015400b800302821cda007c00b000a000c008817508b2123c00c800f0282028a007c003080e003c08240199d7a002c001833f0ed6005e0fd82e88023001c075848e801f05043f6800310f60ba413581db0e5a3152005c0070026255c06d81ca800b004c0f280038062001400182d30026112c19f800b053a06641a0800f026604042a28ca7046e29445b4400f800a00c40018343084e31e4007800d0026066400382c500b21df2007c00b007a001c2d8818b058a1afa005c00d000a00c400980030686109c0cc800712ae0b1c08b8059001607a435f4003800a02c41be80030026112c19f85f68017001419f8341000e1df429b4005801a003c005801700c60a540188011000e092c01e85b1084600cc1968caf0009005e018800f00160044033806300260b4c21381bb10ae085412d84050139003e003800d049600c401e85b1002633a440384f919520a8c05f826301d20f9412a825b01e21cb41e786bf0031002e00380130016255c00780b5016e001c006824b007a16c421184d71aae045415d400f800e0b1c0098957001a092c01e85b1022e0cb426b83bd1339002e0058df70016108c002c03d000e16c400981c1079e00c445d800d000e0774269875f0b62004c0ce80050351002e01882d3001e005c01c800b04b61dac04e40178062001c006824b001e0bc455086bf00d6024c46f842708320b4c009801700a206f43b5803100b9005e003800d00d6024c178824b006200f4009813b052e035c0ac84b7042a2042007c03105a6001c00981bb04b6035c04e82450236225c35f826505b2010c5d1400b8062004c01c84b2800f002c009800d028e001c0a0844b02cd002e00580b1001a001c00981470282059c19f837d0bee003a005c00702820cfc1a082d300c21d3a003c00b001a051c01b801b004a002c018801f0492005c003803f0e91001e00982cd009a20440dd827f05b6001a00bc031002e0094213801b021a003400981010d7e183c01180b5020200c405080310d7e)) (q (ReplayFast.packedGroup 4 0x1c2d88009058a31f442e8069057e37240f5851710810046001800b00260664003889703b20bba004c0030026002c0cc814303fa00043b582e900c601a40078005000e16c44418017027a0554004400180220014000800b0286000c1a280070b62004c1e78641002a003c0b3843f03fa06641748237027a05b41498bb90472272a008c0050002002c0a18003068a001c2d88013079e19041a38199067637ac46c8e510a0e15fa000c013001606640a180050006001c2d88001064e004451483491ca2141a008c0130006002c0a1816703320044000800f064e00ec6bd8613002a07f400382a11d8e0d2c385801d00320604024809104b62d4a00cc0130006002c0a181fd03321cb2000c005001e004c0058199000e000449a802f01c23b1c1d5800c8003004400a800f0026000c0058143033207f400385b1000206fc162891b1d8e0314174872d046e31545908467097a10ec21983028003000400bc0050016050c00385b10c8204bc26d820e800300040058005000e04bc0064001802a003c00980030016050c0b3843f03fa066400385b10a6e1704174823700021cb40b68292802b000c008800b028607f416c800f0026066400280070b620a84202821907420f3c19d83470c82216c02f80471c6e00540db8009027a2aa45b38b5d149e) (q (ReplayFast.packedGroup 1 0x146e8800c800700041298001001e004c001800b028607f40cc80070b621dac1748009058a246c11b801502d6004200ac0030016004c0008063001e) (ReplayFast.packedGroup 0 0x4009800b033201ac0018357000e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30616 : (runProg 6 (evenMask 217) (s30616,get4 s30616 0) p30616).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.H1 := by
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
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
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
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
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
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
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
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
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
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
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
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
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
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z1024 := (m.upC 20 0 [21, 22, 16] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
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
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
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
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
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
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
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
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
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
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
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
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2592 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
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
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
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
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2774 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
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
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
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
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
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
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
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
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z4045 := (m.poolC true [11, 62] [2] 0 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4047 := (m.poolC true [11, 62] [4] 0 0 (by decide))
  have Z4048 := (m.poolC true [11, 62] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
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
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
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
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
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
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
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
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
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
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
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
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 46, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [36, 46, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h12 h28 h30 h52 h56 h63 h64 h68 h76 h80 h84 h90 h98 h106 h107 h110 h117 h120 h127
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u34 := (R u98 Z1712 98)
  have u42 := (R u106 Z2136 106)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u3 := (R (R (R (R Z4045 u12 12) u63 63) u76 76) u127 127)
  have u67 := (R (R (R (R Z4046 u12 12) u63 63) u76 76) u127 127)
  have u5 := (R (R (R (R Z4047 u12 12) u63 63) u76 76) u127 127)
  have u69 := (R (R (R (R Z4048 u12 12) u63 63) u76 76) u127 127)
  have u20 := (R (R (R (R (R Z4767 u12 12) u63 63) u76 76) u84 84) u127 127)
  have u26 := (R (R (R (R (R Z4798 u12 12) u63 63) u76 76) u90 90) u127 127)
  have u43 := (R (R (R (R (R Z4875 u12 12) u63 63) u76 76) u107 107) u127 127)
  have u53 := (R (R (R (R (R Z4900 u12 12) u63 63) u76 76) u117 117) u127 127)
  have u54 := (R u62 (R u56 (R u53 Z2774 53) 56) 62)
  have u58 := (R u62 (R u57 (R u26 Z2972 26) 57) 62)
  have u122 := (R u126 (R u121 (R u106 Z2997 106) 121) 126)
  have u61 := (R u62 (R u57 (R u53 Z3129 53) 57) 62)
  have good : Claims4 f s30616 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z5646 u63 63) u127 127),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u7 Z1141 7),(R Z6866 u68 68),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2071,Z7638,Z2071,Z2071⟩,Z3412⟩,⟨⟨(R u7 Z342 7),Z6148,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1378,Z7050,Z1378,Z1378⟩,(R u43 Z2402 43),Z3691⟩,⟨⟨Z663,Z6460,Z663,Z663⟩,⟨Z1614,Z7204,Z1614,Z1614⟩,Z2656,(R (R Z4772 u12 12) u76 76)⟩,⟨⟨(R u20 Z922 20),(R Z6747 u68 68),(R u20 Z922 20),(R u20 Z922 20)⟩,⟨Z1861,(R (R Z7481 u52 52) u80 80),Z1861,Z1861⟩,(R u121 Z3046 121),Z5007⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z5827 u63 63) u127 127),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1182,Z6889,Z1182,Z1182⟩,⟨(R u106 Z2166 106),Z7724,(R u106 Z2166 106),(R u106 Z2166 106)⟩,Z3472⟩,⟨⟨(R u65 Z421 65),(R Z6228 u52 52),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1447,(R (R Z7072 u28 28) u80 80),Z1447,Z1447⟩,Z2469,Z3778⟩,⟨⟨(R u7 Z714 7),(R Z6536 u28 28),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1659,(R Z7285 u52 52),Z1659,Z1659⟩,(R (R Z2717 u84 84) u120 120),(R (R Z4821 u12 12) u76 76)⟩,⟨⟨(R u20 Z982 20),(R Z6773 u68 68),(R u20 Z982 20),(R u20 Z982 20)⟩,⟨Z1924,Z7518,Z1924,Z1924⟩,Z3116,(R (R Z5234 u63 63) u127 127)⟩⟩,⟨⟨⟨(R Z268 u5 5),(R Z5996 u68 68),(R Z268 u5 5),(R Z268 u5 5)⟩,⟨Z1235,Z6927,Z1235,Z1235⟩,⟨(R u43 Z2247 43),(R Z7754 u28 28),(R u43 Z2247 43),(R u43 Z2247 43)⟩,Z3534⟩,⟨⟨Z531,(R Z6300 u80 80),Z531,Z531⟩,⟨Z1499,Z7111,Z1499,Z1499⟩,(R u121 Z2535 121),Z3854⟩,⟨⟨(R Z780 u12 12),(R Z6648 u52 52),(R Z780 u12 12),(R Z780 u12 12)⟩,⟨(R u106 (R u98 Z1752 98) 106),Z7348,(R u106 (R u98 Z1752 98) 106),(R u106 (R u98 Z1752 98) 106)⟩,(R u53 Z2837 53),(R (R Z4878 u12 12) u76 76)⟩,⟨⟨Z1077,(R Z6799 u68 68),Z1077,Z1077⟩,⟨Z1977,Z7558,Z1977,Z1977⟩,(R u126 (R (R Z3210 u110 110) u122 122) 126),Z5426⟩⟩,⟨⟨⟨(R u7 (R (R Z317 u3 3) u5 5) 7),(R Z6064 u28 28),(R u7 (R (R Z317 u3 3) u5 5) 7),(R u7 (R (R Z317 u3 3) u5 5) 7)⟩,⟨Z1352,(R Z6980 u52 52),Z1352,Z1352⟩,⟨(R Z2316 u61 61),(R Z7840 u52 52),(R Z2316 u61 61),(R Z2316 u61 61)⟩,Z3618⟩,⟨⟨Z628,Z6380,Z628,Z628⟩,⟨(R Z1578 u63 63),(R Z7156 u52 52),(R Z1578 u63 63),(R Z1578 u63 63)⟩,Z2625,Z3879⟩,⟨⟨(R u65 Z856 65),(R (R Z6716 u68 68) u80 80),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1818,(R (R Z7413 u28 28) u80 80),Z1818,Z1818⟩,(R u121 Z2956 121),Z4959⟩,⟨⟨Z1115,(R Z6832 u68 68),Z1115,Z1115⟩,⟨(R u71 Z2018 71),(R Z7592 u28 28),(R u71 Z2018 71),(R u71 Z2018 71)⟩,Z3351,Z5513⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z5662 u63 63) u127 127),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u7 Z1148 7),(R Z6874 u68 68),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R Z2079 u120 120),(R Z7688 u28 28),(R Z2079 u120 120),(R Z2079 u120 120)⟩,Z3424⟩,⟨⟨(R u71 Z370 71),Z6172,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1385,Z7056,Z1385,Z1385⟩,(R Z2449 u107 107),Z3733⟩,⟨⟨Z684,Z6480,Z684,Z684⟩,⟨Z1634,Z7211,Z1634,Z1634⟩,Z2660,(R (R (R (R Z4783 u12 12) u63 63) u76 76) u127 127)⟩,⟨⟨Z954,(R Z6753 u68 68),Z954,Z954⟩,⟨Z1876,Z7494,Z1876,Z1876⟩,(R (R (R Z3092 u52 52) u58 58) u64 64),(R (R Z5035 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z5846 u63 63) u127 127),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u20 Z1193 20),Z6894,(R u20 Z1193 20),(R u20 Z1193 20)⟩,⟨(R u43 Z2193 43),(R Z7730 u52 52),(R u43 Z2193 43),(R u43 Z2193 43)⟩,Z3501⟩,⟨⟨(R u65 Z428 65),Z6244,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1464,(R (R Z7080 u52 52) u80 80),Z1464,Z1464⟩,(R Z2480 u64 64),Z3789⟩,⟨⟨(R u7 Z722 7),(R Z6556 u28 28),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u98 (R u65 Z1692 65) 98),(R Z7294 u80 80),(R u98 (R u65 Z1692 65) 98),(R u98 (R u65 Z1692 65) 98)⟩,(R u53 Z2735 53),(R (R Z4833 u12 12) u76 76)⟩,⟨⟨Z1024,(R Z6778 u68 68),Z1024,Z1024⟩,⟨Z1939,(R Z7524 u28 28),Z1939,Z1939⟩,(R Z3120 u122 122),Z5253⟩⟩,⟨⟨⟨Z287,(R Z6016 u68 68),Z287,Z287⟩,⟨(R u57 Z1248 57),(R Z6937 u80 80),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R (R Z2268 u12 12) u42 42),(R Z7763 u28 28),(R (R Z2268 u12 12) u42 42),(R (R Z2268 u12 12) u42 42)⟩,Z3568⟩,⟨⟨(R (R (R Z544 u67 67) u76 76) u107 107),(R Z6316 u80 80),(R (R (R Z544 u67 67) u76 76) u107 107),(R (R (R Z544 u67 67) u76 76) u107 107)⟩,⟨(R u126 Z1541 126),Z7125,(R u126 Z1541 126),(R u126 Z1541 126)⟩,(R u121 Z2548 121),Z3861⟩,⟨⟨Z811,Z6664,Z811,Z811⟩,⟨(R u106 (R u98 Z1758 98) 106),(R Z7357 u28 28),(R u106 (R u98 Z1758 98) 106),(R u106 (R u98 Z1758 98) 106)⟩,(R (R Z2874 u117 117) u120 120),(R (R (R (R Z4888 u12 12) u63 63) u76 76) u127 127)⟩,⟨⟨(R (R Z1098 u30 30) u54 54),(R Z6803 u68 68),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R u7 Z1987 7),(R Z7562 u52 52),(R u7 Z1987 7),(R u7 Z1987 7)⟩,(R (R Z3315 u120 120) u127 127),Z5443⟩⟩,⟨⟨⟨(R u71 Z330 71),Z6084,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1360,(R Z6997 u28 28),Z1360,Z1360⟩,⟨Z2334,(R Z7849 u52 52),Z2334,Z2334⟩,Z3644⟩,⟨⟨Z635,Z6404,Z635,Z635⟩,⟨Z1582,Z7163,Z1582,Z1582⟩,Z2640,(R (R Z4737 u12 12) u76 76)⟩,⟨⟨(R u20 Z877 20),(R (R Z6733 u68 68) u80 80),(R u20 Z877 20),(R u20 Z877 20)⟩,⟨Z1836,(R Z7443 u80 80),Z1836,Z1836⟩,(R u121 Z2960 121),Z4972⟩,⟨⟨Z1121,(R (R Z6837 u52 52) u68 68),Z1121,Z1121⟩,⟨(R u71 Z2023 71),(R Z7596 u28 28),(R u71 Z2023 71),(R u71 Z2023 71)⟩,Z3359,Z5535⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z5707 u63 63) u127 127),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u71 Z1163 71),(R (R Z6879 u52 52) u68 68),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u57 (R u43 Z2095 43) 57),(R Z7693 u28 28),(R u57 (R u43 Z2095 43) 57),(R u57 (R u43 Z2095 43) 57)⟩,Z3430⟩,⟨⟨(R u1 Z392 1),Z6188,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1390,Z7061,Z1390,Z1390⟩,(R (R Z2453 u107 107) u127 127),Z3754⟩,⟨⟨(R (R Z701 u80 80) u110 110),(R Z6496 u28 28),(R (R Z701 u80 80) u110 110),(R (R Z701 u80 80) u110 110)⟩,⟨Z1643,Z7222,Z1643,Z1643⟩,Z2664,(R (R Z4807 u12 12) u76 76)⟩,⟨⟨(R (R Z964 u67 67) u84 84),(R (R Z6762 u52 52) u68 68),(R (R Z964 u67 67) u84 84),(R (R Z964 u67 67) u84 84)⟩,⟨(R Z1893 u5 5),Z7506,(R Z1893 u5 5),(R Z1893 u5 5)⟩,Z3102,Z5210⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z5964 u68 68),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1210,Z6898,Z1210,Z1210⟩,⟨(R u43 Z2200 43),(R Z7737 u28 28),(R u43 Z2200 43),(R u43 Z2200 43)⟩,Z3515⟩,⟨⟨Z440,Z6260,Z440,Z440⟩,⟨Z1484,Z7092,Z1484,Z1484⟩,(R Z2501 u110 110),Z3828⟩,⟨⟨(R u71 Z745 71),Z6580,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u65 Z1700 65),(R Z7302 u80 80),(R u65 Z1700 65),(R u65 Z1700 65)⟩,(R u126 Z2815 126),(R (R Z4842 u12 12) u76 76)⟩,⟨⟨(R Z1044 u5 5),(R (R (R Z6783 u28 28) u68 68) u80 80),(R Z1044 u5 5),(R Z1044 u5 5)⟩,⟨Z1954,(R (R Z7529 u28 28) u52 52),Z1954,Z1954⟩,(R u126 (R u121 Z3157 121) 126),(R (R Z5267 u63 63) u127 127)⟩⟩,⟨⟨⟨(R Z295 u69 69),Z6032,(R Z295 u69 69),(R Z295 u69 69)⟩,⟨(R u121 Z1279 121),Z6953,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2285,(R Z7821 u52 52),Z2285,Z2285⟩,Z3593⟩,⟨⟨Z606,(R Z6340 u80 80),Z606,Z606⟩,⟨Z1553,(R Z7133 u28 28),Z1553,Z1553⟩,(R (R (R (R Z2586 u34 34) u52 52) u54 54) u58 58),Z3866⟩,⟨⟨(R u65 Z840 65),(R Z6684 u52 52),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u43 Z1770 43),(R Z7393 u52 52),(R u43 Z1770 43),(R u43 Z1770 43)⟩,(R u56 Z2888 56),(R (R (R (R Z4897 u12 12) u63 63) u76 76) u127 127)⟩,⟨⟨Z1105,(R Z6811 u68 68),Z1105,Z1105⟩,⟨(R u7 Z1995 7),(R Z7578 u28 28),(R u7 Z1995 7),(R u7 Z1995 7)⟩,Z3320,(R (R Z5463 u63 63) u127 127)⟩⟩,⟨⟨⟨Z334,Z6108,Z334,Z334⟩,⟨Z1369,(R Z7036 u52 52),Z1369,Z1369⟩,(R Z2346 u110 110),Z3656⟩,⟨⟨(R Z647 u69 69),Z6424,(R Z647 u69 69),(R Z647 u69 69)⟩,⟨Z1591,(R Z7170 u52 52),Z1591,Z1591⟩,Z2645,(R (R Z4743 u12 12) u76 76)⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R Z6737 u68 68),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R u98 Z1846 98),(R (R (R Z7451 u28 28) u52 52) u80 80),(R u98 Z1846 98),(R u98 Z1846 98)⟩,(R (R u121 Z2964 121) u122 122),(R (R Z4990 u63 63) u127 127)⟩,⟨⟨Z1126,(R (R Z6843 u28 28) u68 68),Z1126,Z1126⟩,⟨(R u56 Z2042 56),Z7623,(R u56 Z2042 56),(R u56 Z2042 56)⟩,Z3376,(R (R Z5571 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R (R Z5737 u63 63) u127 127),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u71 Z1171 71),Z6885,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u121 (R u106 Z2119 106) 121),Z7700,(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,Z3446⟩,⟨⟨(R u1 Z404 1),Z6208,(R u1 Z404 1),(R u1 Z404 1)⟩,⟨Z1427,Z7065,Z1427,Z1427⟩,Z2459,Z3762⟩,⟨⟨Z705,Z6516,Z705,Z705⟩,⟨(R Z1655 u80 80),Z7245,(R Z1655 u80 80),(R Z1655 u80 80)⟩,Z2700,(R (R Z4815 u12 12) u76 76)⟩,⟨⟨(R Z969 u67 67),(R Z6768 u68 68),(R Z969 u67 67),(R Z969 u67 67)⟩,⟨(R (R Z1920 u69 69) u117 117),(R Z7512 u28 28),(R (R Z1920 u69 69) u117 117),(R (R Z1920 u69 69) u117 117)⟩,Z3106,(R (R Z5221 u63 63) u127 127)⟩⟩,⟨⟨⟨(R (R Z163 u3 3) u12 12),(R Z5980 u68 68),(R (R Z163 u3 3) u12 12),(R (R Z163 u3 3) u12 12)⟩,⟨(R (R Z1231 u84 84) u120 120),Z6919,(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨(R u43 Z2208 43),(R Z7749 u28 28),(R u43 Z2208 43),(R u43 Z2208 43)⟩,Z3524⟩,⟨⟨(R (R Z487 u76 76) u90 90),Z6284,(R (R Z487 u76 76) u90 90),(R (R Z487 u76 76) u90 90)⟩,⟨Z1495,Z7102,Z1495,Z1495⟩,Z2507,Z3833⟩,⟨⟨(R u71 Z751 71),Z6600,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u106 (R u98 Z1740 98) 106),Z7316,(R u106 (R u98 Z1740 98) 106),(R u106 (R u98 Z1740 98) 106)⟩,(R u56 (R u53 Z2826 53) 56),(R (R Z4853 u12 12) u76 76)⟩,⟨⟨(R (R Z1073 u69 69) u117 117),(R (R (R Z6791 u52 52) u68 68) u80 80),(R (R Z1073 u69 69) u117 117),(R (R Z1073 u69 69) u117 117)⟩,⟨(R u98 Z1963 98),(R Z7550 u52 52),(R u98 Z1963 98),(R u98 Z1963 98)⟩,(R u126 Z3199 126),Z5298⟩⟩,⟨⟨⟨(R u7 Z306 7),Z6048,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58),(R Z6957 u52 52),(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58)⟩,⟨Z2304,(R Z7828 u52 52),Z2304,Z2304⟩,Z3613⟩,⟨⟨(R Z620 u5 5),Z6360,(R Z620 u5 5),(R Z620 u5 5)⟩,⟨Z1559,(R Z7143 u52 52),Z1559,Z1559⟩,(R u98 Z2602 98),Z3875⟩,⟨⟨(R u65 Z849 65),Z6708,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R Z1814 u67 67),(R (R Z7401 u28 28) u80 80),(R Z1814 u67 67),(R Z1814 u67 67)⟩,(R u57 Z2941 57),Z4930⟩,⟨⟨Z1109,(R Z6818 u68 68),Z1109,Z1109⟩,⟨(R u71 Z2010 71),(R Z7586 u52 52),(R u71 Z2010 71),(R u71 Z2010 71)⟩,Z3328,Z5494⟩⟩,⟨⟨⟨(R u7 Z338 7),Z6124,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1374,Z7046,Z1374,Z1374⟩,(R u62 Z2362 62),Z3672⟩,⟨⟨Z652,(R Z6444 u52 52),Z652,Z652⟩,⟨(R Z1603 u127 127),Z7184,(R Z1603 u127 127),(R Z1603 u127 127)⟩,Z2649,(R (R Z4749 u12 12) u76 76)⟩,⟨⟨(R Z915 u90 90),(R Z6743 u68 68),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z1852,(R Z7474 u80 80),Z1852,Z1852⟩,(R u57 Z3022 57),Z5000⟩,⟨⟨(R u7 Z1132 7),(R (R Z6847 u28 28) u68 68),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2052,(R Z7630 u52 52),Z2052,Z2052⟩,Z3385,Z5600⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z5655,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u7 Z1143 7),(R (R Z6867 u52 52) u68 68),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2074,Z7639,Z2074,Z2074⟩,Z3413⟩,⟨⟨(R u7 Z343 7),Z6152,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1379,(R Z7051 u52 52),Z1379,Z1379⟩,(R Z2425 u63 63),Z3696⟩,⟨⟨Z665,Z6468,Z665,Z665⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z7205 u28 28),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,Z2657,(R (R Z4777 u12 12) u76 76)⟩,⟨⟨(R u20 Z924 20),(R Z6748 u68 68),(R u20 Z924 20),(R u20 Z924 20)⟩,⟨(R Z1869 u68 68),(R (R Z7484 u52 52) u80 80),(R Z1869 u68 68),(R Z1869 u68 68)⟩,(R u121 Z3048 121),(R (R Z5011 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z5831 u63 63) u127 127),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u20 Z1187 20),Z6890,(R u20 Z1187 20),(R u20 Z1187 20)⟩,⟨(R u106 (R u98 Z2171 98) 106),(R Z7725 u52 52),(R u106 (R u98 Z2171 98) 106),(R u106 (R u98 Z2171 98) 106)⟩,Z3473⟩,⟨⟨(R u65 Z422 65),Z6232,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1458,(R Z7073 u80 80),Z1458,Z1458⟩,Z2472,Z3780⟩,⟨⟨(R u7 Z716 7),(R Z6544 u28 28),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u1 Z1672 1),(R Z7288 u52 52),(R u1 Z1672 1),(R u1 Z1672 1)⟩,(R (R Z2718 u84 84) u120 120),(R (R (R (R Z4825 u12 12) u63 63) u76 76) u127 127)⟩,⟨⟨(R (R (R u20 Z992 20) u28 28) u52 52),(R Z6774 u68 68),(R (R (R u20 Z992 20) u28 28) u52 52),(R (R (R u20 Z992 20) u28 28) u52 52)⟩,⟨Z1926,Z7519,Z1926,Z1926⟩,Z3117,Z5236⟩⟩,⟨⟨⟨(R Z269 u5 5),(R Z6004 u68 68),(R Z269 u5 5),(R Z269 u5 5)⟩,⟨(R u57 (R u26 Z1239 26) 57),(R Z6932 u80 80),(R u57 (R u26 Z1239 26) 57),(R u57 (R u26 Z1239 26) 57)⟩,⟨(R u43 Z2248 43),(R Z7759 u28 28),(R u43 Z2248 43),(R u43 Z2248 43)⟩,Z3563⟩,⟨⟨(R (R Z540 u67 67) u76 76),(R Z6304 u80 80),(R (R Z540 u67 67) u76 76),(R (R Z540 u67 67) u76 76)⟩,⟨(R u126 Z1530 126),Z7121,(R u126 Z1530 126),(R u126 Z1530 126)⟩,(R u121 Z2541 121),Z3858⟩,⟨⟨Z782,Z6652,Z782,Z782⟩,⟨(R u106 (R u98 Z1753 98) 106),Z7349,(R u106 (R u98 Z1753 98) 106),(R u106 (R u98 Z1753 98) 106)⟩,(R u53 Z2838 53),(R (R (R (R Z4882 u12 12) u63 63) u76 76) u127 127)⟩,⟨⟨Z1079,(R Z6800 u68 68),Z1079,Z1079⟩,⟨(R u7 Z1981 7),(R Z7559 u52 52),(R u7 Z1981 7),(R u7 Z1981 7)⟩,(R u126 Z3302 126),(R (R Z5430 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u71 Z320 71),Z6068,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1353,Z6988,Z1353,Z1353⟩,⟨(R Z2318 u61 61),Z7843,(R Z2318 u61 61),(R Z2318 u61 61)⟩,Z3619⟩,⟨⟨Z629,Z6384,Z629,Z629⟩,⟨(R Z1579 u63 63),Z7159,(R Z1579 u63 63),(R Z1579 u63 63)⟩,Z2632,Z3881⟩,⟨⟨Z859,(R (R Z6729 u52 52) u68 68),Z859,Z859⟩,⟨Z1823,(R (R Z7421 u52 52) u80 80),Z1823,Z1823⟩,(R u121 Z2957 121),(R (R Z4965 u63 63) u127 127)⟩,⟨⟨Z1116,(R Z6833 u68 68),Z1116,Z1116⟩,⟨(R u71 Z2019 71),(R Z7593 u28 28),(R u71 Z2019 71),(R u71 Z2019 71)⟩,Z3352,(R (R Z5520 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z5688,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u7 Z1149 7),(R Z6875 u68 68),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R Z2080 u120 120),(R Z7690 u28 28),(R Z2080 u120 120),(R Z2080 u120 120)⟩,Z3425⟩,⟨⟨(R (R Z386 u68 68) u80 80),(R Z6176 u80 80),(R (R Z386 u68 68) u80 80),(R (R Z386 u68 68) u80 80)⟩,⟨Z1386,Z7057,Z1386,Z1386⟩,(R (R Z2450 u107 107) u127 127),Z3737⟩,⟨⟨Z686,Z6484,Z686,Z686⟩,⟨Z1637,(R Z7213 u52 52),Z1637,Z1637⟩,Z2661,(R (R Z4801 u12 12) u76 76)⟩,⟨⟨Z956,(R (R Z6754 u28 28) u68 68),Z956,Z956⟩,⟨(R u53 Z1877 53),Z7496,(R u53 Z1877 53),(R u53 Z1877 53)⟩,(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R Z5041 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z5856 u63 63) u127 127),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u56 (R u20 Z1195 20) 56),Z6895,(R u56 (R u20 Z1195 20) 56),(R u56 (R u20 Z1195 20) 56)⟩,⟨(R u43 Z2194 43),(R Z7732 u52 52),(R u43 Z2194 43),(R u43 Z2194 43)⟩,Z3503⟩,⟨⟨(R u65 Z430 65),Z6248,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R (R Z1469 u30 30) u61 61),Z7082,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,Z2485,Z3803⟩,⟨⟨(R u7 Z723 7),(R Z6560 u28 28),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u98 (R u65 Z1694 65) 98),(R (R Z7297 u28 28) u80 80),(R u98 (R u65 Z1694 65) 98),(R u98 (R u65 Z1694 65) 98)⟩,(R u53 Z2738 53),(R (R (R (R Z4837 u12 12) u63 63) u76 76) u127 127)⟩,⟨⟨(R u53 Z1027 53),(R (R Z6779 u68 68) u80 80),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R (R Z1945 u34 34) u54 54),(R Z7526 u28 28),(R (R Z1945 u34 34) u54 54),(R (R Z1945 u34 34) u54 54)⟩,(R Z3121 u122 122),(R (R Z5257 u63 63) u127 127)⟩⟩,⟨⟨⟨Z290,(R Z6020 u68 68),Z290,Z290⟩,⟨(R u121 Z1274 121),(R Z6939 u80 80),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u106 Z2279 106),(R (R Z7764 u28 28) u52 52),(R u106 Z2279 106),(R u106 Z2279 106)⟩,Z3570⟩,⟨⟨(R (R Z545 u67 67) u107 107),(R Z6324 u80 80),(R (R Z545 u67 67) u107 107),(R (R Z545 u67 67) u107 107)⟩,⟨(R u126 Z1542 126),(R Z7126 u52 52),(R u126 Z1542 126),(R u126 Z1542 126)⟩,Z2560,Z3862⟩,⟨⟨(R u1 Z814 1),(R Z6668 u52 52),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u98 Z1761 98),(R Z7358 u28 28),(R u98 Z1761 98),(R u98 Z1761 98)⟩,(R (R (R Z2875 u117 117) u120 120) u127 127),(R (R Z4889 u12 12) u76 76)⟩,⟨⟨(R (R Z1101 u30 30) u54 54),(R (R Z6804 u52 52) u68 68),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R u7 Z1990 7),(R Z7564 u52 52),(R u7 Z1990 7),(R u7 Z1990 7)⟩,Z3317,Z5447⟩⟩,⟨⟨⟨(R u71 Z331 71),Z6092,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R Z1363 u28 28),(R (R Z6999 u28 28) u52 52),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2336,(R Z7851 u52 52),Z2336,Z2336⟩,Z3645⟩,⟨⟨Z641,Z6408,Z641,Z641⟩,⟨Z1584,Z7164,Z1584,Z1584⟩,Z2642,(R (R Z4738 u12 12) u76 76)⟩,⟨⟨(R u26 (R u20 Z879 20) 26),(R Z6734 u68 68),(R u26 (R u20 Z879 20) 26),(R u26 (R u20 Z879 20) 26)⟩,⟨(R (R Z1839 u34 34) u52 52),(R (R Z7446 u28 28) u80 80),(R (R Z1839 u34 34) u52 52),(R (R Z1839 u34 34) u52 52)⟩,(R u121 Z2961 121),(R (R Z4978 u63 63) u127 127)⟩,⟨⟨Z1123,(R (R Z6839 u28 28) u68 68),Z1123,Z1123⟩,⟨Z2024,Z7613,Z2024,Z2024⟩,Z3372,(R (R Z5541 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z5725,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u71 Z1165 71),(R (R Z6881 u52 52) u68 68),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u57 (R u43 Z2099 43) 57),(R Z7694 u28 28),(R u57 (R u43 Z2099 43) 57),(R u57 (R u43 Z2099 43) 57)⟩,Z3441⟩,⟨⟨(R u1 Z395 1),Z6192,(R u1 Z395 1),(R u1 Z395 1)⟩,⟨Z1391,Z7062,Z1391,Z1391⟩,Z2454,Z3756⟩,⟨⟨(R (R Z702 u80 80) u110 110),Z6500,(R (R Z702 u80 80) u110 110),(R (R Z702 u80 80) u110 110)⟩,⟨Z1650,(R Z7238 u28 28),Z1650,Z1650⟩,Z2665,(R (R Z4808 u12 12) u76 76)⟩,⟨⟨(R (R Z966 u67 67) u84 84),(R (R Z6764 u68 68) u80 80),(R (R Z966 u67 67) u84 84),(R (R Z966 u67 67) u84 84)⟩,⟨Z1899,Z7507,Z1899,Z1899⟩,Z3103,Z5215⟩⟩,⟨⟨⟨(R u98 (R u65 Z70 65) 98),(R Z5968 u68 68),(R u98 (R u65 Z70 65) 98),(R u98 (R u65 Z70 65) 98)⟩,⟨Z1222,(R Z6899 u52 52),Z1222,Z1222⟩,⟨(R u43 Z2204 43),(R Z7738 u28 28),(R u43 Z2204 43),(R u43 Z2204 43)⟩,Z3519⟩,⟨⟨(R (R Z462 u12 12) u42 42),Z6268,(R (R Z462 u12 12) u42 42),(R (R Z462 u12 12) u42 42)⟩,⟨Z1485,(R Z7093 u52 52),Z1485,Z1485⟩,(R (R Z2503 u80 80) u110 110),Z3829⟩,⟨⟨(R u71 Z746 71),Z6584,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u65 Z1701 65),(R (R Z7305 u52 52) u80 80),(R u65 Z1701 65),(R u65 Z1701 65)⟩,(R u126 Z2816 126),(R (R Z4843 u12 12) u76 76)⟩,⟨⟨Z1054,(R (R Z6786 u68 68) u80 80),Z1054,Z1054⟩,⟨(R u98 Z1956 98),(R Z7530 u28 28),(R u98 Z1956 98),(R u98 Z1956 98)⟩,(R (R u62 (R (R (R (R Z3194 u30 30) u54 54) u58 58) u61 61) 62) u64 64),(R (R Z5291 u63 63) u127 127)⟩⟩,⟨⟨⟨(R Z296 u69 69),Z6036,(R Z296 u69 69),(R Z296 u69 69)⟩,⟨(R u121 Z1280 121),Z6954,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R (R Z2293 u76 76) u107 107),Z7824,(R (R Z2293 u76 76) u107 107),(R (R Z2293 u76 76) u107 107)⟩,Z3609⟩,⟨⟨Z609,(R Z6348 u80 80),Z609,Z609⟩,⟨Z1554,Z7139,Z1554,Z1554⟩,(R u98 Z2589 98),Z3868⟩,⟨⟨(R u65 Z843 65),Z6688,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u43 Z1773 43),(R Z7395 u52 52),(R u43 Z1773 43),(R u43 Z1773 43)⟩,(R (R u56 (R (R Z2899 u52 52) u54 54) 56) u64 64),(R (R (R (R Z4903 u12 12) u63 63) u76 76) u127 127)⟩,⟨⟨Z1106,(R Z6813 u68 68),Z1106,Z1106⟩,⟨(R u7 Z1996 7),Z7581,(R u7 Z1996 7),(R u7 Z1996 7)⟩,Z3321,(R (R Z5487 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u7 Z335 7),(R Z6112 u80 80),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1370,Z7037,Z1370,Z1370⟩,(R u62 Z2351 62),Z3658⟩,⟨⟨(R Z649 u69 69),Z6428,(R Z649 u69 69),(R Z649 u69 69)⟩,⟨Z1600,(R Z7178 u28 28),Z1600,Z1600⟩,Z2646,(R (R Z4744 u12 12) u76 76)⟩,⟨⟨(R (R Z912 u84 84) u90 90),(R Z6739 u68 68),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R u98 Z1847 98),(R Z7469 u80 80),(R u98 Z1847 98),(R u98 Z1847 98)⟩,Z3018,Z4991⟩,⟨⟨Z1127,(R (R Z6844 u28 28) u68 68),Z1127,Z1127⟩,⟨(R u56 Z2044 56),Z7624,(R u56 Z2044 56),(R u56 Z2044 56)⟩,Z3378,(R (R Z5576 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),(R (R Z5742 u63 63) u127 127),(R (R (R u65 Z34 65) u67 67) u69 69),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,⟨(R u71 Z1172 71),(R Z6886 u80 80),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u121 Z2126 121),Z7715,(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3469⟩,⟨⟨(R u1 Z405 1),Z6212,(R u1 Z405 1),(R u1 Z405 1)⟩,⟨(R (R (R Z1441 u76 76) u84 84) u90 90),(R Z7066 u52 52),(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R (R Z1441 u76 76) u84 84) u90 90)⟩,Z2461,Z3763⟩,⟨⟨(R u7 Z707 7),Z6524,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R Z1656 u80 80),(R Z7248 u28 28),(R Z1656 u80 80),(R Z1656 u80 80)⟩,Z2706,(R (R Z4818 u12 12) u76 76)⟩,⟨⟨(R u20 Z971 20),(R (R Z6769 u28 28) u68 68),(R u20 Z971 20),(R u20 Z971 20)⟩,⟨(R (R Z1921 u69 69) u117 117),Z7515,(R (R Z1921 u69 69) u117 117),(R (R Z1921 u69 69) u117 117)⟩,Z3107,Z5222⟩⟩,⟨⟨⟨Z247,(R Z5984 u68 68),Z247,Z247⟩,⟨(R Z1232 u120 120),(R Z6922 u28 28),(R Z1232 u120 120),(R Z1232 u120 120)⟩,⟨(R u43 Z2209 43),(R Z7750 u28 28),(R u43 Z2209 43),(R u43 Z2209 43)⟩,Z3528⟩,⟨⟨Z493,(R Z6288 u52 52),Z493,Z493⟩,⟨Z1496,(R Z7105 u52 52),Z1496,Z1496⟩,(R u57 Z2509 57),Z3837⟩,⟨⟨(R Z754 u80 80),Z6632,(R Z754 u80 80),(R Z754 u80 80)⟩,⟨(R u106 (R u98 Z1743 98) 106),(R Z7322 u28 28),(R u106 (R u98 Z1743 98) 106),(R u106 (R u98 Z1743 98) 106)⟩,(R u56 (R u53 Z2828 53) 56),(R (R Z4857 u12 12) u76 76)⟩,⟨⟨(R (R Z1074 u69 69) u117 117),(R Z6794 u68 68),(R (R Z1074 u69 69) u117 117),(R (R Z1074 u69 69) u117 117)⟩,⟨Z1966,Z7551,Z1966,Z1966⟩,(R u126 Z3201 126),(R (R Z5306 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u7 Z314 7),Z6052,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R (R (R u26 Z1312 26) u28 28) u58 58),(R Z6961 u28 28),(R (R (R u26 Z1312 26) u28 28) u58 58),(R (R (R u26 Z1312 26) u28 28) u58 58)⟩,⟨Z2308,(R Z7830 u52 52),Z2308,Z2308⟩,Z3615⟩,⟨⟨(R Z621 u5 5),(R Z6364 u28 28),(R Z621 u5 5),(R Z621 u5 5)⟩,⟨Z1564,Z7152,Z1564,Z1564⟩,(R u98 Z2605 98),Z3876⟩,⟨⟨(R u65 Z851 65),(R Z6712 u52 52),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R (R Z1815 u67 67) u107 107),(R Z7408 u80 80),(R (R Z1815 u67 67) u107 107),(R (R Z1815 u67 67) u107 107)⟩,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R Z4936 u63 63) u127 127)⟩,⟨⟨Z1110,(R (R Z6819 u28 28) u68 68),Z1110,Z1110⟩,⟨(R u71 Z2012 71),(R Z7588 u28 28),(R u71 Z2012 71),(R u71 Z2012 71)⟩,Z3333,(R (R Z5498 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u7 Z339 7),Z6128,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1375,Z7047,Z1375,Z1375⟩,(R u62 Z2364 62),Z3675⟩,⟨⟨Z653,Z6448,Z653,Z653⟩,⟨(R Z1604 u127 127),(R Z7186 u52 52),(R Z1604 u127 127),(R Z1604 u127 127)⟩,Z2651,(R (R (R (R Z4750 u12 12) u63 63) u76 76) u127 127)⟩,⟨⟨(R (R Z916 u84 84) u90 90),(R Z6744 u68 68),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R u98 Z1855 98),(R (R Z7477 u52 52) u80 80),(R u98 Z1855 98),(R u98 Z1855 98)⟩,(R u57 (R u43 Z3032 43) 57),(R (R Z5001 u63 63) u127 127)⟩,⟨⟨(R u7 Z1135 7),(R (R Z6854 u52 52) u68 68),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2058,(R Z7632 u52 52),Z2058,Z2058⟩,Z3386,(R (R Z5607 u63 63) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z5656,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u7 Z1145 7),(R Z6869 u68 68),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R Z2077 u120 120),(R Z7641 u52 52),(R Z2077 u120 120),(R Z2077 u120 120)⟩,Z3415⟩,⟨⟨(R u71 Z363 71),Z6160,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1381,Z7054,Z1381,Z1381⟩,Z2429,Z3722⟩,⟨⟨Z667,Z6472,Z667,Z667⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z7208,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,Z2658,(R (R Z4778 u12 12) u76 76)⟩,⟨⟨(R u20 Z926 20),(R Z6750 u68 68),(R u20 Z926 20),(R u20 Z926 20)⟩,⟨Z1871,(R (R Z7486 u52 52) u80 80),Z1871,Z1871⟩,(R u121 Z3059 121),Z5029⟩⟩,⟨⟨⟨(R u1 Z40 1),Z5838,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u56 (R u20 Z1189 20) 56),(R Z6891 u28 28),(R u56 (R u20 Z1189 20) 56),(R u56 (R u20 Z1189 20) 56)⟩,⟨(R u106 (R u98 Z2177 98) 106),Z7727,(R u106 (R u98 Z2177 98) 106),(R u106 (R u98 Z2177 98) 106)⟩,Z3475⟩,⟨⟨(R u65 Z424 65),(R Z6236 u80 80),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1459,(R Z7075 u80 80),Z1459,Z1459⟩,(R Z2475 u64 64),Z3783⟩,⟨⟨(R u7 Z719 7),(R Z6548 u28 28),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u1 Z1675 1),(R Z7290 u52 52),(R u1 Z1675 1),(R u1 Z1675 1)⟩,(R u53 Z2731 53),(R (R Z4827 u12 12) u76 76)⟩,⟨⟨(R (R (R u20 Z996 20) u28 28) u52 52),(R Z6775 u68 68),(R (R (R u20 Z996 20) u28 28) u52 52),(R (R (R u20 Z996 20) u28 28) u52 52)⟩,⟨Z1928,(R Z7520 u52 52),Z1928,Z1928⟩,(R Z3118 u122 122),Z5240⟩⟩,⟨⟨⟨(R Z270 u5 5),(R Z6008 u68 68),(R Z270 u5 5),(R Z270 u5 5)⟩,⟨(R u57 (R u26 Z1242 26) 57),(R Z6933 u80 80),(R u57 (R u26 Z1242 26) 57),(R u57 (R u26 Z1242 26) 57)⟩,⟨(R u43 Z2250 43),(R Z7760 u28 28),(R u43 Z2250 43),(R u43 Z2250 43)⟩,Z3564⟩,⟨⟨(R (R (R Z541 u67 67) u76 76) u107 107),(R Z6308 u80 80),(R (R (R Z541 u67 67) u76 76) u107 107),(R (R (R Z541 u67 67) u76 76) u107 107)⟩,⟨(R u126 Z1535 126),Z7123,(R u126 Z1535 126),(R u126 Z1535 126)⟩,(R u121 Z2542 121),Z3859⟩,⟨⟨(R Z783 u12 12),Z6656,(R Z783 u12 12),(R Z783 u12 12)⟩,⟨(R u106 (R u98 Z1755 98) 106),(R Z7353 u28 28),(R u106 (R u98 Z1755 98) 106),(R u106 (R u98 Z1755 98) 106)⟩,(R (R (R Z2872 u117 117) u120 120) u127 127),(R (R Z4883 u12 12) u76 76)⟩,⟨⟨Z1082,(R Z6801 u68 68),Z1082,Z1082⟩,⟨(R u7 Z1984 7),Z7560,(R u7 Z1984 7),(R u7 Z1984 7)⟩,(R u126 Z3303 126),Z5431⟩⟩,⟨⟨⟨(R u71 Z321 71),Z6076,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1358,(R Z6990 u52 52),Z1358,Z1358⟩,⟨(R Z2319 u61 61),(R Z7844 u52 52),(R Z2319 u61 61),(R Z2319 u61 61)⟩,Z3620⟩,⟨⟨Z631,Z6392,Z631,Z631⟩,⟨Z1580,Z7160,Z1580,Z1580⟩,(R Z2634 u52 52),(R (R Z4734 u12 12) u76 76)⟩,⟨⟨Z864,(R Z6731 u68 68),Z864,Z864⟩,⟨Z1825,(R (R Z7432 u52 52) u80 80),Z1825,Z1825⟩,(R u121 Z2958 121),Z4968⟩,⟨⟨Z1118,(R Z6834 u68 68),Z1118,Z1118⟩,⟨(R u71 Z2021 71),(R Z7594 u28 28),(R u71 Z2021 71),(R u71 Z2021 71)⟩,Z3353,(R (R Z5531 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u3 3) u5 5),(R (R Z5692 u63 63) u127 127),(R (R (R u1 Z18 1) u3 3) u5 5),(R (R (R u1 Z18 1) u3 3) u5 5)⟩,⟨(R u71 Z1158 71),(R (R Z6876 u52 52) u68 68),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R Z2081 u120 120),(R Z7691 u28 28),(R Z2081 u120 120),(R Z2081 u120 120)⟩,Z3427⟩,⟨⟨Z387,Z6180,Z387,Z387⟩,⟨Z1388,(R Z7058 u28 28),Z1388,Z1388⟩,(R Z2451 u127 127),Z3750⟩,⟨⟨Z695,(R Z6488 u52 52),Z695,Z695⟩,⟨Z1639,Z7216,Z1639,Z1639⟩,Z2662,(R (R Z4805 u12 12) u76 76)⟩,⟨⟨Z958,(R Z6755 u68 68),Z958,Z958⟩,⟨(R u53 Z1879 53),Z7497,(R u53 Z1879 53),(R u53 Z1879 53)⟩,(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R Z5046 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z5956 u68 68),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u56 Z1197 56),Z6896,(R u56 Z1197 56),(R u56 Z1197 56)⟩,⟨(R u43 Z2196 43),(R Z7734 u28 28),(R u43 Z2196 43),(R u43 Z2196 43)⟩,Z3505⟩,⟨⟨(R u65 Z431 65),Z6252,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R (R Z1470 u30 30) u61 61),Z7084,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,Z2488,Z3823⟩,⟨⟨(R u7 Z725 7),(R Z6568 u28 28),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u98 (R u65 Z1695 65) 98),(R Z7298 u80 80),(R u98 (R u65 Z1695 65) 98),(R u98 (R u65 Z1695 65) 98)⟩,(R (R (R u53 Z2740 53) u54 54) u61 61),(R (R Z4838 u12 12) u76 76)⟩,⟨⟨(R u53 Z1032 53),(R (R Z6780 u68 68) u80 80),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R (R Z1950 u34 34) u54 54),(R Z7527 u28 28),(R (R Z1950 u34 34) u54 54),(R (R Z1950 u34 34) u54 54)⟩,(R Z3123 u122 122),Z5260⟩⟩,⟨⟨⟨Z293,(R (R Z6024 u52 52) u68 68),Z293,Z293⟩,⟨(R u121 Z1276 121),(R Z6941 u80 80),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u106 Z2280 106),(R Z7765 u28 28),(R u106 Z2280 106),(R u106 Z2280 106)⟩,Z3572⟩,⟨⟨Z599,(R Z6328 u80 80),Z599,Z599⟩,⟨(R u126 Z1546 126),(R Z7130 u28 28),(R u126 Z1546 126),(R u126 Z1546 126)⟩,(R (R (R (R Z2581 u34 34) u52 52) u54 54) u58 58),Z3863⟩,⟨⟨(R u1 Z817 1),Z6672,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1765,Z7366,Z1765,Z1765⟩,(R (R Z2876 u120 120) u127 127),(R (R Z4892 u12 12) u76 76)⟩,⟨⟨(R (R Z1102 u30 30) u54 54),(R Z6807 u68 68),(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨(R u7 Z1992 7),(R Z7566 u52 52),(R u7 Z1992 7),(R u7 Z1992 7)⟩,Z3318,(R (R Z5453 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u71 Z332 71),Z6100,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R Z1364 u28 28),(R Z7029 u52 52),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R Z2342 u110 110),(R Z7852 u52 52),(R Z2342 u110 110),(R Z2342 u110 110)⟩,Z3647⟩,⟨⟨Z644,(R Z6412 u28 28),Z644,Z644⟩,⟨Z1585,(R Z7165 u52 52),Z1585,Z1585⟩,Z2643,(R (R Z4739 u12 12) u76 76)⟩,⟨⟨(R u26 Z882 26),(R Z6735 u68 68),(R u26 Z882 26),(R u26 Z882 26)⟩,⟨(R (R Z1844 u34 34) u52 52),(R (R Z7448 u28 28) u80 80),(R (R Z1844 u34 34) u52 52),(R (R Z1844 u34 34) u52 52)⟩,(R u121 Z2962 121),Z4980⟩,⟨⟨Z1124,(R (R Z6841 u28 28) u68 68),Z1124,Z1124⟩,⟨Z2030,Z7615,Z2030,Z2030⟩,Z3373,Z5559⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z5727,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u71 Z1167 71),(R (R Z6883 u52 52) u68 68),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u121 (R u106 Z2115 106) 121),(R (R Z7695 u28 28) u52 52),(R u121 (R u106 Z2115 106) 121),(R u121 (R u106 Z2115 106) 121)⟩,Z3443⟩,⟨⟨(R u1 Z396 1),(R Z6196 u28 28),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨Z1392,Z7063,Z1392,Z1392⟩,Z2456,Z3759⟩,⟨⟨(R Z703 u110 110),Z6508,(R Z703 u110 110),(R Z703 u110 110)⟩,⟨(R Z1653 u80 80),Z7241,(R Z1653 u80 80),(R Z1653 u80 80)⟩,Z2694,(R (R (R (R Z4812 u12 12) u63 63) u76 76) u127 127)⟩,⟨⟨(R (R Z967 u67 67) u84 84),(R Z6765 u68 68),(R (R Z967 u67 67) u84 84),(R (R Z967 u67 67) u84 84)⟩,⟨Z1908,Z7508,Z1908,Z1908⟩,Z3104,Z5216⟩⟩,⟨⟨⟨(R u98 (R u65 Z71 65) 98),(R (R Z5972 u68 68) u80 80),(R u98 (R u65 Z71 65) 98),(R u98 (R u65 Z71 65) 98)⟩,⟨(R Z1229 u84 84),Z6900,(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R u43 Z2206 43),(R Z7740 u28 28),(R u43 Z2206 43),(R u43 Z2206 43)⟩,Z3521⟩,⟨⟨(R u106 Z473 106),Z6272,(R u106 Z473 106),(R u106 Z473 106)⟩,⟨Z1487,Z7096,Z1487,Z1487⟩,(R (R Z2504 u80 80) u110 110),Z3830⟩,⟨⟨(R u71 Z748 71),Z6588,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u65 Z1703 65),Z7313,(R u65 Z1703 65),(R u65 Z1703 65)⟩,(R u126 Z2818 126),(R (R (R (R Z4848 u12 12) u63 63) u76 76) u127 127)⟩,⟨⟨(R Z1070 u69 69),(R (R Z6788 u68 68) u80 80),(R Z1070 u69 69),(R Z1070 u69 69)⟩,⟨(R u98 Z1957 98),Z7547,(R u98 Z1957 98),(R u98 Z1957 98)⟩,(R u126 Z3195 126),Z5293⟩⟩,⟨⟨⟨(R Z297 u69 69),Z6040,(R Z297 u69 69),(R Z297 u69 69)⟩,⟨(R Z1282 u90 90),Z6955,(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2295,(R Z7825 u52 52),Z2295,Z2295⟩,Z3610⟩,⟨⟨Z615,Z6352,Z615,Z615⟩,⟨Z1555,Z7141,Z1555,Z1555⟩,(R u98 Z2592 98),Z3873⟩,⟨⟨(R u65 Z845 65),Z6700,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R Z1788 u3 3),(R Z7398 u80 80),(R Z1788 u3 3),(R Z1788 u3 3)⟩,(R (R u56 (R (R Z2900 u52 52) u54 54) 56) u64 64),Z4926⟩,⟨⟨Z1107,(R Z6814 u68 68),Z1107,Z1107⟩,⟨(R u7 Z1997 7),Z7583,(R u7 Z1997 7),(R u7 Z1997 7)⟩,Z3322,Z5489⟩⟩,⟨⟨⟨(R u7 Z336 7),Z6116,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1372,(R Z7038 u80 80),Z1372,Z1372⟩,(R u62 Z2356 62),Z3663⟩,⟨⟨(R Z650 u69 69),Z6432,(R Z650 u69 69),(R Z650 u69 69)⟩,⟨(R Z1601 u127 127),Z7179,(R Z1601 u127 127),(R Z1601 u127 127)⟩,Z2647,(R (R Z4745 u12 12) u76 76)⟩,⟨⟨(R Z913 u84 84),(R Z6741 u68 68),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1849,(R Z7470 u80 80),Z1849,Z1849⟩,(R u57 Z3020 57),Z4994⟩,⟨⟨Z1128,(R (R Z6845 u28 28) u68 68),Z1128,Z1128⟩,⟨(R u56 Z2047 56),(R Z7625 u52 52),(R u56 Z2047 56),(R u56 Z2047 56)⟩,Z3382,(R (R Z5580 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨Z35,(R (R Z5746 u63 63) u127 127),Z35,Z35⟩,⟨(R u71 Z1174 71),Z6887,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u121 Z2128 121),(R Z7716 u52 52),(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3470⟩,⟨⟨(R u65 Z415 65),Z6216,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R (R (R Z1444 u76 76) u84 84) u90 90),(R Z7068 u80 80),(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R (R Z1444 u76 76) u84 84) u90 90)⟩,Z2463,Z3775⟩,⟨⟨(R u7 Z710 7),(R Z6528 u52 52),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R Z1657 u80 80),(R Z7252 u28 28),(R Z1657 u80 80),(R Z1657 u80 80)⟩,(R (R Z2714 u84 84) u120 120),(R (R Z4819 u12 12) u76 76)⟩,⟨⟨(R u20 Z973 20),(R Z6770 u68 68),(R u20 Z973 20),(R u20 Z973 20)⟩,⟨(R (R Z1922 u69 69) u117 117),Z7516,(R (R Z1922 u69 69) u117 117),(R (R Z1922 u69 69) u117 117)⟩,Z3114,Z5223⟩⟩,⟨⟨⟨Z264,(R Z5988 u68 68),Z264,Z264⟩,⟨(R (R Z1233 u84 84) u120 120),Z6923,(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨(R u43 Z2212 43),(R Z7751 u28 28),(R u43 Z2212 43),(R u43 Z2212 43)⟩,Z3530⟩,⟨⟨(R u43 Z506 43),Z6292,(R u43 Z506 43),(R u43 Z506 43)⟩,⟨Z1497,Z7107,Z1497,Z1497⟩,(R u57 (R u53 Z2512 53) 57),Z3839⟩,⟨⟨Z774,Z6636,Z774,Z774⟩,⟨(R u106 (R u98 Z1746 98) 106),Z7325,(R u106 (R u98 Z1746 98) 106),(R u106 (R u98 Z1746 98) 106)⟩,(R u56 Z2831 56),(R (R (R (R Z4858 u12 12) u63 63) u76 76) u127 127)⟩,⟨⟨(R (R Z1075 u69 69) u117 117),(R Z6795 u68 68),(R (R Z1075 u69 69) u117 117),(R (R Z1075 u69 69) u117 117)⟩,⟨(R u98 Z1969 98),(R Z7555 u52 52),(R u98 Z1969 98),(R u98 Z1969 98)⟩,(R u126 Z3203 126),(R (R Z5312 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u7 Z315 7),Z6056,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),(R Z6969 u52 52),(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58)⟩,⟨Z2310,(R Z7832 u52 52),Z2310,Z2310⟩,Z3616⟩,⟨⟨(R Z623 u5 5),Z6368,(R Z623 u5 5),(R Z623 u5 5)⟩,⟨Z1574,Z7153,Z1574,Z1574⟩,(R Z2608 u122 122),Z3877⟩,⟨⟨(R u65 Z853 65),(R Z6713 u68 68),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R (R Z1816 u67 67) u107 107),(R (R Z7409 u52 52) u80 80),(R (R Z1816 u67 67) u107 107),(R (R Z1816 u67 67) u107 107)⟩,(R u121 Z2954 121),Z4955⟩,⟨⟨Z1112,(R (R Z6827 u52 52) u68 68),Z1112,Z1112⟩,⟨(R u71 Z2013 71),(R Z7590 u28 28),(R u71 Z2013 71),(R u71 Z2013 71)⟩,Z3335,(R (R Z5502 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u7 Z340 7),Z6136,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1376,Z7048,Z1376,Z1376⟩,(R u62 Z2368 62),Z3689⟩,⟨⟨Z654,Z6452,Z654,Z654⟩,⟨(R Z1605 u127 127),(R (R Z7200 u52 52) u80 80),(R Z1605 u127 127),(R Z1605 u127 127)⟩,Z2652,(R (R Z4770 u12 12) u76 76)⟩,⟨⟨Z917,(R Z6745 u68 68),Z917,Z917⟩,⟨(R u98 Z1856 98),(R Z7479 u80 80),(R u98 Z1856 98),(R u98 Z1856 98)⟩,(R u57 Z3033 57),Z5004⟩,⟨⟨(R u7 Z1137 7),(R Z6864 u68 68),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2061,(R Z7633 u28 28),Z2061,Z2061⟩,Z3388,(R (R Z5631 u63 63) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z5658,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u7 Z1146 7),(R (R Z6872 u52 52) u68 68),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2078,(R Z7685 u52 52),Z2078,Z2078⟩,Z3422⟩,⟨⟨(R u71 Z364 71),Z6168,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1384,Z7055,Z1384,Z1384⟩,(R (R Z2448 u107 107) u127 127),Z3729⟩,⟨⟨Z683,Z6476,Z683,Z683⟩,⟨Z1633,Z7210,Z1633,Z1633⟩,Z2659,(R (R Z4782 u12 12) u76 76)⟩,⟨⟨(R Z943 u3 3),(R Z6751 u68 68),(R Z943 u3 3),(R Z943 u3 3)⟩,⟨Z1873,(R Z7491 u28 28),Z1873,Z1873⟩,Z3071,Z5031⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z5842 u63 63) u127 127),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u56 Z1191 56),Z6892,(R u56 Z1191 56),(R u56 Z1191 56)⟩,⟨(R (R (R u106 Z2185 106) u110 110) u122 122),(R Z7728 u52 52),(R (R (R u106 Z2185 106) u110 110) u122 122),(R (R (R u106 Z2185 106) u110 110) u122 122)⟩,Z3500⟩,⟨⟨(R u65 Z427 65),Z6240,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1461,(R Z7077 u80 80),Z1461,Z1461⟩,(R Z2478 u64 64),Z3784⟩,⟨⟨(R u7 Z720 7),(R Z6552 u28 28),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u98 (R u65 Z1689 65) 98),(R Z7293 u80 80),(R u98 (R u65 Z1689 65) 98),(R u98 (R u65 Z1689 65) 98)⟩,(R u53 Z2732 53),(R (R Z4832 u12 12) u76 76)⟩,⟨⟨Z1023,(R (R Z6777 u52 52) u68 68),Z1023,Z1023⟩,⟨Z1933,(R Z7522 u28 28),Z1933,Z1933⟩,(R Z3119 u122 122),(R (R Z5246 u63 63) u127 127)⟩⟩,⟨⟨⟨(R Z271 u5 5),(R Z6012 u68 68),(R Z271 u5 5),(R Z271 u5 5)⟩,⟨(R u57 (R u26 Z1245 26) 57),(R (R Z6936 u28 28) u80 80),(R u57 (R u26 Z1245 26) 57),(R u57 (R u26 Z1245 26) 57)⟩,⟨Z2259,(R (R Z7761 u28 28) u52 52),Z2259,Z2259⟩,Z3566⟩,⟨⟨(R (R (R Z543 u67 67) u76 76) u107 107),(R (R Z6312 u28 28) u80 80),(R (R (R Z543 u67 67) u76 76) u107 107),(R (R (R Z543 u67 67) u76 76) u107 107)⟩,⟨(R u126 Z1536 126),Z7124,(R u126 Z1536 126),(R u126 Z1536 126)⟩,(R u121 Z2547 121),Z3860⟩,⟨⟨(R Z784 u12 12),Z6660,(R Z784 u12 12),(R Z784 u12 12)⟩,⟨(R u106 (R u98 Z1756 98) 106),(R Z7355 u28 28),(R u106 (R u98 Z1756 98) 106),(R u106 (R u98 Z1756 98) 106)⟩,(R (R (R Z2873 u117 117) u120 120) u127 127),(R (R Z4884 u12 12) u76 76)⟩,⟨⟨Z1088,(R Z6802 u68 68),Z1088,Z1088⟩,⟨(R u7 Z1986 7),Z7561,(R u7 Z1986 7),(R u7 Z1986 7)⟩,(R u126 Z3306 126),(R (R Z5442 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u71 Z322 71),Z6080,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1359,(R Z6996 u28 28),Z1359,Z1359⟩,⟨Z2332,(R Z7846 u52 52),Z2332,Z2332⟩,Z3642⟩,⟨⟨Z632,Z6400,Z632,Z632⟩,⟨Z1581,(R Z7161 u52 52),Z1581,Z1581⟩,(R Z2635 u52 52),(R (R Z4736 u12 12) u76 76)⟩,⟨⟨(R u26 (R u20 Z875 20) 26),(R Z6732 u68 68),(R u26 (R u20 Z875 20) 26),(R u26 (R u20 Z875 20) 26)⟩,⟨Z1827,(R (R Z7442 u52 52) u80 80),Z1827,Z1827⟩,(R u121 Z2959 121),Z4971⟩,⟨⟨Z1119,(R Z6835 u68 68),Z1119,Z1119⟩,⟨(R u71 Z2022 71),(R (R Z7595 u28 28) u52 52),(R u71 Z2022 71),(R u71 Z2022 71)⟩,Z3355,Z5534⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z5701 u63 63) u127 127),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u71 Z1161 71),(R Z6878 u68 68),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R Z2082 u120 120),(R Z7692 u28 28),(R Z2082 u120 120),(R Z2082 u120 120)⟩,Z3428⟩,⟨⟨(R u1 Z389 1),Z6184,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1389,Z7059,Z1389,Z1389⟩,(R (R Z2452 u107 107) u127 127),Z3753⟩,⟨⟨(R (R Z700 u80 80) u110 110),Z6492,(R (R Z700 u80 80) u110 110),(R (R Z700 u80 80) u110 110)⟩,⟨Z1641,(R Z7217 u28 28),Z1641,Z1641⟩,Z2663,(R (R Z4806 u12 12) u76 76)⟩,⟨⟨Z961,(R Z6759 u68 68),Z961,Z961⟩,⟨(R u53 Z1885 53),(R Z7499 u52 52),(R u53 Z1885 53),(R u53 Z1885 53)⟩,(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R (R Z5050 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u98 (R u65 Z68 65) 98),(R Z5960 u68 68),(R u98 (R u65 Z68 65) 98),(R u98 (R u65 Z68 65) 98)⟩,⟨(R u56 (R u20 Z1200 20) 56),Z6897,(R u56 (R u20 Z1200 20) 56),(R u56 (R u20 Z1200 20) 56)⟩,⟨(R u43 Z2198 43),(R Z7736 u28 28),(R u43 Z2198 43),(R u43 Z2198 43)⟩,Z3512⟩,⟨⟨Z436,(R Z6256 u28 28),Z436,Z436⟩,⟨Z1475,Z7088,Z1475,Z1475⟩,Z2497,Z3827⟩,⟨⟨(R u71 Z742 71),Z6576,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u65 Z1698 65),(R Z7300 u80 80),(R u65 Z1698 65),(R u65 Z1698 65)⟩,(R (R (R u53 Z2741 53) u54 54) u61 61),(R (R Z4841 u12 12) u76 76)⟩,⟨⟨(R u53 Z1038 53),(R (R Z6782 u68 68) u80 80),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u98 Z1951 98),(R Z7528 u28 28),(R u98 Z1951 98),(R u98 Z1951 98)⟩,(R u126 (R u121 Z3156 121) 126),Z5261⟩⟩,⟨⟨⟨(R Z294 u69 69),(R Z6028 u68 68),(R Z294 u69 69),(R Z294 u69 69)⟩,⟨(R u121 Z1277 121),(R (R Z6944 u52 52) u80 80),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u106 Z2282 106),(R (R Z7768 u28 28) u52 52),(R u106 Z2282 106),(R u106 Z2282 106)⟩,Z3589⟩,⟨⟨Z605,(R Z6332 u80 80),Z605,Z605⟩,⟨(R Z1547 u90 90),(R Z7132 u28 28),(R Z1547 u90 90),(R Z1547 u90 90)⟩,(R (R (R Z2582 u52 52) u54 54) u58 58),Z3864⟩,⟨⟨(R u1 Z823 1),Z6680,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u43 Z1767 43),(R Z7381 u52 52),(R u43 Z1767 43),(R u43 Z1767 43)⟩,(R (R Z2877 u117 117) u127 127),(R (R (R (R Z4893 u12 12) u63 63) u76 76) u127 127)⟩,⟨⟨Z1103,(R (R Z6808 u28 28) u68 68),Z1103,Z1103⟩,⟨(R u7 Z1993 7),(R Z7568 u28 28),(R u7 Z1993 7),(R u7 Z1993 7)⟩,Z3319,Z5457⟩⟩,⟨⟨⟨(R u71 (R (R Z333 u67 67) u69 69) 71),Z6104,(R u71 (R (R Z333 u67 67) u69 69) 71),(R u71 (R (R Z333 u67 67) u69 69) 71)⟩,⟨Z1368,(R Z7034 u52 52),Z1368,Z1368⟩,(R Z2344 u110 110),Z3651⟩,⟨⟨(R Z646 u69 69),Z6416,(R Z646 u69 69),(R Z646 u69 69)⟩,⟨Z1590,(R Z7168 u52 52),Z1590,Z1590⟩,Z2644,(R (R Z4740 u12 12) u76 76)⟩,⟨⟨Z897,(R Z6736 u68 68),Z897,Z897⟩,⟨(R u98 Z1845 98),(R (R Z7449 u28 28) u80 80),(R u98 Z1845 98),(R u98 Z1845 98)⟩,(R u121 Z2963 121),Z4983⟩,⟨⟨Z1125,(R (R Z6842 u28 28) u68 68),Z1125,Z1125⟩,⟨Z2041,(R Z7616 u52 52),Z2041,Z2041⟩,Z3375,(R (R Z5565 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R Z5731 u63 63) u127 127),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u71 Z1169 71),Z6884,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u121 (R u106 Z2117 106) 121),(R Z7696 u28 28),(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,Z3445⟩,⟨⟨(R u1 Z398 1),Z6200,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1393,Z7064,Z1393,Z1393⟩,Z2458,Z3760⟩,⟨⟨(R (R Z704 u80 80) u110 110),Z6512,(R (R Z704 u80 80) u110 110),(R (R Z704 u80 80) u110 110)⟩,⟨Z1654,Z7244,Z1654,Z1654⟩,Z2695,(R (R Z4814 u12 12) u76 76)⟩,⟨⟨(R (R Z968 u67 67) u84 84),(R Z6767 u68 68),(R (R Z968 u67 67) u84 84),(R (R Z968 u67 67) u84 84)⟩,⟨(R Z1919 u69 69),(R Z7510 u52 52),(R Z1919 u69 69),(R Z1919 u69 69)⟩,Z3105,Z5217⟩⟩,⟨⟨⟨(R u20 Z157 20),(R Z5976 u68 68),(R u20 Z157 20),(R u20 Z157 20)⟩,⟨(R (R Z1230 u84 84) u120 120),Z6918,(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,⟨(R u43 Z2207 43),(R Z7748 u28 28),(R u43 Z2207 43),(R u43 Z2207 43)⟩,Z3522⟩,⟨⟨(R u106 Z484 106),Z6276,(R u106 Z484 106),(R u106 Z484 106)⟩,⟨Z1490,(R Z7097 u28 28),Z1490,Z1490⟩,(R (R Z2506 u80 80) u110 110),Z3832⟩,⟨⟨(R u71 Z749 71),Z6592,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u65 Z1704 65),Z7315,(R u65 Z1704 65),(R u65 Z1704 65)⟩,(R (R Z2821 u117 117) u120 120),(R (R Z4852 u12 12) u76 76)⟩,⟨⟨(R (R Z1072 u69 69) u117 117),(R (R Z6789 u68 68) u80 80),(R (R Z1072 u69 69) u117 117),(R (R Z1072 u69 69) u117 117)⟩,⟨(R u98 Z1962 98),Z7548,(R u98 Z1962 98),(R u98 Z1962 98)⟩,(R u126 Z3197 126),(R (R Z5297 u63 63) u127 127)⟩⟩,⟨⟨⟨(R Z298 u69 69),(R Z6044 u80 80),(R Z298 u69 69),(R Z298 u69 69)⟩,⟨(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58),Z6956,(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58)⟩,⟨Z2299,Z7827,Z2299,Z2299⟩,Z3611⟩,⟨⟨Z618,Z6356,Z618,Z618⟩,⟨Z1558,Z7142,Z1558,Z1558⟩,(R u98 Z2598 98),Z3874⟩,⟨⟨(R u65 Z847 65),(R Z6704 u52 52),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R (R Z1813 u67 67) u107 107),(R Z7400 u80 80),(R (R Z1813 u67 67) u107 107),(R (R Z1813 u67 67) u107 107)⟩,(R (R u56 (R (R Z2904 u52 52) u54 54) 56) u64 64),Z4929⟩,⟨⟨Z1108,(R (R Z6816 u52 52) u68 68),Z1108,Z1108⟩,⟨(R u71 Z2007 71),Z7584,(R u71 Z2007 71),(R u71 Z2007 71)⟩,Z3326,(R (R Z5493 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u7 Z337 7),Z6120,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1373,Z7044,Z1373,Z1373⟩,(R u62 Z2358 62),Z3665⟩,⟨⟨(R Z651 u69 69),Z6440,(R Z651 u69 69),(R Z651 u69 69)⟩,⟨(R Z1602 u127 127),Z7181,(R Z1602 u127 127),(R Z1602 u127 127)⟩,Z2648,(R (R Z4746 u12 12) u76 76)⟩,⟨⟨(R (R Z914 u84 84) u90 90),(R Z6742 u68 68),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z1850,(R (R Z7472 u52 52) u80 80),Z1850,Z1850⟩,(R u57 (R u43 Z3021 43) 57),Z4995⟩,⟨⟨Z1129,(R (R (R Z6846 u28 28) u52 52) u68 68),Z1129,Z1129⟩,⟨Z2048,Z7627,Z2048,Z2048⟩,Z3384,(R (R Z5597 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R (R Z5822 u63 63) u127 127),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u71 Z1175 71),Z6888,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u106 (R u98 Z2164 98) 106),Z7723,(R u106 (R u98 Z2164 98) 106),(R u106 (R u98 Z2164 98) 106)⟩,Z3471⟩,⟨⟨(R u65 Z418 65),Z6224,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),(R Z7069 u80 80),(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,Z2465,Z3776⟩,⟨⟨(R u7 Z713 7),Z6532,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R Z1658 u80 80),(R Z7253 u28 28),(R Z1658 u80 80),(R Z1658 u80 80)⟩,(R (R Z2715 u84 84) u120 120),(R (R Z4820 u12 12) u76 76)⟩,⟨⟨(R u20 Z976 20),(R Z6772 u68 68),(R u20 Z976 20),(R u20 Z976 20)⟩,⟨(R (R Z1923 u69 69) u117 117),Z7517,(R (R Z1923 u69 69) u117 117),(R (R Z1923 u69 69) u117 117)⟩,Z3115,Z5227⟩⟩,⟨⟨⟨Z267,(R (R Z5992 u28 28) u68 68),Z267,Z267⟩,⟨(R (R Z1234 u84 84) u120 120),Z6925,(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,⟨Z2242,(R (R Z7752 u28 28) u52 52),Z2242,Z2242⟩,Z3531⟩,⟨⟨(R (R Z514 u3 3) u12 12),(R Z6296 u80 80),(R (R Z514 u3 3) u12 12),(R (R Z514 u3 3) u12 12)⟩,⟨Z1498,(R Z7108 u28 28),Z1498,Z1498⟩,(R u57 (R u53 Z2518 53) 57),Z3840⟩,⟨⟨(R Z779 u12 12),Z6644,(R Z779 u12 12),(R Z779 u12 12)⟩,⟨(R u106 (R u98 Z1749 98) 106),Z7346,(R u106 (R u98 Z1749 98) 106),(R u106 (R u98 Z1749 98) 106)⟩,(R u56 Z2832 56),(R (R Z4877 u12 12) u76 76)⟩,⟨⟨Z1076,(R (R Z6796 u28 28) u68 68),Z1076,Z1076⟩,⟨(R Z1974 u110 110),Z7557,(R Z1974 u110 110),(R Z1974 u110 110)⟩,(R u126 Z3208 126),Z5423⟩⟩,⟨⟨⟨(R u7 Z316 7),Z6060,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1341,Z6978,Z1341,Z1341⟩,⟨Z2313,(R Z7838 u52 52),Z2313,Z2313⟩,Z3617⟩,⟨⟨(R Z625 u5 5),Z6376,(R Z625 u5 5),(R Z625 u5 5)⟩,⟨(R Z1577 u63 63),Z7155,(R Z1577 u63 63),(R Z1577 u63 63)⟩,Z2613,Z3878⟩,⟨⟨(R u65 Z854 65),(R Z6715 u68 68),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R (R Z1817 u67 67) u107 107),(R Z7412 u80 80),(R (R Z1817 u67 67) u107 107),(R (R Z1817 u67 67) u107 107)⟩,(R u121 Z2955 121),Z4958⟩,⟨⟨Z1114,(R (R Z6829 u28 28) u68 68),Z1114,Z1114⟩,⟨(R u71 Z2016 71),(R Z7591 u28 28),(R u71 Z2016 71),(R u71 Z2016 71)⟩,Z3341,Z5509⟩⟩,⟨⟨⟨(R u7 Z341 7),Z6144,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1377,Z7049,Z1377,Z1377⟩,Z2401,Z3690⟩,⟨⟨Z657,(R Z6456 u28 28),Z657,Z657⟩,⟨Z1606,Z7202,Z1606,Z1606⟩,Z2655,(R (R Z4771 u12 12) u76 76)⟩,⟨⟨(R u20 Z919 20),(R (R Z6746 u52 52) u68 68),(R u20 Z919 20),(R u20 Z919 20)⟩,⟨(R u98 Z1858 98),(R Z7480 u80 80),(R u98 Z1858 98),(R u98 Z1858 98)⟩,(R u57 (R u43 Z3034 43) 57),Z5005⟩,⟨⟨(R u7 Z1139 7),(R Z6865 u68 68),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2067,Z7636,Z2067,Z2067⟩,Z3390,(R (R Z5637 u63 63) u127 127)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30616 ok30616)
