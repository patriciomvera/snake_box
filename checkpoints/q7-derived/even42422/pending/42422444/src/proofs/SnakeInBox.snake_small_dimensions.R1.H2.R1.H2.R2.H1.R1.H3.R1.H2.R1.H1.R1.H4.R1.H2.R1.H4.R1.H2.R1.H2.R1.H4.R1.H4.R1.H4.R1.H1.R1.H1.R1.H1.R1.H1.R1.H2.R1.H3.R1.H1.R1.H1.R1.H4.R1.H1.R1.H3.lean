import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1_H4_R1_H1_R1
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
private def s39149 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 123154362794008) (lf 855785094605422618) (lf 57349)) (node (lf 53328528744465) (lf 8412634117704157593628) (lf 53328528744465) (lf 53328528744465)) (node (lf 13356277955) (lf 12885606464) (lf 13356277955) (lf 13356277955)) (node (lf 13651122103079349665842) (lf 828744803935240200) (lf 13651122103079349665842) (lf 13651122103079349665842))) (node (node (lf 9739988966106397196292) (lf 15436177460) (lf 122058140057636) (lf 9739988966106397196292)) (node (lf 127005875298467) (lf 126456722620456) (lf 127005875298467) (lf 127005875298467)) (node (lf 1044953874766020744) (lf 16846143605) (lf 1044953874766020744) (lf 1044953874766020744)) (node (lf 3260675) (lf 7453367386077380771848) (lf 3260675) (lf 3260675))) (node (node (lf 11879456909) (lf 1884171) (lf 936853188446388286) (lf 11879456909)) (node (lf 3288703017) (lf 126455380623404) (lf 3288703017) (lf 3288703017)) (node (lf 14564352149) (lf 138004279771158) (lf 14564352149) (lf 14564352149)) (node (lf 3309867) (lf 936849886958714892) (lf 3309867) (lf 3309867))) (node (node (lf 50031738707987) (lf 704536) (lf 50031738707987) (lf 50031738707987)) (node (lf 1414162721943142426) (lf 9150449851752004452406) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 1153045214162190496) (lf 138003608895536) (lf 1153045214162190496) (lf 1153045214162190496)) (node (lf 3391835) (lf 7969687076654419230742) (lf 3391835) (lf 3391835)))) (node (node (node (lf 1335429) (lf 819740903416971292) (lf 828753601639006240) (lf 1335429)) (node (lf 1008911880453079196) (lf 9150593952646429409308) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 15369543875) (lf 1026932871938097228) (lf 15369543875) (lf 15369543875)) (node (lf 991351) (lf 6051252706886319079432) (lf 991351) (lf 991351))) (node (node (lf 42333143932933) (lf 12214255627) (lf 7453277330577507614758) (lf 42333143932933)) (node (lf 1342096881098178570) (lf 1026943867054456872) (lf 1342096881098178570) (lf 1342096881098178570)) (node (lf 44535388921869) (lf 1130517864806744072) (lf 44535388921869) (lf 44535388921869)) (node (lf 3260685) (lf 5534689831825006821388) (lf 3260685) (lf 3260685))) (node (node (lf 10403094675) (lf 94560953106456) (lf 999907981678657598) (lf 10403094675)) (node (lf 3959857203) (lf 918834384642424884) (lf 3959857203) (lf 3959857203)) (node (lf 53332287348761) (lf 1130500274231050272) (lf 53332287348761) (lf 53332287348761)) (node (lf 3359031) (lf 828744804740546580) (lf 3359031) (lf 3359031))) (node (node (lf 18143888236557) (lf 819740897712603164) (lf 18143888236557) (lf 18143888236557)) (node (lf 4362592311) (lf 1035951071812124726) (lf 4362592311) (lf 4362592311)) (node (lf 130307766132933) (lf 1130514570432561222) (lf 130307766132933) (lf 130307766132933)) (node (lf 3408241) (lf 7010501420816051503126) (lf 3408241) (lf 3408241)))) (node (node (node (lf 2483101701) (lf 105562176487464) (lf 7969876233336327274528) (lf 2483101701)) (node (lf 11476983971) (lf 1116987273641295912) (lf 11476983971) (lf 11476983971)) (node (lf 179225160597510) (lf 737366) (lf 179225160597510) (lf 179225160597510)) (node (lf 136905775456441) (lf 7010501413119470108680) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 7527046286980775231620) (lf 1008911876090232843) (lf 7969930279830390702118) (lf 7527046286980775231620)) (node (lf 11068262641749675245580) (lf 11543150636) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 1062963875027697860) (lf 1130511268005314572) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 3293463) (lf 6051207673089068548108) (lf 3293463) (lf 3293463))) (node (node (lf 1237015) (lf 5771788312) (lf 127558248759384) (lf 1237015)) (node (lf 11437512784544503578662) (lf 126457528025140) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 6510321755) (lf 1130511269615927332) (lf 6510321755) (lf 6510321755)) (node (lf 3547567) (lf 999887088138846228) (lf 3547567) (lf 3547567))) (node (node (lf 103914654638229) (lf 9150359765465805717532) (lf 103914654638229) (lf 103914654638229)) (node (lf 35738356162593) (lf 918836584605384762) (lf 35738356162593) (lf 35738356162593)) (node (lf 1108013067185963206) (lf 5903588682303826657288) (lf 1108013067185963206) (lf 1108013067185963206)) (node (lf 3375485) (lf 855785094336987158) (lf 3375485) (lf 3375485)))) (node (node (node (lf 13221666949) (lf 1026915282100977708) (lf 999890387747520548) (lf 13221666949)) (node (lf 125905692565667) (lf 126456051449896) (lf 125905692565667) (lf 125905692565667)) (node (lf 14564253833) (lf 15301640282) (lf 14564253833) (lf 14564253833)) (node (lf 2105581) (lf 999892584891760648) (lf 2105581) (lf 2105581))) (node (node (lf 1695903) (lf 123151745499147) (lf 891813893100847152) (lf 1695903)) (node (lf 130303739076749) (lf 7527136367765052981292) (lf 130303739076749) (lf 130303739076749)) (node (lf 14027448525) (lf 1130512368053829652) (lf 14027448525) (lf 14027448525)) (node (lf 3293473) (lf 828750301761896460) (lf 3293473) (lf 3293473))) (node (node (lf 13745439023113) (lf 12482723864) (lf 13745439023113) (lf 13745439023113)) (node (lf 9076653869361651925142) (lf 1117018059967332404) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 53332287299617) (lf 138001058709546) (lf 53332287299617) (lf 53332287299617)) (node (lf 3375437) (lf 122058139926548) (lf 3375437) (lf 3375437))) (node (node (lf 12819112095) (lf 7527109337371195686940) (lf 12819112095) (lf 12819112095)) (node (lf 106115557105825) (lf 123157785346106) (lf 106115557105825) (lf 106115557105825)) (node (lf 7315693613) (lf 6272559592575707807752) (lf 7315693613) (lf 7315693613)) (node (lf 9060024344) (lf 7969930271034297679894) (lf 9060024344) (lf 9060024344))))) (node (node (node (node (lf 548869) (lf 15436177432) (lf 7674737332057157451802) (lf 548869)) (node (lf 87046201075363972919820312) (lf 85767947468828) (lf 87046201075363972919820312) (lf 87046201075363972919820312)) (node (lf 13624729795) (lf 126456722833472) (lf 13624729795) (lf 13624729795)) (node (lf 2023603) (lf 7969669054559328321544) (lf 2023603) (lf 2023603))) (node (node (lf 79174032212100) (lf 1138740) (lf 7969876235535350530084) (lf 79174032212100)) (node (lf 1035927981061849222) (lf 112156226453544) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 12175256454401242972170) (lf 1130488177992351752) (lf 12175256454401242972170) (lf 12175256454401242972170)) (node (lf 3482023) (lf 1044942874816839688) (lf 3482023) (lf 3482023))) (node (node (lf 14026940553) (lf 16643981323) (lf 122058945527876) (lf 14026940553)) (node (lf 4362477585) (lf 1026915279752085548) (lf 4362477585) (lf 4362477585)) (node (lf 14497235092) (lf 1130496975293464602) (lf 14497235092) (lf 14497235092)) (node (lf 3522861) (lf 999907978323214348) (lf 3522861) (lf 3522861))) (node (node (lf 85232590957989897410068490) (lf 737304) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 9224227824150619963546) (lf 1035940076695683126) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 15504023779) (lf 138002669437008) (lf 15504023779) (lf 15504023779)) (node (lf 3318163) (lf 6125039690877872898070) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1335431) (lf 126454307315740) (lf 999892586502373408) (lf 1335431)) (node (lf 1335331) (lf 136349911810076) (lf 1335331) (lf 1335331)) (node (lf 1679557) (lf 126457528139852) (lf 1679557) (lf 1679557)) (node (lf 974903) (lf 7010483398720960593928) (lf 974903) (lf 974903))) (node (node (lf 81000834017446539126980612) (lf 102263641784378) (lf 855785095410728998) (lf 81000834017446539126980612)) (node (lf 102815948431523) (lf 15301640232) (lf 102815948431523) (lf 102815948431523)) (node (lf 51132727140365) (lf 138004279656456) (lf 51132727140365) (lf 51132727140365)) (node (lf 3211535) (lf 6124985642184786214924) (lf 3211535) (lf 3211535))) (node (node (lf 12013723795) (lf 123151745089560) (lf 999913479639531588) (lf 12013723795)) (node (lf 12550856883) (lf 12214255668) (lf 12550856883) (lf 12550856883)) (node (lf 1549291054346977304) (lf 1130512368859136032) (lf 1549291054346977304) (lf 1549291054346977304)) (node (lf 3522875) (lf 7969669061156398088212) (lf 3522875) (lf 3522875))) (node (node (lf 18143888187405) (lf 1008892084880736284) (lf 18143888187405) (lf 18143888187405)) (node (lf 106115691405495) (lf 125356540198966) (lf 106115691405495) (lf 106115691405495)) (node (lf 1062977070778040516) (lf 1130517869235929162) (lf 1062977070778040516) (lf 1062977070778040516)) (node (lf 3539313) (lf 1044925283570057238) (lf 3539313) (lf 3539313)))) (node (node (node (lf 4630618117) (lf 123154362794024) (lf 7969930276531855818784) (lf 4630618117)) (node (lf 15235113123) (lf 5771788328) (lf 15235113123) (lf 15235113123)) (node (lf 15503777987) (lf 15033172054) (lf 15503777987) (lf 15503777987)) (node (lf 136904835801273) (lf 7969732104954111623176) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 1187979) (lf 112159246434380) (lf 1044953871946547238) (lf 1187979)) (node (lf 11068532859376786243596) (lf 8264961094718503436332) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 1062963875027648652) (lf 122055186882572) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 3195163) (lf 7231799293808627335180) (lf 3195163) (lf 3195163))) (node (node (lf 47832447000599) (lf 426008) (lf 47832447000599) (lf 47832447000599)) (node (lf 101717107957927) (lf 125351037157428) (lf 101717107957927) (lf 101717107957927)) (node (lf 6510321693) (lf 138003608797220) (lf 6510321693) (lf 6510321693)) (node (lf 3342661) (lf 7305649324896429572116) (lf 3342661) (lf 3342661))) (node (node (lf 846764701413228684) (lf 1026906483658752028) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 175926222913568) (lf 112162668904506) (lf 175926222913568) (lf 175926222913568)) (node (lf 1108013067185733798) (lf 6493884492663606050824) (lf 1108013067185733798) (lf 1108013067185733798)) (node (lf 3473789) (lf 127555698081814) (lf 3473789) (lf 3473789)))) (node (node (node (lf 73735) (lf 1116987274648551468) (lf 1044928583044513828) (lf 73735)) (node (lf 1026915284114751620) (lf 918836583665713192) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 14027366537) (lf 1035953273653985376) (lf 14027366537) (lf 14027366537)) (node (lf 974911) (lf 7674638242969750470664) (lf 974911) (lf 974911))) (node (node (lf 1140957193) (lf 737291) (lf 122058140155952) (lf 1140957193)) (node (lf 8707709976289488486540) (lf 8412580083304722071596) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 14027432081) (lf 1130491477466808342) (lf 14027432081) (lf 14027432081)) (node (lf 3211559) (lf 828753600296828940) (lf 3211559) (lf 3211559))) (node (node (lf 48929945346057) (lf 1008911876090232856) (lf 48929945346057) (lf 48929945346057)) (node (lf 136902151184567) (lf 7527109351664846848054) (lf 136902151184567) (lf 136902151184567)) (node (lf 12986944727638820388896) (lf 1130514568553513002) (lf 12986944727638820388896) (lf 12986944727638820388896)) (node (lf 3211601) (lf 7969903248337021779988) (lf 3211601) (lf 3211601))) (node (node (lf 14966579355) (lf 8412553052910864777244) (lf 14966579355) (lf 14966579355)) (node (lf 141300197630113) (lf 9150611983537613340730) (lf 141300197630113) (lf 141300197630113)) (node (lf 15906480301) (lf 7305577260705321746440) (lf 15906480301) (lf 15906480301)) (node (lf 94560952975371) (lf 127558248218646) (lf 94560952975371) (lf 94560952975371))))) (node (node (node (node (lf 548875) (lf 1138712) (lf 999917874867535898) (lf 548875)) (node (lf 106113677910173) (lf 1008892084881145884) (lf 106113677910173) (lf 106113677910173)) (node (lf 15235375299) (lf 1035951072483213376) (lf 15235375299) (lf 15235375299)) (node (lf 1859795) (lf 6125012661583527231496) (lf 1859795) (lf 1859795))) (node (node (lf 352267) (lf 100064618528822) (lf 999913477492047908) (lf 352267)) (node (lf 22542605918217) (lf 13690830888) (lf 22542605918217) (lf 22542605918217)) (node (lf 113813212455107) (lf 1130496974085505032) (lf 113813212455107) (lf 113813212455107)) (node (lf 3211529) (lf 7674755336560062316552) (lf 3211529) (lf 3211529))) (node (node (lf 7674638256168252833928) (lf 819740897712504856) (lf 122059348181066) (lf 7674638256168252833928)) (node (lf 864788446912544912) (lf 1035951071141036076) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 48934106587207) (lf 1130514567479771162) (lf 48934106587207) (lf 48934106587207)) (node (lf 3260721) (lf 999917873928011788) (lf 3260721) (lf 3260721))) (node (node (lf 102815008776339) (lf 15033171992) (lf 102815008776339) (lf 102815008776339)) (node (lf 12685107373) (lf 12214517814) (lf 12685107373) (lf 12685107373)) (node (lf 15504007331) (lf 1130512370872401982) (lf 15504007331) (lf 15504007331)) (node (lf 3490145) (lf 7674566193072293806102) (lf 3490145) (lf 3490145)))) (node (node (node (lf 1597579) (lf 1116978478555529244) (lf 1044931881311010848) (lf 1597579)) (node (lf 3422871587) (lf 864785690750451752) (lf 3422871587) (lf 3422871587)) (node (lf 1613957) (lf 1035951073288519756) (lf 1613957) (lf 1613957)) (node (lf 16577781943) (lf 7674566185375712411656) (lf 16577781943) (lf 16577781943))) (node (node (lf 95118293049477) (lf 12482723847) (lf 936849888703545382) (lf 95118293049477)) (node (lf 837765199746654346) (lf 819749693805723692) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 114912724082885) (lf 1130488178260787212) (lf 114912724082885) (lf 114912724082885)) (node (lf 3326223) (lf 7010429357724455305228) (lf 3326223) (lf 3326223))) (node (node (lf 1220629) (lf 864785690750451736) (lf 999913479773749318) (lf 1220629)) (node (lf 12550824083) (lf 105558888153140) (lf 12550824083) (lf 12550824083)) (node (lf 16711950553) (lf 122056529059872) (lf 16711950553) (lf 16711950553)) (node (lf 3309887) (lf 6125012668180596998164) (lf 3309887) (lf 3309887))) (node (node (lf 10477894764999764770828) (lf 774704901304713244) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 105015911309471) (lf 136351656640566) (lf 105015911309471) (lf 105015911309471)) (node (lf 1062977070777794724) (lf 122059750285392) (lf 1062977070777794724) (lf 1062977070777794724)) (node (lf 3408249) (lf 7969741119849947774998) (lf 3408249) (lf 3408249)))) (node (node (node (lf 9463472261) (lf 1105960) (lf 1044953871543894048) (lf 9463472261)) (node (lf 55528088969251) (lf 15435464744) (lf 55528088969251) (lf 55528088969251)) (node (lf 14027382981) (lf 1884246) (lf 14027382981) (lf 14027382981)) (node (lf 1121531562716496056) (lf 828753600028393480) (lf 1121531562716496056) (lf 1121531562716496056))) (node (node (lf 1695889) (lf 9060434006) (lf 1044931881982099498) (lf 1695889)) (node (lf 95119232770189) (lf 9150404810258172526636) (lf 95119232770189) (lf 95119232770189)) (node (lf 13893198023) (lf 1130491477332590612) (lf 13893198023) (lf 13893198023)) (node (lf 3375389) (lf 1044917586317459468) (lf 3375389) (lf 3375389))) (node (node (lf 84023517546408279848181766) (lf 1008906378532012056) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 135802505339063) (lf 125351037190196) (lf 135802505339063) (lf 135802505339063)) (node (lf 15034212510) (lf 1130507971215212582) (lf 15034212510) (lf 15034212510)) (node (lf 3260743) (lf 7674593213570546450452) (lf 3260743) (lf 3260743))) (node (node (lf 2214846491) (lf 7527091322972686172188) (lf 2214846491) (lf 2214846491)) (node (lf 106115691389105) (lf 12482953274) (lf 106115691389105) (lf 106115691389105)) (node (lf 16712016103) (lf 7969624018563054534664) (lf 16712016103) (lf 16712016103)) (node (lf 3383707) (lf 7453367393773962166294) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1122439) (lf 105557411659787) (lf 7453277329477995986980) (lf 1122439)) (node (lf 1368103) (lf 1026922976333217832) (lf 1368103) (lf 1368103)) (node (lf 15638143185) (lf 136354475212896) (lf 15638143185) (lf 15638143185)) (node (lf 17248821441) (lf 855785093397463048) (lf 17248821441) (lf 17248821441))) (node (node (lf 2214731785) (lf 1026943869403299936) (lf 999907980739133488) (lf 2214731785)) (node (lf 11879702695) (lf 918828887755554860) (lf 11879702695) (lf 11879702695)) (node (lf 6107619411) (lf 1130500273559961622) (lf 6107619411) (lf 6107619411)) (node (lf 3326247) (lf 7969759128750899150860) (lf 3326247) (lf 3326247))) (node (node (lf 48930482233353) (lf 1116998268757737496) (lf 48930482233353) (lf 48930482233353)) (node (lf 136352328261814) (lf 1035930181090885686) (lf 136352328261814) (lf 136352328261814)) (node (lf 123710025113761) (lf 138001058758704) (lf 123710025113761) (lf 123710025113761)) (node (lf 3408215) (lf 999917874464882708) (lf 3408215) (lf 3408215))) (node (node (lf 8191210140627843104918) (lf 864776896402423836) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 9445602264933595480224) (lf 918839883140268096) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 663601) (lf 999880490263674888) (lf 663601) (lf 663601)) (node (lf 100064886702104) (lf 7010483408616565243930) (lf 100064886702104) (lf 100064886702104))))) (node (node (node (node (lf 77978150488493595035746308) (lf 774704907143184412) (lf 7969732118148251156512) (lf 77978150488493595035746308)) (node (lf 123708011454621) (lf 1116978477548650524) (lf 123708011454621) (lf 123708011454621)) (node (lf 11953940561512599404548) (lf 15436611648) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 991349) (lf 7305604282303086018568) (lf 991349) (lf 991349))) (node (node (lf 1400971) (lf 1008906381418037302) (lf 127558248333348) (lf 1400971)) (node (lf 1333088032240467976) (lf 15435743272) (lf 1333088032240467976) (lf 1333088032240467976)) (node (lf 112163810721930) (lf 1130511267736879112) (lf 112163810721930) (lf 112163810721930)) (node (lf 3326217) (lf 1044949471886704648) (lf 3326217) (lf 3326217))) (node (node (lf 1812127763) (lf 1026906483658555416) (lf 127557308973136) (lf 1812127763)) (node (lf 105564995960976) (lf 125355869110316) (lf 105564995960976) (lf 105564995960976)) (node (lf 12618104419557713690646) (lf 138004279803930) (lf 12618104419557713690646) (lf 12618104419557713690646)) (node (lf 3424565) (lf 6051207677487115059220) (lf 3424565) (lf 3424565))) (node (node (lf 837755303000948874) (lf 1884184) (lf 837755303000948874) (lf 837755303000948874)) (node (lf 12684992669) (lf 126456051744822) (lf 12684992669) (lf 12684992669)) (node (lf 13134604257418382426148) (lf 122058542325822) (lf 13134604257418382426148) (lf 13134604257418382426148)) (node (lf 3424613) (lf 6125057705276382412822) (lf 3424613) (lf 3424613)))) (node (node (node (lf 7158066364012550996100) (lf 100064618266664) (lf 972878685319921696) (lf 7158066364012550996100)) (node (lf 11208532131) (lf 1008900880973791272) (lf 11208532131) (lf 11208532131)) (node (lf 125907840311429) (lf 15436709964) (lf 125907840311429) (lf 125907840311429)) (node (lf 206716307161204) (lf 6125057697579801018376) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 6346382602072256233604) (lf 1116994971229945914) (lf 999903582021468198) (lf 6346382602072256233604)) (node (lf 26941055131685) (lf 94564040212524) (lf 26941055131685) (lf 26941055131685)) (node (lf 130306155323589) (lf 1130496974353940492) (lf 130306155323589) (lf 130306155323589)) (node (lf 3227925) (lf 7674512144379207122956) (lf 3227925) (lf 3227925))) (node (node (lf 10182728842672787832836) (lf 1026915279751708696) (lf 127558248644682) (lf 10182728842672787832836)) (node (lf 11363716796102272647188) (lf 112155958018100) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 1558296054712647706) (lf 1130496975964553252) (lf 1558296054712647706) (lf 1558296054712647706)) (node (lf 3440961) (lf 6125039689778361270292) (lf 3440961) (lf 3440961))) (node (node (lf 88521223397525) (lf 774704903854850076) (lf 88521223397525) (lf 88521223397525)) (node (lf 864796144299262110) (lf 8412580091001303466042) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 135805324288167) (lf 138003609223256) (lf 135805324288167) (lf 135805324288167)) (node (lf 3506553) (lf 828759098526138390) (lf 3506553) (lf 3506553)))) (node (node (node (lf 10000375941) (lf 94561490010123) (lf 7305658340891777351716) (lf 10000375941)) (node (lf 55528894308389) (lf 864791188308672552) (lf 55528894308389) (lf 55528894308389)) (node (lf 14564335815) (lf 126458870366298) (lf 14564335815) (lf 14564335815)) (node (lf 208914994790492) (lf 999890385868472328) (lf 208914994790492) (lf 208914994790492))) (node (node (lf 1302663) (lf 15436144726) (lf 999913477894701098) (lf 1302663)) (node (lf 97318390243469) (lf 8264979109117012951084) (lf 97318390243469) (lf 97318390243469)) (node (lf 1712209) (lf 1130500273425743892) (lf 1712209) (lf 1712209)) (node (lf 3178785) (lf 7453178237092054122508) (lf 3178785) (lf 3178785))) (node (node (lf 100065692762246) (lf 102260353220632) (lf 100065692762246) (lf 100065692762246)) (node (lf 105015642841255) (lf 1026943867054456884) (lf 105015642841255) (lf 105015642841255)) (node (lf 1843297) (lf 1130522264866586662) (lf 1843297) (lf 1843297)) (node (lf 3195211) (lf 7969786154746709934100) (lf 3195211) (lf 3195211))) (node (node (lf 4228112411) (lf 1035927980322766876) (lf 4228112411) (lf 4228112411)) (node (lf 141300197744817) (lf 12482986042) (lf 141300197744817) (lf 141300197744817)) (node (lf 893029) (lf 5682263782215928414216) (lf 893029) (lf 893029)) (node (lf 3539327) (lf 7674737329858134196246) (lf 3539327) (lf 3539327)))) (node (node (node (lf 1122313) (lf 9328869428) (lf 1044931881579446308) (lf 1122313)) (node (lf 1324087979945549830) (lf 105558888153128) (lf 1324087979945549830) (lf 1324087979945549830)) (node (lf 1044953874766020804) (lf 137998105485324) (lf 1044953874766020804) (lf 1044953874766020804)) (node (lf 3195139) (lf 122058139828232) (lf 3195139) (lf 3195139))) (node (node (lf 5436088337) (lf 15033524320) (lf 999917876343930928) (lf 5436088337)) (node (lf 12819226791) (lf 112161729380396) (lf 12819226791) (lf 12819226791)) (node (lf 6107586579) (lf 1130514567211335702) (lf 6107586579) (lf 6107586579)) (node (lf 3162411) (lf 7969786150348663422988) (lf 3162411) (lf 3162411))) (node (node (lf 1269787) (lf 126457528025112) (lf 1269787) (lf 1269787)) (node (lf 34638576050203) (lf 8265006136212335362102) (lf 34638576050203) (lf 34638576050203)) (node (lf 1153045214564909264) (lf 1130514568956166192) (lf 1153045214564909264) (lf 1153045214564909264)) (node (lf 3227993) (lf 6125012669280108625942) (lf 3227993) (lf 3227993))) (node (node (lf 35736342732825) (lf 105563585773596) (lf 35736342732825) (lf 35736342732825)) (node (lf 4765294659) (lf 112163071557696) (lf 4765294659) (lf 4765294659)) (node (lf 974899) (lf 6051207670890045292552) (lf 974899) (lf 974899)) (node (lf 105557411430411) (lf 828753601236353050) (lf 105557411430411) (lf 105557411430411)))))) (node (node (node (node (node (lf 90117) (lf 123151744958475) (lf 936849887898239002) (lf 90117)) (node (lf 53330676293657) (lf 1035940074950852636) (lf 53330676293657) (lf 53330676293657)) (node (lf 13624713411) (lf 1116998268757917760) (lf 13624713411) (lf 13624713411)) (node (lf 2056439) (lf 7010438362724686807048) (lf 2056439) (lf 2056439))) (node (node (lf 9740061023700435124228) (lf 425991) (lf 127555698196516) (lf 9740061023700435124228)) (node (lf 127005875364007) (lf 12885426216) (lf 127005875364007) (lf 127005875364007)) (node (lf 1044953874766004360) (lf 1130480481410842632) (lf 1044953874766004360) (lf 1044953874766004360)) (node (lf 3293443) (lf 7674728314962298044424) (lf 3293443) (lf 3293443))) (node (node (lf 14026940557) (lf 136354877988984) (lf 972881985465417790) (lf 14026940557)) (node (lf 4362477613) (lf 11543429164) (lf 4362477613) (lf 4362477613)) (node (lf 14161584277) (lf 1130491477735243802) (lf 14161584277) (lf 14161584277)) (node (lf 3391789) (lf 122058139861004) (lf 3391789) (lf 3391789))) (node (node (lf 85231410240267290920763402) (lf 123151745499160) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 105015911211163) (lf 918834385582129206) (lf 105015911211163) (lf 105015911211163)) (node (lf 1859683) (lf 138001461477438) (lf 1859683) (lf 1859683)) (node (lf 3440987) (lf 999883789738131478) (lf 3440987) (lf 3440987)))) (node (node (node (lf 1597573) (lf 837755301926486044) (lf 7674593220167616217120) (lf 1597573)) (node (lf 8265006124671624773776) (lf 125354795368476) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 13758931139) (lf 13690912844) (lf 13758931139) (lf 13758931139)) (node (lf 8121147479) (lf 6125039683181291503624) (lf 8121147479) (lf 8121147479))) (node (node (lf 42334217805837) (lf 12214951990) (lf 7674638259462424887334) (lf 42334217805837)) (node (lf 1342104577746755594) (lf 126458870366248) (lf 1342104577746755594) (lf 1342104577746755594)) (node (lf 42336231399437) (lf 1130522262853320712) (lf 42336231399437) (lf 42336231399437)) (node (lf 3293453) (lf 5682263784414951669772) (lf 3293453) (lf 3293453))) (node (node (lf 12013707411) (lf 3489988632) (lf 999917877283455038) (lf 12013707411)) (node (lf 3959873587) (lf 100061598367796) (lf 3959873587) (lf 3959873587)) (node (lf 66526426882073) (lf 138001058627616) (lf 66526426882073) (lf 66526426882073)) (node (lf 3424567) (lf 7010438369321756573716) (lf 3424567) (lf 3424567))) (node (node (lf 15944730714125) (lf 864776894657396764) (lf 15944730714125) (lf 15944730714125)) (node (lf 4228341815) (lf 123157516910646) (lf 4228341815) (lf 4228341815)) (node (lf 130307766132901) (lf 1130517868967493702) (lf 130307766132901) (lf 130307766132901)) (node (lf 3441009) (lf 7674584207470803320854) (lf 3441009) (lf 3441009)))) (node (node (node (lf 4630585349) (lf 105557411561483) (lf 1044942876427452448) (lf 4630585349)) (node (lf 12013854883) (lf 100059182432296) (lf 12013854883) (lf 12013854883)) (node (lf 179226167271430) (lf 136347495645270) (lf 179226167271430) (lf 179226167271430)) (node (lf 141303956185305) (lf 7305649318299359805448) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 253969) (lf 126456723202112) (lf 999913477626265638) (lf 253969)) (node (lf 11068532859376786292772) (lf 1116987273641361452) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 936861435992506508) (lf 1130512367516958732) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 3326231) (lf 6272568601973985820684) (lf 3326231) (lf 3326231))) (node (node (lf 47830433718291) (lf 6040223768) (lf 47830433718291) (lf 47830433718291)) (node (lf 11437512784544503578646) (lf 13690830900) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 6241869901) (lf 1130512369127571492) (lf 6241869901) (lf 6241869901)) (node (lf 3178821) (lf 1044923084412551188) (lf 3178821) (lf 3178821))) (node (node (lf 103914386137229) (lf 918820090991247388) (lf 103914386137229) (lf 103914386137229)) (node (lf 175926223028272) (lf 8265060181606887161914) (lf 175926223028272) (lf 175926223028272)) (node (lf 1108013067185963174) (lf 6051162634893771505672) (lf 1108013067185963174) (lf 1108013067185963174)) (node (lf 3391869) (lf 936849887629803542) (lf 3391869) (lf 3391869)))) (node (node (node (lf 13221798021) (lf 126455381024812) (lf 1044926384021225508) (lf 13221798021)) (node (lf 125905692565637) (lf 12214255656) (lf 125905692565637) (lf 125905692565637)) (node (lf 15637995657) (lf 1117018059967332442) (lf 15637995657) (lf 15637995657)) (node (lf 2105533) (lf 828759097586614280) (lf 2105533) (lf 2105533))) (node (node (lf 1695919) (lf 15436144730) (lf 909828291610361904) (lf 1695919)) (node (lf 6936768500368374268044) (lf 864785692227010604) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 123709085573325) (lf 1130514567077117972) (lf 123709085573325) (lf 123709085573325)) (node (lf 3326241) (lf 999887087601975308) (lf 3326241) (lf 3326241))) (node (node (lf 48929945346069) (lf 918839882200645656) (lf 48929945346069) (lf 48929945346069)) (node (lf 9076626847213796245654) (lf 1884212) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1585320401323098192) (lf 1130507971483648042) (lf 1585320401323098192) (lf 1585320401323098192)) (node (lf 3457357) (lf 7969849205141493235732) (lf 3457357) (lf 3457357))) (node (node (lf 14966595743) (lf 837755298369716252) (lf 14966595743) (lf 14966595743)) (node (lf 106115288670369) (lf 9150593969139103825978) (lf 106115288670369) (lf 106115288670369)) (node (lf 7315497005) (lf 6493920521460625080328) (lf 7315497005) (lf 7315497005)) (node (lf 2684551179) (lf 999913476552523798) (lf 2684551179) (lf 2684551179))))) (node (node (node (node (lf 548871) (lf 196615) (lf 999907979262738458) (lf 548871)) (node (lf 87046201075363972919820304) (lf 1026906483659030556) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 14161600707) (lf 12885639232) (lf 14161600707) (lf 14161600707)) (node (lf 2056419) (lf 999881589775319048) (lf 2056419) (lf 2056419))) (node (node (lf 1138699) (lf 136348502523956) (lf 999906880422182948) (lf 1138699)) (node (lf 1035927981531652230) (lf 1008918473160097832) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 1486229663507824650) (lf 1130491476527284232) (lf 1486229663507824650) (lf 1486229663507824650)) (node (lf 3514795) (lf 7674737322161552801800) (lf 3514795) (lf 3514795))) (node (node (lf 11879587985) (lf 16644137080) (lf 127556503666756) (lf 11879587985)) (node (lf 11215908654132547092496) (lf 11543461932) (lf 11215908654132547092496) (lf 11215908654132547092496)) (node (lf 118761350267028) (lf 1130500273828397082) (lf 118761350267028) (lf 118761350267028)) (node (lf 3178801) (lf 1044943974596919308) (lf 3178801) (lf 3178801))) (node (node (lf 87421711769747) (lf 136347495645208) (lf 87421711769747) (lf 87421711769747)) (node (lf 9224218816401005428890) (lf 112162400469046) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 15369789635) (lf 16846143672) (lf 15369789635) (lf 15369789635)) (node (lf 3375457) (lf 6493974572352735019030) (lf 3375457) (lf 3375457)))) (node (node (node (lf 1597575) (lf 10469212167) (lf 828759099197227040) (lf 1597575)) (node (lf 2617548835) (lf 94561490010152) (lf 2617548835) (lf 2617548835)) (node (lf 15369609413) (lf 13690945612) (lf 15369609413) (lf 15369609413)) (node (lf 7986667575) (lf 7231844327605877866504) (lf 7986667575) (lf 7986667575))) (node (node (lf 95118293082253) (lf 102263910219834) (lf 882806693175001126) (lf 95118293082253)) (node (lf 102816082649251) (lf 1117018059967332392) (lf 102816082649251) (lf 102816082649251)) (node (lf 100344827939109294114947140) (lf 666609718516678668) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 3244303) (lf 6272559594774731063308) (lf 3244303) (lf 3244303))) (node (node (lf 14161207443) (lf 125351036780568) (lf 1044949475913236548) (lf 14161207443)) (node (lf 12282388643) (lf 102260621656116) (lf 12282388643) (lf 12282388643)) (node (lf 1843417) (lf 1130514567882424352) (lf 1843417) (lf 1843417)) (node (lf 3211583) (lf 999881590580625428) (lf 3211583) (lf 3211583))) (node (node (lf 51129505521685) (lf 1026906483658653724) (lf 51129505521685) (lf 51129505521685)) (node (lf 106115691372719) (lf 9150611981338590085174) (lf 106115691372719) (lf 106115691372719)) (node (lf 1062977070778040484) (lf 122059347632202) (lf 1062977070778040484) (lf 1062977070778040484)) (node (lf 3359091) (lf 6494001593950499291158) (lf 3359091) (lf 3359091)))) (node (node (node (lf 2483200005) (lf 123151745089547) (lf 999913477223612448) (lf 2483200005)) (node (lf 8338730055520019054755) (lf 6040223784) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 15503843527) (lf 1117015860944044118) (lf 15503843527) (lf 15503843527)) (node (lf 1153058410315186392) (lf 999889286356828168) (lf 1153058410315186392) (lf 1153058410315186392))) (node (node (lf 1187975) (lf 1026932874287022156) (lf 127558248349734) (lf 1187975)) (node (lf 97318390292645) (lf 8412535047308448284716) (lf 97318390292645) (lf 97318390292645)) (node (lf 14027448523) (lf 138003608600588) (lf 14027448523) (lf 14027448523)) (node (lf 3244315) (lf 7453160222693544607756) (lf 3244315) (lf 3244315))) (node (node (lf 47830836371475) (lf 837769590141796376) (lf 47830836371475) (lf 47830836371475)) (node (lf 101717107957911) (lf 704564) (lf 101717107957911) (lf 101717107957911)) (node (lf 6241755165) (lf 1130496976098770982) (lf 6241755165) (lf 6241755165)) (node (lf 3162439) (lf 7969732111551181389844) (lf 3162439) (lf 3162439))) (node (node (lf 846763051944411276) (lf 10469408796) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 106115691421881) (lf 102260621885498) (lf 106115691421881) (lf 106115691421881)) (node (lf 1108012517094375590) (lf 7231754255613330292744) (lf 1108012517094375590) (lf 1108012517094375590)) (node (lf 3506557) (lf 7305766419586253045782) (lf 3506557) (lf 3506557)))) (node (node (node (lf 188423) (lf 100064618266676) (lf 828759099465662500) (lf 188423)) (node (lf 125355399856260) (lf 102260353220648) (lf 125355399856260) (lf 125355399856260)) (node (lf 15638143173) (lf 125359358771296) (lf 15638143173) (lf 15638143173)) (node (lf 25636552766) (lf 7969786148149640167432) (lf 25636552766) (lf 25636552766))) (node (node (lf 2214731789) (lf 1138778) (lf 127555698294832) (lf 2214731789)) (node (lf 8707709974640019669132) (lf 1035933478954729516) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 15101206673) (lf 1130493676490096662) (lf 15101206673) (lf 15101206673)) (node (lf 3227943) (lf 999890386136907788) (lf 3227943) (lf 3227943))) (node (node (lf 18143619751945) (lf 1026926274868150296) (lf 18143619751945) (lf 18143619751945)) (node (lf 12886417590) (lf 837769592020877366) (lf 12886417590) (lf 12886417590)) (node (lf 123710025179345) (lf 1130517867088445482) (lf 123710025179345) (lf 123710025179345)) (node (lf 3244369) (lf 7969930269934786052116) (lf 3244369) (lf 3244369))) (node (node (lf 12819095703) (lf 102265050841116) (lf 12819095703) (lf 12819095703)) (node (lf 7121298999747529801888) (lf 15436562490) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 130307430383788) (lf 7453151213295266594824) (lf 130307430383788) (lf 130307430383788)) (node (lf 9060122648) (lf 6051252716781923729434) (lf 9060122648) (lf 9060122648))))) (node (node (node (node (lf 286739) (lf 136348502523928) (lf 6125057710773940551712) (lf 286739)) (node (lf 123705863954589) (lf 1026906483659063324) (lf 123705863954589) (lf 123705863954589)) (node (lf 8338874188302428700867) (lf 123158187999296) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1859763) (lf 6493947543058389352456) (lf 1859763) (lf 1859763))) (node (node (lf 614411) (lf 100061598367751) (lf 1044949473765752868) (lf 614411)) (node (lf 26940786663433) (lf 6040502312) (lf 26940786663433) (lf 26940786663433)) (node (lf 927853687049044106) (lf 1130500272620437512) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 3227913) (lf 7969903241739952013320) (lf 3227913) (lf 3227913))) (node (node (lf 1204243) (lf 837755296490422296) (lf 127556906319946) (lf 1204243)) (node (lf 105564995961004) (lf 123156845821996) (lf 105564995961004) (lf 105564995961004)) (node (lf 48934106488855) (lf 1130517866014703642) (lf 48934106488855) (lf 48934106488855)) (node (lf 3309873) (lf 127558248136716) (lf 3309873) (lf 3309873))) (node (node (lf 6862900449933387776138) (lf 1117015860944044056) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 12685107357) (lf 1116992771199778870) (lf 12685107357) (lf 12685107357)) (node (lf 1035953273856082082) (lf 1130514569895690302) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3514795) (lf 7969714098252183502870) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1335443) (lf 94560953106443) (lf 855785095008075808) (lf 1335443)) (node (lf 6644097059) (lf 918828887084204072) (lf 6644097059) (lf 6644097059)) (node (lf 15369543813) (lf 123158993305676) (lf 15369543813) (lf 15369543813)) (node (lf 136356019617974) (lf 7969714090555602108424) (lf 136356019617974) (lf 136356019617974))) (node (node (lf 112710479093893) (lf 12483354682) (lf 972878685722574886) (lf 112710479093893)) (node (lf 837764100167843978) (lf 837764092583641132) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 114912724082829) (lf 1130491476795719692) (lf 114912724082829) (lf 114912724082829)) (node (lf 3424531) (lf 7231790286609372577804) (lf 3424531) (lf 3424531))) (node (node (lf 29138736029715) (lf 918828887084204056) (lf 1044949476047454278) (lf 29138736029715)) (node (lf 837769598262853778) (lf 1026926274868150324) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 51133398212635) (lf 138003608764448) (lf 51133398212635) (lf 51133398212635)) (node (lf 3350935) (lf 828747003763834900) (lf 3350935) (lf 3350935))) (node (node (lf 10478164982626875818004) (lf 6862963500321660567580) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 7084410014100092207262) (lf 7527136375461634375738) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 128108608643271) (lf 138003609157712) (lf 128108608643271) (lf 128108608643271)) (node (lf 3424633) (lf 999890386807996438) (lf 3424633) (lf 3424633)))) (node (node (node (lf 10000343173) (lf 1138728) (lf 127558248300576) (lf 10000343173)) (node (lf 29140078370853) (lf 426024) (lf 29140078370853) (lf 29140078370853)) (node (lf 14564253893) (lf 136354877866070) (lf 14564253893) (lf 14564253893)) (node (lf 1153058409375531192) (lf 7305658325498614562824) (lf 1153058409375531192) (lf 1153058409375531192))) (node (node (lf 1302667) (lf 9328869462) (lf 855785095679164458) (lf 1302667)) (node (lf 130303739125925) (lf 7084387488397454164012) (lf 130303739125925) (lf 130303739125925)) (node (lf 14966972619) (lf 1130493676355878932) (lf 14966972619) (lf 14966972619)) (node (lf 3440925) (lf 6051225687487578062860) (lf 3440925) (lf 3440925))) (node (node (lf 84023517546408279781031942) (lf 126456051449880) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 101717107859607) (lf 15435776052) (lf 101717107859607) (lf 101717107859607)) (node (lf 123160269275294) (lf 1130512369261789222) (lf 123160269275294) (lf 123160269275294)) (node (lf 3293511) (lf 7969741118750436147220) (lf 3293511) (lf 3293511))) (node (node (lf 2214846487) (lf 819740900128636956) (lf 2214846487) (lf 2214846487)) (node (lf 106115691389089) (lf 1116994970223034426) (lf 106115691389089) (lf 106115691389089)) (node (lf 16712016101) (lf 999876092217098248) (lf 16712016101) (lf 16712016101)) (node (lf 3408255) (lf 7674728322658879438870) (lf 3408255) (lf 3408255)))) (node (node (node (lf 1237127) (lf 9060401204) (lf 7674638258362913259556) (lf 1237127)) (node (lf 30239321546787) (lf 126456319918120) (lf 30239321546787) (lf 30239321546787)) (node (lf 14564335753) (lf 15436906596) (lf 14564335753) (lf 14564335753)) (node (lf 141303889002688) (lf 891813890416492552) (lf 141303889002688) (lf 141303889002688))) (node (node (lf 3288473609) (lf 126458870685792) (lf 7969930285327948841008) (lf 3288473609)) (node (lf 12819243183) (lf 918828888023990316) (lf 12819243183) (lf 12819243183)) (node (lf 5839151171) (lf 138001058545686) (lf 5839151171) (lf 5839151171)) (node (lf 3408169) (lf 999892585160196108) (lf 3408169) (lf 3408169))) (node (node (lf 10330320810210796666888) (lf 112156226453528) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 16644571321) (lf 102266795671606) (lf 16644571321) (lf 16644571321)) (node (lf 123709622460577) (lf 1130507971886301232) (lf 123709622460577) (lf 123709622460577)) (node (lf 3424599) (lf 127558248202260) (lf 3424599) (lf 3424599))) (node (node (lf 1318945) (lf 8265006121918684200988) (lf 1318945) (lf 1318945)) (node (lf 9445602264933327044768) (lf 8265060184905422045248) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 202317387923504) (lf 1044916486537379848) (lf 202317387923504) (lf 202317387923504)) (node (lf 102263641554968) (lf 7010501423015074758682) (lf 102263641554968) (lf 102263641554968))))) (node (node (node (node (lf 1106053) (lf 85770967089180) (lf 999889287967440928) (lf 1106053)) (node (lf 123708011454609) (lf 8412724189696705167388) (lf 123708011454609) (lf 123708011454609)) (node (lf 1459221259480481796) (lf 136352327729216) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 958565) (lf 7453178234893030866952) (lf 958565) (lf 958565))) (node (node (lf 1663115) (lf 126456052113462) (lf 828755801064947750) (lf 1663115)) (node (lf 1333091880732491784) (lf 704552) (lf 1333091880732491784) (lf 1333091880732491784)) (node (lf 113263322349706) (lf 1130512367248523272) (lf 113263322349706) (lf 113263322349706)) (node (lf 3178765) (lf 999917873659576328) (lf 3178765) (lf 3178765))) (node (node (lf 3422740499) (lf 126454306406424) (lf 122060287705176) (lf 3422740499)) (node (lf 105564995944592) (lf 9150611975841031946284) (lf 105564995944592) (lf 105564995944592)) (node (lf 12618104419007622332438) (lf 1130493677161185312) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 3473717) (lf 6124994653782087483412) (lf 3473717) (lf 3473717))) (node (node (lf 837756402512576650) (lf 16643981336) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 1564735) (lf 12214550582) (lf 1564735) (lf 1564735)) (node (lf 13134604253569890156580) (lf 138003609010238) (lf 13134604253569890156580) (lf 13134604253569890156580)) (node (lf 3457381) (lf 6272631657866327261206) (lf 3457381) (lf 3457381)))) (node (node (node (lf 1089541) (lf 100059182333963) (lf 122058140024864) (lf 1089541)) (node (lf 11476967587) (lf 1026915279751708712) (lf 11476967587) (lf 11476967587)) (node (lf 15369543813) (lf 136353133035596) (lf 15369543813) (lf 15369543813)) (node (lf 1693419988264583256) (lf 6272631650169745866760) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 7526974222789667537028) (lf 105562176667712) (lf 999906880556400678) (lf 7526974222789667537028)) (node (lf 26941055131661) (lf 1008900880973856812) (lf 26941055131661) (lf 26941055131661)) (node (lf 114912724033677) (lf 1130500272888872972) (lf 114912724033677) (lf 114912724033677)) (node (lf 3162391) (lf 7969660049559096819724) (lf 3162391) (lf 3162391))) (node (node (lf 10537312403) (lf 11543085080) (lf 999917878491414608) (lf 10537312403)) (node (lf 1387172460461588500) (lf 112156226453556) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 1558296054712582170) (lf 1130500274499485732) (lf 1558296054712582170) (lf 1558296054712582170)) (node (lf 3473729) (lf 828750302298767380) (lf 3473729) (lf 3473729))) (node (node (lf 88521223397517) (lf 8264916049926136627228) (lf 88521223397517) (lf 88521223397517)) (node (lf 864796144030826654) (lf 1035933479894253626) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 128108608413863) (lf 16846225630) (lf 128108608413863) (lf 128108608413863)) (node (lf 3539321) (lf 7674638250666331865110) (lf 3539321) (lf 3539321)))) (node (node (node (lf 11074117765) (lf 837764092583575563) (lf 7453232293481722200100) (lf 11074117765)) (node (lf 55528894341157) (lf 918834384642424872) (lf 55528894341157) (lf 55528894341157)) (node (lf 15638077639) (lf 15033172058) (lf 15638077639) (lf 15638077639)) (node (lf 2105595) (lf 1044926382142177288) (lf 2105595) (lf 2105595))) (node (node (lf 1433735) (lf 704523) (lf 127558248382506) (lf 1433735)) (node (lf 130304007577765) (lf 8412553061706957799468) (lf 130304007577765) (lf 130304007577765)) (node (lf 6510223437) (lf 138001058529300) (lf 6510223437) (lf 6510223437)) (node (lf 3211553) (lf 999883789067042828) (lf 3211553) (lf 3211553))) (node (node (lf 100066162565254) (lf 102260621656088) (lf 100066162565254) (lf 100066162565254)) (node (lf 105015642742935) (lf 15033172020) (lf 105015642742935) (lf 105015642742935)) (node (lf 53332555800657) (lf 138003608813606) (lf 53332555800657) (lf 53332555800657)) (node (lf 3244363) (lf 855785094202769428) (lf 3244363) (lf 3244363))) (node (node (lf 4228112407) (lf 100066027552796) (lf 4228112407) (lf 4228112407)) (node (lf 141300197744801) (lf 1116994970223067194) (lf 141300197744801) (lf 141300197744801)) (node (lf 893005) (lf 5903624711100845686792) (lf 893005) (lf 893005)) (node (lf 9060401163) (lf 999907978994302998) (lf 9060401163) (lf 9060401163)))) (node (node (node (lf 22541666164741) (lf 123154362794036) (lf 855785095276511268) (lf 22541666164741)) (node (lf 1324087979878400006) (lf 105559156588584) (lf 1324087979878400006) (lf 1324087979878400006)) (node (lf 972891882010476680) (lf 137999045009434) (lf 972891882010476680) (lf 972891882010476680)) (node (lf 3219847) (lf 127555697967112) (lf 3219847) (lf 3219847))) (node (node (lf 5436219409) (lf 126459139121252) (lf 1044953872617635888) (lf 5436219409)) (node (lf 855780697969082534) (lf 94564040491052) (lf 855780697969082534) (lf 855780697969082534)) (node (lf 1728707) (lf 1130517865746268182) (lf 1728707) (lf 1728707)) (node (lf 3195179) (lf 999895883695128588) (lf 3195179) (lf 3195179))) (node (node (lf 50029725442067) (lf 13690830872) (lf 50029725442067) (lf 50029725442067)) (node (lf 1414164371814629418) (lf 8412580088802280210486) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 1013431976446263456) (lf 936845487368699952) (lf 1013431976446263456) (lf 1013431976446263456)) (node (lf 3277145) (lf 828747003898052630) (lf 3277145) (lf 3277145))) (node (node (lf 53328528777241) (lf 9150449837458353291292) (lf 53328528777241) (lf 53328528777241)) (node (lf 5033730115) (lf 105559156768832) (lf 5033730115) (lf 5033730115)) (node (lf 811091) (lf 6124994647185017716744) (lf 811091) (lf 811091)) (node (lf 9060401176) (lf 999890387076431898) (lf 9060401176) (lf 9060401176)))))) (node (node (node (node (node (lf 155653) (lf 125353386082328) (lf 122058139975706) (lf 155653)) (node (lf 87045020344130017658339344) (lf 112160655638556) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 14161584323) (lf 1008911876090445888) (lf 14161584323) (lf 14161584323)) (node (lf 2023651) (lf 7305586267904576503816) (lf 2023651) (lf 2023651))) (node (node (lf 9740061028098481635332) (lf 1105972) (lf 7969849213937586257956) (lf 9740061028098481635332)) (node (lf 819750800901554310) (lf 1116998268757737512) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 1663051) (lf 1130484879457419272) (lf 1663051) (lf 1663051)) (node (lf 3318163) (lf 7969876220142187741192) (lf 3318163) (lf 3318163))) (node (node (lf 10805715081) (lf 16643981319) (lf 122058542874686) (lf 10805715081)) (node (lf 35737416572945) (lf 1116987273641639980) (lf 35737416572945) (lf 35737416572945)) (node (lf 14564237461) (lf 1130493676758532122) (lf 14564237461) (lf 14564237461)) (node (lf 3440941) (lf 127555697999884) (lf 3440941) (lf 3440941))) (node (node (lf 85232590831888008332066826) (lf 125351037190168) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 9224227824150620029098) (lf 8265060179407863906358) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 6778806339) (lf 138001998348358) (lf 6778806339) (lf 6778806339)) (node (lf 3490139) (lf 1044919786011836438) (lf 3490139) (lf 3490139)))) (node (node (node (lf 1138823) (lf 85771235803164) (lf 7969741125347505913888) (lf 1138823)) (node (lf 1008911880453079184) (lf 9150611967044938924060) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 125907840311491) (lf 1008918473160212556) (lf 125907840311491) (lf 125907840311491)) (node (lf 8121147447) (lf 6493974564656153624584) (lf 8121147447) (lf 8121147447))) (node (node (lf 80999653353768227677749252) (lf 1116992772206690358) (lf 7969786164642314584102) (lf 80999653353768227677749252)) (node (lf 1342104577679573002) (lf 15033172008) (lf 1342104577679573002) (lf 1342104577679573002)) (node (lf 51132727140421) (lf 122054918447112) (lf 51132727140421) (lf 51132727140421)) (node (lf 3326221) (lf 5903624713299868942348) (lf 3326221) (lf 3326221))) (node (node (lf 14161191059) (lf 105557411561496) (lf 7674737355146901635140) (lf 14161191059)) (node (lf 3959840803) (lf 1008906378532012084) (lf 3959840803) (lf 3959840803)) (node (lf 66526963769369) (lf 1130507970812559392) (lf 66526963769369) (lf 66526963769369)) (node (lf 3359035) (lf 7453160227091591118868) (lf 3359035) (lf 3359035))) (node (node (lf 51129237069845) (lf 918820090991149084) (lf 51129237069845) (lf 51129237069845)) (node (lf 4228341791) (lf 9150593966940080570422) (lf 4228341791) (lf 4228341791)) (node (lf 128108474179749) (lf 122059079196742) (lf 128108474179749) (lf 128108474179749)) (node (lf 3457393) (lf 7969732112650693017622) (lf 3457393) (lf 3457393)))) (node (node (node (lf 1409392645) (lf 112159246352424) (lf 7969903254934091546656) (lf 1409392645)) (node (lf 15235080355) (lf 105557411659816) (lf 15235080355) (lf 15235080355)) (node (lf 1468220762288046086) (lf 1026943867054456918) (lf 1468220762288046086) (lf 1468220762288046086)) (node (lf 141303956185273) (lf 7453223270889304653832) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 253963) (lf 12885426187) (lf 1044949473899970598) (lf 253963)) (node (lf 11068532859376786292748) (lf 7527091331768779194412) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 1062963875027697804) (lf 1130514566540247052) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 3408153) (lf 6493929530858903093260) (lf 3408153) (lf 3408153))) (node (node (lf 30238650343447) (lf 123151745187864) (lf 30238650343447) (lf 30238650343447)) (node (lf 11437512780695877238806) (lf 6040502324) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 6241869853) (lf 1130514568150859812) (lf 6241869853) (lf 6241869853)) (node (lf 3195205) (lf 6125057704176870785044) (lf 3195205) (lf 3195205))) (node (node (lf 720662262378037388) (lf 85767947190300) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 175926223028256) (lf 8412634134196832010298) (lf 175926223028256) (lf 175926223028256)) (node (lf 1044962122311188646) (lf 6124949611188743929864) (lf 1044962122311188646) (lf 1044962122311188646)) (node (lf 3416479) (lf 972878684648833046) (lf 3416479) (lf 3416479)))) (node (node (node (lf 7231862348606289805445) (lf 11543085067) (lf 7010528450110397169700) (lf 7231862348606289805445)) (node (lf 94569074278532) (lf 1116992771199516712) (lf 94569074278532) (lf 94569074278532)) (node (lf 14564335813) (lf 1884250) (lf 14564335813) (lf 14564335813)) (node (lf 1941693) (lf 7305703361494888349704) (lf 1941693) (lf 1941693))) (node (node (lf 7600842271574581133446) (lf 737287) (lf 936849889374634032) (lf 7600842271574581133446)) (node (lf 8707709976289488486564) (lf 864785692495446060) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 15101206735) (lf 138003608666132) (lf 15101206735) (lf 15101206735)) (node (lf 3178789) (lf 7969732107153134878732) (lf 3178789) (lf 3178789))) (node (node (lf 18143619768329) (lf 105558888153112) (lf 18143619768329) (lf 18143619768329)) (node (lf 9076653869361651826838) (lf 16643981364) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1585320401323098144) (lf 1130511270018580522) (lf 1585320401323098144) (lf 1585320401323098144)) (node (lf 3490125) (lf 7674737328758622568468) (lf 3490125) (lf 3490125))) (node (node (lf 10671579287) (lf 837755298638151708) (lf 10671579287) (lf 10671579287)) (node (lf 141300197695665) (lf 1035953271103848506) (lf 141300197695665) (lf 141300197695665)) (node (lf 15906676941) (lf 828743704423596040) (lf 15906676941) (lf 15906676941)) (node (lf 9328459800) (lf 999917874599100438) (lf 9328459800) (lf 9328459800))))) (node (node (node (node (lf 155659) (lf 1105944) (lf 7674755346455666966554) (lf 155659)) (node (lf 87046201075363972919787536) (lf 10469687324) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 15235342531) (lf 1116998268757950528) (lf 15235342531) (lf 15235342531)) (node (lf 2056403) (lf 1044917586049024008) (lf 2056403) (lf 2056403))) (node (node (lf 106507) (lf 837769595309211702) (lf 999907979933827108) (lf 106507)) (node (lf 8486322024707295297670) (lf 1026932871938015272) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1486237360156401674) (lf 1130493675550572552) (lf 1486237360156401674) (lf 1486237360156401674)) (node (lf 3383707) (lf 999907978054778888) (lf 3383707) (lf 3383707))) (node (node (lf 14027071633) (lf 85764591550488) (lf 936857586492899398) (lf 14027071633)) (node (lf 106114751783085) (lf 1116987273641672748) (lf 106114751783085) (lf 106114751783085)) (node (lf 14094467220) (lf 138001058578458) (lf 14094467220) (lf 14094467220)) (node (lf 3211569) (lf 999910177346502668) (lf 3211569) (lf 3211569))) (node (node (lf 102815008792731) (lf 1026943867054456856) (lf 102815008792731) (lf 102815008792731)) (node (lf 9224227823600260169882) (lf 100061598629942) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 15369789603) (lf 16846225592) (lf 15369789603) (lf 15369789603)) (node (lf 3408225) (lf 828750302432985110) (lf 3408225) (lf 3408225)))) (node (node (node (lf 1204363) (lf 10469212171) (lf 7969786161343779700768) (lf 1204363)) (node (lf 2885984291) (lf 819749693805658152) (lf 2885984291) (lf 2885984291)) (node (lf 13758931077) (lf 1117004865827717196) (lf 13758931077) (lf 13758931077)) (node (lf 16712130791) (lf 7305631303900850290696) (lf 16712130791) (lf 16712130791))) (node (node (lf 112710479126669) (lf 1008908580441292858) (lf 891813892429758502) (lf 112710479126669)) (node (lf 6862972516324592599178) (lf 1884200) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 100344827939109294114947084) (lf 1130484879725854732) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 3260687) (lf 6493920523659648335884) (lf 3260687) (lf 3260687))) (node (node (lf 14161240211) (lf 327704) (lf 999917877686108228) (lf 14161240211)) (node (lf 12282388627) (lf 1008908577555300404) (lf 12282388627) (lf 12282388627)) (node (lf 16711950553) (lf 1130517866417356832) (lf 16711950553) (lf 16711950553)) (node (lf 3244351) (lf 1044917586854330388) (lf 3244351) (lf 3244351))) (node (node (lf 51129505521677) (lf 126454306504732) (lf 51129505521677) (lf 51129505521677)) (node (lf 106115691372703) (lf 15436529718) (lf 106115691372703) (lf 106115691372703)) (node (lf 1044961022799544484) (lf 138003609108554) (lf 1044961022799544484) (lf 1044961022799544484)) (node (lf 3252619) (lf 828753600967917590) (lf 3252619) (lf 3252619)))) (node (node (node (lf 4630683653) (lf 125353386082344) (lf 1044949473497317408) (lf 4630683653)) (node (lf 1351717) (lf 123151745187880) (lf 1351717) (lf 1351717)) (node (lf 127007486173379) (lf 15301640278) (lf 127007486173379) (lf 127007486173379)) (node (lf 1153058410315186360) (lf 1044925282630533128) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 1302673) (lf 13690830855) (lf 7674638261661448142890) (lf 1302673)) (node (lf 97318390292621) (lf 1035927981396508716) (lf 97318390292621) (lf 97318390292621)) (node (lf 14027448519) (lf 1130485979774369812) (lf 14027448519) (lf 14027448519)) (node (lf 3277083) (lf 7674521151578461880332) (lf 3277083) (lf 3277083))) (node (node (lf 84022336846697872777953286) (lf 864791188308672536) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 105015777091751) (lf 136347495612468) (lf 105015777091751) (lf 105015777091751)) (node (lf 15034212558) (lf 1130500274633703462) (lf 15034212558) (lf 15034212558)) (node (lf 3211591) (lf 6494001592850987663380) (lf 3211591) (lf 3211591))) (node (node (lf 846764701413179532) (lf 6863008536317934354460) (lf 846764701413179532) (lf 846764701413179532)) (node (lf 106115691421873) (lf 1008908577555529786) (lf 106115691421873) (lf 106115691421873)) (node (lf 136904835916005) (lf 7453115184498247565320) (lf 136904835916005) (lf 136904835916005)) (node (lf 3539325) (lf 7969849206241004863510) (lf 3539325) (lf 3539325)))) (node (node (node (lf 319495) (lf 100064886702132) (lf 7010555471708161441828) (lf 319495)) (node (lf 1026915284114751620) (lf 102260621656104) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 14564237449) (lf 9150612004428334268512) (lf 14564237449) (lf 14564237449)) (node (lf 17249018081) (lf 999895883426693128) (lf 17249018081) (lf 17249018081))) (node (node (lf 3288473613) (lf 136347495645191) (lf 7674701315354766327856) (lf 3288473613)) (node (lf 8707709976289488437388) (lf 105564659515436) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 1008921229322190992) (lf 1130494776001740822) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 3260711) (lf 1044926382410612748) (lf 3260711) (lf 3260711))) (node (node (lf 48930482233365) (lf 126456722620440) (lf 48930482233365) (lf 48930482233365)) (node (lf 136352328261814) (lf 837769592289312822) (lf 136352328261814) (lf 136352328261814)) (node (lf 123710025179297) (lf 138003608846378) (lf 123710025179297) (lf 123710025179297)) (node (lf 3342673) (lf 999913476418306068) (lf 3342673) (lf 3342673))) (node (node (lf 14966579351) (lf 7527136358968959959068) (lf 14966579351) (lf 14966579351)) (node (lf 9445602264933595545776) (lf 136351925076026) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 893009) (lf 7674512142180183867400) (lf 893009) (lf 893009)) (node (lf 9328558104) (lf 6125039693076896153626) (lf 9328558104) (lf 9328558104))))) (node (node (node (node (lf 548883) (lf 85771235426332) (lf 6493992592248802672672) (lf 548883)) (node (lf 123708011454623) (lf 126454306914332) (lf 123708011454623) (lf 123708011454623)) (node (lf 1613893) (lf 9150593972437638709312) (lf 1613893) (lf 1613893)) (node (lf 1728691) (lf 828747002958528520) (lf 1728691) (lf 1728691))) (node (node (lf 1155211) (lf 100064618561590) (lf 999917875538624548) (lf 1155211)) (node (lf 26940786647049) (lf 123151745466408) (lf 26940786647049) (lf 26940786647049)) (node (lf 927853687049044106) (lf 138001058430984) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 3260681) (lf 7969930263337716285448) (lf 3260681) (lf 3260681))) (node (node (lf 1543675923) (lf 85767678558232) (lf 972891881070067792) (lf 1543675923)) (node (lf 97318457409680) (lf 9150593961442522431532) (lf 97318457409680) (lf 97318457409680)) (node (lf 47834326425623) (lf 1130522264061280282) (lf 47834326425623) (lf 47834326425623)) (node (lf 3375413) (lf 5682272796012252938260) (lf 3375413) (lf 3375413))) (node (node (lf 711654513434574986) (lf 126459138834456) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 12953559213) (lf 1008906378532306998) (lf 12953559213) (lf 12953559213)) (node (lf 1876069) (lf 1130517868430622782) (lf 1876069) (lf 1876069)) (node (lf 3375461) (lf 999887088273063958) (lf 3375461) (lf 3375461)))) (node (node (node (lf 1597587) (lf 9060122664) (lf 909828290536620064) (lf 1597587)) (node (lf 3422904355) (lf 94563771711528) (lf 3422904355) (lf 3422904355)) (node (lf 15369609413) (lf 1035953272311808076) (lf 15369609413) (lf 15369609413)) (node (lf 2039929) (lf 999887087333539848) (lf 2039929) (lf 2039929))) (node (node (lf 112711552835717) (lf 12482723851) (lf 122058140074022) (lf 112711552835717)) (node (lf 837765199679471754) (lf 864785690750517292) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 112713566560397) (lf 1130493675819008012) (lf 112713566560397) (lf 112713566560397)) (node (lf 3178773) (lf 7305577262904345001996) (lf 3178773) (lf 3178773))) (node (node (lf 29139004497941) (lf 94563771711512) (lf 999917877820325958) (lf 29139004497941)) (node (lf 1387172460461703204) (lf 126456722620468) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 50033349713947) (lf 138004279853088) (lf 50033349713947) (lf 50033349713947)) (node (lf 3375425) (lf 7969687075554907602964) (lf 3375425) (lf 3375425))) (node (node (lf 10478164982626875817996) (lf 7084324429206577840156) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 864796144299327662) (lf 864793389076840506) (lf 864796144299327662) (lf 864796144299327662)) (node (lf 128108608643239) (lf 138004280246352) (lf 128108608643239) (lf 128108608643239)) (node (lf 3449251) (lf 6494019608349008805910) (lf 3449251) (lf 3449251)))) (node (node (node (lf 11074084997) (lf 136348502523944) (lf 6272640672762163413028) (lf 11074084997)) (node (lf 55528357437477) (lf 136347495333928) (lf 55528357437477) (lf 55528357437477)) (node (lf 15637995717) (lf 16643981398) (lf 15637995717) (lf 15637995717)) (node (lf 2056379) (lf 7453232278088559411208) (lf 2056379) (lf 2056379))) (node (node (lf 1433739) (lf 123151745466379) (lf 122058140106794) (lf 1433739)) (node (lf 130303739125901) (lf 7527109346167288709164) (lf 130303739125901) (lf 130303739125901)) (node (lf 14966972615) (lf 1130494775867523092) (lf 14966972615) (lf 14966972615)) (node (lf 3490077) (lf 6125012663782550487052) (lf 3490077) (lf 3490077))) (node (node (lf 819742003734659206) (lf 12214255640) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 135802102669479) (lf 737332) (lf 135802102669479) (lf 135802102669479)) (node (lf 123160269275294) (lf 1130514568285077542) (lf 123160269275294) (lf 123160269275294)) (node (lf 3342663) (lf 7969759133148945661972) (lf 3342663) (lf 3342663))) (node (node (lf 4228128799) (lf 8264961085922410414108) (lf 4228128799) (lf 4228128799)) (node (lf 141300197744825) (lf 1008908577555562554) (lf 141300197744825) (lf 141300197744825)) (node (lf 136355080093924) (lf 1044912088490803208) (lf 136355080093924) (lf 136355080093924)) (node (lf 3441023) (lf 999906879482658838) (lf 3441023) (lf 3441023)))) (node (node (node (lf 1368199) (lf 9328836660) (lf 7969786163542802956324) (lf 1368199)) (node (lf 10846928731713944436742) (lf 12482723880) (lf 10846928731713944436742) (lf 10846928731713944436742)) (node (lf 15638077577) (lf 136354743648356) (lf 15638077577) (lf 15638077577)) (node (lf 3162371) (lf 936849886690279432) (lf 3162371) (lf 3162371))) (node (node (lf 5435957257) (lf 15033491552) (lf 999913478297354288) (lf 5435957257)) (node (lf 11745452199) (lf 8265060173910305767468) (lf 11745452199) (lf 11745452199)) (node (lf 5839151123) (lf 1130507970141470742) (lf 5839151123) (lf 5839151123)) (node (lf 3457321) (lf 1044928581433901068) (lf 3457321) (lf 3457321))) (node (node (lf 10330573015638421454868) (lf 1008918473160097816) (lf 10330573015638421454868) (lf 10330573015638421454868)) (node (lf 1531963) (lf 9150422830154240180278) (lf 1531963) (lf 1531963)) (node (lf 141302345441441) (lf 1130511270421233712) (lf 141302345441441) (lf 141302345441441)) (node (lf 3490135) (lf 5903651740395191353366) (lf 3490135) (lf 3490135))) (node (node (lf 53328528793629) (lf 8412580074508629049372) (lf 53328528793629) (lf 53328528793629)) (node (lf 9445602263833815416992) (lf 8412634137495366893632) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 974947) (lf 5682272789415183171592) (lf 974947) (lf 974947)) (node (lf 102263909990424) (lf 7674584209669826576410) (lf 102263909990424) (lf 102263909990424))))) (node (node (node (node (lf 1138821) (lf 85771235524636) (lf 1044925284241145888) (lf 1138821)) (node (lf 864779649745649808) (lf 1035951070067294236) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 13758931139) (lf 112156226535500) (lf 13758931139) (lf 13758931139)) (node (lf 958517) (lf 7969687068957837836296) (lf 958517) (lf 958517))) (node (node (lf 1155085) (lf 12214255623) (lf 828759099599880230) (lf 1155085)) (node (lf 1400875) (lf 123151745499176) (lf 1400875) (lf 1400875)) (node (lf 1679437) (lf 1130514566271811592) (lf 1679437) (lf 1679437)) (node (lf 3195149) (lf 1044953869933281288) (lf 3195149) (lf 3195149))) (node (node (lf 82814444134824463330082835) (lf 10469212184) (lf 127557845844056) (lf 82814444134824463330082835)) (node (lf 1466419) (lf 15436447788) (lf 1466419) (lf 1466419)) (node (lf 1777753) (lf 1130494776672829472) (lf 1777753) (lf 1777753)) (node (lf 3506485) (lf 6272568606372032331796) (lf 3506485) (lf 3506485))) (node (node (lf 1286173) (lf 774704900767809564) (lf 1286173) (lf 1286173)) (node (lf 35738356244535) (lf 1116992771199811638) (lf 35738356244535) (lf 35738356244535)) (node (lf 107598678076771388835266596) (lf 138004280098878) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3539301) (lf 6493992586751244533782) (lf 3539301) (lf 3539301)))) (node (node (node (lf 872488965) (lf 102258474024971) (lf 127555698163744) (lf 872488965)) (node (lf 12013838499) (lf 126455380279336) (lf 12013838499) (lf 12013838499)) (node (lf 1630279) (lf 123151745499222) (lf 1630279) (lf 1630279)) (node (lf 206716307144792) (lf 6493992579054663139336) (lf 206716307144792) (lf 206716307144792))) (node (node (lf 7527046280383705464964) (lf 105559156588551) (lf 7674737338654227218470) (lf 7527046280383705464964)) (node (lf 24741897609229) (lf 1026915279751774252) (lf 24741897609229) (lf 24741897609229)) (node (lf 130306155323533) (lf 138001058463756) (lf 130306155323533) (lf 130306155323533)) (node (lf 3227927) (lf 999880490532110348) (lf 3227927) (lf 3227927))) (node (node (lf 10537312389) (lf 1116987273641295896) (lf 1044953874765119568) (lf 10537312389)) (node (lf 1499191) (lf 1008918473160097844) (lf 1499191) (lf 1499191)) (node (lf 12765561280206010400794) (lf 138001058660388) (lf 12765561280206010400794) (lf 12765561280206010400794)) (node (lf 3506497) (lf 7674566191972782178324) (lf 3506497) (lf 3506497))) (node (node (lf 86322065875085) (lf 8412490002516081475612) (lf 86322065875085) (lf 86322065875085)) (node (lf 860289795624386718) (lf 105565599039546) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 127008828350631) (lf 5460866824533992112136) (lf 127008828350631) (lf 127008828350631)) (node (lf 3187075) (lf 7969786155846221561878) (lf 3187075) (lf 3187075)))) (node (node (node (lf 13221601413) (lf 864785690750451723) (lf 7674593222366639472676) (lf 13221601413)) (node (lf 88253503491431971867082756) (lf 1008906378532012072) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 14027382921) (lf 1117015860944044122) (lf 14027382921) (lf 14027382921)) (node (lf 2056429) (lf 6494019600652427411464) (lf 2056429) (lf 2056429))) (node (node (lf 1695879) (lf 1138774) (lf 855785096081817648) (lf 1695879)) (node (lf 130304007577741) (lf 102266124582956) (lf 130304007577741) (lf 130304007577741)) (node (lf 6510223377) (lf 1130507970007253012) (lf 6510223377) (lf 6510223377)) (node (lf 3244321) (lf 6051252709085342334988) (lf 3244321) (lf 3244321))) (node (node (lf 819742003734659206) (lf 1008908577555300376) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 7010591510958326464662) (lf 126459138834484) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 53332555800609) (lf 138004279902246) (lf 53332555800609) (lf 53332555800609)) (node (lf 3293515) (lf 936849887495585812) (lf 3293515) (lf 3293515))) (node (node (lf 10805829787) (lf 9150404801462079504412) (lf 10805829787) (lf 10805829787)) (node (lf 106115557171377) (lf 8412724206189379584058) (lf 106115557171377) (lf 106115557171377)) (node (lf 892973) (lf 6051198663690790535176) (lf 892973) (lf 892973)) (node (lf 85770966892568) (lf 7674755344256643710998) (lf 85770966892568) (lf 85770966892568)))) (node (node (node (lf 22541666230281) (lf 125353386082356) (lf 936849888569327652) (lf 22541666230281)) (node (lf 100617059360931) (lf 1008911876090232872) (lf 100617059360931) (lf 100617059360931)) (node (lf 1044949476048404616) (lf 137999716098084) (lf 1044949476048404616) (lf 1044949476048404616)) (node (lf 3227907) (lf 7969849198544423469064) (lf 3227907) (lf 3227907))) (node (node (lf 9731940489) (lf 15301640203) (lf 127558248431664) (lf 9731940489)) (node (lf 1450033) (lf 1008900880974135340) (lf 1450033) (lf 1450033)) (node (lf 1728659) (lf 1130522263792844822) (lf 1728659) (lf 1728659)) (node (lf 3244331) (lf 1044931879968833548) (lf 3244331) (lf 3244331))) (node (node (lf 50031738724379) (lf 123151745466392) (lf 50031738724379) (lf 50031738724379)) (node (lf 1414164371814629402) (lf 1035933479625818166) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 1153045214564909216) (lf 1130517867491098672) (lf 1153045214564909216) (lf 1153045214564909216)) (node (lf 3342681) (lf 7010456384819777716246) (lf 3342681) (lf 3342681))) (node (node (lf 53328528777233) (lf 918820091930968092) (lf 53328528777233) (lf 53328528777233)) (node (lf 5033746499) (lf 1008911876090413120) (lf 5033746499) (lf 5033746499)) (node (lf 811059) (lf 6272568599774962565128) (lf 811059) (lf 811059)) (node (lf 9060433944) (lf 7010555466210603302938) (lf 9060433944) (lf 9060433944)))))) (node (node (node (node (node (lf 286725) (lf 15436144664) (lf 999903581216161818) (lf 286725)) (node (lf 87046200935750735069642768) (lf 9150503880653881835548) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 15235326147) (lf 1026926274868363328) (lf 15235326147) (lf 15235326147)) (node (lf 2023635) (lf 7674521149379438624776) (lf 2023635) (lf 2023635))) (node (node (lf 9740061028098951421958) (lf 425995) (lf 999903581887250468) (lf 9740061028098951421958)) (node (lf 1035923583015338118) (lf 112155958018088) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 50032947060803) (lf 1130485978969063432) (lf 50032947060803) (lf 50032947060803)) (node (lf 3449251) (lf 999906878543134728) (lf 3449251) (lf 3449251))) (node (node (lf 11879456905) (lf 16644104312) (lf 127556101013566) (lf 11879456905)) (node (lf 4362477609) (lf 1008900880974168108) (lf 4362477609) (lf 4362477609)) (node (lf 14497235140) (lf 1130494776270176282) (lf 14497235140) (lf 14497235140)) (node (lf 3457325) (lf 7674737324360576057356) (lf 3457325) (lf 3457325))) (node (node (lf 85232590957989897477251082) (lf 15435776024) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 9224227824150620029082) (lf 8412634131997808754742) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 6778806307) (lf 138002266783818) (lf 6778806307) (lf 6778806307)) (node (lf 3539291) (lf 6051252714582900473878) (lf 3539291) (lf 3539291)))) (node (node (node (lf 1204359) (lf 1026906486007955484) (lf 1044926383752790048) (lf 1204359)) (node (lf 1008911880453062800) (lf 15436316700) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 15369543875) (lf 1026932871938129996) (lf 15369543875) (lf 15369543875)) (node (lf 974935) (lf 828750301493461000) (lf 974935) (lf 974935))) (node (node (lf 81000833945388945089052676) (lf 864793387331960843) (lf 1044931881713664038) (lf 81000833945388945089052676)) (node (lf 102816082665643) (lf 126459138834472) (lf 102816082665643) (lf 102816082665643)) (node (lf 44535388872717) (lf 138003608567816) (lf 44535388872717) (lf 44535388872717)) (node (lf 3162383) (lf 6051198665889813790732) (lf 3162383) (lf 3162383))) (node (node (lf 10403111059) (lf 5771690008) (lf 999907982081310788) (lf 10403111059)) (node (lf 3959840787) (lf 1026920777309929524) (lf 3959840787) (lf 3959840787)) (node (lf 1549304248956297302) (lf 1130511269347491872) (lf 1549304248956297302) (lf 1549304248956297302)) (node (lf 3391803) (lf 7674521155976508391444) (lf 3391803) (lf 3391803))) (node (node (lf 51129237069837) (lf 85767947091996) (lf 51129237069837) (lf 51129237069837)) (node (lf 11732417495893935570974) (lf 1035953270835413046) (lf 11732417495893935570974) (lf 11732417495893935570974)) (node (lf 130307497435301) (lf 138003609075782) (lf 130307497435301) (lf 130307497435301)) (node (lf 3482023) (lf 999889287296352278) (lf 3482023) (lf 3482023)))) (node (node (node (lf 2483134469) (lf 9060401192) (lf 999910178688679968) (lf 2483134469)) (node (lf 12013887651) (lf 112155286732840) (lf 12013887651) (lf 12013887651)) (node (lf 13893165251) (lf 126458870366294) (lf 13893165251) (lf 13893165251)) (node (lf 141303956054201) (lf 7674584199774221926408) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 1215988393138274310) (lf 1116998269764829248) (lf 999917875672842278) (lf 1215988393138274310)) (node (lf 11068532857727317475340) (lf 819749696221659180) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 1062962225558880396) (lf 1130517865075179532) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 3490073) (lf 828744804203675660) (lf 3490073) (lf 3490073))) (node (node (lf 47830836387863) (lf 125351036878872) (lf 47830836387863) (lf 47830836387863)) (node (lf 105015777091763) (lf 123151745466420) (lf 105015777091763) (lf 105015777091763)) (node (lf 6510321741) (lf 1130517866685792292) (lf 6510321741) (lf 6510321741)) (node (lf 3227973) (lf 6493992585651732906004) (lf 3227973) (lf 3227973))) (node (node (lf 846764701413228692) (lf 1008892084880834588) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 1441187619047604256) (lf 1035940076964118586) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 9076843046387410583718) (lf 6272523563778688778248) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3441021) (lf 122058139942934) (lf 3441021) (lf 3441021)))) (node (node (node (lf 1105927) (lf 11543863340) (lf 7969759141945038684196) (lf 1105927)) (node (lf 125355869642914) (lf 864793387331960872) (lf 125355869642914) (lf 125355869642914)) (node (lf 15638077637) (lf 16643981402) (lf 15638077637) (lf 15638077637)) (node (lf 140754267504828) (lf 7453277314084833198088) (lf 140754267504828) (lf 140754267504828))) (node (node (lf 1187857) (lf 1106010) (lf 972878686393663536) (lf 1187857)) (node (lf 8707655931444491223180) (lf 8265006130714777223212) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 15101206733) (lf 1130488178931875862) (lf 15101206733) (lf 15101206733)) (node (lf 3162407) (lf 1044925282898968588) (lf 3162407) (lf 3162407))) (node (node (lf 48930482233367) (lf 105559156588568) (lf 48930482233367) (lf 48930482233367)) (node (lf 9076653868811560468630) (lf 7084387493895012302902) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1585320401323032608) (lf 1130512369530224682) (lf 1585320401323032608) (lf 1585320401323032608)) (node (lf 3178833) (lf 999907978860085268) (lf 3178833) (lf 3178833))) (node (node (lf 12819095707) (lf 8264979100320919928860) (lf 12819095707) (lf 12819095707)) (node (lf 141300197695649) (lf 125356808634426) (lf 141300197695649) (lf 141300197695649)) (node (lf 15906676909) (lf 7010429355525432049672) (lf 15906676909) (lf 15906676909)) (node (lf 94567060045848) (lf 1044953870872805398) (lf 94567060045848) (lf 94567060045848))))) (node (node (node (node (lf 286731) (lf 196619) (lf 999913476820959258) (lf 286731)) (node (lf 87046201075363972785569808) (lf 1116978477548617756) (lf 87046201075363972785569808) (lf 87046201075363972785569808)) (node (lf 14161633475) (lf 8412724209487914467392) (lf 14161633475) (lf 14161633475)) (node (lf 2056371) (lf 5903651732698609958920) (lf 2056371) (lf 2056371))) (node (node (lf 221195) (lf 837769595577647158) (lf 7969930278730879074340) (lf 221195)) (node (lf 26940786663461) (lf 126457528025128) (lf 26940786663461) (lf 26940786663461)) (node (lf 1486237360089219082) (lf 1130494775062216712) (lf 1486237360089219082) (lf 1486237360089219082)) (node (lf 3178761) (lf 1044943974328483848) (lf 3178761) (lf 3178761))) (node (node (lf 14027202705) (lf 774704900767711256) (lf 122059079745606) (lf 14027202705)) (node (lf 106114751766673) (lf 8412724198492798189612) (lf 106114751766673) (lf 106114751766673)) (node (lf 14497120404) (lf 1130507970409906202) (lf 14497120404) (lf 14497120404)) (node (lf 3244337) (lf 999913475881435148) (lf 3244337) (lf 3244337))) (node (node (lf 102814874558611) (lf 126458870366232) (lf 102814874558611) (lf 102814874558611)) (node (lf 12953559227) (lf 1026920777310191670) (lf 12953559227) (lf 12953559227)) (node (lf 15504007363) (lf 1130511271360757822) (lf 15504007363) (lf 15504007363)) (node (lf 3440993) (lf 7010483406417541988374) (lf 3440993) (lf 3440993)))) (node (node (node (lf 1335435) (lf 10470121500) (lf 999895885037305888) (lf 1335435)) (node (lf 2886000675) (lf 837764092583575592) (lf 2886000675) (lf 2886000675)) (node (lf 1876165) (lf 8412724216084984234060) (lf 1876165) (lf 1876165)) (node (lf 16712130743) (lf 7453205256490795139080) (lf 16712130743) (lf 16712130743))) (node (node (lf 112711552868493) (lf 126456320548922) (lf 909828290939273254) (lf 112711552868493)) (node (lf 783720904639398026) (lf 16643981352) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 100344827939109294114897932) (lf 1130485979237498892) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 3293455) (lf 828743704692031500) (lf 3293455) (lf 3293455))) (node (node (lf 7748434236364146507923) (lf 94561490010136) (lf 7674755370644922777670) (lf 7748434236364146507923)) (node (lf 12550824099) (lf 12482723892) (lf 12550824099) (lf 12550824099)) (node (lf 2040025) (lf 1130522264463933472) (lf 2040025) (lf 2040025)) (node (lf 3277119) (lf 6051225691885624573972) (lf 3277119) (lf 3277119))) (node (node (lf 51129237020685) (lf 10469310492) (lf 51129237020685) (lf 51129237020685)) (node (lf 105015911309487) (lf 1117019163639873590) (lf 105015911309487) (lf 105015911309487)) (node (lf 1062975421309026468) (lf 138004280197194) (lf 1062975421309026468) (lf 1062975421309026468)) (node (lf 3375481) (lf 7674593214670058078230) (lf 3375481) (lf 3375481)))) (node (node (node (lf 4630814725) (lf 15436144680) (lf 999917875270189088) (lf 4630814725)) (node (lf 29139809902627) (lf 125351036878888) (lf 29139809902627) (lf 29139809902627)) (node (lf 1035941177349128326) (lf 1117018059967332438) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 1153058410315055288) (lf 6494001586253917896712) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 1433745) (lf 13690830859) (lf 7969786166841337839658) (lf 1433745)) (node (lf 130304007577771) (lf 100067101294636) (lf 130304007577771) (lf 130304007577771)) (node (lf 14966989007) (lf 1130488178797658132) (lf 14966989007) (lf 14966989007)) (node (lf 3293467) (lf 999881590043754508) (lf 3293467) (lf 3293467))) (node (node (lf 84023517438318590189256710) (lf 918834384642424856) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 105015777091735) (lf 123151745499188) (lf 105015777091735) (lf 105015777091735)) (node (lf 123160269275294) (lf 138001058676774) (lf 123160269275294) (lf 123160269275294)) (node (lf 3227975) (lf 828753600833699860) (lf 3227975) (lf 3227975))) (node (node (lf 1302559) (lf 7084369465202851627036) (lf 1302559) (lf 1302559)) (node (lf 106115691421857) (lf 1026922976333447226) (lf 106115691421857) (lf 106115691421857)) (node (lf 15638257893) (lf 7674476113383164837896) (lf 15638257893) (lf 15638257893)) (node (lf 3359103) (lf 999903580947726358) (lf 3359103) (lf 3359103)))) (node (node (node (lf 581639) (lf 102258474123275) (lf 7305703376888051138596) (lf 581639)) (node (lf 125355869642884) (lf 1008908577555300392) (lf 125355869642884) (lf 125355869642884)) (node (lf 15637979273) (lf 15436873824) (lf 15637979273) (lf 15637979273)) (node (lf 17249018049) (lf 1044931879700398088) (lf 17249018049) (lf 17249018049))) (node (node (lf 5435957261) (lf 136348502523994) (lf 999906881227489328) (lf 5435957261)) (node (lf 11879702699) (lf 9150449846254446313516) (lf 11879702699) (lf 11879702699)) (node (lf 1728595) (lf 1130496975025029142) (lf 1728595) (lf 1728595)) (node (lf 3309863) (lf 7453250294686092181516) (lf 3309863) (lf 3309863))) (node (node (lf 48929945329673) (lf 12885426200) (lf 48929945329673) (lf 48929945329673)) (node (lf 16644513974) (lf 8412553067204515938358) (lf 16644513974) (lf 16644513974)) (node (lf 141302345490641) (lf 138004279935018) (lf 141302345490641) (lf 141302345490641)) (node (lf 3359063) (lf 1044949472692011028) (lf 3359063) (lf 3359063))) (node (node (lf 14966841503) (lf 864776896133988380) (lf 14966841503) (lf 14966841503)) (node (lf 9445602264933595545760) (lf 918839882871832640) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 892977) (lf 7969660047360073564168) (lf 892977) (lf 892977)) (node (lf 100064618266648) (lf 828750302701420570) (lf 100064618266648) (lf 100064618266648))))) (node (node (node (node (lf 548899) (lf 774704906874748956) (lf 7674584212968361459744) (lf 548899)) (node (lf 106113677893777) (lf 10469720092) (lf 106113677893777) (lf 106113677893777)) (node (lf 1459208065340948484) (lf 125357211287616) (lf 1459208065340948484) (lf 1459208065340948484)) (node (lf 1126035161941164210) (lf 7010456377123196321800) (lf 1126035161941164210) (lf 1126035161941164210))) (node (node (lf 1269899) (lf 100064886997046) (lf 1044953871812329508) (lf 1269899)) (node (lf 1333091880732508196) (lf 125351037157416) (lf 1333091880732508196) (lf 1333091880732508196)) (node (lf 113263389532298) (lf 1130507969201946632) (lf 113263389532298) (lf 113263389532298)) (node (lf 3293449) (lf 999913475612999688) (lf 3293449) (lf 3293449))) (node (node (lf 1812111379) (lf 85767946993688) (lf 122059750834256) (lf 1812111379)) (node (lf 864788446912544912) (lf 1035953270164324396) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 12618104419557713788950) (lf 138003608715290) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 3391797) (lf 5903633724897170210836) (lf 3391797) (lf 3391797))) (node (node (lf 837756402579759242) (lf 15301640216) (lf 837756402579759242) (lf 837756402579759242)) (node (lf 12953559197) (lf 1026920777310224438) (lf 12953559197) (lf 12953559197)) (node (lf 13134604257418382426180) (lf 1130522266477199422) (lf 13134604257418382426180) (lf 13134604257418382426180)) (node (lf 3391845) (lf 1044923084546768918) (lf 3391845) (lf 3391845)))) (node (node (node (lf 1597603) (lf 9328558120) (lf 936849888300892192) (lf 1597603)) (node (lf 6644129827) (lf 94564040146984) (lf 6644129827) (lf 6644129827)) (node (lf 13758931077) (lf 125358016593996) (lf 13758931077) (lf 13758931077)) (node (lf 1693419988264583256) (lf 1044923083607244808) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 112711552966797) (lf 12483387450) (lf 127555698212902) (lf 112711552966797)) (node (lf 1417261) (lf 918828887084269612) (lf 1417261) (lf 1417261)) (node (lf 130305886871693) (lf 1130494775330652172) (lf 130305886871693) (lf 130305886871693)) (node (lf 3195157) (lf 7453151215494289850380) (lf 3195157) (lf 3195157))) (node (node (lf 83417800140907063963435012) (lf 1008900880973791256) (lf 999917878088761418) (lf 83417800140907063963435012)) (node (lf 1387172460461703188) (lf 12885426228) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 1558296054712647754) (lf 1130494776941264932) (lf 1558296054712647754) (lf 1558296054712647754)) (node (lf 3408193) (lf 6051252713483388846100) (lf 3408193) (lf 3408193))) (node (node (lf 10478164980977407000588) (lf 7527046286976412385308) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 864796144299327646) (lf 8265006138411358617658) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 135805324288199) (lf 122060287156312) (lf 135805324288199) (lf 135805324288199)) (node (lf 3473785) (lf 7969759134248457289750) (lf 3473785) (lf 3473785)))) (node (node (node (lf 13221568645) (lf 94567060111404) (lf 828753601907441700) (lf 13221568645)) (node (lf 29139809902597) (lf 837769590141796392) (lf 29139809902597) (lf 29139809902597)) (node (lf 13356277897) (lf 1026943867054456922) (lf 13356277897) (lf 13356277897)) (node (lf 893021) (lf 7969741112153366380552) (lf 893021) (lf 893021))) (node (node (lf 1695883) (lf 125353386082390) (lf 127555698245674) (lf 1695883)) (node (lf 103915728511141) (lf 837764094731173932) (lf 103915728511141) (lf 103915728511141)) (node (lf 999913480378728646) (lf 1130496974890811412) (lf 999913480378728646) (lf 999913480378728646)) (node (lf 3522845) (lf 828747003226963980) (lf 3522845) (lf 3522845))) (node (node (lf 86871553228934) (lf 864793387331960856) (lf 86871553228934) (lf 86871553228934)) (node (lf 135802102669463) (lf 136347495645236) (lf 135802102669463) (lf 135802102669463)) (node (lf 14966964382) (lf 1130517866820010022) (lf 14966964382) (lf 14966964382)) (node (lf 3162443) (lf 828759098391920660) (lf 3162443) (lf 3162443))) (node (node (lf 2080595991) (lf 8412535038512355262492) (lf 2080595991) (lf 2080595991)) (node (lf 106115691323553) (lf 126456320180282) (lf 106115691323553) (lf 106115691323553)) (node (lf 1941613) (lf 5534689829625983565832) (lf 1941613) (lf 1941613)) (node (lf 3506559) (lf 1044942875756363798) (lf 3506559) (lf 3506559)))) (node (node (node (lf 1630343) (lf 9060433972) (lf 999895885305741348) (lf 1630343)) (node (lf 1324080283297005574) (lf 918839882200645672) (lf 1324080283297005574) (lf 1324080283297005574)) (node (lf 15638143113) (lf 16644882552) (lf 15638143113) (lf 15638143113)) (node (lf 3187075) (lf 972878683709308936) (lf 3187075) (lf 3187075))) (node (node (lf 3288604689) (lf 15033171979) (lf 1044949474571059248) (lf 3288604689)) (node (lf 12819226795) (lf 8412634126500250615852) (lf 12819226795) (lf 12819226795)) (node (lf 6107586627) (lf 1130512368188047382) (lf 6107586627) (lf 6107586627)) (node (lf 3522857) (lf 828759097855049740) (lf 3522857) (lf 3522857))) (node (node (lf 10330573015638421438472) (lf 1026932871938015256) (lf 10330573015638421438472) (lf 10330573015638421438472)) (node (lf 34638576115739) (lf 864791190053584950) (lf 34638576115739) (lf 34638576115739)) (node (lf 141302345375905) (lf 1130512369932877872) (lf 141302345375905) (lf 141302345375905)) (node (lf 3178841) (lf 6051225692985136201750) (lf 3178841) (lf 3178841))) (node (node (lf 53328528793625) (lf 1035933477880987676) (lf 53328528793625) (lf 53328528793625)) (node (lf 1597507) (lf 1035940077366771776) (lf 1597507) (lf 1597507)) (node (lf 974931) (lf 5903633718300100444168) (lf 974931) (lf 974931)) (node (lf 105562176487448) (lf 7969732114849716273178) (lf 105562176487448) (lf 105562176487448))))) (node (node (node (node (lf 1204357) (lf 819740903148535836) (lf 6494001599448057430048) (lf 1204357)) (node (lf 1008894837821505680) (lf 123155772080156) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 1614019) (lf 1008918473160179788) (lf 1614019) (lf 1614019)) (node (lf 2023543) (lf 999883788798607368) (lf 2023543) (lf 2023543))) (node (node (lf 42334217707533) (lf 12214919222) (lf 7305703377987562766374) (lf 42334217707533)) (node (lf 10994520700901422022666) (lf 737320) (lf 10994520700901422022666) (lf 10994520700901422022666)) (node (lf 44535388921925) (lf 936823497136144392) (lf 44535388921925) (lf 44535388921925)) (node (lf 3244301) (lf 127558248103944) (lf 3244301) (lf 3244301))) (node (node (lf 10134659219) (lf 1116978477548142616) (lf 15571075256) (lf 10134659219)) (node (lf 3691421747) (lf 136350985551916) (lf 3691421747) (lf 3691421747)) (node (lf 66526963769431) (lf 1130496975696117792) (lf 66526963769431) (lf 66526963769431)) (node (lf 3522869) (lf 6493929535256949604372) (lf 3522869) (lf 3522869))) (node (node (lf 18143888236565) (lf 85765396955164) (lf 18143888236565) (lf 18143888236565)) (node (lf 4362592315) (lf 8412724203990356328502) (lf 4362592315) (lf 4362592315)) (node (lf 13134604257418382180388) (lf 1130512371275055172) (lf 13134604257418382180388) (lf 13134604257418382180388)) (node (lf 3285391) (lf 828752501456273430) (lf 3285391) (lf 3285391)))) (node (node (node (lf 1409359877) (lf 102263909990440) (lf 7969849211738563002400) (lf 1409359877)) (node (lf 15235063971) (lf 11543085096) (lf 15235063971) (lf 15235063971)) (node (lf 1468220762288046086) (lf 125351037190230) (lf 1468220762288046086) (lf 1468220762288046086)) (node (lf 141303956299961) (lf 828752500516749320) (lf 141303956299961) (lf 141303956299961))) (node (node (lf 7527046286980976582794) (lf 105559156588555) (lf 999907980068044838) (lf 7527046286980976582794)) (node (lf 26941055082509) (lf 126455380344876) (lf 26941055082509) (lf 26941055082509)) (node (lf 130305886822541) (lf 1130507969470382092) (lf 130305886822541) (lf 130305886822541)) (node (lf 3277079) (lf 1044916486805815308) (lf 3277079) (lf 3277079))) (node (node (lf 85771907383428) (lf 112155286732824) (lf 127558248693840) (lf 85771907383428)) (node (lf 34638307581975) (lf 1026932871938015284) (lf 34638307581975) (lf 34638307581975)) (node (lf 1558295504352788506) (lf 1130507971080994852) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3522881) (lf 7969714097152671875092) (lf 3522881) (lf 3522881))) (node (node (lf 88521223348365) (lf 94568469331996) (lf 88521223348365) (lf 88521223348365)) (node (lf 1581121) (lf 9150449853951027707962) (lf 1581121) (lf 1581121)) (node (lf 135805189808295) (lf 5682227753418909384712) (lf 135805189808295) (lf 135805189808295)) (node (lf 3219847) (lf 999895884366217238) (lf 3219847) (lf 3219847)))) (node (node (node (lf 11074183301) (lf 1008900880973791243) (lf 7969741127546529169444) (lf 11074183301)) (node (lf 88255274378863047984037892) (lf 1026920777309929512) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 15638143175) (lf 126459138834522) (lf 15638143175) (lf 15638143175)) (node (lf 2056381) (lf 7969759126551875895304) (lf 2056381) (lf 2056381))) (node (node (lf 1433759) (lf 136348502523990) (lf 882806693846089776) (lf 1433759)) (node (lf 103915460010125) (lf 9150422824656682041388) (lf 103915460010125) (lf 103915460010125)) (node (lf 1513262256791060496) (lf 1130511268542185492) (lf 1513262256791060496) (lf 1513262256791060496)) (node (lf 3277089) (lf 6125039685380314759180) (lf 3277089) (lf 3277089))) (node (node (lf 18143619768341) (lf 1026922976333217816) (lf 18143619768341) (lf 18143619768341)) (node (lf 9076653869361651925158) (lf 15301640244) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 53332555735073) (lf 1130500274902138922) (lf 53332555735073) (lf 53332555735073)) (node (lf 3342667) (lf 972878684514615316) (lf 3342667) (lf 3342667))) (node (node (lf 10805829783) (lf 7084387479601361141788) (lf 10805829783) (lf 10805829783)) (node (lf 106115557171361) (lf 1035951072080560186) (lf 106115557171361) (lf 106115557171361)) (node (lf 7315693645) (lf 6124985639985762959368) (lf 7315693645) (lf 7315693645)) (node (lf 85771235328024) (lf 7969903249436533407766) (lf 85771235328024) (lf 85771235328024)))) (node (node (node (lf 79790579942186610048679940) (lf 15436144692) (lf 972878685588357156) (lf 79790579942186610048679940)) (node (lf 127005338427555) (lf 1026926274868150312) (lf 127005338427555) (lf 127005338427555)) (node (lf 1044953874094915720) (lf 138001460928574) (lf 1044953874094915720) (lf 1044953874094915720)) (node (lf 3252619) (lf 999903580008202248) (lf 3252619) (lf 3252619))) (node (node (lf 10805715085) (lf 1117018060974129252) (lf 891817192172601406) (lf 10805715085)) (node (lf 35737416605737) (lf 1026915279752052780) (lf 35737416605737) (lf 35737416605737)) (node (lf 14564352197) (lf 138003608682518) (lf 14564352197) (lf 14564352197)) (node (lf 3260715) (lf 855785093665898508) (lf 3260715) (lf 3260715))) (node (node (lf 50031738740763) (lf 125351037157400) (lf 50031738740763) (lf 50031738740763)) (node (lf 1414164371814563866) (lf 105565330604086) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 1153045214564843680) (lf 122057602801712) (lf 1153045214564843680) (lf 1153045214564843680)) (node (lf 3359067) (lf 7674539171474529533974) (lf 3359067) (lf 3359067))) (node (node (lf 53330676293661) (lf 8265060165114212745244) (lf 53330676293661) (lf 53330676293661)) (node (lf 6644359235) (lf 1026926274868330560) (lf 6644359235) (lf 6644359235)) (node (lf 679987) (lf 6493929528659879837704) (lf 679987) (lf 679987)) (node (lf 9328869400) (lf 7674638252865355120666) (lf 9328869400) (lf 9328869400)))))))
set_option maxRecDepth 524288 in
private def p39149 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1fc002814ca55301d415d8867255203942f88d89099e362a954c10d254f17c46c4470d814a0c2c34e87bf0e194a3690b926d1ae14a2e0298088a503026c26580e4a4db499491e82f900ea19541a6924d077a0a140e781ef045208e49408d8100d635b494582b9057632d290bc2f900ea485c11c928d24d94a7e94f80c6a54b1eb435e52a38d7a4a863d686aaa53f1ab42db814ca4db0be490b823900b601d41438d8d047249b294ec5f119411c4e3428712a53717c4689529983ae33fa94ac00908814a1e04780911a114a0e07d80f3194149fe02d8264a42f0be404a927d00ea197c32e865b0caa183c30682e524fe4a0c1dc83bd077e0d341ad921707ea03949379287252e04bc94a8cf31ae234340eb808f012a1834305806b245203ec0798d89192a014426584cd017a466c25d8412a52b35c494a8d3ca52f02540df9224a52b0ae46b052898f7a1aea943c2f90caa0ef41a6928900a24a1a941c1ef1a9207bc9418d80a52701d4044529180fe489e06392270d1d4a0e17c809524fa49fc941822d03c207ac0f781cf00ea0ae49468cf300d64a2a947c2f900ea4a361a68284a5070be403a8285069a358293fc2f9012a49f4010927f2512073c0f781e11ada08a4941806b1a924a346c046cd8f3e1b32946c2b92517024415086fb0cf61aa406380f71a654a2617c80750caa0ef41a6921701124a1e69e92859ae20a5464a528385f2195494083bd069a0d6c679528183de07ac67f527fa4fe0a0455652178cbe196c32a80cd01fe485a93fc2f9012a49f432a83bd03de197c32e82e51ada28fc6a482b91b0149f632a8241056949ee12c8c44a4f319541e8834d076949de23784770a0d49d60368655018e48a435583bf0cfe0ed4375833d04e949ce1df833d076948fe91f86e6a4e3075c0a6526f83764952936c5cf04d549ae3de86e6a4d31efc36452658cbe197432a82e905da026417b9264a4cf0bb4932c23b0569498e2698556a4c31ef43a5525f8d9249763df86a8a4b7078432a82f307ae0ee292cc6d9040d495e10280c7244e1b6292ac65524a7025c0cb52518cbe196c32a83b5249f0ef417983f4a447183c301807300ea0d8c911524d8caa07841e983b8a49703f4044524983ce4822923c11f02a9491633f8693010d1bb635f879f0dd9490e0a6807f24831aec91fc7bd0d1d1ade3df86b6a47b1954137c09904dd48ee2598496a31b026c8c652398d0a1bba91bc051011148d61a78154a4671bbc06386850d5d48ae32a922a84df0bdc158426784ce008413752318caa0d3c1e983b4a45f025c915522d845e09d2915c127033548a618580c70e16489e3de86a6a44b016405c52238caa036406d83bca443195490fc0cd019e0ef290ec07524370be490cc23905091e9603a82f904720a1a344c6890f49485e1fa83b8a42b1974305805500ae16ba909c023006e0992346c7cf0d1a1f063e08658a4231834906520f820a0222906c42f0a0d482e26c84c0a4131954903c0970335481626a8556876f17442e143b5876e037c1da520381c20ee28ecd1d90e49480612182450c2d47fe29791fd8ba2192a8fdc54903f615928fcc0ad099147de0be81b2a3eb188433551f38f6247c63e28716a3df10a428346878f661a1c39c83c2a3db07bc8ef83b8a3bb19642b391dd0f8547ae317866f06d2193a8f4d1910071479e3468734a3cb18a433551e38e6a478610183c48e431f4439051df81c615528eec7c50f191c6638c83c50d0e1ce28edc7cf23b31f4438a51d7866e464e32c91930e311b1e0a483428d171a2c36351d580be09a23bfc7d10efd474e10c85808e471a1c39183428edf1f443b751d18caa0e1c1c4832f055d473e8e48616a39b1b4c8e5c7b50e31472601980350b25471e3158521238b052428b51c385ee0ab28e0c2f5055d46fe2f28435098146f6296866d0c9546ee20b80190e861ef433a51b98c6e46de2b1878f8f661ed43c751b5847a08ec8d251b3870e469404c823b05ee0aba8d8c071235f041c04444938812124a8d6c09b09a2102424d51ab823e04fa8d4c66d0ca5469e09f803304d50e2e32a83910715469632a838aa3470334068854ea3430e54333519f81a2038410f443f801200140008513087e053c8cec7510b6f1e7c35f45b38b6616dc30b519b81ae037401c51998bb2465e30d859f232b19643cc91938f6a1f1a8c8c23d047e185a8c7c09b194e4636269849aa31701dc325862d089d462608281df04393d9e7b88f2b0a263d9a8c3c1e30a9d46163168650a30704148c0c0710111089e8bc8ca68443089c0668220a2ff14c4329517d82160f8c18c449381361344249517b8aee199a2b7c56f0ccd45d633886668aa3026c20191748a9b1544070854ca2f3078c2b89177899e154a8bac4b10996124a8b9c65907861f0c3e28736a2e317a4306916f8732199a8b6c3970ccd45ae29b86590efe45a63e887c0a2cf186431c859922cb1ec43cbc7c50f2d458e2a185e30586458632c87070f4e1f228afc60d22bb17a4333515b8c2a181c0f281e706c145662a08538a2af139427580e4a2ab1ebc8a9c7d10f9d454630c86230a4618ea8a7c12d0329453630c86250c75452e27d84fd007145262ee83030be50dee191839d06f50a3612082f50519451e2a0914589e214da255c5db0a8e12aa8a1c3030bba0b0a31bc6190c6d) (ReplayFast.packedGroup 6 0x341c687860f0c0619546738367067e4ccc5b9533587a23432999c3a3073e2dfa8f3c3c323ce1c92998c3a116e54cbe313866aa65b0c8419a5329812e1954994532b83ce0ef2994c2b3056200cc06f92089a770a741f1926f1b6a32ec15e8d3aa45707949155327812e195409081bd03314c9619183a306f94a5e07f9296a64705940b08cd124de32b2990c37d0642294a3e7c7d10f9e47d2953ca3f05fa485c97a8d4f052632546c68475254d4c7e0bf8d16a59703f496552f5a5ea0bf4045531d82424922912c0cd01a6489298dd31b263a32b40cf8cb0a63b06a40d08ccea637334468181a319654bfe30e92fea633015c286523580e607ac91a52f5a5ca073c97a8071262e482400f920f25ca4bd498b81cf2412048400f80970caa065c038865f2496073298bc071039e4c5c00f9295263248d4973531987a6041410e531780e24c5a984c07126114c5e8c192e726130d3c9108088a5ff0c8497c52f5a5ca03140e7806d247a19545858a3f15ba0a4c985817f192232a4644822f24120a84019801f006a044c09086fd04d2463c64287ad0b4a327433e8c9907f6013400c52e7a5ce339c0e88ce8a5cb0bf433b5275829a046408a8ccea49b01b46a0c6ad018d1be6150867f818e497437d467b8f7a1be233bc08b00da493407b867b24ea024c06386a70cee1a6c33f803b00a2015402b9265247a36d451f828f196a350425180a89b6b4c249728cb88cff485c301860b249a19ec045927500da03dc04980c725ea172c355867f0dd601c432e865501120334067922101fa04241dc833d24ca0da46da85d508de16bc132822904f54bd6231845d1b6949d633d92f50be249d297ac071242e197430586030b964bfc97a93150136126c24b80230806492c26453158be236a297ac0710cba034406b80890046014402a805724ca132424c92f516394bfe90b86030c16172c038810901120074011805100aa499458e92f50996126a941c1ef0aad49d68d6845d1b5119ee04592ff249a4a0c07b806d24ea324404880c725621aa433d86fb060208bc986c09105414c1604882b7054149d632a809905ee0ac415a82b724ca0b4401982292616492493a808f19114a0e07b865505264c1404c82f7056a00cc9249283011e1f8c0b28ce6a60b0a4c9869304a62735a48d68d66a61b02443f1816519dd4c1614980f7256233bc0b2892ca56301b406386ab0cfe1bac958524d8116485c3058603260a49349768c8b05264c3469591ad0b962ab2986c06d0126031c355867f0dd64b3c68f928381320bdc32a82b1056a0adc1149274a49b4c1432a83d3076a0cf492682f701c60354036928309364bcc01a9249250e031c355867f0dd64c341498c91262308bc13d530d80da09e2941c65507a60ed419e924d05ee01b49418c9d1ad203cc1498091018e4a8491652d98f5a1baa941c65507a60ed419e924d05ee038c0f0931124de4c3407992d925054c3698682930aae329a988c09303c201b498780c70d521aac33d867f0df61bac974809300da08bc916829305420aec641530f81e603b464152f5a5ea3512986d28700da031c355867f0dd648b4974530b851e0a4c6465309857e0aec69c530580e24c140f083d3020a08740449295003e4822982c071260a022408493078be234b2982c65f003e014402a80532492499465981c91a36334468181a3057e0a3c4ce52ff83d60d3c6ac52fd8dba4ab63d686929ab301cc0ad482b993a46b464d408ba42e195497e808b1ab201cc0f5834f24620ed41de83bf01c605549158d071a3a074432f811f19aa071c0cf882b018e1a9c6ad86770aa61b642ac820a9ab3485c04592fd19da35640e98d1d1ab645e4978408b8caa022c04780911a0e352c0f392aca5fb039c0798c8f00e24bfa6acd21719da01ac06386a70d5619dc33f86d90d7a356468e81e1249a038c97e52f18be2355a6acd2f102ca059c6478d5908ee3572978d2f100d619540a6833d076a0efc10685590a9a356a981c16504094c0603580c72546054a97fc0f301da323c91b8cb6a5e3044c08c92f0a5fb155c6ad52fb81f6031a97cc33523b20df297bc7d10e4936d62f88db4a5eb0adc15c923d1ad14bce07980ed250648ec64152f1a492341a977c0e107794bb607b80f319154bae8f98638a5d3155c6b652e783a6075c681528d9a1a4a346c552e5857232d2946d28d24a94b8e32a860f0c060784926836307794b863df869ca2d3180432c91690f554b7e346866aa5bb186434691f4a5b7368c9028db2a5b3089c64552d780b602e296ac09100da08bc95882a10dd24b4e3df86faa5434a8437552d184320fd2967c06d25614b3635387bd0d354b2e04a805101714b2632a8beaa52b197c0288053039548ee265923a8d0b1b9c37786770d0a1a3c3a99294a58f1aac06352c58be235aa961c0c70d4e1aac33b867f0d1e1d3c94ad29501054b0606392bf88821aac95ec7ad0e9d4aee37787890ea54ae6036806f1aa54ade2f88d571b464ac437786850ea611041fe92631b514ad611482b4a56734cc9188d8aa56308bc13b523b812a48ea957c1bf04394ab690482f700660ad2946c2190aa548ae04b922aa4db46b46d35217a42e499491e926d1ac2485c93682f90cbe196c32a928d07ea0ee40f78d8aa553046494f528da51a485c936926505f207849548cbca557)) (q (ReplayFast.packedGroup 6 0xe8c672815f12a9095e1d1922b03e6095c910865b0cbe4cc499c839b03e64d3c1f842579736228444e922b012e196c32f933126720e6c1f8865519d62ca4127825704a62b3c9a981972412073405b803502260b345c5849919de33e415084870d071c0400c87890d054d4e9159220a6a30b6418a534585e20a129a1c639267719643d887c50f854c9621a85aea5eb1c6c37ac7a70de94bae33b88b307464bd499288a3251a19dc45992eb26624ce431d86552676333c0ee9209032e00cc10c8cdb07c6336467282930aa633540718284a67719dc4599251264a4bac99893390c7605849a283e32676339c0ef815aa677228c32a922b03ba4824678819700660a4c10c8ced050a038c2a98cfea64b4c9433b88a326624ce432a8c8903ba065c10c854d194d4c9694688b30cee041498cd2eb0c1a4c6404452f591464a3433b88b325d64cc499c839b0cbe196c32a83f11a0633449158ce925ea322c083808925f3007c02881cd03314bd60b08954a51b19dc4598655251a025c9158121033248240dc81e924a2486c67f8ca702ca34ca697cd2f19d205c46434d2f82d2059c6454cfd99fa34bc0b28ca2a5d70e8c44f528d916619dc99893390736197c32d8bd119ce49449468c8900e2014c0448107020a0fc2946c1691a1a345468c864906dd49461d18954a437033406c928a97a301cc08f815891672f4490d8ce71a2e07b432a88b302b5486e9158bd124360484904922183d233fa90dcbd124561834284921b06de4d1290dc52d0a9a33fa6cbc2f1243135c63c7856497a319545b9896102922f4233bc63b0caa19dc6b892311a1e360c90d8cdd12c20dac0af8d9707c6349290dc12126a648226cbc655165e197c32d865d1ae60fc49a881dd24de34fc176825315b935c633b8655165e22cc45b863b076a365c90d81e7077a0be4179922124a2353c6b8828f1a79488632a867716e62cbc1da863b116e22cc6cb921b2676258290dc6550cbe343466783d3038e27ac09a89609b2f197c32e931d1a1a31fc6858d971a0a094c14792f51a0e0b9417c927c9b2f4c7463f8d0b2442486c02f8d07052602246444c7f8caa0f441da4677a64a19dc12692ff165119de63f865525d64c946cb867703ce0ef417b8b7f07a218ec32f865d05ca2ca4567861d0642094c97c467796fe0f4431d928d05f219dc045528d8caa4d541de4d9798fe4bac9928b7f0caa25549a28d0d2686079c69183bd01c64a3263fcd83264a2ca463f9231264a18ec305865d06420df439287d10e2a1ebc19a8337049a09645d485ab262e2ec4324895502c6365a98bc6210c7149469288d0d03c2496c924926f0066007c9328264a4a349440f38d0c8cef342c1498c89262e19da9aac1ef1a2d4d3e04b865503364d3c0cb535383d2366a9a7c65f0066007c090934f04c94d4604b865f0cb6197432a82fd07e207740cd819724de00cc013801f042e099404482e9192e0ad414982f51aa14d3e16c81cc8117022c6a653498fa61e063e28780a68f17342d55325a3ca1f4c3e2872726494cee915865f0caa0f4c1e881e7249248840cb801f039a022404e933b028a4c8c33b8c92a67733a49a3816b190d4c2666783d31a06057c0b58ce71912015498452eb8c764cec19192eaa67718ec594832125d70df439287d10e6a1dd618383c28c7719549758a750c762a0c1cf81f3078a4cec39b463ba5d618ec3ba8d0f07a634323bac63b0eea4bac0f98a9f10a2214c32a81dd0336065c00f81210432085c4968aa5011215049a4856502d2058c64253498f1a1e443e287930f021f5c8ac85f70cd518ee3ba814125d607cc32a8a75153e214c307860307360e8c531836106d20f8c4968aaf14a61864310934903ba065c10c8aa50a8214942b2878f0c754d363da87b2a693195453a83210c42186432f865d1a164d2431d87b10f8a1c5c39383350702093415c829d26970b9451f5349925a1dd497588510c1a14740b48c890a0e10c490753218d5e031a3bac77514a548c6687922b19e91dd6975865514ea18741909321268a0cdc3ba922b246224b46878135073e26bc541821926791dd632a8a75064218749909345066e04c419a824d25d6197c32e860d19ce07749378caf0a121dd41f18cf105da0afc51f47758a3a195453a8a9f15060e7c3ba8a9aa683496c9325321a6424d1299ec54d1a2d4c8632a8a7506421c543e8872506fa0e7c541932514c61c7c3a087bb0c3a4bac429860d06d22abc49686210c7614742928aa50a12141c10a82190862065c8d58ce6a5d7195453a865f0cb64c841cd839f07462a0c53183f107de0da45578a530c3218841909349267a4d049758336a68324b4428865f0c1a04c409a816b135e14340e381cd00ba48ac0808089190d4cf61b48aaf0c3224b4529933d23e64d029a4ca531a0648ac674934919a2048490481e91a654d26496865f0c1a04c409a8161135e322c28681cd00ae2144496924b02c2322a9a3d34703d648ac1a78155023e333a9a3cce7263a33329a2ccf3245634323bac62709e2145c33587750f261f5a990c65514ea2a6c313866b0fa61f143939320a6771f14393933aa687057c686931d19b54d0630e815f066d4cfe30e8321066d4cf61b48aaf125a18840b3863aa67719549908a74a6670ad46b15331877e19549999330a67319549998bbca66f) (q (ReplayFast.packedGroup 6 0x13c429c4d05821634128f3c65523cd494603a8d96a3cf079c69dc2f307713416915860f0c06496c45983668e4f037c66746b581220a7a0cbc20904ae065c39386b4914319dc14b86f50f6d1c9e91580970cbe183c301865d03ba49bc9a0872706c119de30c9316849f482409081cc832f22841278d3d04ae48ac12788a119d61ad404b865503ba065c0dc8cd302c2095c0ee93291a72252449d8d3b0ced228612b82090f660994915860f0c0600cc11c924906cd219617f83c88f67025c32f8655003e017c02d8199033607740e6472786ce1bf4174871782160f8c459424f849e1ad231dc39f0785093e31d87170c324c5c3d987b50e720a5412682572456025c104807903e60774450920924de00cc69a9329049e094c1e48b371a760f8c6af424f84ae025c12681dd24de48240198d350caa18ec38b8619262e1ec43e2872700d22b044328add049e0c841be8381074a0a8433f807d12751c5e31d8295049a095c9158097041201e432a86b503e60774904926f0066228468282531a6a2b7458f871706d22bb269ac65f0cba195417682eb05de0ad2682c2090caa2d945978369166e0f241cf8d349143183c301836124b64a1238bc39f0e2d1bf632a86fc901f1efc392c6a9018d1c5e19092ff06fa0a548f346b584ae1ad438b81e91a6605949a9471784ae1ad40f481cf04121c5c3928369245625244cd8d3319fe19544b0861d101e0454928480f81e2203c0348209067a4a7a35ac2090e2e1c941b483bf00d2095c04b833d0caa065c904819d0226048468289611292266c19088a124fa334496b86b502994b5e0ed91f506fa1f4c35dc7c50e4d1ad601f86bb0f7a1ad409c527d80d203c40e98205029a48c695286dc91431c5c39282571a0a2524407865512c248ac31d865f0cb633a407888a119e20fc414a839b25fd228612b922b19d2025c32a8197033a08241df863b0c1e180c1e8934f06ce48c467582f103aa093c129927d040a33bc45086de9a0b197c04b8655032e482409081cd013a48ac68247258e2e095c91580970412197c30786030cb619541fa8361263a079c0cb81cd013a1c94682d323199a05ac67447258c1e180c12b922b04120d8491182f306c6492401982870caa0e6c32d896112920c841be87250fa21ebc682899b0ba21932682c61d262d1c5e12b922b0412183c30186550e2e0d841b181e705f20ee238bc2570c76341438b896f25ae0f0c14a867712914b5e32a89611a6b1cdc39f87c50e821c9c3ec837d0bf219aa682d22b18f5333e066831898f701e46978cfd18f64bac69a4c7b82ca4bac6804257841218ec32f865b18f6342c6828d0304ae32241498d0d1a0e0d341a98d0f07e2339c0b2871684af31ec6858257199e01c4029808902124a6a682c257199e34146448d1380e2014c9074d059a0a14ac99e4d0598f6342c31d82951a0a346412b8ccf00be0a4c683823904d61694306850698f7095c6678c7b196301c402991ae98f7322465893351962095c63d82090c1e180c32a8d1319ce0d841b483e31a0605944b0899b1292494619083370e3e1d043dd93169a27095c6678073023e344c06f81569a2732c412b8ccf023e082431d865f0c1e180c96b835f1a0e0f8c1488d0500be04fc0e4810126a132c61048cb11a26494496b860f0c060d7c68c92eb8c920dca96bc20906a63432928cd1324a2339c99b816505e2340c946c10b063149d63b687330d49494668787178caa1c5a658ccb11a2719541799355077132c668c8257199e18ec3068d0f1a2622cc68393370522047c682805f027e141c0ce85a504ce09ac15b82d9059608a46588d09250e03a401e82a1014a345638086a38f121a8a689cd150cb61954087810b1a26340c2c0856117c20e7c609521582020b6418848b385e20c62450c79f0dfe0a8244ec09502020b6496b480ba69a1ce233bc65512c225bc1cf92fe84af095c686867706e51c5e4b0839f12dd19de098860d0a5e142212bc2090c76343433b8c890e2e252412b8d051a32202c1f18d0302da2272405cd0b051e228468347178cee32246868131041218ec38b813504ae341412c880b1a160a3c6838d1911430d4c6738163113b11dc68a480b80e2197c1f18107038e022490a8a2284af19dc6448d0d02624c2412b47178cee322432a89610e2e341c4058d0525fe0e6c12b480b80e218ec12c828f132e342c90a91ae8e2f203c32a8811101619dc6448d0d041204c419e863b06a60d346738d0f03b649d435f879f0dfe095c682824f04a60a8468486fd84820bd415a42578cbe196c12b918323620fc233bc2091a1a0da40988c7b0c76195433b8961101e25244cd86fd0f8a1ec498b46fd864201a463d8209067a18ec38b8727066a0df41c0824f04a60a441d282a11a0e1bf41a987ad19ce1af493a467782c205ac6738d0306a60f8c68382931a15095e098860d00c61432104c67711660e8c32d865f0cee4cc499c839b25d607cc1f88209251a071c4ed931b0202333c4599251263205ac64442098cb6197c33b933126720e6c97581f307e24a34459863b0caa025c12b88a103d2065c0e6809d02020824928931926463212104c8a103d2482408980970caa065c0ce863b0cee22cc94692eb04ae0e8c44e933103aa057c0a686bb0f7a1b6410492218ab21532450c63b0cee22cc94692eb04ae) (ReplayFast.packedGroup 6 0x486233aca570cea07ac349936f1ab6366c68b92331ada0de4396524da4da36b2396d2331ada08bc9b78d17011e1cb2919d36f1a2e023c0e780df01a601a432a82b519cf08ec6a4829100822d9e06386a70f7a1a3c0414a578cea077c34980f11a6519d6349867519fd1d2e91982768d471d2c3de8743082d1a4e33a81ed19da1a4c1498cf126de339c0f78cf5052233ac9918cef06f21a8c04781e319d203c4396c1cf00d21afe33f82a48d2719d40f68ced0d4601a434982768d47037c0698655045208bc15a8cee8d2707b433a81e319d203c49b78ce7011e073c03492328ceb073c06f80690c1e180c0a086750d264e2c971839b067e0d9c926937114ae1afc07486a303c64e0c9558cb30dd64d5c3d68d1f0e5a3352351c33f02821a8a35fc33f249a4dc40a086a3039e0cfc9269371011e01a40f1923325551a8e1cd936f0caa07c46c58d8107c61afc3518b6694af19d4349938b25c60cfc0a0860f0c060e6c1b3924d26e201a417e80f314ae4e0e19f839b0cbe196c0f183f116fd295e0478655270635b41bc8a56a707073c06f80d30caa0ac415b9228a6e34dbc9a8524da6de4d441488293067e073c04793831a424dc49b98379074e1cbc3cf924ca7070a4c0f193831b160f8c6c053919ac24c8c69e52e381be050433a939325c54e2e33a938b27224e4e0f181ef1a494e4606f81410cea4e2c971538f8c920db2971cd9b25c634ca9c5c1410c1e180c1cd836726611a8e04780df01a601a432a837902fa35b415a82b126ae08a415b8ccb04ea03a401e80a50d461bba9c3c39f14ad4e0e06680df05260c646c05381845e0de49bac2b7053d4d4668b81e31a051c3e1d093748d7f19545bb83a317691a4e33a8d1d03c6356a33ad3810cea1a4c0f78d5a8d2707bc35f870f0dba1eb4349937702ca4916078808780d2021a387c6bf03de4ddc0e780f102ca081435f81ef26de01a468b9351248a1c3a9bfc05f027d4d460ce81ef033e06846c08ccb19ca0c2c999c2b724491afe35f833d1a1b07bc63f8d8a8d7f4dbc0e7937d0d7e342c68683d126fd341e0348291008201fa33ac6750d7e065a66ac379074d19d60f9814126de07c4307860306ce4e040b280f100d219d46838d51266632dc9a8819d19aa354432f865b07e24ce29b4d2ad0e1d4d469998cb726de341c9c0816501e2073c06f80d30caa081436586df06f21e7c6a58711056a0ac49ab823b056e353469b829506154cce9b78d07011e4e040b280f1039e037c06986550342081436586df06f21e7c6a586a105620adc01e80a499ab023c0e780df26ae22746a58d3706f208b4365819f19aa489415b867f053d1b2e08c808f270e060a33ac1f326de059407881cf00d2197c32d833f0cea06740e486cb040a0fc436e87ad0d26020406680df00824d4469f4675a6de0cfc687808f266603c40a081cf019a034c034938b0cea00ec01e8041197e34fc05c889d056e4da41499228a7030594078814126de073c0348655077e4e0419e83b527060cfc687808f0d964ccc9c58675007a010465f8d3f113a4da4149938da44e021a33ad36f1a1e046404781f3028207c40b280f101c2034c034865b01021a3c3de867500320fdc24d854d1b2616041fd83fd1b1e114c6c8538ba6de343c08c808f03e605040f8816501e203840698069271a020434787bd0cea00641fb849b0a9a364c2ac938aa71b0334069803b007a010c65f93891b1d4e2e9b78d0f011e03c40e7806901021a3c34987bd0f5a19d436e8019040e0fec9c58d8ea667037c0698655045208bc999538b819a034c0cf81a119ba32fc02c9389897602ea365c16501e2073c0ce9389040e1b743d686930d954e260f9936f0caa0cf41da8141244207c2365c65f03e64dbc0e4819d0caa0cf41da833f1a1e05040b280f100d20204043804105261b2c9b453878d921efc36d9385a442081a9c1c3bf0caa4e0419e83b5074235429c0c3bf02ca03c49b781cf00d24dfc683808f25514dfe9b781cf019a037c9be86bf0632342a35fc1cf02ca03c403486bea6fb0594078829324851afe04793170d7e1e7c35681cf018d1b2e06f9357242a352469c81ef0d9634fa9bdc0690101486606f80d924314de61df8318a6ef0a4c6c052ab81be034c32a922d04ea4ad468f524380d24aac3c486ef04ea004c0039242a55701a434b86c125554a869508278a6eb19541cf8b6ca6e7347c9918d1aa6e3033406f80f101d2346c9a88cb2a6df05e40cb536d81be0c629b5c2b706214da66b9833f19e14d9e32a82f326551b2e08c81d701220de419f8183262e4a94365525da6622ef266dc019018e497433c47018f121c020acc60f0c0605ac0b28cdb19e6047c039815702b207ac1af5365823e4d82991c23b26454d8e0398158a6c301cc0f68156a6ab07640479354a6b301cc08f93588e8f1eb43a3535f84d64d7611d82e8a6b7047c91a535983be055a3aac7330ea94d5e04a8655059a0ac29aac3a703061cc43c486cea59b4b34063535380b60b449a0c23b04c9497e1bc80c724be060a99ecd5f06f235ca99bc0990df94cd640583c8997b06740d0889d19794c8e32a809905960aca947c34d07e134be11c928e99fb34bc67e531d80d203a498e4cd3807a00fc6698cad113a336298ec0a501024c66956869ea62f04640a6530986f20a7a96bc541250b)))) (q (q (ReplayFast.packedGroup 6 0x67c0d08ce51996489415b82a284a3065c356825118f51ab6356936f0cea4cdc94381cf00d2031c12881cf0d4e1ef436c8cc103de4e4c569cad302ca4e12660c6ab0f5a1af435387bd0db2330433f867526de073c034865503e249e46918cd319bf05941029273262d334e67f8cc184a205040f58ad28d5b09443568c7b83e649f2356c6ad03de1ab433f92190ce91ab60ce82510cfe4dbc33a9337250e073c0348d25033e06840638cdd197e1aa444e92250f7e34fc15b86fb18f5094633f936f0cea4cdc94381cf01be0364034839b018e1aa43df86c90df6065c35681df03c633041288cdf030635b4009811702320a7c66682b719a64a5c67582bd195d337e33a933706f248ca660d2871982062408c8cfe99830de46b64251833a4dbc33a9337250e073c03480c7032e1ab40f181df04a21aa43df86fb0d9219fc0be8d6d1982337c9b88d97056e34e26cbc0e1019a034c32e80b9017e008c02e849b0981337e44e93709983036406f81cf0cea4dbc99b92870cfe01a406381970d5a077c0f18d6d2706094435487bf0df60e6c07080d30cba334c66f9379272e34e415b922519824d2c2624d39a6de19d499b9287053e08b46a44cdf81b2037c33a867f07364cdc0cb86ad03be334c066865f0cba02741758cdf042a0c4266fd36f0cea4cdc94381cf00d2031c35587ad0e9e49b2669c60f0c06365c8be83608d5b4dbc33a9337250e073c03480c70d561eb435e86a70f7a1b643568cd326a2347a669c6ad26de19d499b9287039e01a406386a90f7e1bec364867f019a037c1bc818300260a7c15b831499a3127424b46ada6de19d499b9287039e01a406386a90f7e1bec36480cd01a606743568cd12636334c1bc93830312004c08b829f19be0adc02e80b899a7347c0cf8cd699a31ab49b78675266e4a1c0e78069018e1aa43df86c919a20de40c48015271133460ce825126de19d499b9287039e01a406386a70f7a1d9c347867f019a034c6b58d1f034232e444e8059017634e424e804109be07ec04046ad833a4dbc33a9337250e073c03480c70d5a1e7c39786a90f7e1bec33f82fd02fa4b8c9cd8cd1000e01046698d39196a4ccc14f4cd184a24dbc33a9337250e073c03480c70d4e1ef4347865b273215fc0f693a5274233a4668816101014e860cf93a119994e96128865b273215fc0f685590cea4cdc9b79287039e01a406386a90f7e1bec0be867f0d5a1e7c39792e32736067435387bd0ece03340699379273e4e846968cb301764e8e24e84dea7434dbc33a9337250e073c03480c70d4e1ef4347816501014e662a69398a73f33bc6578ceb244a4dd61169374a73b01a40b2814ea737068468f8d1b045a0af414f5399a6de06741cd81f11a66067c0d08ce5023e4de409f5397819a034c05d8ccaa6f319d499b936f250e073c0308059270633029a5c40309354b8e33a81cf019a037c06c823926f109469b78675266e4a1c0e78069018e1aac3d686bd0d4e1ef436c92e3032e4e5c6b492331a3e4d2c12893518d9635b2128c3fd0d521efc3ac86790d4e1ef43a1868f0cfe4dbc33a9337250e03340698069033a067c44e8cd71a72016402093510176359424e84890832020c0bd825100314e5e0cb936f0cea4cdc94381cf00d2031c35487bf0df60de49cc829f056e4e5a9ccc19706f24dbc33a9337250e073c03480c70d5a1e7c397867f019a037c06c822926f30a1419e9379074d4e5e33f9395819a4e2e06f8314a7134dbc33a9337250e073c03492c0a70701a406386ab0f5a1d3c1fc8440a6e333fc6728ccb0232068c0c15351819a034c9c446cba6de19d499b8d09039e01a4365534b8cea4cdc68f936f1a12073c0348cb9034235b4365c1ed19de059498b86cb073a0812971d36f0cea4cdc94381cf01c2034c034849b018e1aac3d6874f07ee4b0e0348440a4db01a422083fd0a9a49b293ed3931b3607846995219a4f2362a65dd2ad0ed519fe33a867f1976485c6b94d0f846e08d42f191689a070de466cc017054932ee9b78675266e4a1c0e78069018e1aac3d686bd26de19fc6858675266e357c1bc81cf00d2197c32e8d031a4236040f68cf102ca04640a686cb067a06740cf81a119b232ec90c82e52449340e0f18d808d2701a4961467f8d2619d490b8d0f0cfe19d499b92170d264dbc32f865b0caa49f46818d1f07e24aae1bc8bbca4fb078c3498675266e19fc9b79287039e01a406386a70d5a1ef43cf870b0e5e4d446b68379074e0cf490c8d49052a0ae4185467f80d24dbc33a8693242e4cdc33f8d0ea4db038406980691b5a46b424d8da707ee110233fd28704ae19fc68f923383c635b233fc1cf06f219fc32a82a305fe29d2687d3931b3531ee33a93371ac64dbc943822d05411a4e33a93370cbe196c32e81f3242e0fc4919869307820c1c6c18c7b04724d2a63dc67526de343c99b9287039e037c06c8069050a0cf41a98cf502ca4aa2349c675242e196c32f81f307e248cc349933926de19d499b9287039e01a406386ad0f3e1cbc35387bd0db207cc19e83a704ae302c1bc817d1ac208141a98c7a8d274dbc33a9337250e073c0348d0f018e1a4c914523386020c0c5414d1782ca49f2349c2950d5634fc34987ad243233d435e833d02ca4c5a569cd9b03da33d252bc6a7018d1cb61e0837915a51a4e69f8d8306a6) (q (ReplayFast.packedGroup 6 0x1a406385ef030e195417793230dce0ac415a82b7045205ec9028da10d521efc33c86a70f7a1a6c04780691a86330c020848682f7023c03480c70d521efc33c86a70f7a1a6c65a804119b2355465b83fd02f5336603482910e9532d635487bf0cf21a9c3de869b011e01a46a28cb507fa00f40bdc17b01491bf604781d900d2031c35587ad0e9e061c377cd6918f648146b346cb899e155a356c33f24851a0e08c833f260117be2f786ad0d061abc6cd86cb2532074495946cb8dde023c034822f0d964ddc3a546af8d06023c0ec83790d5d1a0e07480f50d051abe8d68da700d2031c35587ad0e9e1aa43df86fb19b24b0a356c5ef011e35b437e86af1b36076435646fd9ada17bc0798ceb05de3602356c09b0dfa356c8d68da70d5a4ddc34946ad81360bbc35645ef8bde03c407980e91a663604665925b1b361b9c6b6837919ce0bc48be8d8a99cf03d46d98cc10c16180c32a8beb08b6170a660c60b0c06320632a8ad38b962faa373c2ef26ad17be6d685ef1b361b9c377cd5b2432485a373c6af1ada023c0bc86550d96360414992b1263e29d2365c1870caa0bcc36583b88d5f023c0c380690caa026437e82f7247a356c15a83bd07720adc114823b067a0efc6a4829104ea1bbc37387890f7a1abc38580c7061607446c0925b1a6517be047806903b2031c35487bf0d921bec3ac85ef266e35b41bc8ad3198117be04781d900d2031c35487bf0df6356c2f78d6d06f208bc15245ef9ab6023c0ec8069018e14cc29a8c8119ce360414985f10bde36cc6dd921508b6369a90ac08f03b2031c35587ad0dd61d3c1fe874b088a09e411882330c5645a2673c0990d521efc33c86a70f7a1a6c04780690caa0bbc9ab82b1056a332c15b8229007a121e67380a5090e05ee0bd801899a30aec6688ce68117022c6a74d859b220ee41e88d849a73061c32a8d511a720ee26dcc33d0779094604d82509b2f040426442518996043c128849a9a730f446a74d27a59205f45134d1b8086020a67bc5f11abd33ae04d81870caa039c07980e901ea35b415a802901ca132c6be9357198d339e01e80a899c3034418c4cd38be235e263dc0690e5b0ff422046cb87a2362a356c0690caa1bf415a8ce71ab519fe15d872c8ceb01a400b844084a300ac0724187832e094433f81e30cea4cdc6b681e11b360de40ef8cff0caa369c0c38db902d225820c3c18701ea078c22c8db284a319fc0f1818701ea03a407986831b5a09446c04683999648ec6d942518cea4cdc0c380e90cfe078c6b681e11b360de40ef8cff02324dbc94380df07fa332c1288d49113a084490a467f830e03cc07886751a4219fc93c8d228cff061c07880e9196603d4696923b1a5619d499b8d1f0caa349433f837907f62f64693848709762f2233fc18701e203a46598675266e347c0798d2126de4a1c69283791a6607b4674811904a2346c11c82d924fd09460348041045a1a0c1524187832e09449b78675266e4a1c0e780690d5a061c0ef81e103c6031c35487bf0d921bec3ac867f235a35b469c811903120de46cd467f99ee359c6c8811906f206220c3c6ad26de19d499b9287039e01a467081ef03da19fc3658187101e1b220c3c185030e04641bc8cf48d9719d49b79337250e073c03486cb018d19fe63d867504a233840f781ed0d5a19fc9b79337250e073c03480c70d4e1aa43de87bf0d1e1b2437d875919a646b469c811903120de46928d9302ca33ac2474d3999ea33e4681848e99a736441bc8cd298f733840f68c7a99cb49e46b04ce18cea19fc12886ad26de4cdc94381cf00d2031c670927903d6339469191ad26de19d499b9287039e01a406386a90f7e1d6435387bd0d1e1ab467981651a1e123c6c34d0f80d233ae004808099cb09446c24ce18d521efc3ac86c9250e073c6708187030a00546b683791b2246b42478d9299c30334069819d1ada337c6c88d25235a067c0d08d9319ba32fc02c848d093a02ea66fc655199b0de45ec46b18d62031a356c25126de19d499b9287039e01a435681df03c2078c6cd8d6d06f2031c35487bf0d921bec3ac8da7235a33fc6668119030533366d68ad38a8a0de429a8d0305460a942458c810cd2343a356cccd0d5a4dbc33a9337250e073c03480c70d521efc36486fb0d9633043568ccd0d961a9c3de86d903de073c1bc8ad31a491b2e35587ad0d7a1a9c3de86d903de19d499b8d630d96347a33ec7ad0cf9333635681ed02fa0674128867f26de19d499b9287039e03340698069018e1a9c35487bd0f7e1a3c37d875918f6334c8d68ccd272634ac681848b0546127405182b7017e32ca666c17d033a07b433f936f0cea4cdc943819f034233340b2936f0cea4cdc9438069054a001c0404ccd999a32bc44e939e99a70674694819f03423384661889d244a4dd46a14c7ba6de19d499b9287039e01a406386ab0f5a1af412880df01b2359c68f8cef02ca4c5c19e828b0b7635ba356d36f0cea4cdc94381cf00d2195463d81f1018e1a9c35587bd0f5a1b6435e86ad19fe337c69946ada6de19d499b9287039e01a46b680c70d521efc37d819d02fa1ab263dc675266e35b49b79287039e01a40f58d9b06f2031c63d86a90f7e1b2437d8cc18306004c1524c7b833a19d499b8d6d03d6366c1bc936f250e073c03480c70d521efc37d86ad9a66) (ReplayFast.packedGroup 6 0x33ce99b815b030e155c666c655199a35b2128c4890102056c047818700d2031c35487bf0eb233cc34982511b2533ce35487bf0eb2020499b81870aae1abe0ad808f1ada1abc3498dac8913020417881870caa12241cd925b077a49e463e833d06b61af60478069018e1aac3d686bd19e64c5c0b28d2299eb48c41064489891233d46c884d51b3533d604093370912056c32a8ccd197b35b426a8d66891302040c38cbd03b2075c2448cf4997b056c0478069018e1aa43df8759197a366c26986931b2532f6040808f00d2031c35587ad0e9e1aa43df86c902b632f41bc8189002a4b0a65ed3371ada134c35587ad0e9e4cdc63d8d688913360c03a8353268a00cc0ae415983b2366a040c081030e0bcc32a83b907a2496c0ac81d11a450566040865505e6061c1dc83d11a9e061c04082f30caa0ef419e83b907a20efc92d808f00d2031c0bd86a705221ef46918d3d0db2056465e820482f74a840634081810205ec6ca81870d96366a0bdc48904f2056c305860309aa05ea244c0810912056c32a8d25199a01dc0c38db31ada043c6614d2582b61bae305860302f5122604084891b4e13346d944898c16180c21e85cb1ab607640478069018e1aac3d686eb01c6035c0ad865517ae0de41d18d6d256a09ea040c4890102061c2ab815b011e13542698d911b260ff463d848f19cb1d3466cc7bf0eb1122604081870912155a661c09905de039224bc09b092d12260ec808102b6023c03484d509a6031c35487bf0eb212246a98d550d270ff42474489811e076403480c70d521efc3ac86fb0d4e1ef434786030c1613542e584d302b61a4c6d08cc319b21222349c15b0caa1a4c1bc8bd68d27023c0ec8069018e1aac3d6874f0dfa4c8c3498c7b05223512040cd9b1982369c6ad808f03b201a406391ad0d521efc3ac815b011e34a435487bf0d921a9c3de868f03b2056c047818700d2002400a8081010606240c2829106f206749c88ce50216349269cc069018e1a9c3de868f0106001c3a54d2d8216087a694c48f1b5934961f1821c99cb136432d857f26e607ec62d4cc381a2035c047849d093e12846cf8cc30dce01746b393810179336604780690012340c0418d6705224c8c6a14cc182b617be3058603087a05ea0c0cd4b0dce32da0bdc5cb18c9056e0c386550bde056c0bd80e701e203cc07480f5190233046cb82f324b60ee404a8d2d07a2133c0c04cd3818e4a8c0a7417b8bde061c0bd8556990336548bc8d2498fb05e432a81d125ce349463cc35b0779126e0808da8890f026c24d4181a44603920bdc5ef09aa05ec63e81810be235da0c0c18701c619540ad85ef09aa36140bdc15b0bde1354267860b0c0605ec6ca81811afa485c6ab85cb05262ab20c0c18701c619540ad85ef099e05ec6ca83b907a236220bdc15b030205ec90b85f11ae505ee2f784cf030205ec26984d5011e01a430586030b9631e42438cd3018d31e60c380691af2355414992b68303056c2f784d318f206046c992791b0d06060c0817b01a2038c0478c7b0e9a0c543df82b70df60a8a0c0cc790bde134c071815b030e19540be81811902364c1de83b924b60cf41ad83bf1a56345c67c4c81811e01a40bf8cb498f331e42f7860309aa182c6404c7982b617bc0bd84d301c6023c0c380690caa05fc06386ab0f5a1d3c3758d39045e31ec13d8db91b2505ee0ad817b18f24cdc90b8d6298f317bc0bd84d309aa182c30185cb18f2334e0bf92c898f33364669417b82b605ec99b8ce51ac505ee2f784d50c16180c2e5817b25911bbe32e809d0942131432a8bc882f7056c2f780e3011e061c32a817f02fa31e4377817b0dce358c1dc83d11ac105ee2f784d302f632e263cc5ef09a605ec6b446ef807a1284053869d0f7e1da4377415b8bde061c0ad80f101ea31e496d9179240a34a26ddc33f16e531f626784d51b4531e62f7815b01e203a407a8d97012a03cc6608c7d06f2039c0c38c790d0636a603a82f101c931e62f784d318f1365e66391791965330669091791af931f663e91791a3e1b9c6594c7d998e1b9c6b54c7982b603d407480f30bde01a42678da91afa331c1fe86e71ad608d43df874d088108d636486fb0eb208d2341c43d1981056e2f7818724c6056a128c09b0936100c01584970cba0bc41288d9701c919d61e08bbc853f4bf4106415b82b607642f7808f030e01a406386a90f7e1b2437d8759053e08d46dd466983b2023c341429f8bde061c2ab815b011e076403480c70d521efc36486fb0eb208d435587ad0e9e0de42f784cf1b5219d414f82b719a608de06880e3062908d61bc81d9011e195429a85331a06122c15288b7054612742f18013045a08dc11a82b70cd2060c0ce80a322d231e463e805b018148661bc8cc0a42b0de496446efa442137a0adc5ef02b6061c931415b83b217bc047818700d2031c35587ad0e9e056c99b86ee99ef33dc6b54279830e155a0adc1d90bde1bf40bd815b04f136ee9028da084f317bc0ec808f04f233ae0c392051aa509e603480c7030e339c04c81870caa0ad411492050d561eb437580691aee0a4c13b415b8132023c0ec8069018e1aac3d686eb030e195466c8d551af20a4c13b827904520cf419f82b519f2036c0ad4cd9811e3362673c0e30aad33660348cb5818e121e35587ad0e9e31ea0bdc099011e))) (q (ReplayFast.packedGroup 6 0x332c6d9865509422b5415d8d80891b01548c14181818e03ec07c8d208117095c03e81810116325c2318d9c8117060403e808b193a118c6d7408b8302022c32f860f0c061bac1b3848d03c617bc37381c90cfa117403e8c8f190e322c641833f0342276a33ec6550116037c06985ef05620adc37393230302023c0e7860d0d5e118422b85068bdf022c246860f0c061bac1b381810e9e11743a781e30c16180c2f784630b86485433e448d8c1e180c37583670302022c0e780df01a6195424693230dce0ac415b86ef08ba0a82377c08f0c16180c35784630b863302246cd6d06f212343ac46eb811607b40c082a101c2033406c860b0c06022401184630b86113a33ec0cd01b201f491b8c908bdf197c32e8655098a072433e83790eb21bac19f8d571a3a17bc65b46eb8caa33a467d85ef195d19f66b58d1f1a9632e467784a103420cfc4e845ef834212844f0418181160604301807d192e182c2e5865f0caa1bac5f5817d1b36289c0f1921b038d0606301808b0c16172c30786fd0dde022c301860b0b964ae404780df01a6197c30786550e5a0d9c4e681e30bde0a7499186e705620ad40e482b70452277c5698d5319da34740c08d3707fa04640d0804701d6006433e80a495a701f419f8c8708ea34024efc65516e22e640be89d88bdf180c30585cb0e9e17bc23a89df1ab9273604580cd01be0364069865524320a846b6870f05691bbe301808b0c16172c30786ef0dfb355437e836719f20cfc5d646fd83da36b2377c08b0c06182c2e592b9011e073c30786550e5a0d9c4e681e30dde027437385ef13be06046ab8d1d06f203e437e8bd893bf0cfc964837919dd1d3e03e8c9106f21d3a377c6030c16172c32f865d098a07244ef8d57196e347425086ef03420e8c4e849df95a62eb24e6c72d01164ae404780df01a6195490c8d6d26461b9c15882b519fe0adc114811913bd1cb604580df01a619540f682a124321cb46b6408b811601f46408c888117022c03e8c81192d022e04786550116026417782b500520ac415b86e7264607644e68cb5190232f2660ccff175a0cfc6ae4cbd80fa1abc64e4cb5821e13340724c818116026432a82ef0e5b1cb415a46af80fa323c03686ae939b076404789cc95a70cfc67d8caf07461bba4e6d2b90caa022c04c82ef056a00a415882b70dce4c8c5698c7d0e5a273263ec10f16e7133c0724ad38caa022c04c82ef056a0a84396c1070e59277e6d98da71a92332c1fe8047094203bc05480190cfb19f434f49cd80fa1abc64e472d80521c3e01080888d5f01f46508c8d1906011c25080ef04a34b34054408b8c16180c32a808b04ae056490285cb0dd605fc5f5408ba50e01f412882570e5a1c3c03b89cd192e360c4ef808b09aa1aba4efc10707c61c2e385821c939b183c3018367139a277c4e685570919277e26a848c939b0de43ac470f84ae180c03e860b0caa172c4e68c9700e2041c38786ea939b1cb490c8256901f27341d089de8eb319545b9474f80fa19546478dbb190d1cb6307860304a20d9c6b18d4b19de0cfc2f792051ad917be30586030b962eb2246cd5b067e33fa150c07d194d094612882570542123412882570bde48141508d9b240a10f412b9287249a0de4902843d0caa22c45ec82351a661efc35480c701f2117496d46ab8d5646222f7c6030c16172c150810700e6195490c8d910bde1c3e5f5817d144e1c2e94a80888d5f1abc2668dad1b36356c6998db3199a01b407c86fd901e08d2357d2191b350a8603e860b0c06195464b8379194e4814569415585420552355d295241d123603981570543007c907427980fa322c07c8ca084a34a1c15092e900fa32446b48d4b00da01cc13c80c71ada45e41288d6a85434a1c9748d1f1ad2352c0368279018e03e46b584cf1ad909e66a5806d0d561eb43a7872d197909460778cb9032f01449254187a3ce4d9c1e8836280fb01f40cb415ba4c21a3a040c069012632d203ec15b153e056c040807d131102fe3d487410e7e0f22045c5571b350206040815b04f202fc90b808b153d02fe13c825102b6023c0348489018e1aa43df86c90df61d640c386af19be36546c891ad1b2623ac247848d002a005c24e81850542067415b82bb197e040c05f46af830e0944244808f00d209e406386a90f7e1d6435387bd0d36056c3578d950d26364c04d923b0996334465f46af8e16061e12886fd266e35ac0c38d6708b635ba0c3c6af0dfa061c99b92e88d5f1bf499b82511ad6358c244808f00d2031c35487bf0eb2133c35746fd84a212240ad808f00d2031c35487bf0eb2330437e870b1b2a36448d68d93091e0fec2288d8e8e17056c66f46fd99820944244808f00d2031c35387bd0d1e09e437e8d951b22354414984511a36363a37eccc10dfa33ac6ad46fd84a21224047806904f2056c149870b1982056c98984850dfa3332385c099018e1a9c3de870b0caa05ec3a5833d04521c3c15982b706151af632a8bd8891307640e88c8102b109e604082511afa3604267827881170a4c04542518be202041288d77091209e46c04489810213546c0425182b602046609337242e17c432a933d17b1020604082f1030e122412881d918fa496c2ab815884a30944040818705e219541de835b067a49e492d86bc84a31224040818704a233cc6cd92051b21) (q (ReplayFast.packedGroup 6 0x65e0259223032d066e399875e83131a9c045c04b0caa0bcc1e88ccf0771022604680ed057e011c052404b8096022c04b807d0caa02240ee819b004e007c9078c9d192e024c0ee925503720674937922b00fa324c643930f1906321403581db008a0624052869d0f7e1aa497d82271941062603e82b705764ca46484089811601f4341808b00fa19fc025808b011248ac03e8c9325da321c64581db078208d4642815f031201f49158c8700d6024c92a819d24ad08d603e812104691a0e0448c968cff3274044c6e70d0601c432f80892496033433f46e78242486c90442fb822a057c0a6404b85f601d4045922b012e183c3018655009607740cd8033268a0d841f18d0480970bec045804b00fa325c3418075235d1abe17586ab82020c62025c2fb00ea022c02581070d060222025c2fb05e201d4045807d193a012c65380c7812e07a463e404b80fa4cdc648922b190e01ac64581d5012609e406386a90f7e19e403e922b190e01ac04980970caa329c0f4920503364d3c64d8113024232341fe8c85045a012c00c46a780fa325217dc08b2456183c301836705f51a0e02980970cbe195497c467f839a495229ac25922cd0bee0bc8208846b48240c4c1e9194d022e12b82350116062417d8d7300fa325c08293371ac6364c03a865f0cba12340448d3f05ca014c028929500ae0ae466e8cbf0d4e363a17dc07d05f6325a11ac6af0312022c03a860f0c0619fc11a85350d560d843414535820a180c32d8089252a088410e83730a62078c32584750af108d60c4867f020a1abc1bc808b266e14d40ec928700ea197c32d865d0caa0efc1f6848d01120b94010805300a24a54373833d19aa1cc4397872b0f121e7c3df875d0dfe08d46bc8ce3198a36d40d189b2846b340c11a848e8dcf01d430586030cb60dbc14485d10c9611842e0467f8a6a062403e8c930cfe0a82357c18901164cdc29a807500fa32440828d691abe197c32e848d01120b940298051252a015c66b8cb91b6a3594353c4c70346128c4db467585e20c5217dc67500a20bea33ac10b05e24cdc32f865d0d5e01d402a920e85f7042c94941898cea062433a853505f519d632d865f0a6a0fc404586750dce117404585350cb6197c1f886750dce1bac35346ef847209aa375c3790c16180c23a85c125911a9e32d865f07e2117499b8d5f1a3e0f046b680f703b24a1c6b3806f018e1a9c3de86d90dd60254377854c8dd7197c0e486fc8dcf022c29a865b0cbe0fc433a933719ee0de437386eb25261bee06680d10aad1b9e32a805300a24a5498d89ea8ceb4cdc03e8675192514d6373808b00fa14d464b46e78dce01f464e853501151b9e0458535266e01f432a8c9106f22f6411a87bf0e9a1b9c64d807d266e32441bc92c90b7632a2373c3fd0caa22c422046c980fa32a2357c2eb062914d632f8181020e0bc499b80750cba0c5491b82ea830301548d8408b8302022c29a929b1a1514d603e8c8908ea34620c0c1810116367403e8c9708ea0bee6b985f11b29062603e8c9708ea36720c0c08b030206248bc82fb262a35e217dc08b030206248bc853505f519fe8bc85ee85f7022c0c0818905f619fc4e646838caa0de492e467fa2f2078c2f7810500e21c2a17dd17905f614d634185ef00e2065c246810500e2026432f865d0caa1b22299c5350a6645a217dd17905f64bc48bc85ef091a01c41df81d9011e065c03685f1198e351c14786ae8bdf01f494e42fb85f6078c03e860b0c061954649933d00e2041445b80e5259213542e541899b5a022c0c081890bde026432f865d0caa19fc06d80cf05421234364c2ed0e1e0aca357c2bf01da48a2341c09900fa19546498105091a1a0c01080511a6a0aca341c07d2302324a0c4c181031217be35782a08313022c0c081890e9e35b20c4c07d19261cb42f741818302196c32f808b07e206240f6860f0c060d9c99893388313022c3738d808303196c32f808b07e2076404781811aaa35e469583c101ee06246d686fb1a56197c66281c90d9106266bc8d2b0782196c32f83f10caa4aac6b44181811606240c086e70d06277c2ab84cf260d277e4ef8557099e4bc24efc0f70782076404786fb8aae01b404c865501c6133c15882b705a217c4914828f1a8d1bbe2ac80fd00a2082c0ce84e701751b9e04586e70cfa0a82373c65b0cbe0fc40e48d330782332c364c1a113f106060ec808f1a9a36042ab806d099e13546be8d7703020ff495f468399ce19fe04c865f0cba195493382b08313196c32f808b07e2076404782fb139a1bbc33a80710cfe025407e80e5099e135495c92c506f21a0c97d86a90f7e1b2437d82a5002608d40c4467f8116196c32f83f1139a197432a82e903921bf433f86ef0d96022c32d865f07e227340e486fd06f2197417486e70dde155c036837903b2023c26a82350f7e1aa40c086838d06368a33ac07d0caa324464583790ce9273632a8d4d1abe4cf44588bd9177a0e8411a87bf0dd24c4233fcd1d0cfe32da3acd17905411d3e1bc808b0cbe197432a82e919960aec56e472da2f2360237ecd5f1972347c0d083c113f11bbe32d865f01160fc4375c2a10cfa197c32e865505d235b46c08d330cfe332a373c655176a2b5c1e082bb196517be2f786af80a2460a33ec05100e2492a2f7c65f0cba0ba42628d6d06f2) (ReplayFast.packedGroup 6 0x15246d34f698c6e202c1e24f2586060b126f5c3910ccd36ee295920c9b730e6c1e24db5871e199a6d9c321070136b6049808d1b5936be99d86369b5b136c2564da7811e02340ff81b49b474b5c3c1934d0c6d368617b83832655367e0368753257a48e4963800f04ed367604a80ff01c9366e00f82649b2f19942604cf9840a33e40524d9580ba02ea6c9c497090e100c2644d9180be09aa6c7cd9103ae363a6c8d00703b607647c14d8f83b23f3a6c3c44102b6020a5b9c1e3021a2dca17dc04500d603ac6c382fb25121a6a6c3c1a9014936161e083a69b070f049908189074d36060ad937a9af3014405d4d7383ca049c0c94d6f8bd2131a6b6c2f3062932761178c9c9ad703bc02484a70151358e0858d63255d35a606683149acf07ac0ab4d65821e0c526b1d29705ba0f826b0cd6102c205bc7ef4d619e4a05a47b44d5fa6da08726aec40d0816185a6adc09124bd1afe04883790d7d355e91f82769aab0bcc1e88d4a87c30fa41f0866699670b746594d53a306077c00f81569aa30bcc08583d70621341e1158d071a9b48fc13a4d4b821e0c6268dc10b1a35352603981eb01c9351e3cf8d45806604fa6a1c3dd0ccd34fe19e8d589a7b00f4253937b1a6f4c640534d3583da0572699d2351a57007c8c04d29a5124962686c3b907760e4c6864d278a821a02692c0df0439347e1eb8d1d85e64a3268dc3d7063134661bc81d90305343619491a49a0b0f44681c2f30631340617981ef18f933fe2b084de99f70fe42224cf9a5c21b6a67bc4d5046933ce01e80e9193933be25380a699db068c09c4ceb866a47c439b83c299d31bb413d4019829e16dc00c4ce7819e03341dc42df85c20b7c33343d587aa0dca671c3d50ccd337e3ab86b10d1e1d540418cdd8012111209bd2ff026d335e3a2849d0831106e3a2841a99ab1d5c92c4cd1833a04fa667c4010469333601482649997152c2034cc7a32209b2662c0552301330613a8cbf867a0daa65ec3f9088132e68bd8224996f133411a4cb587a60daa659c4bd01790b9e0f0821c85c70b9c33282e2995f17643c94c9999321b72654c1eb1ab1329e2d282669947040c25d80bc99430f541da4c9d814a34549864c9b8d3e326635c8138880f196439f83c4880b101c2028616992f150c3c94c9580a64602647c7c30f22158a52bc11f2436055a3e8c0ed008e0afc38647cd8eca1f0a3e5c11f02ad1bf60b28c8e86cb01640df86fc86bb0d7430483648f934aec220470d811a1c32128c08d04a11d2e036874a82f701b40bd468580de1a123e3c09126111f1607a84de8d27024c34947bf80de4c423dec08d26391ed602f91a68f5b19548d942fb83a60bea3d5c1d327391e9e0e9937c8f3f017c132408380d2020a03fc06900fd021603480848b37186c2cd459d8c3616720c1c08f030509d60368274815302340544185811e0612220c06f0881029604680a48917024c245444580de1112221c06f088509ee036827a84ef01b413b415380d6054a0a7c06b029d05460358150829b01ac0a640a7811a029a255c4db09550ce630e8338866f187419b433b8c3a0cea19ac61d06690a9604882a4891f024c24746398c3218e231ec6190c790a8e04882a28b3f186c2cf45978c36165a2ccc61b0b311e6e039928a823b1ed408e47738f6a1dca3ccc7b50f311e4e3e287aa8e071f1438147798f5a1de235cc7ad0d711d5e3de8a568e831ef43ab473f8e821cfa394c7410e511c7e3a0871e8e131d0438446f78e821bda36bc7410dad1e463c987908f0b1e4c3c247658f261d9236ac7930da91d8e3d387628efb1e9c3cd46018fa21802399c7330ef91db6399876c8e931ccc3a4477b8f3e1dea36fc79f0dbd19e63df86788e8b1efc3a246598f9a19623e1c7cb0cb11eae3e186588d671f2432c46818f8e1962300c7ab0c010476359811c80331a0400c46798cf20062649c37903b20e9a648c06d2459323e08c806b24e1323603a9344991718749964c898c5a47fa643c0992381321604c91c28183025406040bd812a02f2142c0750509125604d84948933026c24c428980ea0a22143c075050d0a2e03a828a856b026415a42ad81320ab2157c099055d0ac604c82b08567026415943878caa0e1a0aec07302b902ee04a80ba8173025405c415780e6055a1c6c65507190e2632a8388870b19541c24c83812e453a0cac0970329064e04b81928333025c0cc408b890a022a415c07d10550a3603a828c990301f46514bbd80fa328256bc07d19392b4e03e8c9a93bf01f464c49cd80fa324a4d9c07d192122c603e8c8e8f1301f4646475f80fa322a3aec07d190d1d3e03e8c828e6301f4644472f80fa325a396c5e50ccd1cae6f581a31b991c3e03992468e0f1e9c38346fd81fe025405d80b9043a1bf42f4839505c91c2e10f86a904391bfe0ef8d588dfb03fc04a80bb0172087c10e85e905be45d2375c5e905c91b9e07b83c10615055603981df02a91aa6338869d872a4572341c5e9098119fe0ec806d067e4c5a227c059027d0fce0f1856d043d0fae2b68220846b01dc227422783c6155a0cbc56d230d06263c48730830f0fcc33183ea8117012c3078603011648ac0c3408b80960bcc32a808b1a1a0ef2045c1890096180c307808b06c607ac911925b0c16065c6c592050b96095c32f81c9020e4a2c98d8d27142d))))) (q (q (q (ReplayFast.packedGroup 6 0x20e29d4c293052241aa9d3c01b005209aa9d2c76f0f154e868c080210509343e34a87511a1e11126c2c1d51b094e7e3428276a73b184430a824aa7370ca49ccc391070d4e5e0f281568eb71d1c3ad53938b764c4a9c8d0310526409a9c4c0e101a208929c2c2cf062931e617c8c78a707100c24a538181da4b1a9bed20105091b361bc82bb0d9a060c00280131a291b3636786cd0e021a843e3800701494de605c93778726199a9bac1d70232054a9b9c3d307be0e129b8c4110c2d4dbe010813ea6db141424053678876017c2d7525d8392073409092069e97055c1b3487d871e0e1a426c38f24b920d641a884d04a621f241ac25b04aa20d27a4cf491e96144c78c4db58caa36d28d0c671234132de23f8cb709054d5e29791eea6a317f419c45f5a6a21df42cc85f50bfa18e48f98338a6a31c6c3db83390bf218e29a7c1e125394d2e0e481c700b202f27e9c5891fa51d8e3598763095d479e8e5879923ce0cda3e6c5410a6d12ae2a387cd09554d161cc85e9016e0ba29a1c421086600e299cc3a10789208630e8820a44b18b486bc66f0c9941960988338905f20bc45b50559aae020a475d0d71e0a0aec87548a38ede145a417c8a30fca20bc1a180d701a6025c475817d0aae40127fdc52d0c9d3f4e2e785a89ef309542cf4ec99ef23b3424f8ec89ef312842518fd29147228c1a180d701aa034c1de85550746441266dc3fd19b53dde0a48fc69e6700bc1424f1da542159247cc25b191522ae79d8f3303423aba44cc337112f1c7c3dd8636911f175c33348818bce199a43cc09501320ba417185e7265921d6295850690db1df438d483f863e04d419b4829863e0cda3f2c397012a025c3f248259e6e06847534823a44a1962410d193191520763d891f119150d0e1a1836e901318943ffc61926851fb606a80d301360ef402547e5843207221a1c66f06860e5c99e83d304321f94444809b072e4cf41e9804b043219bc04a80970cce072c09887ec8feb15048c947ed8bae0c7c30e83370e3e23ac3f686588fe341947cd833f20a91fb62a088f88fcb223c43688990c3a0c843f283370e3e026c0258667112e175c9a247e5812a025c3efc13103950d0e06a802f050a19bc99c83430fbe1f943f8813510d91f96337881d0fda1fd43f287ff02fa20843f280c9003a460401780971ef237d414888091eee3e142e6826a9043032400e918101ae034c04b88211046155c7fd4823867e0a4497f4821812a025c7088dbf067e06a470b83d31c1d207609a8c8911011f7e6448828868700b400e813f2672026404b883f1042208c3ef881d06460cdc38a8721104a0c8c1a1483f805a007409f80d5005e0a1499c8879107e4d2c3fa483f90f200b400e813f01aa00bc14280c923024ce404a809710ea20fc45581491e36375c469829307c63c7a43ac879005a007409f887490f300b400e813f0192460499c80950132025c44787f110da21e419083370e3a1b5478e8545112d3c769a78f1d03f6059444c852d1bdd4d3e0b38f1d836605f444b487990f2234c1e98f22868718ac0a488790685234e78a8ea103423c5a43ad33901aa00bc142934b0646026404b8875066e1c549a7887902920cfc469817d1e6121e678e83791e2921d604b887910ea05f40a48f14a69f0c8c39092f706fa05f446986c78c561b1a9a5c323012e1fb43ff833702fa1c5478a8f3125ee0cfc1be53498a8e1a029a2c5410cb14cf604a809703914ce6069802d02b9165e359877d0b2d4cce174933181aa032418c532d803a00bc13548678bba219a391c7230fa94c7e38f931ea6570c848eb532981aa032418a53238c3236ba98fc7bb0c714c7617a8241050d4906920814ca6370bc4989531980ba02f2123c2470492185a98bc6630cb60cbc30b824923494c568a3851f0f021e342b2531384720a1a988d221073202ea987c555261303342764ce599ca123a89bc10f09d9411e89b8561208d4c1e08082cd01794bee0f3838303254be608581e101c94bc61f18312a5db042c974c1e301c94b8e1778314a5b70bbc165823b05594b260f082f307ae0eca3e7c7cf0f5d45962cf91650c714b161819172a57f1a243db4d819b02111295dcebb02d23a8295bd3490a714ad633692b386d6193a955c10d01fe3ae2951c03d0942029a68ac2bb014a345435a52a18f221f0a94ec09905ee039294dc2f905094a6608a81191d45334e0358cd2a5270aec11786b4a517018c2d2826aa50f018c01c527f845a0af435a527d8b1e49e63188616a4e70c3c1ca85e9015e0ba2060c5af0bca179c0605271845a0ae4986526f83ca049c0ae526d83ce0e0c17b83b2990b0e0c642526787360a741c2526385ba0c6e08080bc86270c6c0678312a4bf472c39c525d87520ca41c25155874645348aa866aa4b302dc0e6525785e60ef292ac3f51a021602926c66f0ccd492e0908192a48f0e6c99752378852143a91ac5d90f8148ce30885a8a4630bdc1dd522d820613b2912c6d7036d488e35986890be5488608180bca4330c7c38f8334a41f07cc2be52098a8215928ffc7b10ced479e2fe859686ff0e7c1bf51c38bb61a028e0c42f0a1946ce217850ea35f19c42bc51a784320fba8c4c39b070d45ee36a87c2a2eb163401c514f885613223b4c7450ed1401e26d85db09593f7e09e850c9f0716342c580389b4f) (q (ReplayFast.packedGroup 6 0x4be229fc4f10a7d14ee2a0853a9b5b176c6d64d3d81de34f2a1ac2432869509e0319426a84307a4a10545183d2065263cc1eb18f14e5e09393968ceb041c33a5311874247928c7c103262132ce0818cb29a67041c699517f80fa463a688c66d22fd342604780931a2246b40488d09266e182c3019450a8ab19540cc803524a6038424381e70095514e06c807101ba155c150541d83d250a2838c5b52839399e0f48c828fdb19543f64e459cce391414990709ccf0a3c1488e66a8a3172c480544f89b6158aa26c1310a19512e26c9446a893024c46d914711d1511e2958578a88b08642bf544384720a12162d16105895106194835ea87f09642cc543d8cc2141c303864ea877141c303864aa8730bc414554378066007c135543586920a22a19c23905114afe2f992bf0c7950c6079939e9ac718541b143659ac60d929cfc8cb273d50be117827aa85b176c2ec8c36a85718c42c485c0a85304b49034d7981fa35e2a13c2cb0b4a08ec134542583d2492aa11c0ef04a147de2a291f6a803164401c4c878482321a82cd05905265002694c1d702ca34a437e52af83be03fc957542189a6154aa0fd41f284226c412c89bca843094c12a89c8a83f26744d5825b133d5076302860b0c2248043b4c2f1050d1a8e253804907f21da43518cfa8ed3129c02480ef0a42105c3b484dea837087c8d0821ca83306ec05d54178bb2167aa0acd4306e54a869508568a82715ac2a75411867a49b267cc1a901d633e2a07c7e1102550361498854a8171e4439e54098262143aa03c6070c2a0d9aa02c39b1d21500e18183c8a8030a448374ccd80363332676c04519d94ffe3038508a7fb16a49fdc6110a191e9e19f87a6a7f316242d44d4387ca350a9fbc22b04e94fd61c98194a7e71c7c19d53f18c4618da9f7c63923e60cda9f6c5e104b60cec9f5c86d0b3d341e1488d069d231f3c33b4ad782ce074c106408b81162b5a6e7ce910946373a9efc0dd01b2155a9eac897267d4f1e2fc8336a78b1ec4119d1f1105108c611982310c014ece0b385130ff5435e3a892bd0b6e4b1c006814ea17f16242d54e5ba766396a2e4d1f1067517162e486050b89427e2f480b709913de603b807500e6181c30886150b960d9c44d48ff90d2222c12d88fe9c1f1ec46e0d1f10669361e6c38ddb1b7a36fe0d08dd89b0f361c6e081a31c1d361e0d4819f1b7d326e12d85e10b3d23ce64d80a691e31c6499f48cb802e001c6c3487b8bc23de2424c54125bd211e2ec8f1c8fc314bc3f048458c5e0da486b4839910209aa3f0c83909b201dc03887e1090120060a48fe48fc3174c2e88807108a1f84423880100ea006c01493c504d621249e6905f07c60a54852484985220a4c9ef83e320e9211642288388fc3211c400883909b201dc03888450902036c065801b005221243fb85d3063209ac3f08307217d212606c80cb044a006c01493cd05224f549ef4847900201c49e38e9a908b136403b80711089200641c84d900ee01c44008845909211ec21484db10892006479883909b20364065807700ea01c400d8029044a21ec24088cb04b2174c135909f2026211c2b0880090f71fac43d852110e5232e26c807700e2120423d85d311e2136c21488caa13f096406580db0632136403b807300e211ec20a909f1c7a3e740b488010ab6466284fc07700e601c41498df9213e390a675c31f19d54fa618383c8a797144c7cc509f8a264f2a82cd059052a427a9f3c28f052239aa9f2c86d06694f8e1fc8416a7c30e6c1b353df80e601c49eecfa51c92059480c53db9bba058c6fc53d9852605bc7a353d39bfe058c6f14847803600a413593cd11ae211c290884910f6096447853cd80ea01cc0388e5727933ec40b290248fc31fac3f08075003600a4135880504b2417a71cc07500e601c471c8dfb02de3c6a71cc07500e205a40b18dde91af01d403980711c71211e00d802904d601d403980710ff6211c43988d704b238e671c81691f3120e69e38838a17f0a4483a4839a79214bc03a8073003600a49e693cf217e3f9486393d306d220e41489141212a4f562e9826aa7a714bc85f80731fca44ec9e693cf01b2032c112904f02ca01d486380db0fc20a4c6a590f8a17f14bc9e68073217e3f8c9e993d4a7af1d1420b53d5a79e01cc03a8fb301b6036406582251f2a05c43f082931a963efa9e9c52f11e74f3433788f327a318b48fe48f3900e148447950bf8a5e4f349e78169217e19bc6448806a17f01dc9e68513226214bc9e781690fc201d403b90bf01b60a4c6a590f0a79f01dc03980711d363a3670585131d194f3603b807511b218b42e885c8a7970c1c45d53c98a5e4f1c03980772236445c8878fc70a264f2431688d8a793446c03b910f00e63f1c28980db0c9e19bc45d8d4b108e0c1c87453c781ba03642aa53c581ba036403993c5278e05a42aa8fc6a78f037406c855522354f1606e80d900e2155473c53c39cee059c70053c182be380279dcf3b02ca05ac7904f3b9e7605847c653bf84f61bb40a953bd82ca40ea71ac16520a537c603980711c1638d40af8df0a77739e47e381611ec14ee603b910e9bd719546f553b7874247941e193b58e7e1f629d9c28f1cdd49661cc9258a76347c419b53a5a74a471a9d7c0db01960c629d6c38f07e14eae129825910c120e63f088470292) (ReplayFast.packedGroup 6 0x13ec2d784870f5a0384265817919061324a3f81bd2296143c11c851d0b9618f43d88c650f02150429e5317a7624c5cab2c499299a103c20884032ac7143428381310a3a54bc2eb9474aa5f54bc2d753178bca10d498b8487081e104428685070b5e04c428e952f849a543a98bc4350bca132c264849101a200ac04d95630a1a141c09880590a3a54bc9bc80b9027606f498b8038aac710d42f284cb0992034431a86112ac616ba9d8d3b122c9528633b91670f624f962fe8dc0a2cb2c4c635825b0bba17d40989165082a52828b2c25b0bba459464d85f927c95286287851d1892528431185fd22cd4ec658985dd18b61874ab293b1092e126461980e3006e103c2018543055e1a0442691cb17460c7c31283371b5e04c428e850aa76317949d88487006e008c208826526494ec62f28621086a038c06884cb290e13244268ba329d6184428693b12acf016405c54eb863e1794992824d29d5559658985dd18b6559424c8c33081e100c2a193c6aacb2c4c60983030bba559426c84b10a3a4afaab2c4350bca2c4c2ee8c5b0c6a1324ab28487081e10449e385af0a8a558c8fc8a1eaacb179431a80d12ac64c942c48c6eaac7016cab0c67326f1543ea4a863ca99b151c2a08c2aa62b554ca879553299a17845768b0b137e4c5458154cdaaa6533463055538a92150450b514d8c4213ec24380e109fa18543038541181631048a6863717361ebcaa99247a2a6491aaafd32f188155760fd81b2a2f718748bd555b82923e9aaacc5470a82309aaabc25b04b228e2a4fc13503f2527aaaad1cb26a1554e1c983852aa3321c7a5554f896a143aaa6c6310b22185aaa5c25b04b22902aa4d54918ba151451055498a82152450c5547967a150c5a75545990e0e12a9ac6110c0e54d2a3fc0b328fd550e04d94cb0072100c26481bd0a1955068d2838705ee0aba4e3d541138e15145a755418a8215244e254758c3251d2a9fc259147954f62a0854717e154ee2ff87ccaa73096c51b544d8bfe5132a9bc541134d27ce4f8854113e554d614085caa7630e4c283850d0a3a04c40de8637234a1ec418e93b0aa6705e41cd8388a78f186434091cb0a0e143428e8131278e53b26b8cd710c6d51368e58799067251342ce5531826220a2a3ad4ed0d0217e4a3a552f8c0a187c9928637049a5252a96c2531541513620a944caa570ca41d78384a29b0e848a687af22a64792a94c54b1351549ea938b3d0a96271aa93c5470a92270a4e4cb3f0a962722a92c06300be14323eac7830faa14ec8c4d1f502f2462290cc61d2431548e32a83290c5e185aa43d487055d1a1e3438638a36f46dc31e5521874233aaa81c2fd2a05547e2f087929463096c12c8a30a9c7538c31b54878b1a521aa8dc71f2a3554761e4851d03e615eaa8dc5f9066954665c593b717f1545e07f80b8aa2b1ec409a85c8aa270c7ca0f8334aa230ca442683a90c5e0da4643835ea2eb16c42d5843922e9543e31094ecaa1b0ca4a85c63106c5542639f8864aa0f0274164550587364b7aa74d4e92299383e12d831f1c1e18da9bbc65526ed540e0f983c8aa031874a3754ff84b653f618f8334a6e3103c9b853f3a7e6196290cd2190cb153ee1c7832907520e1aa7cd4f90bc2177c57c54f99632178c61b54f780b602eaa7ac1ff080d21b64368338a93f0e84a4f54f3820602eaa78c6050b5153be2658494a9db18746d7447988f2015c24054eb9c1e19da8cad1950b3153a618f8e0e896312c4265850729cf13ec24354e587c6460435354e38f621e048a354e181a2121aa6fd33f066e0c7c5b754dd83fe07e44c654db98b6536628f8c40a9af04ec01c51f3a3e618f2a6ac62725bd5336a668a22a9a7121c26584c8a8cf519c4fa54d181c20eeaa67c1ff1239533660b93151899532e21b8fdea9930e5492654c7824204faa62c6190c362d82a2dc62328b5530e17782b4a98300cc01a82b501c6121aa54c0df01c252a2a5fd4b918c152f617b94bb83ce0ee2a05d40b079136ce0bc8db2a973176499d54b782620cdaa5ac31f067152be27480e4805700aca5754b38cda199a99ad3350c6d52c60c681c8a95f037424354ad8822121a995c61d265552ae124823b0b5552a615a8037090d529e2158fd2a94b07940938194a9470e8459454a19c1e18f2a4fc7191051526e2e6858929354fe62e693f8a93b14748f5549b8c5a1702a4cd1cb0675525e8c0847aa92b17243d85493a2a64cba3c5c77f0f154c560ff9314a923008c135548f83ba0fc2a46c02901b60ad2a45c30f05d9522606f82248f1f1e3c31e51d99b66476464547cf8f9e18daa43c23b0b5d521606d8038a907139c2988578a903018c264547f885a1322a38c61d189a2e442ec9470a78b4f148a6547da65e2d2aa3dc43928f3098c2d75477a69a19daa3ad1cb066d51ce0ee80e4a8e31a048e58828a8df1e4c8ff546d8bb21962a35c6210ffd51a61778318a8cf07ec4b5546388e2518aa32c24105ea0ad2a31c4590b89518606780cd056a00cc0c9545f8bfe0cdaa2ec5d918e94cee99d863ca8b7147c6d754598bb22d7a9bcc65526f1455631491549ab707646ad545783b21afa386c0ed0e1934a60788d289a1f03d46874d1581da34529c0c08d270117d62ec85f4a61f133c987408181ea0202a1fc5d9287d33b608b8cec99df03bc67752f985e6))) (q (ReplayFast.packedGroup 6 0x4ceaab7c941128a148c5a349418a4a147c4a05373a6e60732ab6c39329a60e1c0f081c6aad75584ab4c6192675559604f94a716c5558e2f18b42aac3151c2a08b3aaab70e1c1c480992a09554649e85211609310e04b80990711262e4c585211885550e06480d3044a4cf2a8ccb0d25ae2c12a82c32f066200e2a27c547289d475e30e91d6a9d71f043bf92d7180125ce2a3854112e5534e0e381cb01fe0892a5bc5470a822e0aa43d4d3098d517e5898c1328770c0c1e1537985de0aba96ec54312e94aa626d8547191d239e8ed833690cf188444c47ad8a5e174ca1d464380d64aa204fc42f013d154ea2f8538813f027c473855328ee175c1c986550cce190c09e88670fc2521c2d78265236a06f426384ac8aa71eb447385530c3a4b7463394cd18561f0c26d87910ac6319428e85cd0c5a4fe4330864aa5bb17949bc47ad91ce154c04f85410c3a1f0c3c892dd0f592fe62e686508f5b150430e87c10efe196438f8393296e45640bc8bf909b630ec61c87ad262b19bc6444bf98a8218743e0877f0cb21c7ca5b915902f21f0c3c8839323ba158c0f9851d038e141c0988615066e0e1c2fc95048f5b30ec57c8c3917f216242e683030b5a546419487aca5bb0e4c2f291bf098e13642b1851d0a0e143c3088615037a1eb499248e78aa6027c1c986550c6a4b742eb86670ce64c5425685d711ce131a98ac6572aa14b762a9931525ba1874a6689890a4a4cea9e3c21707e14b762a0861d072619643e092dd0e3e1dfc1cd8541278e52dc30a954322b14c5604f85530c6a1794a9d84c70ce6556c473c0b3012a17944739315290e53ac5cd555b8a8255461c986210c721ec43d791f10f02454c335839b296e45640bc83870c2a184cab154b789de17fca5b554382f20e1aa6bc60709fe192a7a5c3a906523d2aa43c6110b1a162ca6b850ca6a7094c19a5315812a53ec42681bd290e1434155914a8c87143c2868643246545a63d1934d0c71154e04f8c5b0aa631c42178b130bba18741c98c490c4e13c498a8c132a2219bc5d1953b063e30cc2a187c125be45a43bf839b0b0614e463781790b9a18b42e18c8707114c5662486271626177498a8c330a861f048a9931125be54045d14553885e2c4c2ee95430c3a154c9a955438c6a1874339953b26a730cc2a1946e8aa717942638c6f0b124c94a758ba326a6213204fc3930136027c26994210aa6474606f81ef23a1529e2f294a6aa7717949bb550187364ec2a6dc6250c7152dea5b850ca9972e542a18b84a76318bc194839327611ce6a4c8704878f0c0c1c987050e72450c164829d013a0e140e6839b03e60f1a3efc61d0d021acc8e5870706720b1c04e87dea97f094ca7e54b98c4a53b2a50c7930e6e0f22a3bc5dd163d4ec61c38385031a063caa84d5b84b61f3631094a08a7b15242a38a04813f121429e809f0f9a125c24c84cb006e008c136914d1ab653349d88b0b18c251dc61553b1a29a1874ab084f1189a2c0ca3b8c229ab71874a5c8c5a8f9b10a429e809f0f9a356c28693b126ae319aa4dc1fb1e394ec6098914d090a4d5c2a0861d163e31d412d86810f82472c3bf953b0671356e8a6848509de13ec24380e301a2356c6338b0b18c2310412d93b1062e302c181826720ed4ec6a888b9b13120c7c8e3833523e21dc26adc4ef0c3a1504ab047cd8a7a027c8a6861d090a316c62487cd2762151450f47cd8a7a027c6358c711ab63124283850d1626096ca65813b13221f342438037082209b4a918ba326c6556a3e6c9911892038c06880e102ae1f34a888ba302923f1c3248fe89ab72c4c29e809f18d6096c63884fb09fa121c62480e301a203843e69511174605744c887d58292099c7d347cd9626304c18b830318de174487e409f813e10d427cc4030931027e8d68485297e1f5424b849901c6132c01b94cd013e319ca4d8c64813f0abc30e809f095b176c2ee8af8813f1f043bf9147013e526c628409f8f861d943e0877f163e241461d84db0f9a14ec25690d90bee13e404f80a31ab64b7a3ead4bf0bca1f549bccc6727f231923eac7d526f2143428381312a021774a6d55018a5e2c7aa6dc61d0f821dfc34091cb090a517c3e653798bca00ac8d6809b0c0e184427d85af0b52121c06884cb0992016c05c914b26f20e4c11c91b50b9606f4287864318ed1f562f285412aa61f5463354bf8c3a121462d8b1318e2177498a94b99866150c62493b189e245aa98ac5e527f231ba3eac39326ee1f5428395430c8616a23eac6110ba616a229ed315276214f43ea547784b6136c848514d8bba176458c47d5aa021f54283851d0c3a52e49e347d5a29a54041c7861d090a1854a5f94770fa952fea6d94beaac31f0c3c287ccaa03195c2a08b0b18c2096c6208623294145368a69315880610a424c514da29a50b424c94cd081e4f1a8a6c61d229a143428381310a3a4c542a09475297352e42ee8b18a62b2c2c630825b0be9453624284fb090e034426593150bae54042a0955329b6453298ac4c92ac202cc02c850f0a3a4c52ab0c6352ac154be31194eca62f302c5858c61173633ae181825b19d514f69d893172aca179421a838f0a7a143428381310a3a54bcaa1c4350a1a179401586130b1a1044aa08487024203842659543032914f62f28435071e00ac8d6809b090a13bc30386110c2a) (q (ReplayFast.packedGroup 6 0x17e628f852512fd0cc630c945a862f0b1c18b831d06520cc45ad8c7116262e8c12d83350e3e1eeca6d4331862e0cc41978615058e17e428e85090a0e04f44838525083e20344089504920f242c483841f007117e618b8329128217e48b285411c1d459618b89410bf20ca418e809f229a186c32c871f066a096ca2645f992820c5c30a82c718322c7c63385410bf1250630d82c716ca2b042f0924716a90c5e4a0831722c950062a18c32a2cb0b1c638809f22c94f862c794009b6f1dbc8a984f10a2e19ac0a093e092830c5c5ad45f78846143218bc3930bee36dc2a08941062e147c58186210c361784a2f49358a4a147c49a545f84b64b7c34087c30736472c3c28387066a05e42ff8538862f25046db85f7013e0c5aa26d4b9159d4c5e2f085f8862f150418b8b03229a54ba18bc61b0bc20c5a8c4c7b10f5e1e048a991890a71250e4a192d6928317dc4a08db70bee186c56085e1248d1f3e31087cea48f150499d4e0f8c422c2c7078b9a9b6f2c2c5aa825b0bc21f342fb48a391461eba346c3032292157c1e445f98c36096c340879923960cec19a81310bfa36dc28645f7a48e15041638c190c360e4c5b286810f821dfc2fb829d0bf205e4a8c915904b613bc2fd944c8bf3186c3c987d307260e1c1cd94d50cd62c142fc868ca56f10542875247858e319a6d1c51f1b45167620a87990b39486638187369833178458f4b23a4ea137a18bc25b1b5d0b1e18b82c7013e31aa18bc2c7062e19bc6448c6e862f0b1c5898b5b1826096c6248627062e2e8c9d8839b0cd61f6439f945e96030e6c3ef480186525514a2047df8c4e13c495b866a8fab2a2c2a18a9c8a6702cc0e642c7858e5444337809f0a662d7c30e8c61189a2ea42a084f116461e4c3b891c7132d14ce1639511013e0e4c3ef854d0a6615046208b9b1616096c40087d5131114ce30d95110cde36d42eb868123962c042998b0329fe2e42299c61b0f821dfc3c987d30ee20e4c27892d7228e48640bc8533053a17f4346893b238e2b3a600c2592a712c8e2eb937696032e6ca7f8b0a8fbf0b1c04f854d2a220e4c580854110021f7a580d5110c3645343c987712aca2d524a1c179038d2006937936300660cc4aa047df968a2c8c4a1852f0a422002163c09f058e1f7caac94f9182e4c5c3c987d3189a4c44923932e8a6715043e0877f0f261f4c313932f25ae14cc1cd8179063a0e1a3efc09f058e53e46008b010fbd17de2a08385234a0e6c0bc92df0bee4562580c5410c363064581862725be0e6c1d08b009833150430d839306061e4c3e087d30efe4c4460c84db23ba080c4a4825b22c60a744c09219a5ae54cc9974c1998462e2ca80932e8fbf027c16394f9299a2c2c30d87930fa62d5412d92190fbd3006a7c83932a7a302c30d8c010c4e53ac96f817907360e1c1c48c190c12184c64383b6a543136c95042c7813e453416354718f264b1639b94028e7305847de42c78e720b1c0bc92c5013e31342a092d70f0a1f0c98bc61d16bd4b1604f8c60a48f0e6c9d88ba89b6f10542ce47df98824cbc1cd93b117351ce616381790fbe1ce45858b0325ae1e143eb9311265e0e6c580d3b1159d1ce6571873915c91f7e30d82c702f21f7c580854118820c0c2a08b551312096c101831707922e6c39a924727612c063e0877f0f261f4c9888b0125ae45642fb92df07364ec45c84b0186061e4c39b957b13111f7e6058c010e7313c496b87830f0a1dcc3eb932f07364ec45bf91c712dd1a3612d87de862f4c448ed94fc858f0b1c30a9356858f4d5cab683932a8214042818131070e0e6c8d282ab053a027ca4b8b0101a203842708225062e130426185d70cc2027464482c70d1a1ce42a08c071612261461f82030606148481647398c3a4b7c2fc91d68d1b15344a38b490d1a14846db42c78c361a3416387390fa62c2c2a08792960355b41c99541006e140c098838707364694014809f2b460ec458093170c3a51c42a0914d29aa4b12a38cc07172e261418f95a8a62f2ccc55e8b2706064eda580d14d0c361a3498b85410f82524ca38468d96aa51f42a0868c8e734cbc58042c784b61ce41635497806e00848d6848709620344a4b42c586060b12491c255124502fe05f85f2ab430c0c8a495a1078556a68f095a7a4be0cda362d1f10d8956966308b0b0b3e1e641e352c597fe4b1457f54af89c252baad1c487253a02b427484c29b73080c6dc4d5d9aba08d2ad0c6890e75368e3118da2ab3f04ac9b153a5a74a158aacec10d044a0384276520b890a482aacdc303060229eaa84c2032a121962accc4d3092d565e2658496ab2b0c0495f55938efe14e2ac8c2031e39563e1838a36ab1b55e402e81caab17321cac4c34d070948c68d29231070d561eac1958595ce0c1c51c558386060c0453e558189a61252abfc31f23ad55f62c485acaaf7080c1e45563aac62b02abcc1c7039603fc05e52798b1249e26d7c6590e3e0cd42fc8dae8873179401180b30872521aabbc30105850d0618f8625068155d617f83c2a3a3034c8e84025812e0094aad5573aa0a0e12ab8c15706b9027e217809eaad704ec28655659696252459484f1238d541ea8384c8813f027cab2851d0a0e18442e987ad0cc216a2919c5070cc248caab2c09f0a9a14bc2e99140813f027cab284ad16ca55bcab586192a8e) (ReplayFast.packedGroup 6 0x1fca464ce592bd223d428f86070a3a47bc46488d10a8223643188891063e4ffc09885db23ad57f628f95fb8a4a1feaafcc07500e6431c19f8fe4abef0dbc7bb55f582fa4b5aa98d5310a1557ce190837cabe31494ae24e5991ea21cc06e80d90aaa57a428f95f10c7a1ee43c888f500ea01cc06e80d90aaa3ecc0388e590fd605942b2854110ed57c643f863110d618d43e7836f2bd557be3e7833f1147228c9f855eb80e60cfc7e3420581e2081497ed2fd26f557a63f095e581ba0364af595e90aaa5792af4d5eb10aa204c46f88f500e601c400d80290a4257a47008fc505223f247cf846b04d6168c7e98902abd3237c0a495e9114957b619e836eabd70dbcaf4c6311205579ea2980d9004e36d433383970325579603a90b4abc705840af8e36abc301d403986130c0a0d8aaefc3210c015776235850cabb710bcaecc5e727f616baaebc6310b9557562178fd2aba702dc6b754458ce25112a3dc5e928f54c962f293249b5b151c6d655bb8bce56eaa62c61d2989492632a9248908f186c42355d180d64a7a6c1c1d51b05435e03590d6a7b30a449ec4d818f9209da687c04326f51eae0b28d0f0b6e1eac00a80051b01547e30d951eab9f186c3c955cd861e0c3407255cb8a861a02ae4c52b0af947de24f9048a39b47dc8e6933eab8f0c84ae2c1351131569ead394da9ebf176c61d4e779ebe39dc0b08fc4aac30bb4175830d0569522e055948aa8fb025404d84c69a1b025c04a80c901a651f2097c6070c1204ba012c393012e026406980d51a1a009207ec0fd0179551eab09546ab87162c21385a8ab83071406680bc8d9b03b4366548581aa521292dd25b009556fe1cb82190399252e1cf894a8b8f18c42e353a9aa0a4ea25c0c63122962e02adec54706614ea69d48038ab77163413085aaa95752ac15a5489819e5222adcc1dd240d56de1969206aaa3153426b542381c2125c02553c18072063caad50c98092508a84bd0971d3a0a448644b15aaa22c5279dcf3b1c4e4f046f2523d939a48f43a755ab864256aaadac2b9078556ce21384fb0a1956c6ad78bd50a862f0aad7c5410a8e2f02ad6c09701324692abac39b2ae9568e33181cca19f026cad14ef983de0e1a778cef1219e3be415e90749de356b415c82bf1de156b677282bb20cd56ae1cf837ca54f0bbc158424f8cce093c0e4523da47a4a9c15d89b299df012467755a583ce481a6cdc0331b35568e20180389f2712642c584030b5d3cfe7c98f3f1bde05947945593822a053a7c9d5711c1205ac7c9557182be0584719556d85ee0ad2924c0370066481c92480e12acb121c025440f881e12526b3c3631ace0d7aaa2c6110b5d1c6638c8334aa7b39dc8738293216553ae17c82868317062c0e381df025d536e1cf83c4a75304ec0c7956c9ec753ac7b153878c622e065df861696eb2dd45c04a678bc60b2252cca67270e296271fd4db1c7e4ea482b553984a6322aa99c3632a5f04ac30b4bbf86562efa8e8c07501b64742651c05d1945536ea9794da977f0cb401c4a6787420e8c5334b81977e0e8c5c047a79f8e42d48748e79220a1e9c81d552f852a0a3c72855199cf643ac14990b6aa23452c01c813b0a11540605b84c4a9db18541af54eb9f9a058473e54dba13a4ea47314b7587420e7c5ba54d583da0d72a49c62f2925525e09181250c2d2c4e3108b12a9270cb41af548383c20ee2a3ec225038951d640e8676a8bf0c1c9db4fff86f23ffa9d8c67305bd4cee2a194d49af735ec91151d180e603641dc835c9c1f17243d04ceb8bb6488a64bc3732ae12be6109851d19d525061819149079213640f98580920f135424045f5898a364c248918c897b4fac19a42138caa027c1c982130ce2199c2f5809f0a56195404f83930ce2199c10c85810afa12f470789070391084e10989410c2a47442838509267610a4a7c85f488f3120423c91809283084c30d914d23a24cec9d885f50a1e18f420a87b10f2e326c4a08c9715f117d609885f528ea096c57c854316154ec604f91d10b394cee8e8914d0426186c6758b551686150c99d4ceb813e167621484e723de143c27d859d0cc2132426081bf231a15ea2cec5810af206fc8c684c2878f181c283421399d60ca4109914d23a20e4c58f8b651836315412d86272762096c19d8335026217f4287859d078d4ec638d87150e0e454c8a192670cd5241e330890728bd33ae1098ceaa40b13ec271c4230a0d084e8e8809f0cda084c30483292565084e04f83930caa52cc2f5866d23a2084c9d883b1240a027c1c98655296617ac9d883b109c54816483857c89c719b4214948309ce143c9028d1308f5084e04f866d07261954a5991d10bd6084ca2f818d0aae138c2c081b9246d4746295809e99d72ec460d83a119d5459606780cd077533ae58f8b65176233ac60d4213813e0e4c32a923123a2084c8b2545fa8be06e42be4db78c4e36daa2fc50f097215e2a2dc1491f89513617983baa48f18c42e151fd87420f0a8e2c4f1238945960e48667097a15fa4a0c9411815383e1c9818d23a12e4eac987c09627189c3148b9292832c2c8a695a504b62d5218bc62d062d241e2ab84e30b010c5e336853123f90b1e4c685231889027e18b809f18d60c5c163809f18ea17e4483854118c1241e04f8317189a027c163831718ea188c5af914d29d9)))) (q (q (ReplayFast.packedGroup 6 0x19c40f984ff0a0a15f403081a1033a03ac3a483bf0ab236d4a1287310cce47d42288d491bb2478c56b86dd255a1de47d985290a2638626a4c19d23551c3e0f683bf0dbe08340ea870f200207b41d58f771a91478e1df91f5034206740758df51f661a5436f820d03aa478c7bd51f58342067409f811f1e6a37628f1c3cb238346ac7be501187fa11027e9d31f267d3ece01e937a9e6b05c40b38df49bb303ac70e8f81007a074c0b292fd041913fe27f88d38a56142227fc1f301d61d240d481a1033a027433883bf0ab213fc27e857d1cce376479a803d02e24dec34a86df15ae083446981cf02ad3e560f986711ee13de60f68d589eef035c2ab4f718a56160264cc11503a6057c0d480451932083267ac1d319ea05327b3c091057248a23a4c1f30ce21d2264dc4690b0121b64368c9a9e8342b419f90fe8e9311a423685808d4b1d243524f2b80aa09ac1328e598bce16a24fbca1d1236080c4fb4df1820a077c1124db98cda16026dbc589268d35c612082f50509356ea218055019e4602674c105044933462688409046927be00880170e9512a625482c892cb259410181ff122925964b281fb13dd325e838931b0b5d2d9e201958084db018c13648fb8bba356a47acbdd07462e7a477d14b0a0d239e30c854b28dd234603190ce918f12cc91648bb8bb62a42391c6290e464792457c2a7013d22a60dd81dd0326009c6ce489f80d22d9a44ad201051121fea1a82351aba00dc1aa828890ef144c67d486781320bd407247fd87fa1112367c12728a10f3e1ed83cf0ccd145626d91dc895705947d24231a1660cfc881418581e6020a0a1c14300ee01d403981850a3a08c425593f10f5e454c28a932f07361b3c43583670c26172c43f45158d9e050c0c282310956145428e93f10f5e454c3d891f10c4618d406c807700ea01cc013837306de3d2c997839b06ce3de430985cb115e213c9ea8c8b026209648e088fa8f9f10bc2f38fd28d9f061411884ab0a2a08c419e85178c6a0dba28ac51d27e21ebc8a980dd01b2155428a851d27e21ebc8a9807500e64cbc1cd835d113d145603a87fd265d12ae11881850a3a050c4398515026212ac31080d900ea009c31e93d50f6222a48f88f4b10522242255c8f50a3a01d403988bb0ff6219c31e84ab063a1eec1b3873f1b7114560c2823101ba03642aa88f50a3a1fec3e7863d03e61ee43c885650a822342118c2310a2d12ae448831f11762254ad44231830a14bca0782310292037406c855500e657b47e342318956503c0c280dd01b215540a1807500e601c429788a50d9e1f3c11885151c163ecc7e383e310aa0a4c7df45158f9e01d4039807102c239e41e983670c2a577474f42318f9e01d4039823107a614541b347cf80e637c43e78f4102ca3caa3e7c16102d63e52367c8f501b2032c0398225118e37c41018f4102c23e52255c185281e04c428e80dd01b215540a188f500ee01d403987e1111608c4af688a50d9e22e499f871522a64cbc1cd84ab06cd1b3e06c807500e6009c7a5832911de231c1b38db70736478a28ac07700ea12ae30985cb1205110e3138723265d08c603982311eee2292118c88b00ea01cc1ae836307360c74473932e830b061406e80d90aaa01dc03a80730956186431086cf0c7a1ebc8a98443265e4f3c89a90c71fca3d9cafc8515022a076c0b0814d046233a2221c4ab0d9e061406e80d90aaa01dc0398071226a3f9474d8f710f9e110c08a81db02c21d442db814e8d9f325c255c8f50956145c290940e8957061406e80d90aaa12ac28bc7e111bd12ae03b80730fc24f3c7f28f6702c2204a119c5db0955061606e80d90aaa050c47a87e1030a21cc46f851711221b3c11947fdabd642d2119c13123ea08cc3e946cf8a2e2244afd95f88a2f1884098807500e6145c1cd8367065222a4afd93d48a2f57ec3e7418581ba03642aa818501ba03642aa93cf0fc223d4065807500e6145c4098521218e3f940b2904f044a0f8ca0690f88a2f01dc0398fc72236144c8874185804e006c6688877004e006c09f862711ea147c03a90c700e63f9403b91350a2a57bc9e7818502ca03c40e987fd0a3e189c28b41858c4e23d428f8075218e01cc7f28077226a1454af7813101b2032c827822503720efc80881d7023235c40c286cf0f9e06249ea83a69ae3147c31385411ae121de9e786270fc223d4039888b10ee147c2a08fe50fd605946b841438fc2050caf28c97abfa23d23fbd3b529b5050e0a187f701ba03642aa87e1192e23d40658813044a080c1b9903a992f1f8446348e38a8e1e4a28bc6370f5e1dbc2788da30a2e190e0478642912b22ec1d088908fef050c3fb80cb01b2089431a80dd00e601c42aa889506da23267e393bd1cf1225606c81430c6a01d401387cf0736325a3fbc1430fee1f3c1d095ff0fdd21f61c983868fb708ac6c041439192037406c85551cb223d4af486350c3e019c0a187db11a21fec2a086370f721e442b281f704021ac43aa887d0c62236243ec44306de4ee20a1c635077e187c43e91510f9e1ebc3b788e30c6222548e28142912b01ccafb889491c71f3c31a83bf0c3e18cc19e88e3028745443dc879123f61ebc3b787b123e215042788da30aca145c0a1815f267e4d5243ec6090ffa21f4affc631100d21f63f787cf1b460e6c1d1817910fa) (q (ReplayFast.packedGroup 6 0x56b60fc87c30daa06caad3c095012e3262aa9c52b236554ce31a8372922b2454988552d812a0264330866305d553d61c795aca9db17a48b74feb8a9253d2797c3212b4d20964128f2e9dbb3b747f581a31e6d53362f391a09dbf1794215947c9b93026404b83290715371e0d18ede9b7f36fc6ed4dc39b8e53346e182b91b91533615d82bd1c79531e064801d230152561d192dea8f306841034e5d8eaa295271dc3a11ce1371e6e38e3b057e3972a12c31905c545d62f29174a81f14bc91b540da92a19daa00c5e50b514fee21a93fb26494fc632b8f38a7d74fac5ea854913c94fae2a2854113cd27ce4f985490a8a30129f1d357085213eca4353cf8a8e152c4f353c3a99a500462d53bd8bce10eca3c53b985d6040608080baa6d316341309324a6b7554c50f854518b54d562f38435016e427cae984b1290e11c4ae153478a921e4a6e0c18107e9166e6e085fd0b354ce62ef87cca63f189498f94fca5f729345ac825515754b8eaab952d161d49ee93d8a94866b17f419a527f8bb21f320adc15b0ff9492e10c857ca45b49843a15221897636528fac0f51a1d478e11d88d0a38317642ed8c20a2d307bc2be472387461c8a883c04d27c5429e3188366a0c70964a3a5001a16e3f2419f91069f2b04c47ca4fbd86be0d8c0f5953302ad3e5699f851d23e50d6630b85cb24020d627c2c2a907150d6617c8359050923e68e588f89e7309643e64f358b123cce2f28f31886a16a22d5c5e70b553be621a85069dc307a477c4e5b9dc2396c7264ee19dc20a4c14890789dc3418c14a90a69c0b01a470243d58c8e0f52702c06b00de381276bc66503913b5601b802f005200841c995729bdf08e46c84adb8c4646e23adc3fb09161d6c20c40fd80a203f2559c05b244128be56d8ab304b228ba5ddd5650806012a3a4c0610a0d1c365dd870d0e91351e2f285b0977706a43a44b7d8352067c76a4b278c0e53b2558cbbb07462df252ac1d501f21ac248ad3b5267120662bc810d0af91f467548f3103423ce23a4cee1033e3b5a386c1a31fdd1b865558a5504b6290236dc25304aa2d8227fd1690be512e625c8b2704a62b2a25cc25904aa2ac2107cf3301c9082e1498eec80f701049bd400183e619c41df855901d61d2427f89150a0a16046f7820f19fa3e0440c83970cce0004255807b07a23df404487d10d420a5436f820b03a63e1203dc0eb0e9224542828def041e13fc40c81f319fa19c41cb8667000212ac023858109720efc2ac842f08ce01ec2f582b7014a1a8436f820b03aa074c701407b82ca3e52000c1f30ce20e5c2d3800107e20b6c13340019f0207cc338858101d60efc2ac83d11a5e3df403d82b70002082c0e98f85007a05c438682931f6101ee2d384b90bd5000637087130db64b8436c8f7d01d6023415b80a50616000403d84671e6a059c70648198e9224542828def041e07cc67e84ff077e156440c82b72342179c6a387b509551c4610586df0e21351e0758047014a1a6c350867b0dbe082c0e781d503a2074c6a4812124960dd493f8d4702e23edc1c18fcc9a8f380c97d8dfc90331d2448a85051bde083c40c8d4709553e069e1817102ca3f1240cc67103e62454282858108ce15641df874909fe245428281f30ce216042be8def041e3e040238819057a043c7de816502ce4b8c72f4fbd9f2a4b8c6fe4f9582e23f9a40cc0eb102e20640528d010d421b7c10581d503a6380c0b88fcc9f03083c6f781f30ce22454282858109fe1d241df8f7d1f02351c25587d1052a3e162338e0c9a8f24540308d469f0303ac3a489150a0a37bc107806109fe0efc2ac81d304161b6c97080891a8e12aa7becf7d02e205947de4f7d9f0237fa255cf7d02e212aa7c0c1671cd53df672481671bf13dde145828706aa480219cd3eb06713a3e01e80a48ef304640a7420f877e156427f80eb041e1b749568def03e619c448a85050b021d2423384511f6615641df820f0dba1de47474f359c12074c3ab4e8f9c1a3a746ec8e8e9e53525c09f4f15a32236426f7c1f3122a19c428293650af9350637d80e499330e5c0e449158e9207cc3388915193205b429585810afa3cd479f4ced8eda137a64cc0eb0e9213fc04e95bf122a15641df8c991bde07cc338820f0dba1ae4676852b0b0215f46a08f351be937be2ac83bf01d6245427f816b041e1b749568fb2922b07cc3388f710ce21d2427f809d2b7e07cc48a803d2b920efc6f481f30ce215ac79a8d411e523c540b881d1040937a60e98165040924560f995c90ad63cd448a84511bd124566f78dd702ce144c48a4f358ad607b428484fd02ad09b62d2826c9c2b4da41854d499e6a38740b28f809a8315f4733850895af07547be470fa8aa1cc227fcad70cca3e5433881f309fe06846a4870f07e20fd49ad8d4108ce3e126a0c4ff00c20674a63470f8ab20efc075874909fe01842828e151a923e5433881f30afa133c0d0819d011a043c2288d411f661a54a6383bf0dbe08340ea870f07a24702387c70f1ef535066a094c71c3138560ce94c723e935062ac8d4107a2531c70a4d41877e350470b8e03024e04fa6a0c1d5041a1b7c0378d409a933e5427f850500c206743a483bf0ab2531c6a44dd98a2614a26a4c1d3028201840d080eb23ea376410686dd255a1de47d985290a26114470c4ad79f2a) (ReplayFast.packedGroup 6 0xa4c2d9939f1d6916ce6568ebf0b6608d2268c1cf2c4a1344294962c8d7f355475744d18d7e3ac42688eaf069e1f22268c0d10d7e3ac48ce8ea900da049c751808f26424b1c91c92bd2c66134475a8441002e09dc9818ead2bfa0c62b19c1271d46023c8ce8ea900da4b1c95e8eb71d7a13548088eb48d7f009c01681cf0d7e58c6073852901ca58b675c84cf1d791afe0938ea303b20e6c8ce8ea900da04a401995ef1d5608bc35f55ef856a4e64157519dabde46722dfc5bd0b7e185ab14c1cf1ab1589e0198286a33b00cc142415382a646743fe56258aae3af2b11c1571d41587e01b9603846a507626a8ebca53f076c035852902ca4a7c9d0868f255a4a240a6800d258d4e86294937aa53f076c03585290006001494f52f180da3aac048868f0eae4b5675881db1d420764b015287839e055a838c2ef2c61061614981848e2f0fe422087550d32010c65c8ea50e2e3aa439993031d591c5e02183f908821d5434c92bd00de147438b8ead01e64dec95d83531ae21f24b038eaa8e2f010c65c87171d4932e6078817126f51cce68e8dbd021e073c6568ea90e660a447578ea725e20f8c43bc2db05ae32e2399cea91d5e45f497882ef056e4b5475545b985e20c5415b831920e210f465684d31d6e31ec3a692d319b21ccc2dc88771d561a4c04082a306ea0e940bf8eb11d4650741ac487789a63adc63d87550d320e5429482cb1ae209041678ea72ac201041d480831d624a1c75081db01011cce98e82871d5608a4986467fa1ae11120e7c67f1d7214a40e78eb510ee3aa475e81ed03de07a40f18ea11d623a8c752833f274236f40b286fd0b6e3afc34a8732a743073c75a93a110ee3aa433f8eb91d7a07bc75881ed1d420cfc0f18ea503d24a64294856102ce33d406680df077e0f0418c8eaca743118475d47339a1e1154759452981ea03e49d041cfac4619fc75c88771d52073c2948ebb2c5a3a9407c8ebd03de07a47588ea325320cfc04795d102ca1b0e6de84771d7d14a633f8eb910ee3aa428985291d4a34740ee81e11b7a3a8c75880f50cd114a6289867f1d7215840b3961f0d861ccc294467f8cfe3afab0fc16710ee3aa40a896272c3d19fe33f84751b7919feb1496231d7e19fc23896248cff21dc75496330cfe3a8c0f48ebcac6721dc754833f01be1b0491c963305220a4c7538ead1aca0b2ca178eaaac6721dc754833f039e037c35693f7192203cc7538eab1d5a58c61658d64ac57091c15a561f867e3ac2b0cc0f701e64e867528d1d1b7921de43b80df2c323aba43bd61f1d4234747528ebf2c564e8419e88771d4158be2dd8286ac3f3a84b0f8ea52c5b078c75e561f9b7a0594b0f53a1819a037c9d0562b82ce57e2b14ceb12c4f07bc75e48779a3a3a9423b846f08c63aec7598eb502a2467443b56259d764aec0b881df1d49588e75081ed1d795886205850cac330d4cb0c561f81e2073c06f80692c3e0cf4a218d711d4e3aacb0392ad00f5587e6de80f1039e3af40f48ea32532023cae8561d9ae20244755467985960c520a5c2411d56024411c82f91d7a07bc37d8ea71d423af4114802f0052008407284cf09a63ae475b814b230236f20a5c3fd00de010463d80810e9a052c33c561ba4c21102b0cc28500664d8a9dfc3fb0915347675f84631a3a3ad29bac1db00d60cfc9ba92c726024b64009827aa6eb003400793be8ddb0bc41798ea91d6208bc19f827b0dda4dd2b05c3c10eae1b649908189067a0d4c6c28c931d420dd475181652ba23b14089960aac2f074c0ea8ea106b63ac2a97c1292a5d48fe91f8082ac2b059482a56139d72584622d8ebeac1f01c408380e4ac1b0dd4b05c19d032558260ea8756ac0f0244963528785223abc1a98ea8880b101494356059d5e0d4c7505603a72e3a8ab00c5f11d59346e08292ab1b7a0a5413fc0412bed090e13f8243048208e41718391070a346c120839104860e2c01981cd032957f61e88eaea0ab05747504d5388c63afa68ed5fd1d42347482a8eac9a3b11bc7598d5319f61d4c91c81811d4e347417896009a3b3aa4115827b1d5e0cfc1f18d1d1d6157f681c810503be17c47569183003a57f40719601a51a57fe1f18eaeabfb01c46d48cc31d521c4475555fb8be23ae26a9c4771d76144c6a98ea0abf311dc75d55f781ea020aaf7c3531d5d539e26994e6abd70d3475752b181224ac2af4c33d2bcb3aac9368ea2a6070a4c75f8dbd20ab17c481cc4751d71397607d8293273d34ce001800f20a91f260e78d588e233afc2378eb308c63ad41fc87c908de3acc048806d0f7e0fe419e81551d4a3abc6998eb108ea110472e8eb88dcf1b9c1e081d50e212ee62b0901a96f724e4499c5e312ed22ae2ef89328e1b1c344554b6f96de2dec1d18bb896df0e841cf8b6e95632ac41d0839f16e1389e81c8e2702d23e3278bc16902de05c478b4ec581e24c0a4a6c391129937866f081631bf93b0676082bd05723b12760cec105763e723adc49f0eb505460e9851302a1577608a95d0ab870244ae85391804202ea669ccd321ae00542225083a10642dc1488e7a929b0e2c0f3838484173bf41058dd49297252c4a64a7da72238da4d1cb251592096c5cf490d921a29f410181fb134529f653e81f913512436494892503fe2432a05ca45146229fa2b2c20328161592950c5472541))) (q (ReplayFast.packedGroup 6 0xbc41078da9109a025c3498ea3010205fc45b467985ee3adc75a8eb90cf219fe4598ea88cf313446de8c7b0e9a4b4c117808125aa4c34179936a85ef3ad475c84d11b7a14a41218069002e073c04d8da91d520bdc2dc8eab06320bcc75892d52c0e4b643df833d067e41522dcc1cf275e330a17bc243039e026c6d48ea905ee3ad22d9c4d11b7a14a40348eaf07a23ac496a833f0b66581a17bc4d11b7a14a40348017039e0bdc1488ea71d5e0f8c1e88ea51d62075433c8eab25e2581c95e92d908821efc004833d2c2a4dea17bc4d11b7a14a49cf42779ae24944175427385ee3a92121c0e304ee0c5407184d11b7a01a400b81cf056e16e43328319059e0b6c7558ea7012208b41488ea91d5e45f41e88ea5039a3ac407881d504e64c84a1c8c8d0e02090c3e3867e8b73038c18c8cad0b7109de13b8eb709a63af22dccd431d5d09de75a84d11b7a2e0475c852911961a1413b8ea91d7e12142dc84d69703038c06e80d7039e31f475e474b8e963ac25b9d6151d49060e65c81828ed34804143474b87ae3a92388c057230113462688ebe8d873ab4753867985de19e235ad30506290fae1f5819289a313442318eb489a311d475c85291a3a3a940bd8ea12bf200460e981670a2613440088cd289a3059c268467f83263a8a268c1d30a2619fa1d9cebf2c3e58ba139ceaf09a23ab417883b32c2e03c419e807506a609cc7508eb92b864a640638ebc89a30244b0b80f100d2073cb058eae87d70dd46c243b382ca581217bceaf04e70cf41a9834d1d424a7c75841979d560754b034183abfe3a920bdc017250d04be1fe961a802f3af40978769032e005c75187111d6a05ec750801f004e060c75680c71d7209cc75287ab236236f2139c12f1d7a060c756819702f63a845c08ea90ed20faa0c1c7111d6a2e047548ebd025e1da40cb817b1d42009c01693030306074c7528d1d16e636f472e8eb8832f3af43888eb502f63a840e785131d76065c29487691d72038ca0941978e223ad40bd8ea10a263aec5c08ea91d7a009c016827303a6076c7528eb11a3a15b46de819716e63ae472e8ead25da0f5c9c4419781c6065a139cb811d523464758827305e60bdc7568eab012208bc981874a84e7324c0bd8ea117023aa42688eaf067a346475887111d6a144c75d80171d4601ac0e7872525a6321413986c31d5a0f4493683b31d560dd435a82b706251b0e14986c2990b2e0475480171d4605ec750806b00664ac43a58eab04560e0c642926d1d4e4b6c15b83bf24523ab268cc17b1d422e04754833f09a304bc5c08ea90e223ad40bd8ea100d61344649cebd004e00b40e780931d6e134c6a04b819d7a2e0407181cf0aad2e0600b8ea3025a00d400f8027005a00cc6568285050e4e1c2da8ebe93df134c8c34769804e00b40e780e70a5203942678eb88ddb0e0ca3243eba6ea3ac475783d12519060e6cf89ef088904be0e78d32802f04bc754817b1d42075c00b81831d5a586469f83eb1b7a0cfc8ce8eb08307005c07187111d6a04bc754817b1d42073c17782f31d563ac4376833f0a260fac75e8ebb0a52504c75c401783061c4475a812f1d5205ec75081d7011e01ac99086b124721d541f587691d5a4c0c69f82771b7a005c003844502924a423b4c17b1d4204bc75483eb1d5e0cfc7588769039e34e21f5c7111d6a05ec75081d7011e01ac3588755264248e409783eb1d511da63888eb5025e3aa40bd8ea103ae023c035833d0306134699086b124721d541f5c27b002e11020c1c027005a073cb18412f806604bc0c196190ed23ab20c1c12f0066060c17a82f905e23aac7588ead09a2324a0c1d627025f00cc09782f92bd60a12097c17b02f204bc0198ebf030614a4b0c8eb91d5a323417884751a960cb41b08dbd07c603c475241839d7e16d401a801f004e00b40198cad03063ab45c08c8c83073ac46a98c931d56060c1ba946483071c4475a817b1d42023c0eb81132602144c75d8ebd00d64c840c4872524d2360c1d381831d4a0efc0ce83ea99271c4475a817b1d42023c0eb81132602144c75d8ebd00d64c840c4872524d234641bc8c93033a360c1df83eb1d49354e01981cf067a0a14699c0e32c491c466a98dbd0e220cf40bd8ea1004e00b481c8ea9067e3ac47578d330186074c0eb81451d7a3a9475184d507a649b497c8eab1d5a08bc149827724d61a3c0434d3382f63a8438890391d523abc19f8eb11aa636f419e81cf233a34cc7568d3987a20eea699cd531b7a58641498d331a71467617982f71d5a3aacb0c8293256140e681c85bb1d7d40e601a96028e23507438847338526061400382748e23584cb00817b1d4201ac38882f105e60bbc7548eb11d56076c04885b3258e14a4b09471182f63a840898027005a073c072960f01ce042c6de8ea502ca074c0a695d10b6e000c34a937a8b674b64a1744d1867a0a220bdc5b309a2049c751808f02f63ab417782f11d563aa481c87111b7a3aa403687250a5203c475c87331d4940e60938ea309a205ec75682f31d620bbc755837905e23aa411792d3054905ee0bd8ea91d5e0d4cb14417ba60605ea6aad6111d6905eeb0c817a9a7f17c481c8ebe82f716cc0938ea3011e073c69f817a8b67134407181271d4604ac0948035004e00b406181d103b23a947588d1d25f20be46de8ead1d52) (q (ReplayFast.packedGroup 6 0x20407384d11b7a01a4948800500825744753833d02fd0026048808f1d561bb47514007800e3a9c11580091aae001c75384d11b7a0104004817b1d420204073807f02ca3a94afb92aa800f00240bd8ea10102032c2688dbd002e00340b28ea52556003c347820f1d66001c37892d90eaa021c04880931d56478c75b408789a236f4040817b1d42059475292ab041e3acc95d80e700d24b1c0a384531d6a3374afb4007801202040bd8ea109a236f400681651d4a4aac007868f000e000c75783d3257609d419e938f1d7d001e2688dbd000e57da007c00309a236f40bd8ea1001a3abc0b28ea507a6002404080e700d249ac0078757028a075c6488ea31d560e0c673400f8122023c0078eab1d46504413a400d8012000c0bd8ea10102039c2688dbd00d232ac0c28ead001a0efc043868f0d2a1a5c06286df0e263a9418581d31d8a08342ee87570a92023c41140878012021a062c3d31d5d00360c28ead0012000c062800d010205ec75081d31d4a065e2f892aa810f020407384d1010e36f2006c009001a0202062c17b1d42020407384d11b7a024404780c51d563a8ca089242830b0024001817b1d42020407384d11b7a042c75281d324863abc19e83d10222024404795e4822305ec750808102163a940e9800d81ce13446de806927190026001817b1d42020407384d11b7a01a414982911d5a3afc7538eaf02160f44752816503a604443ab92c70d1e4af4687800d1d66002496184551d6904460bd8ea10102042c75281d309a236f40b28091011e57a40c2400d8102039c268937b1b79000e0bd8ea10102039c2688dbd00d23ac40ed80031d5a042c7528165001a3aa419f8d071d7e065c753400d80063ab40068eb109a236f49288ea7008202040bd8ea102163a940b2810f1d72076c07380691ae23aacb0392ad2741000e00684d11b7a000c14a8293054a3a9c11c8ea88007020407384d11b7a01a40bd8ea11d62076c00192c725b21d5c34781111d520cfc3994111801a13446de811100823a9c0bfc2390102033c1424111801a05ec7508eb103b613446de80690102039c00187570d1e033c00b81cf25225854752944302223a9a001c00d1d6205ec7508081019e032c00b80910126000c0078eab1d6e05fc753823b11a23acc15282430d1e49ac17a94431d510bd619f8274854b020406784d11b7a0a4c1428ea88487020407384d11b7a005c0e7820f00fe4aac5b9417f801a05ec7508eb109a236f414a817f1d520cfc41d417fac3a0036758817f001a3aa20a6c56d13dd044668d8080801b04440068003067a05ec75081db0102039c2688dbd029a3ab40858ea502ca49049bd414d8222023c751800d067a05ec75081db010213446de8017039e17c49558ea502ca0f040a68d170d8206740c483ea82230cf40bd8ea103b6020407380cf09a236f40348757258e1a3c36c92bd254a0a9412181111d5a3acc10782951d7e3a9c9c98cbd1d690a960bd8ea103b6020407384d11b7a01a400b81cf1d724aac0878ea51d5a1bf41e08d831d465834762411182f63a840ed84d11b7a01a404080e70eae1a3c06580c9002e32b426c82431d5a0444757834906aa09cc68d8ea684e708e42024243810213446de810b04e505fe19e817b1d423ac40ed808101ce13446de806902fe1ab468382931d4e3afc7568197830a1d5cae8868f000a4dea0c2c08102f63a8407384d11b7a02440068eab029a509c2db8eb30d2a343a0bfc33d02f63a8475881db0102039c2688dbd2576059475292ab02163ab4149817f1d66114c75a81970006003c6a6818482ff010c107889f0d1e003c9358274810302040bf8eb8841f010cafb418383a63a92040c0811aa9051619e8017039e051482a4147802e073c0a39622810313446de808103063aa41499619273d065e0348757258e227c66f868f25b2001c043814904e9060e04095fb030602042688dbd032e3afc757845b08e2119c75a8ebb0e2e3aca0cbc2f51d56024417c8eb12c3213446de8ebf08b6119c75a8eb30086020c44f868f03aa04bc75e8ea51d6e15c44f7418380ea0204b0c84d11b7a01a40e7817f1d724a0475b8093032e3ad40c183fd052a3a9c7578d2f28860d4c7588ea103b64b020cbc17f2c25060e0bf8eb900ea073c75e84cf10a603920bfc08105fa5802040cead1d7e02040bf8ea905e216ec1d9417f9d5a060c755817f1d7214a42688dbd00d2083c04892c725b250bc9908701045e065c17982a507463ac2107ceaf1d5a341496a419781224c8438086b4830713446de818305221b0a0c1cead010201dc0e78183283a330a0c1c17f1d723ab40408077039e3aac96792d90306214ca0e80e483073aac048852909a236f403482f325aa4b1a0bfcead1d7e116c040cebf1d6a02040bf84671d660fe42688dbd08ce3acc02184711d7611043aa8699030505fe33f8eb51d7e02042338eb307f213446de8069088205fc95e86bf041e0c647588ea505de03c40cb420f810213446de81cf195a0a4418988771d4d05fe6c087db045e3a9c8388eaa8103090c75a81cf1d720bdc75b817f1d56330c2dc80731d4213446de808103a6076c3a5417f9d6a13446de8eb905ee3adc63d8753247219e40bf8ea9285e16cc040833d0f923a820bfc679053a3ad42688dbd1d720bdc75b8c7b0e9a336412181cf00ea) (ReplayFast.packedGroup 6 0x219e03a8866804b00c4012467f837e19fa342c1b90d0907960f2922e99bb040c9104cdb87264f02669c3952ac1332e30e8dae876f18b41db4cb58c4e47124c5d4d9131532b60b19570804b00740124cab8a8e401a63dc32b2a992d96200962096c70e3caad4b5f8c3218745ab4b5b81fe50625aac05f23d12d2e07594788ef3075c3bc42bb85763a3a5a1c06b03b64c8259bc1e725390f661e683d90ccd2cbe3038d62958314b4336857894a704f409d93e092970be41454949929207ec10189f89293533c4b7478f8a4a1e3c8fd488f8ac6482c29b47ad8df20e02063cb4b018e252c5b240c78f5a031c5ad854116a91eb63d6888f16c61984aea488f818e2d6c5978c7b166e2d7c423820312911eb60638b5b0f5a2d0c26d85db0a8e14bc529888f0c95294e63d8b370ba6294c5af83071397186c9114889873a22223d6c9cb0f5a2d7c30d945914a6031c5ad8c7b166e4d5c5aa917112921504a848ac09927324c04f47ad88561eb24e5c9cb0ba610aca00861126ad272e4e58b5f18f62cdc0638b5b03fe15244238b2f965e2d2a649c5e926ed324618394a098f7324463d8b6499234c545b14c8587361b1a63dcb4b1297188c0638b5b0a3e2d542a08c7b168618dc56d87b109b21e048a38485237e252a63dc0c716b62d542a084db018e2d6c5a5851f15b5110e0a484429727120c6678480965f031c5ad852112912b7e2e8922488870e8c191844292af07fc48a48d18502092a063c0c711a1252e5af94592b9d223e3168b6291130c8c36348878c4e0e7c31d93b50cd522162968508910719c41cb92550305095e2a2817d1725031e30c86771d221ec41cd8883110e2cbc1cf8b370ce2095c10c800928de0e5c10c8889110a175c2ee85db15822d0c18680b70bea031c0e442578c32095c56f8792910f220c4448b631d220e6c33b934d0c3219544438b3729460ca4447868116e6516456092791cce4e62447c3290726223c5aa48878c32220c32a8adf28dd220e32b86770f6e1a2474889570be61eec39f8883110e252c59b83c914aa1db463d854316a931ee07c8b298ab2137a4a5c6570cee1edc3448e9112ae17cc26c867112963dc24abc39b12ae2cdc3388a5318f6252e10c894a911f05145a5488991122d0c2ed888f0cda2d943108b550a861ffa444c88f0cda2d943108671166e222452983070c721edc3dd86890e7e17cc26c951d111e19c459b8a53060e19b45b28621190a4cd44478671166e294c183866d16ca188431c88890f6e1a242f9849d0ab2220c4438b28990b223c3388b3714a60c1c3368b650c421a1a594c0f919da2952444c88f0cda2d942ee8ac128b218843388b370cb62214444936914a60c1c31c87bb0e7e47f431d8b29165e2d8c194858924f251ec8a5488f8a56223c468cb65062e2d8a447c949111e2cdc9258c8504ae3244468862128b24c8a648cc7d299a2b02642c88f166e492c4a5c94b139531f62ee946a911f483ca258c8516ca188431c87b70f761a2439f914929b62b0459783910caa223c6428b650c4218e43db8689289631f2642cb63241e512c316864b0b9a294ca2c8307017d31f64ab85f298f70bf418083f1072a2b025c0c5e91bd52dce2ee868095bf175c2ee91a1158127be291945a92af0c1c529494b8a8a2d52468c5231695095e4e5865528aa095c597817d16a9232eab19322916f1774abb48b38146152c8b082c8913f07041ef82208df3024437c42bf857e3b047614877821608922dcc1490b71214e2a4949a90770d841b182f90ed1208e8108fad02ca39423e4c54709b633aa3e3c3a315bd1d4e12c86b28d4b012420b86a5014d1ace30e86b30cb21df438f87528f7f178412d879723e21d4e19a85988e970e7c997433fa0ae41ec19f8f9e8e6705940b38dd08e2f074c10347138572164c8e4936e897b0c8425e46fd9d06128474046f19d923f4215fc09d1d823e6c15f8fb48ddb033c69246c58ce236d2361c49329de11ea360c0e126111afe02f805b03951ad60498cda8447032406982228d5b16a42c594868d2f04840ca469380b253ca342c12103ba065233fc0ff0cf3016405d45b9826a05d436288288b6716cc2dc8e250522407a2dcc295051e388a2d9d0151c420a4c80945298f2e47c49a8859889f318748b944d1a1323a7c14890ca898b53ec42683a9024e4c741b343eb83f2332a1e0c54b0cb10ece1cc81c686bf152c8e143558bb23ce2185c4c9098a100c24342f7990e429a17ad3f507090ae601a8023027d0a9604d84d325d1001e0038efd1dce0ae477a42758cc219941f6427389ce1322121c5f121f9083e0f49206839f0ca4adb41979cee065c790816f1c01065e0b481631bc90616303861506c1060e3388397234d05fe03a827282f73e04713414b863e57120a3c5e70b5d051627891888223464ca5f40c583de1552043c5e9013d020608180b880ff17a4a8040178c2618141af400f896a13e2006c94b07420e8c4ab4009872e0fc2003c00721a20af483c4007857e0aec83440038006001c75480092bd605ec750808101ce033c2688dbd050a0a2c90e8ea7052a3ab475f810f021616ec75c8ea51d6a052c3d54009800e3aa4001817b1d4213446de800902ca3abc752834d196900260bd8ea1001a060c00180071d5200240888ead032e0202006c003000e3aa4004817b1d42)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x674406c0db01960c5403a8071004e006c01482650e7204fc3f0cf4d1bc60a447a347398602215a188ce4520b6428414a8e54846357b4295823110190c1609f9552846300ac00d807300e2065c013817b043204fa015c23106224bac015415380e601c415f81651b8500ae713802a823301cc0388e6b01131ce47ac402b8056215403880891c92237c9d78e6a8113022442a8293275e3be2044c02b0fc2215406d8075279a417c94688df214900ae3f0885501b636f4713928d00563be4149829511ad00ae06d8dbd10aa389c946807500e601c40158dff00cf37ec1478df88057036c6de885501b2389c789928d019608740df81b9033a1f84420807500e2019c0158e4f1c22371446b8305011e075c96680888057036c6de885501b2389c789928d019608740dc8311046201dc0388f21051e3994709851300560cf41b885d111b100ae08c81d700e201dc732885502a600ac7224f2181b636f442a8e27251a210403883071c793c4e3f0885501b601cc0388e391e424a34789828f27b53c860b7816905223c6278fc16f02d23c7a789c07300e24f4a713c029003609ac1888f13046136f618887e1046201cc03880291e563c846de8e269e574ebc3f0885500ea01cc0388f238b663df40b8816709560a3c6fd4f219b223c4e2e983729c4b38947c5816920593be63f0885500ea3be40b490750522429277cc07500e63e74751c2911f551fee6e18ef102d20afa188c02900361fec42a807500e2032c06d831104ca396a71dd1bd0a5a4ffa53ec07500e2226e80e8e370522409a3fdc07500e2215406d80cb06321f84118884100e60c1c71d83730ff629f444d8f7c8ff7514c06c80cb044a1fec10e4e3b90aa01d403880db01960c649d38e5a8fc33a8c3f08ea3100f0c5c40349038bce45ba42ace3b109e240c2e888549d470dcc1184e3b909e01dc03a85c49c4f01cc0388f171bee058c6ed437b873a56d41bd4903aa6608c246fc07500e20a541478e569173175472d48a58f2e47c419a943e91333a8c7e74891863e389a446c399016e17a417647fb8732179ca5942318462201c11881430ff614ac03a8073111a1fbca8691d08613177c3ff42318612210403980710462222c43581971f0204c479788b91122229444688de912301d4039950d1205223642080db01b20cf41d083bb1df108c60398071046205ec435c52b028508c606d80d9019601d403982250a5621ac19e83bb111a08c47e2488d81b60364435833d0776210403980711c760e840b48fc090d70364065821d00e601c4112852b032e06e40e0813103e62104789886b0c423cbc4469231063a226429188909e2701cc0f9807506ba47441cd950d0c423c4c29188d89e273da44204ef980e63be47e0851322050c2603a807306122cbcaf0952323a13be603b807500e63be2461c62d0c9d226e29681428613230c2e8889b1082036c06c83bb01960c641d0807700ea01c486e90ff1ce242a41838309273d3be67a08fca9a2309ac71f48c39a22050a420c8c31e263be406d80cb00ea01c442083192a313c4e06d80cb003600a42e78841063209ac77c8f0780ea01c471f4ef982863be41b94efd852a395a77cc31711853bd63128a6086470c8c1908b249ddf41ac32490749dbb179421a93fc9db3174c217852f2466192a769c6070a5e4832765d4970a062d52764c58b2426109c2d74ec3a5c64bea412cec310493b1604b94729d873b740d4819f1da50bee7f490531e260bec7b94ec1a0a6158489f4419894e01241fc8cbd245a106275fcf07225e128c892440f811a024c76c42f589a6103a0e7c1cf05ea481a75ed03b1e0606848024ebb87220e12054c4a109be49d40544eb9812202340498eee9d6f14ac2874eb5a2961432759c3f91ab53abe28990f09d47448428991229ab701bc96046f19d921bc47578eca8b7b356c23185bc9ab7356c02a9181019e4c4c11c8ea29d5f129c7ee4ea39d4609aa2dec0552302033c9898eaf047216f47954eb18bd209ca542d0e10a263ee2520ca4106062a12757c055047210bc1354ead80aa09aa755c58103c615e2754c05b04d53a9e2a395289cdf39bc2f88e989d4b05a48124ad795ae075c0e981db1fe12b5e56b81d103b23e3a56bcad71ee90bd617a838c9d47173ca15481d903a18da750c38f07093a3e1da91009d070c4c8724e81816e17a4a434c19983231d273bc4fd027d397677c8611264932be30d8cae86171994185437d8d761e041be85ff22b1389e31293ee9bcf136c2f94de58b9e42fa6ebd07f21ce0a3c8594dd19bce05a47914dbd9e2e05b46d7c1671bad202e1e2880b0ced367e016813e9b0b17642ed8bc49b0717643a94d818afa077c40c4d6384b212f24e7c18505f22cba407c80f073e0e8c4e745538a8a06cc36986d123961dfc2a94819903208742be4d57978615244f04d5583fe536a6a9cf432bc63e5a6a6c613107535062ec8a8c84a303b41284d3f816a04fa69cc2b505c534ce2ec89769a5f518417149499292304c50f81f9132134960cf94da9a3b0e8c9974d1b874647925a5c1d11695131619684c4802303e4008415182ce054268cc397278d345e1cb948a9a1f17948a74af98b2a2be2109c59504251676295859c8d9b07643664d05893e4efa676c671249533ae932923c8937025424d4cdf81d23eca463c4cb118d) (ReplayFast.packedGroup 6 0x3a1656d857e9cfb15142a58c289c4f389c0254e558b1a0a1c00b4e4f99a2130a722c9f703f207fc4c74e3985e23dda717d1c9292d38b620f881e9c57177c4714269806e008c1344769830a1da2389c7131e51292e6008a4a85ef0ca41d4809f29f62134a5282f69c4f022c6754e218e722152709c4310906014c2874e11a6da11f26f2c3af076203926f1c0b5290d373e308886b0a1137361728ea905d11d263a485089b9718842a091b891af1f6c46b80e49b8b04840cc4dc38c2a206c6dfc4311fbd22ce2f188b29b7b322c92f863a9b3b176cae54d6d87fa356a694d39706cd171e14085c69a2304ec45c4d018bb64a8267ac3ad01c913fe10c86710c423a442c0839b09b2333417e84fe86fb0e8c8f2817d06fa1f4a66dc399016e0722666c67104320022661c5d928d5218e10c87e510c633b25dfcfcd1cfa059481f4b6385d246447544b55a94a0d9a2cbc61b0b2d2cde2a487fe8b7307ec29085b895b70344070821c94fb143c0e6805d24c5294e28484fd028523fe25588ff203205a47c348ff89563882478cd6d07dd23be477816902ce38bc715849f1c6123be47781651d0a3a5424f8e9291df41048fb90448037006c6e7849f094e37320a1c14303952366a7e8829049a04c446c48df8a822b6a46cd2592a062232182c39906091abe35782e4840b00f410248d784361602002c0051d9522e60028eb4911700147624883800a2d52439c00516c521ae0028a5290d3001459b4863800a220a152c0050549218600293e090af00149404405800a101242ac005270d21460028f82909f00144774841800a55ca41cc0052b9920d60028cda906300149d44827800a433a40fc0052a21206e0028bbe902f0014a574813800a5412406c0052ab5201e0029174900b00149a147f3800a4d3a3f7c00519851fae002929c8fcf00146ce47dd800a3402072c00501c91f6e00291568073001401c4739800a452a399c1ff27d11bf60fc83c889c707e409a88f086ab17a4a6443058bd202dc17542ad80b214320a1d5b9039903760ee81b90439036600280950072452c27140758cfe06fc09f812523dd01ce085946880e30a04923402b821e36a2014d52f02ad006e37e8dca800b001400d88070285009e2898e2c803721ac0a1802b0036009c014813f27be33b2014c14310d6143c002802901ba03642338557158100a6002886b005619bc325862d0c0e050c014945300ea01cc03880270036141c284813f072e52cc10c8db9109e396c53e8cb300021ccc768402980560014337802884630fe43ed420d863e054e09893ee82330e5c3388219280a0fc2002c00510a1036e2ef95ca819719c41cb92d080ef425474d8291218d001600281428053006c014820d04c9001601586710ab2036c065807500e601c400d80290462001408c8077062a09940a987e70fd61f741808253043200247ce8e3d0b660e6c1d48d2925fe1fca0a9c00500ee054c182883082a7054c09882ad102e206c47d9553104d0ab609880290036099406d80cb062a00ac10c852b06a9054e06d80cb062a0c14014801b04ca009c40b813f1036094c42040778056514c8d0802b0ce204640a9820d072a001406c807700ea01cc03885d70bce0ab41f182cf05ba213439c81c9285214ac283858108ce29f400090971da24ecc78547399062209c79c881a855b00ac3388119041a0c14156435580ea01c42d980731efa12ac79f828f1c710c1601580dd01b214ac2ab8cec855b179c03a80711cb6175431885e9005603640658027003602ec1718f4b29190836015839528a6006c014883882a70464015867128a601d4038801b005208341ca86670bce054c688420d81b6032c03a8071003600a418a82651c7d054eaf0807700ea01c416d90832bae175208cc231000a207c015821900e601c41b787ef0a5605ea002c11906de0ab4002880510260d543f54005800a04640158153055a006c013819d027e01cc0388305041a210478c8ddd07c6059479b4305826a031a106c01b00560674a2980cb041a1aa405d420d8056009c0ce80d900ea01cc0388305041a064c426832907520b3c85388b8841b006c0158027033a04fc00180db00ea01c401494fb056a083417143058056514c8d0420d87c60832156c01b004e0674182420d8fa20a446df41538036009c0ce813f0052554c135411982320014014801b0056514ca66826a8233067411881190fde06740398071004e006c09f852b032d0466783807100ea00ac039802700360d741eb83a9027e3cec40987f30fd6418caa98804800b036c065807500e20c546668e3f199a00140ce811901b6032c18a807300e2009c00d886911fe0c047ce8e3d027e054c409411980e2036c065831500e6046441a820d11f61ce47ce8e3d0fd60584406420d906a01cc038802700360c047ce8e3d027e20140a9c1611081046642b835510c1001603a807101b6032c18a8ccd0232006c0ce80b9046200ac338855928a601cc0148de50cce36d4af383df07960ab42d98ad710c600ac1df807300e2370c15f815301e233d4106800525f904662eb80db01960c540ce8027003600a408c8265027e215442081351026554c79c880490ab006c08c8027033a04fcaa993aa908301d40388f451bba0a4c7a3411981b6032c18a884102621fac44587390a56046429188729083)) (q (ReplayFast.packedGroup 6 0x15142a48c24a0b7186c8ca50559c8a25b2828c23508f54116671847aa087153488d43e987d2326220ec41d102e11f2820ce7b207a05947e444138922104a60fc5230a4a307a5ddd0f7218a0a3c84944978cba012c5dd84969faf07440e9873124561d72533c0a314cd3cb61d189128fa31f446c34ddfa7ba0a449e44d539aa605ac0b28f2c9bbb37741478dde9d13410c74481651fad40fe17c8f76a073162441d502dabc638323e8c82505221f42812c2551165407e2a5951ea0274e5c1ae4fe78b1249e432e85a8918719bc4614fb1a16605a47d64f53a232442c2538f04857b3c0c84082bd21a93a768288e9d02ca3f9a646cc8d25360fc277ecefd27ce392414990749dfb429477e905e81133d4c14980889ea73d4c0b08fb0a00f177449d44978992125a7f8d251243a0fb27efc0cf01be087a7e7d38b043d3f36267857c9f9743ec2f8913c9ed3184c2094f3782922e92790c0e325dd39f608684ec9ad30fd41f7925705e635a2614c307060628ca5f8cedf086a3cda4f6c9ed27f515ee37d857a978b3c8461485411861280e73e8a029783151c2a1854b142127b676f84350bca56cca43805b11724da405c80d10206121c8df49e393c615145e5439d873a152c7b449b7936e152c2a189b8936f26dc2a28af293c327842a5854313c927865e0854513c11bf637e8bf10a8a27b24f4cbc50a9627a26cbc4291b2d27fe2a2854313fd3c4e4d485451539218693e886110a93496446830505de58aa5d4c5db17152e46ad58d25267d274678989d10a86274a5bfccd109812a6e4ea854517292a0e6458b6c8ec710543b149c3a96e532a4b7c099012a4cca4aacfed135d23669fd843526d2098c45c46fd8a96150c4f846878a8e1ffa2fccc570a8a286a1cec9c30a8627121b6ccd108f5084e1c8832f055246944a6869682ef05dc10989550a462e42109c625042625bc31c87af22a64c42109c1770c4a147431a8f0b0c721ec48f8851d06da031c414813102c6143c0cb846f1f9105de1098a6316fe25540bb8acf1fbe031a1bdc3070c7505de109895514c62dfc31e87bb0e7e1ee434587b123e20dec4ed81f90dfa05dc063437b818e084c31e934d0c320dec9aa8b8b1b3a2e6a1bdc21314c62ea44448f388427084c4b7892d0c4a18dc3d787210f6247c446c80c684272a0c10986250c6e1ebc39087b123e2031c41f88d9135d084e2fc8a830c4a18dc3dd873f0f5e1c843d886bb23e2031c10994fd06f61a1ca5f839c86f728fc1bd8a748427189431b87b123e2031c10985f91f96027a109c5f90c4a18dc3d891f1018e084c55494bf163117e606386250c6e1ec48f894fd049a17e47e688288bf3189431b87b123e22a0c3d787210bf223661d086868bf32a0c31286370f6247c43dd873f11b218d41b8942d152255a42a38a9b0bf22a92541c6250c6e1ec48f88a831f9e2bb4a5f80c69f9f189431b87b123e23fc47e780c69fe32a0c31286370f6247c460b80c71fdb0964a7e4177826a05dc19d4fdf8c7a1eec39f87b70dea0bfc4328253053605aca874177852a05da573c1fb15cd1a1e31294fd0d0e0a3c1a04ae386022b8a7e8d25900e7223403983049f9f53f4414824d1f9b04c4aed4fcb90523f1609895529f6b0baca6182ec8abf157c9f44fb3827a04ec42848278526437203fd09f104e01fa518ca312816095455a4f9faa4e1e4a404c54710113e6eaf7838c9b2f139c43a86631b2e539ca234f8b8e720aa49ce418ba6c63564094818a9e973d2c4fe491992325374a338c0e832300b40c84f838c3a577a15dc0e90575237e28f88de99ff03e467f47ab81e21eaa403c425100d162e33891d280e3164403844258b161092207c08f081d17de27d85f69a173e0c94a4cf183a2342c0e9922b19e13e0e00f94550cbe195402880530285223e2a0888e8d6b01bc35a46ad8bca1ab20a5c62502953dd607b96088dcf03dc37349f5852650c2420cc431081084e31e87af0e4223ec1098aec911317645d442139276084c5678b0311122b721cec39d15b924664fa89190406286a7b4c54516753d6601180b500c2521a032c0b300c914f629e8a170a86281229ec5450a9630aa1edc53d07b6152c6194d119a2200e26e0c48d1b8127be295836f10c517e62958f0b13dd0b1e2fc82c69e9b198433182e486370b6418d4f0ba6c62f4427e850884af13c412b4c279e16152c6134f4b8a8227fa7a3c9ab0a962a324ebcb870a96275a7a1c5410a92284a5c7c6230c4a2e3a69fc4290bd247bc91b84fb09fa34fca434f419232152c4bb4f3b9f8205a47384dc7885213225bec43100be143a406c13f0072107c45c4191872200d400f8841101a0a9c0c880e48fa31f445be8dc71fd93cde308956b10a11fce3f985490a962e12753cea7151615244d24f2b979a148c4ae47f393a2151c4ea43db8a7a287a1c5ca910a9626ba055c399031e20d40e5838b038e02ac2ba83db27121fca790c5430a8e31622bfc6fb0afd3c4e2a5854517053c2e50985431401309e2a28c269e0f2f742a38bc49df305e404e8c989dbb086404f4425884a5002749d31d1d253b4602d805f03993b2e338916c9d8b0fbc2be87dd0b013ad62d686110a0d3956a008edd10771814309860b0c2220ec08f815701be07ac72a4e93850e0bc41724e9185e23592671c0cf01c613b21e5c3cb19c5) (q (ReplayFast.packedGroup 6 0x142c33c8cd2898b13148ff48d7865253ec87d89be8d0b1a148ff4017802e16ba45dc42f229202e431e87b102961a141ed88d71176179c48985b09177238c45d48d7885e18f43d8868507ba0f9446b81470c16220246bc0b90c7a1ec434283dd07b6052c9ca88bb065253ec878803303291a162179149029627ec1c7868511ad27ee21780b9098a179c1ca82ed05ca051c308860b0c0a58ac06786792bb1131630c84c52a4e355c7538517136d1a16217914906520e3ca7d90fb272e0d9c30386050b5e19841f886850a1926fea5283c706cd244e2f38017028d235e194884d263a27ea262c4ad0f2502e60a586710172147426283ab075a10bcaa9921110ea452430386110c2a13f44df44c581721474338814b085e484443a86070c2218540a384c5046e4e5499488d70aae0bc4ae483e31f79131621788750c22051c25686070172554c09891490296131431087ff073a3f4c48940b98ce2052c217852b2aa6484443a91490c0e184430a84fd01720eac1d689bf827e008400e94eb0fb60f4c7de40b9885e21d430881470a5619c40a580b9046e4e5499488d70aae0bc4ae483e3164d02e621788750c22051c27e86070ce214acaa980b92292052c262813f00420acc4df4ef19ace007c83445ab828e11ac2d54de7828e1634ab644c58ce20e3ca7d84c507e208540ca4c7f803e04f40a14b8b80960f4435348e386520e3c1d4884d190e27ea45dd5690c4247cc45d4017992e005a45dc8bb11c515fe338857e91a30cac46849bf8c423bc44db87ff11c7558c4df8aef2b8e24ea45dd56315de178ca9c8a908a2f094ca3a443b88d64292106c8e3148d052e0a581770c6a08344f78ba9138651aa055c5e7072e1954055442793861e4a210c54728d50f662198421106902ae8b7952d1dea109c21d80ab05520b941ec8840841b083428b86250c3218e43d887d5117502ae409881f0072141405548bb91761e4a481cde70a8e150457945178296240c28e81770a2e218a481c14b1206179c0bb91a10c16051c2d5846b18fd240e10684ad0c4a18dc3d7876f2ad2225c615897b196a308a44bc543153d0d06233846b0af1083606383410a3a189410691b286832e2c0a580c70c4a18dc3d78721112e179c7c98341120654b42178ef5828e3eccaec48978c4a18dc9a688970c3212b46f3868715e615043ff4de7960e572c57a4c7f8ce23b2c2c58c9b08ce1b221a0c60b0096051c2d5839b08de0d04353930b18fe27326ebc5db1791332e21791489717052c0bb8a638c6a27ba502c5db1409052e21791492202052c5318ba30a4a254a531c62514c610bc0a5851d0c721ec48f880c71716189431c87b123e252fc25689b70ffd298e0a5851d085e45248808ef50c721ec40638a6323e210bc89f8b8b828e1844a98414b885e452488086351996179c0a385b10c22182c3028895227a375c17e863d0f621edc8f8868902962e8c5c5912f1bcd052e31e87b70d121ec48f880c7029644948a3c5db1bcd052e4c8814b143944f653191010c7a1ec406391f11d4e44bca5c4ccba202451c31286370f6244fc8f884ad227a332c80951498b9e55f28a3c4ad0c7a1ec48f88a63018e332c5674dd7a28e0dbc6eb514788ee0dbc71f513f8c4a12b475387fe912f189444b94be9997094ca5f87f3199544f6ab195272ad14406217955310ea04c430881470c4212b431c87b123e244043ff512f8bb64492612cc250f2544960638a05171620fc4bd51238c321e4a890c1e901c944064e8882907392d565aa9398a1fb33b42389444a1f74c74ac450f1a6f20f441c24ac58bbe178456250dd8bbe178451950d18c42309ca7c87fea19f188433b87ff0f6241e4a8f85df1465432e29091faa0f328ec2f18a8c9aaf4f3c6ab4aef8bba176c56a46bf8d7e050c02d907894832bbc52048a38c46228a816c817099123be47786f0962b2c5430b40998132025406480d528492c561258738925324a458a4fa98cfa06041744f2b99c6352a64dc0572306326a732c2cf1999394e82c8e53051e3992577c30715dd0b0690c82c09a8355048168c82929b25340ca46bf8d7e55e2617d43900110ffe1ff8d5a8637016c18d4a898bb630ba3eaca890fa9314e56c944f15a92bbe1808aee975f176c6a04a07975e28642a18a06975f152c2a28c2c92b325647954a95826227b23edc7db0b012566292851f12b118ae5d7862b18a524d62569568925324d449b852315f9249e49485250a3e249a494ca950a4624a2726d01d1f5205947264a898a82151c54450a79a26429c8c04f439892148c4c845f99e8617e285fc5dd0bb628ca60ac5d91829278ea5d94830391241e4838b928d27278c2bc40b98cfe1a4c2c04081a90e016404080b909820344a565013936e55a24fdd013070d278e37d909692b7080c4fd436d86da1302489c9e30a46256c2a28912982b177458749fb83f226ea4b8cc1512e2080c510497192e230544fd502d81be0abc4c94f8fa8ca1712714ce2902e2059c7014e299c5205a47c74df3870a0eec4c9c38503ce469248fc993123d354e6a9902d1be5429e2758580a14b119c2c050a182de39c284bceab043a160283cc143017a0334903507181c653427b4c6151ed141a69dc82e49e773cec88149338bc224ca60ac1fb03f230524c9c99303fe25c282fc66d0c9d34ce2ed8d32984b) (ReplayFast.packedGroup 6 0x20fc5cf48cd8bb22332469c301204923466bc8d9508f523362ed8b3e915714ac33883d303de22862c084e50aad21ee2c888d0901315044ff46fd9da63b62374c65b0a9a16042739597009613949414687886a3952321c5db2551161e31394948b0b199453e40d980b2036229ac3bf1c8901d602c80748a53075c32144218bb2358a0e3c1cd024256920c2c301116504ce0638017038e04cca1686fd030a108434341858cee4d3430c86e917c2418c6ce8a9c8267071c33b87b10f2e18840638185072a005ca1686fd10122a4412c85350b3e14a42c2858712f6233c466804d026646ea404c6770f721e44404827b289d202633b87b10f2e2a949f882590b3e14a420a81310a1a1854624814518b51bf661b8c6b132e136c2928dcb18c113fe61b8c4d0a3e513a0e3c38b0cee1ec435d91f1018e061400b942d0dfa071c5f384ff14e9071e10c8671072a4cfc09895bf038e05e4af9839b199a0b748b7860d11a51bf631a851713dd1ba65e1906315151a1e548906317910e2e0638017285a1a1c79c838b28d51a1e6138621285a1ffa2fdcda11dad145e338937707523994426427b9e86147c2928980841b3b842aa41858a2e061400b820d11f609ec3438a3315ea418c56a94fb02f217ea343c01704f623ec34388e314711a1e00b868729f209ec47d86770f721e443d8879720c60964294859f02621054287851d013e314a343c27b122653e446b45fb95e6368c578427b901209ea27fc79704b214a42cf8131082a3ada13dc8fb04f628cca7c86fc84f723ec2ef827b11ce267213dc5df11f61bf2106c1850cee1edc37a87b10f2e188428b833d0bf6178427f820d148e095443d91670b0a161c18088a1053609ec02193d70dd108362f086770f62186410685e10cee1ec43cb887b2ade1a1c25295948d0f19dca8f87b089ff145c2fd85e109fe145c2fd867713621ec22fdc677269a186455b85df0bf64d2455d45fb956e177c27f8ab70bbe1bf45154517830a19dc3d891f10e06188400b85170d0e53e42fd8017101353e427fc52b09fd17ee481880904a654e43ff85fb1e0d202659f842116b11a1e00b81850a2e19dc3d891f10e061884a7c87ff1e8e2724129953913d217ee426829d116d145e57b893315ee14aca7c84ff12690ebe4bb8a01219630820c2c517002e186445583af030a19dc3d88929147228cc4048a2c875f005c28b88ab0c4219dc3d887af23e21dbc1d7894111f609548b385fb0d0e2cf45908b39238e24fa343c621115619dc3d891f1075e23ec3d7876f0d0e2c94ab78b47128a32d45a74941802e145c45586770f6247c41d789411e722ada4a0c0170a2e22ac33b87b123e20ebc31086871d861f3455d48ab920619dc3d891f1128222ac57b49418cee1ec48f886211266178c3438ec316b253f45cf4933961e151c49945179282005c31a89ef0a2d250631a89ef128219dc3d8801721a223ec4d8c39d2a3d250631a89ef0cee1ec48f8801712820ebc37e49418cee1ebc39086710c6a2af45658af7063e53e449a839704320dbc49c8aff190a0fba49ac8e7137924cea7c946a925323ec106c20d1499244e75390ce92072a8454688e38a8e433a46bd46b1e72549a455cb3f297e2e1a28bc1850cee1ec48f8851711561efc523901f133d22ae490899d145620fc51646fd9e7251ac4d8854b156d145e33b87b123e251ac4eb8f41139220fca8943af8bc22b142ef8fed156d061686e907882970084144414796f624cc455401799961bf400b814702960e6421795431de9052e0a380170c6a052cab7892906260dcc493830104a641aa0a5c1470a2e1bf20a3c6fd002e052c31a842f0a56554c43a9211027a04ec1b986070c2218547de81470b5e321c3308665075e20040c289cf19ce02f44f14801a6b24d842be43af804a20044c991a5075e06e43ed48bb865234a41c340a981de02a241dcfcd0b011bf630c88d70dfa188431c87b110761ffc5e088ba9077147400b814b0c6a175c21785af0c22142c1b9883a8dfb235c28e80170c4218e43db87bb0d121cfc471842f10ea18440a385af0ffe26dc33086fc91c7175c217954510e9235e31e87b111ae238c1ed912291c710bc00b86350296175c25685af06e640e4aec48d7802e18f43dd873f0f6e1a24217852b10ea184431081470b5e12b4330932320261bf64a086fc917730947a546138aaa0314a6a45b18bb6308a262c0e324050f3682c8e531c8502ae1408366802f005c21783cd0bce02ac77a802f012a334a1e6c017029613141d583a9075a184c1e686350b610f3600b814b07560eb41e686138ce208643f285ad8a561f6a262c42f002e18d42629329046e4e5405c85ad0c26027c2d884c5046e005c2179395265202e42d686130a2f027c31084ad0c3224d431b934d0faa56c4aa385171205184e2ab90fc898b005c666809f0c6a13142d8c9292ade256428b8926898b005c66683cda78624d205cc6111f66143200bcccb085e052c00b83a9075622ec1e883cd0172179c0a385b1192e184430586130c0a58ac77840b98296005c1d480b9098922ee217814b002e0ea405c84c50bce0e546f382e48d0b18443058d4c802f02e40a5842f229222ec28e8eb50d0a235c4898017272a19843328d2d07dd235e342842f117614748a480b902960f7446b84c50bce051c18786110b1a)))) (q (q (ReplayFast.packedGroup 6 0x11bc92d804b011626cc3c482790ebe31e4116875d00d61be2015c65f0c16180c9aa85e70b4a51f471580f705d235bc26491ad0996043c23a80e500561c3c4d982f30b96485439740f781ee08bc23a8758845f4d5444e860d24ee17bc4e640f7a6aa179c15b80f70b4a13048d6889d28aa34241178d771afa34846788d751c5b03e4759475f9fae1d7a117c60d24ee17ba07bc89d247611d4025870f136627343af81d101ee485c11788b09c57179c2d280e11c5600d4ab2848703de130423a82a09c57179c2d2947d04c2182ca3d9355101938a60bc939a9c070e6c4204d458bd2205ca3f807e8c5318a41d1884891a7186c46949438a821f0c78e878503e6250a3c5c5210f1516be2d7865d0c2d2dbe5ba89bd16dd2c3e5878efc90a300846a246e190a2500236dc6db0dc137fe7688264955704f439c455383f6154a36dcaab0db6552c5614b1ba72a523a555caab0db62c6a6f3c6191bcd2fe63168bf89bf30aa404f4de78cb2546c3ff4af38c5a2bca6edc31f074256a23fbc7f70e95340e1268132916f04d40fd91cc8f330ca487d88ba8bfb096445b870523961e649a985fd287d2ba68b28d02947728ec57443b78ba20eda055c6150c0e02aa574ca7f06022ba21dbcddb09fa1854308860d0c0e46f4110852f0c96143c330866314a6072c0c68877013e0edc0bf82ec9bb70c5c06980c9044937461b5862f06e51f1e3e38ad09b5f3cb44884da181223aca6b3c06f01264b1a6b1c28f27ed353633084c89a5b3b0c10189ef93de502c599825315d127de33780088a6b27dc29a81fb182134a6331866106261c9c3f782ea9a4b018c02e8fb49a3b431c89a90f913ea3a6a670c16702d238da669c51f29c532b6770855694cb09545324c978ce21cb2642c61d27e5314e29592368adf016c8c78ab305c215ba623d325002d309e24f87c4984b4d8c6ac801f019a46025e0cbc121f13006180830712612f067578fbe961f2c3c5e08c01051e394c2898dfa9803390c2898df89783416414a829327952efe0b793d9177305a478d4ba39e7e3c5c5d18cad02da37da5d1cf171b5e376a5c8c951074225a25bdd09521f20a3c8634b0f961e144c7ce8ea31bfd2d667148bbe8af311ec2bc84d51ab925964b2897c969f3c8c77e4b479eaa397c0b08fb695c72b8c51a830314f12b8e1838ae2967f038c6704b3996723d8a59ed0871cfe0a4485c4b399ba205bc0b18e0295ab073456a81ca964b21dc06f928c964335c4a1c82e2961f394c8374aff8c5e417a57bc6632b46072c0ee8ce880cb04f4032432d865a473a526c60714992bd6280850308f508be036822e8d9317543644af38b9a193251dc307060628ea492d04d0be240c2490c92106062492578c58d15ba21d2403c2a910f508be11786f8889b14bc8f54263ab7600e4131880688271134209458d8bce163413085ae95bb18449de873886630cc428f85ed236d2b560ee887690a714844294abd8c5e2af2565c623188d28fe2ee8a3e958b186c715478ba5ae1e2c9044abfa2b650a255ec66d1ff52aeea9f8abe925f031c12c892e9497292c600825515711e966b387a526260d8406f815693831854195832d0e9214244e7813e925f031c12d8a3e8ed318bc3b4835c9247248c4908259125d24f64e0813512792ade38d87150e0e4bdc1648ef92be52a6e01491c902ad29f615c85f694eb198433283f4949b184430a8fbc886f481440f8437027a143a518c4d92a0d286e6f281909403465c063825b163927fe5dc909080cb10dc032492384b6248a211c61b084527ee06884e920a127be2ca8a3093d30aa476a49e383d2155a4edc5d90be5275e0588c7e885b02d42168eb0939f38b442749c9a3de39dc91b49bd840a05da441c0b3290109ce214827290cf03a4352453389d247e2211c6812aaa416a10bd24f07dd08160d289bd0b3a26f421481a5040a085c10881f3137a273c33b87b90f221ec48f885e92ba6427ca3e84cb10ae20e49a2888d115e219c12680c7096209eca318c6f191648245ec4205937a06944e786770f620e5cad392590a6604c409d8205084600e48f880c70b92096499f824d060a0aa453a4205834a26f44e786350cee1ec484f95d30996496409880b71932569c102818d1072223412685c9018d081684f92592ba612c42398501016e3264937813b2b4e0efc0ce89c908b21b24a7688830c6608141f28f8f2689081681e8e7b20823f2478281d30409220e692919111060ccc9b849cf834a26f457c86770f5e454c4e787b08a6704f429949cf818e1efc56e8b031a3a2b3a4e4c46b08e2427a4dfc6030ccd26f6099824d24fe031a4ddc037292126de23384710a0d26c61338132834b06940bb495588923da24a2c4e70852511c29588751d6e1604a739297098524a61ca867122be21d20d2c6770f6247c42ca80c712aa06944948fed0bb251ac2a48aa492532e8c44482098a9251aa0d2c0c712aa25141ca89290cee1ec48f886710bb251ac2a28b9b10520694104915c92ab276c06386770f6247c44aa4945928219dc3d891f1018e2b3c7f68a3e928323ec063493395361524499493f9e261524a9b4935926a15042a289ba926b2c1c2a489b8926715044e945698a4a15a2494c0c712270e2c126927e9207093499c48e3abe225fa46bc7b10f7647c435d873f172120fe5ac898d1436) (q (ReplayFast.packedGroup 6 0x76e85a815b012e0054733850683b3010c65c412582b6025c85980150a6a15640618507024a13247d685131bb21ddc94487790b5e42d20adc15b216211a4728801519ba3ba430790ad0186337c34a86df0ef6025c85980150a6a15640618dd91f5a047c9ac90b528a207620adc60f02b507667fc8b4b2041056e04b80150df6056c2019205215e365477484a103b60bbc728415ba15a005406186fb05de39440ad876b255a337c77484290cf1056e07a8097216614d42ac81d909be3ba424e815a83b7030c66f86990eda03a4594853483b3005466e90b10df619e429a855901ea4e8a04bc52b0a6901ee00a85350ab2030c0ec91f519761f1200ac5350ab2030c0ce80151dd201640df81bd20423fe40e8807b2156025c85880f9040e1b7495691f51a12394204bc07b2156005477481bf204206f47fc81d10a6a06742ac80c3039e394402180f125fa081a03dc0151dd206fc81081bd1ff207440ce8535012e01ec053c4691ca101ee2ac80c301e2081c36e92ad014e01ec82b40a78976353c2b790b4812f005477481bf204206f47fc81d1011e067429a8559018642c407c8097215a01bc66a40978e5e005477481bf204206f47fc81d10a6a1564061819d216203e410386e30eda1b749568079248a01ec82b93a306361154a8c4015833a029c85580151ca215b481080972162076c85a4097894e3fe42b69021002a394429a809701d206742ac80c30df6337c348869525c21b7c10381d5216a42a426788690fba426c15d909c894f15b481080151ca214d42ac80c3094e2d2a2b6c01503723fe43a78e5101d201a4046842b1ca2030c3478cde8857075c3ab4015885614d405390ab0ada1bec23690b3033a15640618457215a00543cd8fac802b074c38b8513002a1b622b6c0ef0a0b11a485840a7814e03a4075842b1ca1029e0ce85350ab2029c85984c91f5a14142398b23216114160ce85590186394469e90b10ae6408425387168993047c63c44a78dba4ab466f40a7814e3eb40ce84c9093a129c25190b12b2e42ba264c04901861bec0a7879b1ca1029e2648513215a42d426a8049033a14d42ac80c30a0a1274053450589aa14d4024819d0ab2030c28280a7814e1a8436f8717044e4082264c049033a13243a886a119f6029c856849d0a0b128c37c44c9833a14d42ac80c30b6e1b7c3bc87171ff206e4810414f99be03a469b40859ca2030c0428cdf2a32420c44e8ee8802b49849448445002a053a0edc0f9018600f466f869125c2029c951849d1045076637d849d094e19e4774415b8186337c34c876d02b6144c85a8fad26b2408467f84a12b0242ba0adc0c302b642bcac090b482bf1bec64a415b82b6337a061c15f2042076c72881d90186132485841db818642c423981da8857344c81041db82be40840ed8d131e9d09fe09f81250a0d076e06190b108d250220e7c475216d030e21581cf02be408437d8d4f0ada1b3c3518e510a0a1bec215815f204215b4367821d03b6030c33883bf1a9e073c35182b728360b7c16e909d1c7e385413f46cf839e19f40af902103be39442958fb083b715b421581cf02be408437d8d4f042a1a8c72881db0a0b4a5ca8b8f4f003e05840ab8fac83b7353c37d815f2042073c215856d042a1a8c72880f50ce20efc0ed90ad00de0b7ca0d905705aa0b7428246a39af21c2c965456d82be408437d842b043e078c85a442b885614d62a690b48a0b427471f8f67213510ae0e7815f204206fc7a7842b1ca205bc85984bf8ada42d2215c67d039d076e0e7867d039e057c810842b1e9e4a5c0df867f1ca2076c37d84bf03be4abc494821e897f39443ac8fb0885739440b787592165076e0e7815f20421bec6a781db1e9e05bc37541db8cfe06fc94b84bf2836077c2828fb0839f14d40ed8fad039e42ac2158e508a6b073c85582ef8df61c420edc2ef03b63942177c15f2042077c0ab801f1a11076e0af902126b23d3c0e790ab02de1e2485941d9a1663ec40b793591e9d073e77485350bea057c8108e5100d2347c0e782b71ad61a6c85480ef011a1d5c0ed81d90911073e0af90211a3e42a4728806901de023437d86a3033a33bc34d8315272a0bbc3ab81db03b23eb47fc8127039e49ba351c15f2042347c8548e5100d2129c077808d0df61a8c3b3875703b6076485a8fad0d9e3fe2351c7c50ab23f3a29acee9216e11dc23190b30d4642b20afc6fb0a6a39446788fad02be32547a74d098df64602352c4a70d4933c629a8e510df634ac63cd361216914d60f980790a6a42d2591c4a7164633ba3d5c5130f5510ae7d8816108550a7e2b08171053e32e237dc6fb2169208e5b390ae8f1311ac85b4535a04214d4728475988be42da3a7d3591f5909fe7288e3f04fe415a397c4571ca11c3e30790aa8df3124c85746eb88a642ca307c455216d17d62f8909c8b5f51447fc4535904605ac9b28f4e899311c485b44899ff24e5c7d6442b8a0a3d3a185c61b246909460e5829d1b6508be181952081ef1cdc3d0868c818318b4325408b8bea3a14185402b8a6a4152007c60b0bce3cc432a9355093a179c15b800f28ca00ac13082cb0b4a0b44ab68d6f099246b426c84752572277c38789cd0e9e012424482508057183c30586030c1a10ac2d7400f8c1651ec32f865526aa179c15b802b05d60304375800f0976) (ReplayFast.packedGroup 6 0x29bc12c86b327d62f7c21b85d100e10bd6992837320710bce59682f513ce0bcc09a895c85e70bcc5968bcd0c4618e43d891f1067609346658bde85eb29bc4ae8b2d179a25648a887b1269a1e5c38182f517ba50fc12c93e485eb22b421780b917aa311c12682f486373d743248f6a85eb18646ce8bc30bca10d49aa8ad90602177451892be85e72f74596862114de17649f887fe85df162c7658cb319990b5e79b8c4a829b053456842cd826a2882128c52f133614ac4c882cd04a225eca53899884a3260428e86210c6e265c3d88781137a0cf41288988859b147426d8547236d0aee063898f12e6108a151c98d12be25dc2a388208183173406042518a3e237c96b84f109ba14a4451422d885e554c295820780be09fa0f2c6070c2a13f43d241db8c2e206c44a41d786964d8a074c0f101d23b8a0e7cee71dda0a446ea418b86522d520afc2d7001e22020adc8271ce1053e25c8a43145a096c52f40fd924603f20a6ca65175504e65e8959f0a1904de5e8959f031504be79984351dbe02e2092c62311be334c26c8485237d045e0bc839b2735045602c8121037a04fa088c157280d03e61cc80b704a20c1207ac61d0221030e7528e22817b1f2c0ab812b0a15029e1898267017a030c07a80f911f6029c1818301148903e605e80c30bb203d407c826706260dcc83583070f9a2ad207cc7cd145503d649780c3862628ec06180f5022a099c1b9906b205603f407c8e6302d205bc7dc93591ead03e6237847508c603e208ac0c31476099c189837320d603f40b6817102ce3d5c7318a571f7103f649c894704a624aa07dd07320de1eac7ce40f9a0d6437c87290e1009e106465e83f91dee1d3466b80fc81eb28ec189837321d5030e51d80c306260dcc87590e708d6117c86f90e1009e0fe465e841b0e99030e51d82670626029a05ec31304ce290436d80a786e641aa04bc6b3018d021642a937c80bb199433088f114e901367609140803353d44174015802a02f43874015809a408400a84bf0a69005602690210032077c00a8d4f1ab200fe5268508803342b402690210df63eb401f80190a2642d485983f3033a19f47748473022d006604290af215a00643fe8085215e0ff43a68cd9091500fe72890b5002a3d3c01f8085215e42b4061805d216203d49bd812f0d1d01760269179204100667d6804d20421bec24e8019216242d426782068033127400a8f4f022a021485790ad07fa01bc02690210126030c37d84a1093e3ba4855805d26322d6c7fc81d7012e03d407d8e51213a11b416682d92166426c82b8513087e08b400c409783ae42b404290af012e4a946b3409783ae00547a78085215e42b403780930186564c28990b308da394401f937b08561a3a026c04d2152075404b90b3010a42bc04980151e9e02f485580f91dd201140758125014e049e034812681f3013485481d5012e42cc04290af012600547a780f91ca201a401f80f1024f489c65c40f9817a42ac02690a9012e42cc22b90ad00de14140ea8085215e024c06186fb01f2158452a8cd50eda06749d18d94817b025c00a92b680f701a4078922703b1013604b90b3216a021485780151e9e1bec0f7807b099e1fac84d80bd215601341fd81371ca201a407881d90d224ab43a2841709463ba404a960703a2074c7fc8fad03ca049c6f28d34826f073c03d40bd80f6029c07880151e9e00fc85a81ef0df601ec26787eb2136025c8598cb90d224b8405e8ee90352029415d82b7213a0bcc6b240bd8d221adc347867b255a03c400a8f4f007e01a40f786fb099e1fac84d839b018602546518cdd0fba0adc0ce909d261a581c15192710026074409b407b812e42cc04290af002a3d3c06186fb2162049407c85611dd204e4728803f00f632e4855868f0d3217c402e867b0eda42749d180bd260e0c6c15b909b20ae08b49864139824a3ba404b90b3216242d404290af002a3d3c09c90ad05de42ac24f81db093e441a09cc6fb012a07bc26a80e505e617d2092c0151e9e06a408b4085829a3ba409c9021002a3d3c0d48117024a42ac026815f0186021424e8473029e39420a6d0b5029a056c856414d827240840a684b32162049485582f51ff2023c0e88e2c85eb0bd44f190b485eb134c85a414dab3242d209cc14d02bd04960af80151e9e04947748139022e06a4810814d829a42d2092c15f002a3d3c06186fb096a017405d819d05ea394401f8465216203d49bd86910d6e049217ac46d02bf42d400a815f1dd2553c17a80150a11081e2b884ec83b71d1c3b58cfe82bf00540af85510a1d057e00a8f4f022e06740d18ff9216a514401a918c82b7135420484868273119c85b4117802a3d3c08b813902b6057c24e8b672169057e85880ef002a3d3c02280c311e5056e85880ef002a3d3c02280c3215e12844794139a16200547a78045018642ac677869f0d72049609c80151e9e045e08a81170911021626586fb09da15ac85a407ba3ea32ec6134015824a42b40ad90ab002a14d42ac80c30df6076c0908ff902be3944021807b2162116c04286950dbe42d427385710cf240845a58ee880f7057c728815b00f642aa0edc01503b63fe410384031ca2014c09f4403a042056c85580972166005429a85590186076434a86df1696113c774420782b642ac29a90b50ae242c4689807b1ca1))) (q (ReplayFast.packedGroup 6 0x34ba13dc4690a0d08ce6f380c683eb09ec16182330a3a16440fa83110a462044282900728d50c4612688dd0a0a2c0c06385dd1bcd0b0e0fa8cc284673134291899683eb07d4119854312f6148c6114257a81a031a119cc410a4626220fac2330b3a07d2119c2330a4626242a2891c846728342a28c4083eb4d6c0fa851d0466148c61e8543183e481421492371d0204c4063809f15fa2f8447d8321058e4fbca538aca8467260c4be85430c4618e44ba87b1240a10a491b91f11d0204c4063809f03fb4cfc5f041f58c6a15044c541b7a3ba323c0f9851d039a143c04e876283430c1c4b54089833e02240d0829302de2ee20d0cde106f238642898df481132d1c04483791c39067e0cf93d31cd5067e78f808883373bf41e68b0f0a4e1ddc93087fd0621019e0cf8bbf0336058c033419f8fc2377414a82931e89006e378816900350416082909683372efc9e9419386020c1c576417d921a2492093ca33060629da050c30101410476ac18a388187030c7c441138b662c3c4b240a18142044a08dd01d204e0a3c8184113921e24c40ff89368143256c57389b480d314bc37e8b9f014217640348b850226105428781311386108a089c49d13864662081cc8b17c101a64de8ba500d210a429780a38bd202dc90294868143031c30d895113aa04d4050833b0e3e176449986588143031c12c8a5c80d301a41028ba500f719bc6448ba080d3031c56485e10b2a268c03487cd174901a60638b790b2a268c564830300d22e1403d89d5084a299a03dcb7906062e142f0861b172a270c8b1882109f24c5c14e8be10736185422f406996f22b24181852f018e17842ca89a3246e4814098833b03522e8438d91f113aa32243838737027a198c161863b07860a747018be080271524313860f02fa176c26d80690c86095c96f87930f821f0c2c391dd0a420e941cf87710eca07f46d6801306ee0684294811d195613cc247819b0d6222f4476844d1125004e2a4817d0bb6136c31380690c864b7c2c391dd0a420e943e1876503fa36b436a87930ee2147400984af036e105475981312bba146c277850a802715240be85db09b6156431380690c864b7c2c391dd0a420e943e092f70f861d940fe8dad0daa040c03d87930ee20e7c340819d06ea02840518cf9024e004c089811b023a14440c98d731c3e117480541939fb61174705411d8a360ffc300411b8c4e17fc192851b1d661ad4119411389ea0c9c08e407b833a0dd403d80a30342403c6b98fe300272d0cae887010026046c986838080f712742578f0f00f635e474b4103893a06741ba930f2346040c2aa84d309aa044c0d084af082a01ec7598ebf1af23a2a089c113032635cc8068d6d2011064e7ee8d6d1fb1044e28995d12012044c0c94103893a07a40f681031efe01acaee95d1036e004c08d80a30f59040e0ce819f034214a479386791d9901a62ac854d02fa127426d85590a9236c40348d310ace39f43c684cd09961e046d28dab2bea0ff4672901080d315640fd81fd03ea01a426684cb1b4a36ac1fe80931ab501a627691370212040c6bf8ca5199201a466f92ad270105f60be83af0c1e517463a868518cd05f61d785490d0e1764630817d2bea0df43ef878111120e7c2f6878d182e52742b14687818e1a1c30e88528d0f26244cb86858c36095a1d7c6fd075e529c3078c768c5704c412743af8d0a18ac2a4819d0d0e1a4468d87d30fae32bc3c883ae8d231524348852103f6211c61a8b870ba22112348c9790ba221144a746878a921a1c3a58bf5195e1e3486589628d0f15243e987d9195e1cfc6aa8bf48d0b1bf4315cc3b0c1f152419845f58a424e922efd21f23011736298866d0ba6192c6e886528b8f10d44f682071cb916de12889ce8b5f0c1c8a3427f84fe143a2cdc0c704b224b22c8ce5d002d15fe2ef85470ea515ee3cb82590b3515be0bd856d9c7e24b218dce951fc2058418d456b8cda322444b8a8e8aa31784359451f8676031a209c58f0825145ea198b208a0b10bc57844df8732275a26ec6050d09075e09481d6899316442e3424f9dbe23620f3c6210c55057ea2a865d0cbe196c9248dff05b2093c0f387b304d6057ca1144bf9d8a0fd225dc0791bbd12d679a86868967047c40044a78c2a3502251c053214d1286a3e902c883b00c420e448b869243ea244c5dd1e490aae10c83a9109a145c6669379055635942bf8314841f33b42c591eb1ef2218c10c839708ea2e8c67e813b027a122430a848b041e072445582ee891733b42c584cf072e32b2244c2190ce210ec283446b826a1524aae446599163e0c1268583188d117e1c98384889f003c34e443f84a65262215cba1074230420d7c5d9151106b630e85dd0f8506a621285e104b60c0c164861d035a0cec0d481af28e106b638f91f10cb21cdc0d69402884b096c2f0861d0e0a1c2438391cb0e760ceca0181ab0cb1106eac588ba883317746bd44038852139c29589451a9a559c94b857a87e730044904263884a098a1a5cb3f0e4e043c6a587ef2a550ce62ec825906710bce59682f317c60d2c09886fd281e2f7453795b11b050d2e1798be307e60d2c5e185db05e62f8c59686fd17ba29bc12c83070b920cec3d0871b1b0617cc3be84a50b3d0d2e1798be306961bf45ee43f3889a2eda1a5cb2d0bb20bcc5f188ad0a5e) (q (ReplayFast.packedGroup 6 0x11c1ef86fd029619bc05d857d05861ba48f5842500d20fb45878d4305ba17aa000c3df041e052c33780bb0b0213ac161857d0dd247ac0238425062e01a41f6864b196e181c2848431039e2c3c00083d105de19e20e7c26d10a20a22000c89b0002073a1efc66f0176160425184751c75083e20f80230cde02ec2c084eb2302052c01b803108fe143c15c820f0b6d0d56063821b84b2265a0a5c66f0176160422f8451081621d205dc6fd0436086402383df23d619bc1618425062e01a424783550846052ca598289004202ec28b85ea86ab19bc22e8354829747ac02382c307da0c5c337842507c6123c255845d0296031c1ef83d308462c3ca59824d04ce0b4c2eb850f16fa210420a8961097a265a255c037004626ec1449183161d123e22e8b6508bf0c5c337845e88bb086402383e323d619bc1618425062e0fb425182b910a21ed41448b0f1cb603a422d91ae8297011c1e991eb0cde109418b814b19a2012c10a845d08bf03a411a84e5235d11761f68047004626ec8c18066842b0a2c071887e8297086c10c804707c647ac33782c3084a0c5c03483ed042a19f4a7b80bb02962c3a10ac66f08be47ac02383df07a6085410c83e30586109418b83ed0a2e14242878e3b08ba18546418c9b25160e1c59c823b01122faa22fc21504ce11768f5866f008e109418b83ed0a1e38ec64d83410aae019c071828a86ab326c2874069818e01a422e835509ce011c33791af0b023aac2ab83d309a6012a22ec66f128a01a2212c6ff1ef215f2211cc810eba144c56943ffa83e03f425c85b925c50cfe22d8e4e81d3135467b85d1231501a61f682c30cde1bf46449237085247bc306835504ce01a41cb8c9302ea0cfc0748c6f0a42266219fc25304b22c62074c0e9211105d633e8d13243650a40e440e9808e47ac5e88fa5033a0fb41df8e49008637a480c83d307c606fc0dc90851dfa41d47728ff71ae21b3483340698dfa47bc306835504ce13f430a8607058647ac91b8bd1026210a43378c89240a0fb419f885101b227ec144806901d212e40ba8efd046e4e542a7909482eb14844a940e9858647ac5e8826710a20a241ff813102ea148407e882925ea03a21ffc3ed0586011c1f1919f1aba2c3a074c2c3008e47ac42882890cde192c5e883ed01d216cc587856119ee0ce622d909081d30bf41e88237272a1fbc14d8d5d0d2e153c3f880e915ae422c6d0908c82eb011c13383ed05863bf41f18237272a153c0b980fd212905ce0a484bb1c1101a637e82670cde322416191eb1d8601a4a5a871d0d16263c255814902ea0fb41618047095605247c3817307c60ce21f6c66f19122ab21e6c61d0c850ebe70681711f2d07be0f786ca874b09bc95389f6870319bc9e8437d89560df472b81671bf50df603c829506fa3bf41f184ba86fb05a40b88f8907c63eaa1bbc1611f490cfe02989c880cf2e8c1f18066867305a47cc82931f390c9e063825912ed03d65f280f516e10a36146943512963a82192c3a312210c460b4816f1e31019e0338efc858719bc161864b0c5a3142161c5d118a109b64a58c2e834f396c4a589f682ff0bb42fd82e2820b310c1a140f58bb255fa023c66f0c9e181c02385068117177407a40478116041406380470cde194c46191eb0ba6119c1338415034e05fc58b8acd147a0c7c19c417f882a09b4530817f154d09b62ee841504a609b49f68ba684db0c7c8eb907f0ab641f20d3cba118d22c440bfc31f04b621b2045c66f072a193c301888111862ab433786531186193c301839522ba11bc8f5808b082a04142a68bc502fe09348cc8c7282ff14d484082911cf10416063866f0ca6193c3018607118647ac43188850a0e03fc030813f05720414019802d02420e54a6684bf24ee0d0411387b5051205fc43983d7033738fc556417f9e4231cc5d6833f04b22ab2082c0c70cde193c30385070ca622144318061027e00cc136812101fe011c30188c323d6128c14481051c7e10ec20a8d5107c21684201817f174e27645c488d3159905fe18f833f0672094c58b4105935a28f454c8a61125a177418f814902f6475c7bd9297034e3b1a07fd1eb1e1502a627885f48117252ca1c83ec808f19bc327813127fd000e1ca86630cca197c8b782210a56000c33186650cbe45bc1ca8221008e143c28486070c2a13f4349839504420e44331865f0ae2206406981df03c205fc1b3817706d6193c5ba9104808f000c33186650cbe45bc1ca82210cc6199432f916f045a1ed2001c6630cca197c8b78395044214ac023800301fe198c332865f22de0e5437682210722425c13f810b004234e2023c00301fe198c332865f22de0e543768221072215cc2b8827f1032008415a808a800703fc33186650cbe45bc1ca86ed0442000c2b985711032077c0f084690722198c332865f22de0e54023946501171c9c17140479a960b8c15a8021006604fc28480470c0e501c959400381fe0e4433186650cbe45bc1ca8adb0dda0b0c1108559056e022c6c981050a5610c4a23909701ce042c1719465056a00cc9b0813f0006011e1b981970ad9000e1c58c89199e066c4968a99135a0c44063813500063d2402380a91eca3d449cf8dec862335843958e1a820b0884331846d020903fe33186650cbe45bc1ca82211b2e03fc33c8d951d6d0b0e44588a90216) (ReplayFast.packedGroup 6 0x4cf442791eb0cde09b49ce860d22da0e9416782d502fe0fc2031c02723d60b0c1cb81370cde018c23780670b421154211916c80cf47ac031804700ce19bc034810504e211bc32084150092009c1618397026e00041f693d10862115420f826d051a0a24145894b084607cc1a1824501c645b40ed91870bae140c44c80c70c3a01dc12c88f51782556414a8e8d1e3901de7a4899900ee15ec25e86f317c20a64290837680ef23d4290909480cf19bc9e8804700c611bc32084150092009c8f582c3072e04dc000806907da19bc22a8423161e45b41f183d10bae168499e8585027a140c20f89cf048e210403380c704b226645ac88f50a4205cc5d3406791fe031c4b084bd0545018e0248027072e19bc8f5864b29ae1824302862d137e14243a480630cfa1c446588d13083e032468c8ed704da207c2ef83830495018e8f5804705860fb40348001004e0124337864b0c5a1bf4a6b8509027604c41cb89bf0bae1d2430f8603026e107c031845100ce396c0d382711ae20a3481f82110cfe0b8c8bb8899018e187403b807b13864fca03dc31f296a1c543908345212a144c846407784a612e41d18a2e80cf009c33794d70e920e5c32589bf0c0a1824024800100d2011c8f583e3020a043c99e84ed046e207c167824a80c7009c33783970c9626fc31686050c12180c02483ed008e47ac5c9848101c603448cd814b04964e1472d4049804e0e5c337804900c6141c2d385a5137e192a031c049004e19bc303860d0c96168c8b64049804e47ac1618397026e067400080690cde50dc13389bb265a018c283850f0932181c3068aab1bde192c8b682df045208ec16d8067091a33140ba847508c6468c1ba8bc10112029403b804900f6345486c4089a2763c4403d912c80cf01a433784991d72141c303864b056e019c074845b0017009c28791eb008e0e5c09b83ed011202ec00580c19d2e430c14990f48017067403d80ef1ad60f4c0dc86a50d36363c005875681773bac6e982931df5022674390bb052643ba03dc0ef16461a941fd904680cf19bc01385070a1e2aac114860d072e45b415b91eb058604dc0ce800100ce0fc476b95a506ea153403d8bc11a3a0224052cfd50a26449a044c0ed0092029468a869f2052398495681d880f7153403b8d1c80cf11ec75c80270a1e47ac02382c3072e04dc0ce83d3037245e46c78d1d00ce01de76785131e11019e7028bc101da1c9497080a5009200f47434063808e4cb44dd8267286e009c8f582c3072e04dc337806304d608ec11e823f00ce190423784550846001416f93730285019e337806900c64f441358239047608a40138267056e0e5c0ce800107da192c30189bf05be0b6c033820b00ee4c3c4834077a1b633cc74f40678cde4f44000848d198a11a48d18001009a31ba013c66f00ce009c02a86fd0f6a09fc284846f29ad009e0338047004e00041f682c30cde47ac03b806300f616943da943704ce09ac9b18395047608e49e8845508ce0a8492682db017606644cc8ba3033e0f4c59c808917c214842f8831a817708f411d894d236901ee03380770cde192ca6b86030a1221443da879f0b4e532203bc0670dfa1ed42874067804e0fb4161866f23d60efc03380770a1e2f4415c80bb01ea01ec37e835480f73e9c84a908b2036392c28980f103a6010c846829f27a20ce465b407780ce143c03380bb0dfa03d416191eb17a20fb401380c711fe0304098800100d20f6c03b852100f606bcabf40c190a200041f682c30cde47ac64681cf072a03041ff40f5808e214415c82c323d62f4400083ed0cde0f8c7ef919f050a4f4411a8b0e80cf00040348047004e0f6c1f682c30cde47ac07a80ff07ba0f8c1e8810507021bf4218810103ae0a840338131027e350c09181210bae0e1c0f488ff018e187412c919329bd07a61ed80c726562582033c0f523d619bc023806901fe04141f183ed08620404161802707021bf400083dd07a2075c033891b0fa205e41ed81e90f064a144c341e9a396254c0638fed132d075e9378bd103ae0e1c3e88b3d1b5e01dc2908a1c820b4f44a1c40ff81ea011c013866f01fe04140f4864127a247ac337804705860a840a5800100d20fb444a828b12960a3428180cf01be3f7c44c9253174636544b08bc1064a361c14a882483d319bc8f5864b29ae18b414488510a11052e10a862d0b76192a082c0ff01ea0fb41618e5b08aa2c3a07ac02707da19bc8f58c2508ae11a423780570e224f4437e94d72306033c06681070516046c07a93ad073614240988105009a00041f680c704b231a2082c3ed004e000416191eb16f627fc063807b296a0c7c38a87210d8e263a07ad1eb0516009c00083ed058619bc1de83f111320e5407a8b7b13fe2f841d1807a81eb3b0c07e81fb283d030e28780bb80a609fa013c54d000319bc05d857d0b021bf40008267072a1ba4a6482db03de0fc2000c3df0dfa052c33780bb0afa160416186e9107647ac0238425062e0fb4000843b041e0bbc58783dd07a2350c082850f0262102c41c82cf03d232641c4845d06aa2d6407a80c3052238cc0138df681eb01a41f6804723d60df46a4829108be0de44f080f5018d117e6fe81671cbd117647f899888174e5436542ef8cde47ac0e7850e841f19bc05d858109d60c5c03491eb041e09b49c88288841f))))) (q (q (q (ReplayFast.packedGroup 6 0xf0633b87bb0e7e1edc34481a5078227c4508868d18f90f061e086770f6218642ee9346878316541e043df961623ec63043c198b2021462b41a5834a0f0463386770f62031c6328085153e31841eec25911490f5655c894116a10f0e3078bca878311340d243af80262d12103ca072a9217a436241a582fe319c1d78207034a18841e0824f0262031c4488b9a87830e2c12687ff0bb62cec98f8b82877b179c8d087ed0a090ebe10381a5075e0e740a989d0875f093c16f8131138e22444994207834a081c1d78153018d0ebe31089d3172a2b1c2ee8b36840f0694aa9842f0a56081c2c841a5834a2e5c5a88a13112204d44c243ad8806314a1d5c71f06f90e9e0858d5e874b03c40b88d0687470e7c2034389967e2c94106904e8703176418388a51b061cdc3d0855f0be50596725901b02ca3e9a1bfd3e9195e1cda046c0f102d602321bec5db07810ce630e87f529fd092e3d891f1269a186419c8d9d04950de60638c8b1bad0dde2ed8514859b0b3406341c7872e071c64c43559d86040e08180c6868b10a426143438bb6379a19cd4fd19162da2195c89918a10c960f0944c85ff47c46458f9e81ef1efc07b82fe82a70c7c312931f049a005c0a993fa86373f1419d418983120e9a17fc25b0aa10be62ee825310410bd6465881d15de55a2177c6230a310986130880685bf003ca6642c18c2a0c74832850c810b031c2c486770f6247c4a538c470f9e57542eb808505be0b0430a832b1b7e0992160d5d50cca10bc2e794a71fce13f435f813d05810b7e623824d191627846f340858c6202143e7953306520ea41c7841a8583173c03882648313062416042db99ce125a16ac2b71b3617741268de70cee1ec48f8833b026214f415583970d7d02360468cd4858b02347ba42c3811a1d5a160c08d264109d6046922882571994330827507de4e540858da8810b0b042e794a70b1218c42e1942b00e20a0c042845908a24614abe8e591d222acc64388eb163d02162e791190892529c249812b08a6115c042412b8b9e444ca5385890b52442c330849f15e630ea042c5890b9e170c6c69185090610cc4858085100a04aca4b819713350b062c48c470b9e529c2ca86310b8650ac2de844b08920b0473d911903ea4474229910b092a010c3ad9112858311640fa911c857712b41ed9568854718c42e0429fa90a0a1a146cf7d1c490a1617c82f1030d09b683880c483f709b40fd81f9180909b64b381ff1305092ea7e8a82848b0bd49fd42238bb656f2107cf39153d082e031883483df317c18b8c5683d3566cac78ae483b3005c21c8bf1188d06662ee81ff0331074620484110b95073e6268da318d506d626791208363037c1d6931306b906ae05b95be81f304c407c4199a68e4b12049c251246d02461c79540811b023404886390c420232048c7b10f0207ba047cadd24f10236046819911890236049809110b202440e78093011e02343f481f9026a06c436a873d27d220ca048c1cf011a024418184890e0e1cec1e481f90fc606d40d580c6836b094c06341ab8c3a0c0c046809109121c1c39d83c90e0a472c19d81ab03a1024e0ec808f012607a447081b50da21dfc29f88d4836b07640f481cf03322304047808d11c215140da81f9100507a60f481ce83fb0e4439641e983d207be047809311d214fc46d41e98efe07a447488fd0a8a0c2a0f4c7870e5224243368199011e02442f388c506fe37ac45a41cf839e20b20ecc1cf105a023c04981d91b4e1b443bf853b11d107660cc808f012621c445f853b0f0e1b5c0ec41db8c3651b20ecc46b0ff1073e0e7890883a3023404881d8839f06640e781d083b3177416241d78c5e1e620e8c1d1013e075c0e8808f012207641bf839f0d761cdc1e194db03b60bfc42f82030fd1076e42591e10fc507660e88be110b60234048896110de20f410182ff04a60b0443241d783a22174453808f012221c48ec8253108507460ec81db03a202340ec80910a9a3bca0e8c1d703a215340ec808f011a3b6a0ebc1d903ae021c9f141db812602342a68f0c83b302dc0ebc8f7119e024c0468cab0ec21dfca2441d1a952530490341cf862e24020d3c52d0001067e32a91a0833324240bfc52f000105ce0e89004803b00746cf414b875633d209fc0c7267e2582091c1fd018d01ae7e48f05207a442c7a9911900d6074c8644105a6be2232080cb6305c903fe2f48f5881eb4d74176402d805e00b403b40ef975631b4631862917d103b601c88131f090326a92826a8177096484940a59d260f541b3408993763ed203dd543044501de01c9543027d01a64b8891e80cf3a7467083ae80c727a404f4049a8ba3d7c9aa9476801308440044047a51e0fd2013c93d1585006e33885ac801708e475440018702019c000804900c6009c287813d008e460c16183d30a9a031c28384fb037221cc034867f07c61bf4337860d22da175c303864b026247ac1cb813707da1b0c207807b161e116c00d800b04a601da00dc66f004e018c28386070c960b0c27d850f027a011c033918307c601241f691eb072e04dc03480010c1a0e0403d8b0f08b63bf4361867f0a42006c618407b8296411414540678cde4f44033407785760a8a033c049004e018c283850f027a0e5c99e884f23d619bc136939d000237e4024802700c6141c287813d072e) (q (ReplayFast.packedGroup 6 0xea4426838f268208ec169826b15ba22ec217927729e10136063848d198a0334a6380cf0036015412681f50cee1ec48f88c8b17c20134236847700ae099c6cd86e10c4256bc17a4057998a033c0c080550cfa0e5402b85e729563ea202bc3950cee1ec48f8824d191609ac11d80f524e6175cad78de6809b123466280cd298e033c00d810901a2015433e81f50aaa0134237808d0a82015c1ca925d04fd015e12682670b4618846e382f480a319740118d0b00ae0144a43838a83d353a431087f317521ffa0edd525198d06ae8aa8be0826f086433883950bd22e040d594ed016e336c7ac924904d63ed208bc62f0c9903de0df9486811b0814046817f03b6153407b808d022e2fec6028b7712ce14842218149176a0e4c29781371fc9076e07b808d03b611344b341db81ee02340ed8bfb06d22b7c62841db8a9a03dc04681db180a148429791410ba230220edc44d011903de06381e903b603dc0f741e983de083c0ed825b0b2a0adc1df821104ce07a4189836b20d50846046852d03b6096c2ca82b713120efc31791bd04ce07a418987bf20ea1cdc1e481f302e236e423a8e3c841f076c12d8117045e0c0c5ca8dbd05e60e4c1948a9d0bfa0f7414e87372aea0e120edc20f03b6081462d41db840a15341df811704220e64aa181db1312080c1168261171a30fc18f83a11bb6478438c81310e6e09345628c1d016e2b544464261822e080c1cc83bf0a421fdc48a904f16da2e5ca448847296e10dc19782a91be508b610283bf022e08444c481ef0406153430e8261045a093412c8a930bb21484ac8904f00e61f52130c9890406098414dc2590701098654987f714d908b608b8205077e08441cc9543131207bc101861d065208b454985d90a4256441c487d5016e17a407a8436845b0e040f74211840a076c4c48b09160e153457d8521041e292c1339094841f14bc0464205811a0c5c63241fb8a624ad20f7cc6103b71bf404641d5813e56c2046c1db18ce045c0ce86770f621edc3dd91f10dea1a2439f81ef03f64d5400b824d1816031c4728c2b153e0c1c9f485af0eea0cec14d81d5011907ee0638c670cee1ec41fa8c670cae083c63041ef83b6029c0f78c670cee1ec48f880c71916319c0ed81770cee1eec39f87b10e06045c6058b0b17b250ec8a183930652499a0f7cc6703de045a0edca9f18ce076c0fd859507be031a0fdc1fb018e319c0ed906317b107ee63381db040a19dc3dc8791022e372442683a929f60aa4153818f031a35140998c2b0596333462d94d9289d076e63081db18ce045c063947503df09340ec41db818e318463386770f6247c40ed811703f607bc2f28a9f1616005ca5f82d5173507ee08b809f17b1076e633811726aa005c12680c728ea179c08b81db03df1af476541db822e4d546158c5b18ce151c26d81f5236d06a6155809e834b0e4c10894b0822f045c4c4412d8a960d0a08bc12d022e06a40d2838b049a08b45098b512a2a19da0d4c12d034a06a408b8621073a0c2459d41a9822e04b40d481a50716240c4fe41a9822e19dc3d891f1025a04d419d824d071606960fd83ac822f069408b812d03520c5c604411783de17640ed81f9022e04b40d48317034a292c0f483c90e6e1e5c8f88599066a2d4a0f7c361035204b42ac81ef237a18bc130436183b604b40d48317293e2d4a130c6fd172d07be2e981ee83b706a409683171429045e09681a9062e2854096831716a6069409685cd0ab207bc2ec812d026a0c5c08b81db03f23cbc5eb41db834a302208bc12d062e0694604812d0cda2e0409a861d062e527c0ed81171731076e2a58a02835304b40d481db03f710b429589c8822f07e420381172b59076e0d483ad025906a65ab81a5181a286409a81f91e5e2f6ca4f8b9d16be281c616837d0bb61cfc1f595ad28060e6c7148b0c83334d846c0418b8b223e549fd412d831606640d2812d176a27c40098bfa8333062c0968199138a0ebc5954199825a062c0cc89e5141206a4443419983b607fc2a4861d033207ec1b0826107450d861e18bda84c3176c1cf88d71e5e09844058b0d0c5630b2130c67718c507ee0ff81fb0bae2f643fb8321073e138c38c824d187e36dc4c341fb8c3a07fc2a483a3268e1cdc3998a6c83b707fc2a4861d0bb20e8c6c18a6c8317031c0d2812d17c23014508839f09c6260a096cc5b142e04b44ab818a825b2e6c1e0812d142228640d289f1138a269c18389172af61cdc1ee86fd142506a618389a6825b04b40c5c1a5181504b60968c5a811f0984047412d818e0f040d481db161607ec1cd8c6706523aec1549399294a179c6e483910caa18bc0c58361091636dc93c93f9025a10120fdc1ff078a1cd48a9955e83b715240ed8b091b0628da0edc1ff0a9218741948c610bb2076c20386d707364e640bc846b131106a606381a50c3a0fb40fd89f307b615240d48c570bca10d49fc8c5883f7069430e83ed07aa07ea1f6cc0d033231720fdc5dd0c3a1e4c39b81a503f6500c37e8c0687ab06946c181a914f50f0633b934d0f62069431a86190ce60f041f683ef07aa0fec4f98935035217e21fdccaf16e62c221f7c1a50c6a19dc3d8867307820fbc1faccaf18c10fbe5c083da87db271450988fb12262e044dc43c1834a18d4339865507820e4444043c187822c1c4dc860f15f5) (ReplayFast.packedGroup 6 0x27c1cb8175011a04c4133854d00a2266c36d8e4b212a05a40b88fa726b2406a028c6770f6247c41aa813f0a4a372a027c13104ce013c0288ec3283e1e3c07e40518a9a07d484a404f819a306436d8c85018d011e046800708e2147401a844d0012139c26c80471832372c60a4047a98a011c026c08d0a82323a023c54d04ce3b0c84c4035800e10a4023803500b62df423886ac808f10a472e84711a8d00d600384e92302006c2708edf02961794a53844d0012139c21482651b36484c11c86e12aca08d4238941518ee15340fa8d1c8037529c0038429096a11c428381e51cb9002600384e70012006c297847106e6153488f401b885248dc0518034801310a42f4947d072a006c00485070c1a457402380b7086e03d41f28abf07d1011e00d80091a7d00d607f89c88047446c73c81712075006e21485e928fa001c27084e929f6286c42682a70552205c0c68a7d1bc62032004c251000e11cc00484e7003602dc1ca85e90a9a137c150915d020a0a841f283e107d24e5c464401b806a3714214800709ce1134004847304a211c41ca85e928fa13a4270814b14fa55948ae8023093a0234066854d008e35bc176848507ca0f8400d8f031d7a39e488484f710cd011e01a88510852001c239825108e20e542f4947d09d213840a58a7d2aca457405a880d023e447c74f8fe907ce38d201ac429000e139c22680090a3a11cc128845908e20e542f4947d09d213840a58a7d2aca457401184d90a1a023406684ef09fa00d400d8485098e02d440684c918ed00d62a686770f721e4484c8f731d3e158c0b080c7114649ea011c7b50a9a447c74f8f7307ce05ac8294009800e139c22685e9085251f427484e109b21f3c2c6824f15ba04c48f7851d08e2098c50d8c77011a19dc3d887b923e21e4409185410ac5001e21480070bd2427ca3e8dc70cfa02d4004836d00a214bc128852b08fa29f402b85d50b1a093c406811f006a0e542278047004616ac30280a480471754011824e808f003c127867d09ba4c9416881b106ca15344644035800e00242f484291b8e19f41b6852f00a211f42ea800f0a564ec41224009a94e001c2f48dc7016a10a4341947d213e29f402b8008803714dc3c1877f269a19dc1858a2516c231b445b8be8801309fc297867d235a121c23e80e301c2007c01a8501022a006c00494fb06e500d628695351171006e2808851056a00241b983951b9a45fca0a40098d4e542c2da8854800f006c1078429000e529c2f291bf090e038c070801f00124c4c011850d0c1a2934a0383cb06e5008e126813104ae31da004c5e51dbe10a499293fb01720202003c01b000e083c02684290012026c8d6848708fa038c2ea80a704ce0bdc02382b100ca21ec68840098036001c107804d085213041a2865d0cc2008c01a800908965542004c4fd012a029c13382f7008e02b4059814b0e7202ac43d92a70012055a023d14d019a51ac36d809718e900d63188429012a453402691ef0a1a31ec0ed825100b24a5c02380cd23560812011c42909820d148a6801b000e083c026808d0baa120c23e825119ee08d407180d101c208dc00f80230a02354c10f82251dba099ca6281ef0cee1b6c84c40238baa1974286929720823ddc1338e5b1c9a24bc554401b800e083c21484fb0036038c0708491088e104c20e91bf0ba9006e00d85e51d91006e2fb801b252e13ec0118007041e10a401a84c1090a46b4208847d0baa18c40e88283190e013c1a483530c2e4c9c97389b313be09e46d0882a809f18c421486a706b2029c79481870a660c5201ac2690bee006c94b920504a2147427d83f70046001c107804d0852127432e84b7006a175423e840d00ba153488f83571d12393402784170e861d04726854d011a04447618dcb1a0a44e202ec5d50cba4a5c0538f29015a153402e887f09a22ab201ac023006a00c44aa8860803713ec01180350062001c10784291b8e343c261865d235a1044248847d0baa18c42e5835910c20d2409580a6800f083c02684290cfa371c68784c30bae1994242822d090e00dc01182692302033c15784290cfa130c24380230bee295c68984fb24ee46c4a5691ad0546001c035801b18ed08b633e808d01c603448c0802100a60abc28680a7298a21342778c7f019a45aa107c429281e4d5c27d820f00a619f48c094e10985083e9ab84fb089a0c4c37e914d0a5e503c026808d0852120c23d85d119ee0cfc11a929701c2007c108828d041e186c51d421184ce0c4c07e83f320ed083e133831311fe0a347618d2d15c615042908f1c840b51ac08841ef8f624d348f88d2706a904462a682670db60592066c93f2a92271c9f885f880af1854156881a80a310a422c8b7e809b16741d6404780ca21ac710401f8f96055c27e850c803754cc33e94c7009a04cc21480512306460406780cd01a2006c25085550cca10a433e9181019e0334250865d021235348c194c700ae007c02383f1068e0d441d4826f162a18448f7927708c2090c89990c522562eec118909280a319f402681330852015c00f833d0042008c02980510a1e314c28693fb08e6118423b854d0c0e184430a8345090e170407180e115360a1c1578367000e0f4c17d401fa3620f446588675272a007c088850c80af10a433e85e91ade371c23984b0809b531c02a85bd009a))) (q (ReplayFast.packedGroup 6 0xf443af92e51399011e02387e50a0901363ef8c54808f19c4023867d2b7e14ac2514047808e333402688ab0195013602381a7199a032c3f2944509d613940a5836e808f069c09b80470c06182c364804d009e511487e84590b81013eacc8b8a809b08643748cec808f0c3418787e504320e5c8d082dd039214ac2c581b519d900d61c8952b0d5d00c66e483290caa023a00dcba307e50026004801b00622ff418b8c508063151c598803117fe360c53c40318dfa006e00d8c02804f322c99f824d01f1006e0038bef0cee4d3430c8d9d011900265f7800780360024297800126ae181c00381fa803700242978001000e0dac004852f0002001c00d8027076a10a409c940f027a15349ab86070dfa50f432885330ba24604051821115623cea013c009281e04f4297800126ae13ec03480251061006e004852f0002001c214801b06d650f200dc009281e4d5c27e852f10a203649f14009800e023402380090036009c01a94a70062079c28e86370f6247c44f681310246049406393c527aa2daa01ac0070036009c4de8b8f001217e4163808d085218dc99187b10bae013a018c5e5001210a4283923704fe18449b34027804e529c63b4027811a002400d899b018e531453e9549000e10a4a2e80270bd2521c02b80b50a3a2722013d45d133600d401882cd004e04d419c89dc80635174642957f0299006e00d86610bd2251200dcc5304e6016429589c9001316740038429027200242878093003604bc1b784770a9a4eea00dc0470852002428684fd000e15340188397028602dc277850f0a3a024c04694c5003626f431e87b10f724d343c08791009a349c2eb888e809b06ac5cf401ba98a023460c80ef00362f8419182d70e462e9200dc9431a4e2d345e988f91609002602380070a9a006c00480308037006c0178131000e10a409c8047011a529c2f280b9264a079c319853306de331411e86a70c2e14041b684d918ee18e43d887b923e21e4409f81231f0215042b44009800e0e5c2a6801b026210a409c804706de3f1c02686610bd235a41338d13210239e407e86db02d20022026c007085204e41b78fc722120efc01b813d033a14cc8c08e79008637a407b903a80630ed403a401b8852006c018947d086e371c23886ad027a147409d84d9007204c40238007009a0e64044404da98a00248a6804d18e100c609e8047000e19940288031105e00b2028c01b0a9a011c2f482b30bca4754a6285d7027a04c400384290272023421b85b70a3a0024589805100ba212433591db024501760f98b6f0f8e01741f182bc80bb1f1c15f82d70a823c72028c1310bd2011c2f280070cca19842eb813b24ba3b5c02e95a516362dba00dc131000e10a409c8047012a06f40df81c3086e147402885d70cc217942a6805d07362dbc0f8801a80bb53140468009162621246384051808e04f409d8095007216dc21b8aab000e0ccc02e81c3008e14740df81bd012a04c40038429027201ac32d80510c2e02e42c7800918ed01460df81bd015a025400384290272153431981f10892104c07294a70a9a001c2148139008e01d41b78051050a171203ac37116de4412035c6670a9a07c400d83711b15017609e80950b6e011c05b8437038606fc00383b500ba01961b78d6880bb011c003854d085204e4650911f00a3153423b88c8808f011c028805d0852021c2fb806480bb011c028805d008e10a4028808728fa01a421b813d0276324c6e384710d5a027c0358d45034a19ca035c8af04d60c12034c429010e00dc032d48700bb02dc04f40518b3a011e21480470a56314c1d688751d62084c27e80d8808f001c02385d70bca01444de81f50bf255a2028c0470bca175c04680072a92266c63a861b00ae1474028923680af1a043c987730f1a31c48fd89dd196a283a028c047085217a4332850710a2129a023c54d000e011c028837100d2088481d4051800e011c4cd8a7d085204e46da854d0caa0dbc7e3911f00a211c423b8d4d11924eec02c8115079e21ca028c99b0a9a030c82181691cf1011e00380471b6a05da023c0070c4226f4214808d0ce607d431b87b123e21e0402885f9008d01464f6842928fa153432a80070272171c4288a7d04a2521c02c8115102621cc04883cb079e02bc8c088c8809f47c43c08047858e20fc8dc84d90982121429b91450bfe2d244718a0a806b2d845d58c6d189e16e4512401b86de085a004c9bd0c7a1ec48f894df018d001e00d8009000e00d4274842900a2029c53e940f0a5e559c02393d10cc2521a023c05708520144003801b006a0024053852f018629f413384e70442138411a804706a61534108804f02c9011e133822106261534108804f008d015e003801b006a00240538051281e13a4ab3852f14fa10a4a1e9486803700d400d4051806a014400dc6fd06e6006a028c08d0012001c01a831309ce13a426c80a704ce503c9ab852f027604f430a84fb23021534108805103e601d40dc81c126b2089403b81e110fa501c120914d0ff6015c76189ef145e15041cf8d9923b9015e2a682671c9642540b48fa680a3002400384e7006a13a4053940f0a5e1534108813d2302099c027901b1c9605c484a404f86263b0c696904f205e148457140479c9641dc83089f5211900d6004800709ce1364214844d006a011c2839237009e) (q (ReplayFast.packedGroup 6 0x94c9a9871b0e0e0b2404e8c99285236ea027c04f001e31c42a38074809f003c0638b1f00ba013c5f6406b801e28a402e8bed018e0c8430e899b026a0cdc38f837d00e90176007805d18e20e3c32a8b1f018e1874036825300d6325c61d8185145206a45d8808b00ef150c046406b801e031c58f806d04a618740358a29030a01d60038c3a80d7003c02e8c710ce21954765806b0bd501b60078aae80d7003c57c953b18e90176007805d29f605e42ac809f14522c7c4cd80c7026a11ac557843f0da50176063800f17622abc0078559013e55240458b1e80af16e462a404f85f22aba01fc00f163d00d61c194bc8063195419486168033136c0038c34802f0c041838aea801f00d400b8085011a00d400c81d9049a00fc00780070cee1ec48f88103269a18641bc8d26801f00d400c800f072e005c01f809f26aa02349e180308033023400b800f144e151400c838f0061006651386770f6247c401f803500ea0934081820900ee2a5428f4017801e00fc01a8635085e001c00b824d00ae017406381f50c6619dc3d891f103d2013c16080190b1a02e456e861680bb00d40038017049a00fc02e809f03ea18f412580c680bb1884035405780ae00d401f81f5000e1f3c15d4057807e00d4003801703ea18f43d895d50cca19843e784ad0c6a173c00780570c32027c6cd836f26c635a47f88dc12a324b24800842680630ca433b814518a1003e31a803f006a19cc036800f0062001c2f38017049a19dc3d8861905fe1e4c6f58d568063179c31a86730cee1ec48f8934d0c324d540468017049a4ddc6938102801f01b401f8035001e01fc4fc8c130c1e0022007c635018e01b401f86730cee1eec39f803500ae01fc040800f0062287c46b81fd17c100c601f81770cee1eec39f805727d200d4036807f03fe01740188a268103176c5028733186501fe2ed865726aa30cc19885b080ef005c126837880db01b400384ac80db188401f86770f6247c43d7803528d6001c036842f0a1a13bc1ed81d508ca551a036c035007e51ac0038017049a19dc3d891f102620cecaa3406581a2195416d403f8c4200fc032806b800e12b429e87fe80cb00d42f38065033e00d403282df002e093401f86770f6247c41bc80c70a7a379a032c03f00d619dc3dd873f269a1864032805d06be001c5e440658cee1ec48f8803500ca031a035c03502ee3724282403f806a00fc02385e7073201b201fc035000e005c12686770f6e1a2402b84ad007e0c042f984d900d605dc04286770f6e1a2418085f30f621c0c3108c3909521ffa035c52b0b1500fe0038035002e093402b803f00d60bf408c406b8cee1ebc3b787b70dea0a5c1388b1d0b9e07d40428b030b8a24ec5678149087a0bba01fc177010a2c7201ac03500d6288c003838b285a30dc126854b046500d602b8035007e01fc03b94fb02f2023403581ce80ef01dc01a806b018e2f9c33b87b10d7647c4a3a80271a0501de02b8035007e01fc33b87b123e2027c03b407f8cee1ec48f88047035201de03b806b018e54e458c403f806a18d401f836f280a060a01fc06b0cee1ee43c88c6b000e13fa01ac635014e031c04081770cee1ec435d91f1004e01dc01f8035286e063c0398cda807f18d404085e926ee19cc0bb86551fa249642ba857706e6220c377803e806b17a41cc81311eb20cec1268035111a0aa41a5807e810319dc9a6806b0c3202346ce8c3680ef01ac5f34075800e0e2a02bc05700ea179caea8aac80af001c03b80570ab2027c04080570ab23a9c4ce89a50bc651aa040c057010217743078a348103082402b407780ee01ac0408a710cee1ec48f88c8b049a1ebc8a9800702662a5c3a58a7e810301dc02b8559000e005c12689270c7a1ec48f88c8b14d2151c1a14077800e291c02b82231491015e0038077018e015c1c5824d0cee1ec48f8833b026a24b203bc07500ae19dc3d891f1133e26a4003838b049a0c6a03ac06b1551015e0358aa9154a015c0468047147e19dc9a686192b96001c548405780ae0e6455285e700db25bc282405780ae021400390bf0cee4d3430c808d2b962a3a032cc8b049a062c00b405782ee01b403a8057154a0e5c31a86710432019202bc07502ee031c02b8007011e04ca03ac17700d601d455283bd149e001c044407580ee05da036c17700d6021c036819d008e01d4550406d810e05dc035806d0caa1aa404083bd011304cc126806b0c32297c4d58a8d075653f2043c177010e2a9402b838f0caa325c09990bf0112023c473899e811f09340448153025a2682044ca4702a6296a043c17700d6298c036c0c700da2a82040c06b149e20dc282407582ee01d403bc047154901d640a8505135101b60a98a5c80d719dc9a6806b0c32036c046406b800e19dc3d880c707ba2a42034c67d05d901764d789eb06f627e202cd32d0131015e00389b080a31834526404f80a219741cb804f05da19f4028865d072e013c172933705da02c4446865b056e273435388b100da4c2c02b875f25ca0fc202bc3bf07a62d6c02587312b324bcc0ac8274809f19740288d17072e19540278fb500ae0084a72404f816e19f402782a080af197432a8fb524920722028c0510302196c32a8397091a0fc433e81c680a31a9c028804b00ae0e5c1f182d902be072202bc9cd000e565c2f7405187a6) (ReplayFast.packedGroup 6 0x10202dc0a121460c4c81180bf015201cc6994041801e3ebc03e803b0c82174c78a905d0082192486080f126f61a3c944815100b642f2058c21515ea2252016c0c7005a0a440028e0f13b6003c2e885d318e500b600785d10ba600140168a510b921e842f985d9154d00b6050803b045600b4372926b198100b6050800f045601042e9803b0c920014016825f14fe0adc2ee8313083202fc87981f30aba36e4761402d801e028411580410076192400285d9005a097415b831321e617cc3d4873f148a56841e483a1074900b600785d9000a17cc3d091f10f4600ec32480070ba21914320807d00f2479c19b802d082a0c742bc87d4805b17644e54005805a0a4c0578005125a003c050852f007602c465f80c08163423c058816926b23e8a060c29301e6010491f8d628163423c0b89016800b003c050852f0dfa00b4149807d00f202bc01d8d91265a26ec11f8dd1000a032c241402d801e02bc29786fd005a37bc05c892d001e1bf401d8def0a5e26ec17e807d00f2431432086451e2a2bd407480c0805b03cc057802d052a424c82e80cd006e107c05840cd801e174401d86450c8214bc847807d019a1d2444a80b7067a0d4c0908fa31fea05a429440cd801e14bc03c8af501d24242016c2fd005a003c065c5d1155902e6860817102d2408c9ac8fae816f480414f406d814224b448691ab044241240b48f90805b003c050852f00fa01e405784830902384c20f8503011618bc8de864b125a198c01689c10c2e02dc435806c816f028466793891f9605c449240b581420daa059c23501c60a1a058c00f00fa01e401d82952126417432486410ba20a1ca1a847b01c63572057cf6f001e14bc28784551eca1744628800f0a5e142427e8f6b0a263c9c9b08f6c81571bf400740a981420e9a045c0a10115029e050826c80130284004408b86d600ea035d0c505220a3c74c8cb121ed017e0b8816f1e7900ee00780a9007641f488c85d10ba6031c49682590161016e22a85068077003c01d85d10a5e461201dc03b272e003c88c85d313763f0c007911719ee44346288513015d00ee00780a9018e24b404580ab014e0adc1c891190ba602c412c907d236a09ac02a803b00b6017c73a8f0100d61ef2058c0a9132902ae00785d12231022e055808b157a003a055c0a10152003474740a7814e02a600780a91cea02ac81b8171015f14bc88a40a9815240dc056911502ce05b47e18a571eb902b6297800e8153003c6c480ad015202840078d130cfa0884a448ce91be22bdc0f081170ba21da2056cd1302aa3d747e18163222a11dc88c40ab815602849c49187222d02ae00780a98a5a003c88a8aff01523d745e88fc302ce05a473a8d13206d02a60b6816f02c640dc73a81551f85029e05083f31d05029601b881305523aea051c24905c5020e0508adb044d010e0218082814305fc007409d9c0239cc04dc51318a1009e6ae847a8003003ca7c80011476186c007800101360284007800106020c1cac2802715c1026e4868127023a009e26d80268037003c00083131746006c07e8e3d202a03ec7774093925a003c00082210225011e2cb88cd035e2ebc12c901b008e4252048c7cb280d023e04382a48117153488b408989f6141a043c0df23bd02168b480568103096419387c9131901d66e682391e9901b6110817c80d73c0480181a31eb900ce019832f236a08ec4c9819480bb031c49181470d65004e11089190b66004a02bc8a10af9013e48d898f1fd625b2026c52b16fa08e401c404980423492023c1f313fd00fe1eb8324804f15048ee40139356293c4958aa1116e29c2007c0470026013c0078027110e0c1c036400f807e003c2f380131bd619cc024800f0a0a00fa007c00f000e0172007c00f018e01dc6c1806c807f013402b800700ba00fc009804f0606031c30e807511650136026800700ba01ac06380470c3a01fe99d808c809b001c02e8013009e0e84026839f004e0ca41cd808d0a860e4c1c38179007e031c0d680470f0a4a1203ac25300d9003e0078c7480d7003ca3b405d801e30ea02bc00f1451013e0078c1a809b003c5d84049801e242a023c00f18a9009e0078bec8027003c027801318e2015c0138a29009a2fb4046890b0a0a31543428c748027003c0098027818e003c046804f008e31c42a08049009a2fb41ca861d0d0219648e58729267e009c0988c3b09b606da02bc00f00ea0b7ca2e4013945201340098bec809b003c0038c3b011a013c02b804718e21504026899b09b602a462a4057801e0134514805d00d631c419e805680eb003c7af406b801e195402786a91ebe031c103957f009901760078a29018e04d44cd404d801e031c32a808d009e2ec442694fb075205e44cd804d14520174638867100d607cc9d682cf234101ae0078bb1009e023406394fb02f2266c0268a2900ba31c432a86a91ebe04d4103917b0365017609a8552809b003c5d8899b29f605e41ba804f008e31c4007808d0a820efc4828c55009a1e2c10081f70311015e0078bb1018e015c4cd401380263152027c00f018e2c7c0278c75183201745f68aaf1b060c0421083dd0f4217cc2528074809f003c027947700d6086402e8bed018e0c8458f807f07362abc1298301156e4d4a03fc00f009e51dc035821900ba2fb40638321163e333417e9395155e)))) (q (q (ReplayFast.packedGroup 6 0x1d60738117005a198c330804100e601d2073c11701d2010206ac0d5022e00b402086610cc6039c074c0a92639039e17582e901524c6a06acd710a2e044c0c4802d0cc2198c13b8074811f07840f5806f82f624b2008c007002100f60bb80bb00220ff401e40438ab6410a01ec0af261e338c874803d002a008c88f80f308ea39e201ed0e901aa00d60c98aac8047447c220847508ce1d5473c91090d320a4c0214011817601bc0579043002203a49878ce30d82444442b88c701ce04240868f03004639e4047803d26f61a3c33d82c3058a074c0b991051f8e00d40a480ef06b643541ba9293002903a601d9043017617c4008408fa086348c81d9035010e134ca1080c50aaa3fbc81981ed03063e3414585130cd20052008d0e321d2134c8d1930f011e155401d902b03da00447dc40d5a63a0a2c98981171e9a00b205dc0bb00764c3c88740bb8be24382058ca8b060e0412057c0a90255027e0398c7281173f1c81d910f0a26061a040c1210af9019607c815f065500de145815d016a15ba002c037015a02bc0028d1302a201944968c95234644ec0b3904a806f02bc0028c9501a202b4689815114ae486c2a78fe2800b001405780370116381a01bc00500ca02bc04080b1006e3a5c056809f0152468c04380f11cdd00de05780ab007637bc5de80ad09022bd408e81230152480471c8037051102c60568e95016238c40b3892c816302040a080ad0076036444f8145027602d40d389c106ce07842a78e96810302b40588e9480cb00140578065010102c609f816301363a2c04fc4d50111020604580811c0d022e08f93611d2d020605680810116022426a8e96811702a474c4089846a333c04440819d2a3a2c240851301523142032c0ad015e02ac01d8d13192a32c490d867d14ae531c05a81a702a203440738065138202046c887b504ce3c5411d839905d2140c330854f02663574825808b227644c47f191290a260fe422281d321ad022e89d81671fc50206040803b015e069c05a8a57015a531c4e08367192a19f4689815100a632c4055808b02960e4c04f408b815a054413f808b08de046a04fc1c9006a0b8c04f408b815a09fc063816f08de02ea040c0af0102325433e80d1243632c468980ab1bde02b40a8808b01624c74171854f209642440e180fc816302bc68980ad02a23254a6380530502273c8d181c7209502060578005015600ec6f78bbd01023a6408e8123015202c401bc03b286a4c740028e69015a3a540038bbd015e0d4c703803701aa033c071827d1aba3a2c23d851300c206dc4e788d105c500de01d80ad177a001405782871eee00dc57a80e91d2d02060568e95000e327c055803b1bde391c17e82f1033a0d4c70381351c6205440b38081018d067617894391ae204cc330866300fa067417540a18142561a0e3c0a11291013e050804e8027028400940658142019202cc0a100b1005e050801683870284696419981420662015c0a10055003e0eb800e837f028426241bd81420b9a0dbc0a115c500d60508034836b0284a4440e981d2003a03dc0a100f5064e0508192834302840d041b38ad6003a0d8c0a1085506b6050944c8357028469441a9801e02841db41a7814237420d2c0a11475068e050959c833f0284592419d81421aaa0cac0a1167d063e0508b90831b028452c418b81421c9a0c4cbf9001d061e0508964830b2bfc00741838ed2003a0c0c0a110ed0266050809882ff02844b7417d814234320bbc0a11e5505d6050907082df028448c40dd814203720b6c0a1290505ae71d800e82d3028469d41658142203a0b1cac1001d058605086ec82bf0284558400d814200320acc0a113dd054e0508ce882a336e4007414da37a003a012c0a10049052e0508ce682930284a5d4147814245920a2c0a12711050ea49800e827f0c5c007413b8142550a09cc0a129a504dea59800e826b028494641339912003a097c0a123d904b68d4800e8257461400741278ca6003a092c64b001d048e322800e824319b4007411d8c82003a08cc63f001d045e317800e822718b4007411181422eca082c0a117e5040e0508bf681ff02845fa40fb81420ee207cc0a1076903de0508c0e81e3028418c40ef81420eea072c0a10449036e050821c81b3028411040cd8142258a065c0a112d103060508b34817f028459940b98142304a054c5d1001d01f6050831280f3028454040738ba6003a035c649001d0106328800e805b193c00740278c8e003a002c0af00f201f4013802d000a01ac050800f0076374405580411e2901b6281848280d701ac8494005801e001401380af011614bc00780a10c5e46f403e807909061204030850308024cc459f806d1036185c4358d5c80b702845744005800a009c87b402d801e009c002807d00f202bc01d90f7005a38e4020c503008100b601380af011600ec03e8079001e0d2401680418a5e120a016c5030b7e3842013c00f000a02bc01d86490ba61744016808b004e37bc98e943506a60d3402d9073219a43b402080fd1d760b8c4b081151ffd016e050807d00f22cfc1788e39050e140c01b9050808343cc0b48fba804f003c050803b0ba2190432490a3167e009c05c8040804f01f403c86150a06009a020c00f014200ec04580c7125a428c393833d0ba6190403e8f1520ba09644b5805b0f96) (q (ReplayFast.packedGroup 6 0x10c420f842f082a00e4024808d028a461c06c817d103e001c28486070c2a008c00181e103be082c8c1801106ce08e4a168c73002a2ab402f90950622392a00ac59b00b1000e06c817d103e001c0118c39011a150c0da81450fce060428484fd02ae461c06c802318a22f0401a8003002a294c0bc8b0100c5012600780390a12181c27e80070862107c2178415004604840a6834108de078c9b080830aae466c0ca80110452014c138823900924c7476a942900aa016c030caad00bf31cc12c80c680b750b4702808d00b231cc2cf879d0dee2ab414b829901e60c445a394571fed01660638961097a20842a1897680ab004419e8b39018e24b402a821b1c8241b47d080f30a51015670b8ffd052a3fca029c00f0a12181c0a68007004602340908341010600440f1855701c6035c27e93610c2a184430684ef0862107c217841506ce05b4029817907062c54126805500461e543bf85390a8630e202ad41718e5014e1c980ed2af100e620f8023046a11540b58144801f107c011800f046a114467b81630289003e68980388017003c00540518916002a025c353001501261a6800a808b048c0054043823a002a020c119001500fe035800a80770d3c0054027804e002a01cc00b000e00e401d812308ce062c0cf81950aae511a01dc10b01ba4d64011936d22f200ec304811700ca00fc9cc838d10fa21449bc403980724db4003803b007b045c008403b829a068a01cc00b000e107c33f80390156140c0309359004604740918e2f016e00ec38980b503820d9c3338dc300b217aa01dc00b1e2a19fc0118713016a07041a386670c2e17ac05185928073196c3018499024a012c92d846f19d5008e0548022806319f4689815303ba072a011c0ad004500b65e78d8314d5008e00580b50046044c09286630cc205fc09080d91b9e196c00389c10346185c70980710e71008e08981250242198c32d807b01b2373c00880071382068c01186171a2601b2011c50f0a1256340dd81a88033412402f8e30802f17c41464015873204e2008c0b500150036005847b00d611f2005c0ad001a002c090812d005a119c30388748017002c006845b000e00f2005c0af001a049c02086630c12045c005843d223e133c0539177041a07b403a400b8016008c057800d099a0222005c00b00f90036057803b001a02ac005807d04ce004403c85f120d64edc0a740118016099c03e8011034a41ac0a7945f02b10046005807d002e41ac12a8aba801b00ec0c29043001a022426a814500aa31ba006c00b022e01040398267030a01f401d800d002243a484080a1000e056426d8c288023045c016865b030a021c2aa80c503da060a006c185001601f400684850021003626b81850a99002e00a80e1001a045c0208073015e00b432d800b003206fc1948a9b06c500660068117005a00540ca80e3008201cc331865b0cc2002ca208b272c56040200ac00d030a00e400c8015000e44da011c00701750056006800b002a045c02080390032116c2338031221e39e488490e907f203cc0114039801a045c020800b00722cbc93b4039801a045c020846f14ae143a018c00d030a002c3094019801a002c08b802d0cc2196c331817f015e01040398019008611ec20f8051022e0cb408082470b2600e40188048808702bc044401983160bf401d8045001a045c0208073015e0614021801918d1010e00680af030a014c021800700ee30c2029cd83018d01160068117008201cc0058aa9008a0e6c1ae814302ad01162ec80af030a01e45288aa3008613e2006c05b00a649bc022800b002a02bc7bc93631ab22f44094818b273201a4006911b1ec206348504069802a057c0ad405b9952014e02280af0016014c0ba814701f20e4402d8069011e01bc49687eb01b603940cb81b902424694304802c80d30054a9e808b046a0274628829315090036496800d02b5014e057805300d20222045d5191c7e01cc4dd406980a6011400580d101c2065426a806901ca1e9a034c4d5099a058a029c0450016005405780530116446c034809c8117014c0578075008a15341c886a7024200b43048ebb026e002c169819a80d32ab414990e880a7002c05780750722310c00a8069008a062c0ca808b0fde3aec304802d0242410c2aa809d155a0104148807321020b64029408b832a062c067810b021e05ec01d808b02421f6a045d0430aaa01540c74053832a062c3f78ebb0c2a1824197802d019206aa022c0af00a6062c0ca8107035a1fbc33e8045011601d475d8609065e00b402081ab00e63ab2045c053032a02bc6678463012901d60af80699f8243fc04d9102808b19f40298107032a062c3f781ad0016005415b8a5724de05540ae81c50e1a06440b290d320663d6c77f80eb008a327202ac5612075014e034846f00aa0264057800b0a0e143c0298f8b01f2027a034c055024e1984331806880ab01d4020860704f602bc03a81270cc621e404a8457025a410c330805508f2309433e848d028e468c19580f500ca06c41358c5107b214840454095878e010203ac05500e609ac11d80750cc2198c7d4407588de0f1c016400b81aa01d46b880e7012a044c0c4802d00163d3204ac0d500ea039c6b880950512252ca1980211e9a0294093809f955a031c0af907b04b2027a03ac0d500ea039e0c581950935) (ReplayFast.packedGroup 5 0x50b409881f3002606cc6428a50802750b400980150033150c5a0401596ba0dfc0604013802620846c28c848027150c5e38f2f0205003e00080090022045c0568125000e04cc05580231076020421d8027136e143c30a84fd011a13ec09884b30aae02140698367009a50b4556800f12c2031c995854312f5003e02f88fe8003031c00480ab000e0004a16800f002604c4099808d003200545f040198a824cac30e802d0a4256443218110802b4cfc8e5861d035e572c61840138002003c0988007015625840638d33265602342a092dc801f00240088117015a04940038133015602342878509082a000c218846f09fa003c5d18d33002a2652007d39702ae0eccae040018022002408b80ad024a001c09980ab01b200c4000808d0a1e142423784fd001e2e8c0ab818b0a9a0364015902f0be20062007c809018e24b4699875313290006018801101b2002408b80ad024a001c0558131003a1ed400289c1006a1054281843108de46ac0008367029606fc097808d1b2a20249c1800f1c4e062c30b80130b06011a007c809037e052c06c87eb02d20b8c009801700b900060088031006a10c48d58009022e02b4092846f082a02ac3da885101b2001c0998287263a033c1788d9505c60234000828d001d00d60088851057202b400481330a0e030c0068235016603840df8090806300240088117015a04940038133136e119c67186c10c2a143c05e80fb06ce21441434027815a002423a8469078e0492011cf710013004400381210a9a002401a8031008a048401380490a42008c0ca91371c2646c40208aa4804702ac0258045004e008c5be807104d5008e0558031001200d4024852100a600e409080230bb2186c33180450cc20bb433e8055060e02c482982b70a4207e4373807e80ab40bc0b88e6c80a70484063807d04ce0284aab9076809704840048035009214840638031011a2a8c61885431b05012602280272281008e09081450045010609080c70cc60114020802709061054001842100ce2f8401d804b117500e601c81210a9900e60048035024202e402280270a42450201ac031125a031c0908035019615fc0664035806224b4063812105362642004c0310242002401a80c712fa0a6c4964035818e048462480090062186c101829b150e151c1bb403181560484018800912fe30845a48c4523822a5c2a3861d04063242018c1210062031c4968977131a068430e87c880630484018852118d500c6090803101ee02fc1e680fe8063031c0908c6b0c3a080c6808a8d060e15942a0808c8047198c0228121004e008c73e80d9011200c4240400fa9f203f402c4003801e))) (q (ReplayFast.packedGroup 4 0x2400280010caa010c055843102661c4a005c0010caa010c05580050a063c5401f8003001211bc09983930022002c01d899900c223fa002c003001204cc01f80010a0e00149bb8393027a004499e8051001a09340468007001204cc055942d18e630e42a18096801b001c05580011f1617aa002c03f0a0e13f49bf80050c2a010c0038009026600040088851018611ec00680df07621b04143819906cd003601f80c308f6000c00380090266007c02b817719c60a1c0498b4f1559001601f850709f613f430a81310006010c0038009026602ac231845b046a008c00280e301c2065400f800d1b22003c0598037002e0d9c0638d3307361874027400d90a2008401f850709f60024099823501c2007c22d8003000e124c23184fd0002003408a899911de30e2006c39301a2035c076934a80070024099803f0086000432a80030a0e143c30a84fb1a26004c0068579028a08d2009c03f0006141c27d84fd0c22143c02180070156000432a8009021a03740098021005e03b42f593771e51004e01f80030a1e043406e85070c2a000400781bd02c23e6a007c001004a2aaa000c0ab001204cc00380ad001e07cc0008003011a143ca168015002604c402f81b3265629ca00ac019002a2942009c0ab001204cc0038001015a003c001850f011a) (q (ReplayFast.packedGroup 2 0x1e01f8005011a000c004850f0876001c0058809082a04cc055800d29f22804639400d807e001428784310a121ce40068011001204cc000839100a23e2a006c00b007e0014287800100660e44653400b802200fc0018009000a143c21d84310a1204cc0009377072605f40e68051001a0b8465340058016) (ReplayFast.packedGroup 1 0x1015a002401e81248003000432a803f008602ac00180050a1e142422a846708de1844008800701a6372499680290035)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39149 : (runProg 6 (evenMask 217) (s39149,get4 s39149 0) p39149).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1_H4_R1_H1_R1.H3 := by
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
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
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
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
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
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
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
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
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
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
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
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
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
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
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
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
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
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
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
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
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
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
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
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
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
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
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
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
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
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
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
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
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
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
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
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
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
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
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
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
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
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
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
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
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
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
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
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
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
  have Z2772 := (m.sepC 53 (by decide))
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
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2881 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2882 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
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
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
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
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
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
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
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
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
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
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3979 := (m.poolC true [11, 19] [4] 0 0 (by decide))
  have Z3980 := (m.poolC true [11, 19] [4] 0 1 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4032 := (m.poolC true [11, 50] [4] 0 1 (by decide))
  have Z4033 := (m.poolC true [11, 52] [2] 0 0 (by decide))
  have Z4034 := (m.poolC true [11, 52] [2] 1 0 (by decide))
  have Z4035 := (m.poolC true [11, 52] [4] 0 0 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4054 := (m.poolC true [13, 21] [2] 1 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4105 := (m.poolC true [13, 52] [2] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4135 := (m.poolC true [19, 28] [4] 0 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4174 := (m.poolC true [19, 52] [2] 1 0 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4190 := (m.poolC true [21, 25] [2] 1 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4230 := (m.poolC true [21, 49] [2] 1 0 (by decide))
  have Z4234 := (m.poolC true [21, 50] [2] 1 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4297 := (m.poolC true [25, 52] [2] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [2] 1 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4337 := (m.poolC true [26, 44] [2] 0 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4353 := (m.poolC true [26, 52] [2] 0 0 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4355 := (m.poolC true [26, 52] [4] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4406 := (m.poolC true [28, 52] [2] 1 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4437 := (m.poolC true [31, 44] [2] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4537 := (m.poolC true [37, 52] [2] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4633 := (m.poolC true [44, 52] [2] 0 0 (by decide))
  have Z4634 := (m.poolC true [44, 52] [2] 1 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4641 := (m.poolC true [44, 59] [2] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4713 := (m.poolC true [52, 59] [2] 0 0 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5878 := (m.poolC false [5] [57, 60] 0 1 (by decide))
  have Z5890 := (m.poolC false [12] [57, 60] 0 1 (by decide))
  have Z5898 := (m.poolC false [17] [57, 60] 0 1 (by decide))
  have Z5918 := (m.poolC false [30] [57, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [46] [57, 60] 0 1 (by decide))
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
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6009 := (m.poolC false [3, 39] [57] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6017 := (m.poolC false [3, 46] [57] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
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
  have Z6072 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6089 := (m.poolC false [5, 46] [57] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 33] [60] 0 1 (by decide))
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
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6337 := (m.poolC false [15, 46] [57] 0 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6513 := (m.poolC false [23, 39] [57] 0 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6521 := (m.poolC false [23, 46] [57] 0 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6589 := (m.poolC false [30, 46] [57] 0 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6641 := (m.poolC false [34, 46] [57] 0 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6661 := (m.poolC false [36, 46] [57] 0 0 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6677 := (m.poolC false [39, 46] [57] 0 0 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6689 := (m.poolC false [43, 46] [57] 0 0 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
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
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 30] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 20, 46] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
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
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [20, 39, 46] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 46, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [36, 46, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  intro h28 h30 h47 h52 h55 h56 h63 h64 h76 h84 h90 h100 h106 h107 h109 h110 h117 h120 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := posOk (f:=f) (i:=55) ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mpr h55)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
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
  have u42 := (R u106 Z2136 106)
  have u119 := (R u55 Z2825 55)
  have u53 := (R u63 (R u56 (R u55 Z2827 55) 56) 63)
  have u51 := (R u63 (R u56 (R u55 Z2830 55) 56) 63)
  have u39 := (R u63 (R u56 (R u55 Z2833 55) 56) 63)
  have u23 := (R u63 (R u56 (R u55 Z2834 55) 56) 63)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u122 := (R u126 (R u121 (R u106 Z2997 106) 121) 126)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have good : Claims4 f s39149 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4022 u76 76),(R Z7353 u28 28),(R u1 Z3 1)⟩,⟨Z776,Z5006,Z776,Z776⟩,⟨(R u65 Z1689 65),(R (R (R Z5621 u53 53) u107 107) u117 117),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R (R u57 Z2948 57) u61 61),(R Z6754 u28 28),(R (R u57 Z2948 57) u61 61),(R (R u57 Z2948 57) u61 61)⟩⟩,⟨⟨(R Z163 u36 36),(R (R Z4296 u51 51) u90 90),(R (R Z7528 u28 28) u47 47),(R Z163 u36 36)⟩,⟨Z958,(R (R Z5122 u51 51) u84 84),Z958,Z958⟩,⟨(R u100 Z1869 100),(R Z5942 u47 47),(R u100 Z1869 100),(R u100 Z1869 100)⟩,⟨Z3323,Z6857,Z3323,Z3323⟩⟩,⟨⟨(R u71 Z363 71),(R (R (R Z4695 u51 51) u53 53) u117 117),(R Z7736 u28 28),(R u71 Z363 71)⟩,⟨(R u56 Z1195 56),(R (R Z5280 u51 51) u107 107),(R u56 Z1195 56),(R u56 Z1195 56)⟩,⟨(R u106 Z2166 106),(R Z6228 u52 52),(R u106 Z2166 106),(R u106 Z2166 106)⟩,⟨Z3524,(R Z6996 u28 28),Z3524,Z3524⟩⟩,⟨⟨Z618,(R (R (R (R Z4872 u53 53) u76 76) u107 107) u117 117),Z618,Z618⟩,⟨(R (R Z1472 u30 30) u61 61),Z5441,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R Z2506 u110 110),(R Z6524 u47 47),(R Z2506 u110 110),(R Z2506 u110 110)⟩,⟨Z3735,Z7184,Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z4064,(R Z7413 u28 28),(R u65 Z22 65)⟩,⟨(R Z807 u76 76),Z5040,(R Z807 u76 76),(R Z807 u76 76)⟩,⟨(R u100 Z1741 100),(R Z5719 u107 107),(R u100 Z1741 100),(R u100 Z1741 100)⟩,⟨(R u63 (R u57 Z3019 57) 63),Z6779,(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩⟩,⟨⟨Z265,(R (R Z4355 u53 53) u117 117),Z7582,Z265⟩,⟨(R (R Z1046 u23 23) u53 53),(R Z5172 u84 84),(R (R Z1046 u23 23) u53 53),(R (R Z1046 u23 23) u53 53)⟩,⟨Z1928,Z6012,Z1928,Z1928⟩,⟨Z3376,Z6884,Z3376,Z3376⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4751 u76 76) u84 84),(R Z7779 u47 47),(R u65 Z418 65)⟩,⟨(R u57 Z1242 57),(R Z5316 u90 90),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2249,Z6308,Z2249,Z2249⟩,⟨Z3572,(R Z7043 u28 28),Z3572,Z3572⟩⟩,⟨⟨Z654,(R Z4906 u84 84),Z654,Z654⟩,⟨(R u63 Z1560 63),(R Z5489 u51 51),(R u63 Z1560 63),(R u63 Z1560 63)⟩,⟨Z2598,Z6632,Z2598,Z2598⟩,⟨Z3827,Z7206,Z3827,Z3827⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4138 u84 84),Z7464,(R u1 Z38 1)⟩,⟨(R u65 Z849 65),(R Z5071 u84 84),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R (R (R Z1788 u36 36) u39 39) u51 51),(R (R (R (R Z5792 u53 53) u107 107) u109 109) u117 117),(R (R (R Z1788 u36 36) u39 39) u51 51),(R (R (R Z1788 u36 36) u39 39) u51 51)⟩,⟨Z3106,Z6797,Z3106,Z3106⟩⟩,⟨⟨Z298,Z4443,Z7623,Z298⟩,⟨(R Z1097 u30 30),(R (R (R Z5204 u53 53) u90 90) u117 117),(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨(R Z1971 u110 110),Z6072,(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨Z3428,Z6903,Z3428,Z3428⟩⟩,⟨⟨Z493,(R (R (R Z4790 u76 76) u90 90) u107 107),(R (R Z7849 u47 47) u52 52),Z493⟩,⟨(R Z1363 u28 28),(R (R Z5368 u51 51) u90 90),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u62 Z2351 62),Z6372,(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3620,(R Z7079 u47 47),Z3620,Z3620⟩⟩,⟨⟨Z690,Z4935,Z690,Z690⟩,⟨Z1614,(R Z5534 u109 109),Z1614,Z1614⟩,⟨(R Z2660 u119 119),Z6716,(R Z2660 u119 119),(R Z2660 u119 119)⟩,⟨Z3873,(R Z7248 u28 28),Z3873,Z3873⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4230,(R Z7498 u47 47),(R u65 Z70 65)⟩,⟨Z897,(R (R Z5097 u51 51) u84 84),Z897,Z897⟩,⟨(R u100 Z1853 100),(R (R (R Z5824 u53 53) u109 109) u117 117),(R u100 Z1853 100),(R u100 Z1853 100)⟩,⟨(R u126 Z3201 126),(R Z6826 u47 47),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R u71 Z331 71),(R Z4623 u109 109),(R Z7690 u28 28),(R u71 Z331 71)⟩,⟨Z1121,Z5236,Z1121,Z1121⟩,⟨(R u100 Z2057 100),Z6144,(R u100 Z2057 100),(R u100 Z2057 100)⟩,⟨Z3473,(R Z6936 u28 28),Z3473,Z3473⟩⟩,⟨⟨Z548,(R (R (R Z4822 u53 53) u76 76) u117 117),Z548,Z548⟩,⟨Z1390,(R Z5406 u90 90),Z1390,Z1390⟩,⟨Z2472,(R Z6456 u28 28),Z2472,Z2472⟩,⟨Z3671,(R (R Z7134 u28 28) u47 47),Z3671,Z3671⟩⟩,⟨⟨(R u71 Z739 71),Z4968,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1646,(R (R Z5568 u53 53) u117 117),Z1646,Z1646⟩,⟨(R u62 Z2790 62),Z6736,(R u62 Z2790 62),(R u62 Z2790 62)⟩,⟨(R (R Z3978 u76 76) u84 84),Z7283,(R (R Z3978 u76 76) u84 84),(R (R Z3978 u76 76) u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),(R (R Z4032 u51 51) u76 76),Z7378,(R u1 Z7 1)⟩,⟨Z781,(R (R Z5021 u107 107) u109 109),Z781,Z781⟩,⟨(R u65 Z1698 65),(R (R Z5627 u51 51) u109 109),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u121 Z2957 121),Z6760,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R (R Z188 u76 76) u84 84),(R (R (R Z4300 u53 53) u90 90) u117 117),Z7542,(R (R Z188 u76 76) u84 84)⟩,⟨(R Z967 u84 84),(R (R Z5140 u84 84) u109 109),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R Z1893 u39 39),Z5968,(R Z1893 u39 39),(R Z1893 u39 39)⟩,⟨Z3335,(R Z6861 u52 52),Z3335,Z3335⟩⟩,⟨⟨(R u71 Z367 71),(R (R Z4715 u53 53) u117 117),(R (R Z7745 u28 28) u47 47),(R u71 Z367 71)⟩,⟨(R u56 Z1202 56),(R Z5286 u109 109),(R u56 Z1202 56),(R u56 Z1202 56)⟩,⟨(R (R (R u106 Z2185 106) u110 110) u122 122),Z6248,(R (R (R u106 Z2185 106) u110 110) u122 122),(R (R (R u106 Z2185 106) u110 110) u122 122)⟩,⟨Z3534,(R Z7019 u47 47),Z3534,Z3534⟩⟩,⟨⟨Z625,(R (R (R (R Z4879 u53 53) u76 76) u109 109) u117 117),Z625,Z625⟩,⟨Z1497,(R Z5459 u51 51),Z1497,Z1497⟩,⟨(R u121 Z2535 121),(R Z6552 u28 28),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3756,Z7189,Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z4104 u51 51),(R Z7431 u47 47),(R u65 Z26 65)⟩,⟨Z811,(R (R Z5052 u53 53) u117 117),Z811,Z811⟩,⟨(R u106 (R u100 Z1749 100) 106),(R (R Z5727 u51 51) u109 109),(R u106 (R u100 Z1749 100) 106),(R u106 (R u100 Z1749 100) 106)⟩,⟨(R u63 (R u57 Z3031 57) 63),Z6784,(R u63 (R u57 Z3031 57) 63),(R u63 (R u57 Z3031 57) 63)⟩⟩,⟨⟨Z270,(R Z4386 u107 107),(R Z7588 u28 28),Z270⟩,⟨Z1054,(R (R (R Z5179 u53 53) u84 84) u117 117),Z1054,Z1054⟩,⟨Z1939,(R Z6024 u52 52),Z1939,Z1939⟩,⟨Z3384,Z6888,Z3384,Z3384⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4761 u76 76) u84 84),(R Z7809 u47 47),(R u65 Z427 65)⟩,⟨(R u121 Z1274 121),(R (R (R Z5323 u53 53) u90 90) u117 117),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R (R Z2264 u36 36) u42 42),Z6324,(R (R Z2264 u36 36) u42 42),(R (R Z2264 u36 36) u42 42)⟩,⟨Z3596,Z7049,Z3596,Z3596⟩⟩,⟨⟨Z663,(R Z4914 u84 84),Z663,Z663⟩,⟨Z1580,(R (R Z5495 u53 53) u117 117),Z1580,Z1580⟩,⟨(R Z2607 u122 122),Z6656,(R Z2607 u122 122),(R Z2607 u122 122)⟩,⟨Z3832,(R Z7213 u52 52),Z3832,Z3832⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4162 u84 84),Z7479,(R u1 Z42 1)⟩,⟨(R u65 Z856 65),(R (R (R Z5079 u84 84) u90 90) u107 107),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u100 Z1794 100),(R (R (R Z5798 u53 53) u107 107) u117 117),(R u100 Z1794 100),(R u100 Z1794 100)⟩,⟨Z3117,Z6802,Z3117,Z3117⟩⟩,⟨⟨(R u71 Z318 71),(R Z4518 u107 107),(R Z7628 u52 52),(R u71 Z318 71)⟩,⟨(R Z1102 u30 30),Z5215,(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨(R Z1976 u110 110),(R Z6089 u47 47),(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨Z3443,Z6909,Z3443,Z3443⟩⟩,⟨⟨Z503,(R (R (R (R Z4795 u53 53) u76 76) u90 90) u117 117),Z503,Z503⟩,⟨Z1369,(R (R Z5384 u90 90) u107 107),Z1369,Z1369⟩,⟨(R u62 Z2364 62),(R Z6392 u47 47),(R u62 Z2364 62),(R u62 Z2364 62)⟩,⟨Z3641,Z7088,Z3641,Z3641⟩⟩,⟨⟨(R Z702 u110 110),(R Z4946 u90 90),(R Z702 u110 110),(R Z702 u110 110)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R Z5538 u53 53) u117 117),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R Z2664 u119 119),Z6720,(R Z2664 u119 119),(R Z2664 u119 119)⟩,⟨Z3877,(R (R Z7255 u28 28) u52 52),Z3877,Z3877⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4246,(R Z7510 u52 52),(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z913 u84 84),(R Z5104 u84 84),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R u100 Z1857 100),(R Z5838 u51 51),(R u100 Z1857 100),(R u100 Z1857 100)⟩,⟨(R u63 (R u55 Z3229 55) 63),Z6834,(R u63 (R u55 Z3229 55) 63),(R u63 (R u55 Z3229 55) 63)⟩⟩,⟨⟨(R u7 Z335 7),(R (R (R Z4635 u53 53) u109 109) u117 117),(R (R Z7694 u28 28) u47 47),(R u7 Z335 7)⟩,⟨Z1126,Z5241,Z1126,Z1126⟩,⟨(R u100 Z2069 100),Z6176,(R u100 Z2069 100),(R u100 Z2069 100)⟩,⟨Z3500,(R Z6961 u28 28),Z3500,Z3500⟩⟩,⟨⟨Z555,(R Z4831 u76 76),Z555,Z555⟩,⟨Z1427,Z5420,Z1427,Z1427⟩,⟨(R Z2480 u64 64),Z6472,(R Z2480 u64 64),(R Z2480 u64 64)⟩,⟨Z3690,Z7159,Z3690,Z3690⟩⟩,⟨⟨(R u71 Z746 71),Z4973,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1652,Z5575,Z1652,Z1652⟩,⟨(R u126 Z2818 126),Z6741,(R u126 Z2818 126),(R u126 Z2818 126)⟩,⟨(R Z3983 u76 76),(R (R Z7290 u47 47) u52 52),(R Z3983 u76 76),(R Z3983 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R (R Z4036 u53 53) u76 76) u117 117),(R Z7392 u47 47),(R u1 Z14 1)⟩,⟨Z787,(R Z5029 u109 109),Z787,Z787⟩,⟨(R u65 Z1704 65),(R Z5633 u51 51),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u121 Z2961 121),Z6766,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4334 u107 107),(R Z7558 u47 47),(R u7 (R u1 Z206 1) 7)⟩,⟨Z973,(R (R (R Z5144 u53 53) u84 84) u117 117),Z973,Z973⟩,⟨Z1898,Z5984,Z1898,Z1898⟩,⟨Z3352,Z6869,Z3352,Z3352⟩⟩,⟨⟨Z386,(R Z4736 u76 76),(R (R Z7756 u28 28) u47 47),Z386⟩,⟨(R Z1229 u84 84),(R Z5293 u51 51),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨Z2191,Z6272,Z2191,Z2191⟩,⟨Z3548,(R Z7031 u47 47),Z3548,Z3548⟩⟩,⟨⟨Z637,(R (R (R Z4885 u53 53) u76 76) u117 117),Z637,Z637⟩,⟨(R u126 Z1535 126),(R (R (R Z5477 u53 53) u107 107) u117 117),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R u121 Z2548 121),Z6576,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3762,Z7197,Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4114,(R Z7442 u52 52),(R u65 Z30 65)⟩,⟨(R u1 Z825 1),(R Z5060 u84 84),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u106 (R u100 Z1753 100) 106),(R Z5733 u51 51),(R u106 (R u100 Z1753 100) 106),(R u106 (R u100 Z1753 100) 106)⟩,⟨(R u121 Z3059 121),Z6788,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z290,(R (R Z4405 u53 53) u117 117),(R Z7592 u28 28),Z290⟩,⟨(R Z1073 u117 117),(R Z5193 u90 90),(R Z1073 u117 117),(R Z1073 u117 117)⟩,⟨Z1951,Z6040,Z1951,Z1951⟩,⟨Z3390,Z6892,Z3390,Z3390⟩⟩,⟨⟨Z440,(R Z4771 u76 76),(R Z7824 u47 47),Z440⟩,⟨(R u121 Z1280 121),(R (R Z5343 u90 90) u107 107),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u100 Z2285 100),(R Z6337 u47 47),(R u100 Z2285 100),(R u100 Z2285 100)⟩,⟨Z3611,Z7055,Z3611,Z3611⟩⟩,⟨⟨(R Z673 u30 30),(R Z4921 u90 90),(R Z673 u30 30),(R Z673 u30 30)⟩,⟨Z1591,(R (R Z5504 u53 53) u117 117),Z1591,Z1591⟩,⟨(R Z2612 u122 122),(R Z6677 u47 47),(R Z2612 u122 122),(R Z2612 u122 122)⟩,⟨Z3859,Z7223,Z3859,Z3859⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R (R Z4174 u53 53) u84 84) u117 117),(R Z7484 u52 52),(R u65 Z62 65)⟩,⟨Z868,(R (R (R Z5083 u51 51) u84 84) u90 90),Z868,Z868⟩,⟨(R u100 Z1845 100),(R (R (R (R Z5807 u51 51) u53 53) u107 107) u117 117),(R u100 Z1845 100),(R u100 Z1845 100)⟩,⟨(R Z3121 u122 122),(R Z6808 u28 28),(R Z3121 u122 122),(R Z3121 u122 122)⟩⟩,⟨⟨(R u71 Z322 71),(R (R Z4590 u107 107) u109 109),(R Z7641 u52 52),(R u71 Z322 71)⟩,⟨Z1108,Z5220,Z1108,Z1108⟩,⟨(R u71 Z2016 71),Z6112,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z3451,(R Z6915 u52 52),Z3451,Z3451⟩⟩,⟨⟨Z518,(R Z4806 u76 76),Z518,Z518⟩,⟨Z1374,(R (R Z5391 u90 90) u109 109),Z1374,Z1374⟩,⟨(R (R (R Z2450 u107 107) u109 109) u127 127),Z6416,(R (R (R Z2450 u107 107) u109 109) u127 127),(R (R (R Z2450 u107 107) u109 109) u127 127)⟩,⟨Z3647,Z7102,Z3647,Z3647⟩⟩,⟨⟨(R u7 Z707 7),Z4955,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1637,(R (R (R Z5555 u53 53) u107 107) u117 117),Z1637,Z1637⟩,⟨(R u100 Z2700 100),Z6727,(R u100 Z2700 100),(R u100 Z2700 100)⟩,⟨Z3881,Z7266,Z3881,Z3881⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4263 u90 90),Z7516,(R u71 (R u65 Z115 65) 71)⟩,⟨Z917,(R Z5109 u84 84),Z917,Z917⟩,⟨(R u100 Z1861 100),(R (R Z5848 u53 53) u117 117),(R u100 Z1861 100),(R u100 Z1861 100)⟩,⟨(R u126 Z3306 126),(R Z6839 u28 28),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R u7 Z339 7),Z4650,(R Z7715 u47 47),(R u7 Z339 7)⟩,⟨(R u71 Z1161 71),(R Z5259 u107 107),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u57 Z2095 57),Z6192,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3506,Z6978,Z3506,Z3506⟩⟩,⟨⟨Z564,(R Z4836 u76 76),Z564,Z564⟩,⟨(R (R Z1445 u76 76) u84 84),(R Z5426 u51 51),(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨Z2489,(R Z6496 u28 28),Z2489,Z2489⟩,⟨Z3718,(R Z7167 u47 47),Z3718,Z3718⟩⟩,⟨⟨Z754,(R Z4983 u109 109),Z754,Z754⟩,⟨Z1656,(R Z5600 u109 109),Z1656,Z1656⟩,⟨(R u56 (R u55 Z2888 55) 56),(R Z6745 u47 47),(R u56 (R u55 Z2888 55) 56),(R u56 (R u55 Z2888 55) 56)⟩,⟨(R Z3992 u76 76),Z7298,(R Z3992 u76 76),(R Z3992 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4056,Z7407,(R u1 Z18 1)⟩,⟨Z800,(R Z5034 u109 109),Z800,Z800⟩,⟨(R Z1735 u36 36),(R (R (R Z5643 u51 51) u53 53) u117 117),(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R u62 (R u57 Z2966 57) 62),Z6772,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4344,(R (R Z7564 u47 47) u52 52),(R u71 (R u65 Z232 65) 71)⟩,⟨(R (R Z994 u28 28) u52 52),(R (R (R Z5160 u51 51) u84 84) u107 107),(R (R Z994 u28 28) u52 52),(R (R Z994 u28 28) u52 52)⟩,⟨(R (R Z1922 u109 109) u117 117),Z6000,(R (R Z1922 u109 109) u117 117),(R (R Z1922 u109 109) u117 117)⟩,⟨Z3359,(R Z6876 u52 52),Z3359,Z3359⟩⟩,⟨⟨(R u1 Z398 1),(R Z4745 u76 76),(R (R Z7761 u28 28) u52 52),(R u1 Z398 1)⟩,⟨(R (R Z1233 u84 84) u120 120),(R (R Z5299 u53 53) u117 117),(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨(R Z2214 u47 47),(R Z6288 u52 52),(R Z2214 u47 47),(R Z2214 u47 47)⟩,⟨Z3566,Z7039,Z3566,Z3566⟩⟩,⟨⟨(R Z650 u109 109),(R (R (R (R Z4894 u51 51) u53 53) u76 76) u117 117),(R Z650 u109 109),(R Z650 u109 109)⟩,⟨(R u126 Z1546 126),(R (R Z5483 u51 51) u109 109),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R Z2582 u52 52),(R Z6589 u47 47),(R Z2582 u52 52),(R Z2582 u52 52)⟩,⟨Z3778,Z7202,Z3778,Z3778⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4130 u84 84),(R Z7449 u28 28),(R u65 Z34 65)⟩,⟨(R u65 Z840 65),(R Z5066 u84 84),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1757,(R (R (R Z5743 u51 51) u53 53) u117 117),Z1757,Z1757⟩,⟨(R (R (R Z3093 u28 28) u52 52) u64 64),Z6793,(R (R (R Z3093 u28 28) u52 52) u64 64),(R (R (R Z3093 u28 28) u52 52) u64 64)⟩⟩,⟨⟨Z294,Z4414,(R Z7602 u47 47),Z294⟩,⟨Z1077,(R (R Z5200 u90 90) u109 109),Z1077,Z1077⟩,⟨Z1962,Z6056,Z1962,Z1962⟩,⟨Z3415,Z6896,Z3415,Z3415⟩⟩,⟨⟨(R Z462 u42 42),(R Z4778 u76 76),(R (R Z7840 u47 47) u52 52),(R Z462 u42 42)⟩,⟨(R Z1312 u28 28),(R (R Z5364 u90 90) u107 107),(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨(R (R Z2318 u47 47) u61 61),Z6356,(R (R Z2318 u47 47) u61 61),(R (R Z2318 u47 47) u61 61)⟩,⟨Z3616,Z7069,Z3616,Z3616⟩⟩,⟨⟨Z679,(R Z4929 u109 109),Z679,Z679⟩,⟨(R Z1603 u127 127),Z5515,(R Z1603 u127 127),(R Z1603 u127 127)⟩,⟨Z2648,(R Z6692 u47 47),Z2648,Z2648⟩,⟨Z3863,(R Z7238 u28 28),Z3863,Z3863⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4191 u90 90),Z7494,(R u65 Z66 65)⟩,⟨Z879,(R Z5089 u84 84),Z879,Z879⟩,⟨(R u100 Z1849 100),(R (R Z5818 u51 51) u109 109),(R u100 Z1849 100),(R u100 Z1849 100)⟩,⟨(R (R u62 (R (R Z3194 u30 30) u61 61) 62) u64 64),(R Z6815 u47 47),(R (R u62 (R (R Z3194 u30 30) u61 61) 62) u64 64),(R (R u62 (R (R Z3194 u30 30) u61 61) 62) u64 64)⟩⟩,⟨⟨(R u71 Z327 71),(R (R Z4602 u51 51) u107 107),(R Z7679 u47 47),(R u71 Z327 71)⟩,⟨Z1114,Z5228,Z1114,Z1114⟩,⟨Z2030,Z6128,Z2030,Z2030⟩,⟨Z3469,Z6926,Z3469,Z3469⟩⟩,⟨⟨(R (R Z543 u76 76) u107 107),(R (R Z4817 u76 76) u107 107),(R (R Z543 u76 76) u107 107),(R (R Z543 u76 76) u107 107)⟩,⟨Z1378,(R Z5397 u90 90),Z1378,Z1378⟩,⟨Z2454,Z6436,Z2454,Z2454⟩,⟨Z3663,Z7124,Z3663,Z3663⟩⟩,⟨⟨(R u7 Z719 7),(R Z4961 u51 51),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1641,(R (R (R Z5562 u53 53) u109 109) u117 117),Z1641,Z1641⟩,⟨(R u62 (R u56 Z2783 56) 62),Z6732,(R u62 (R u56 Z2783 56) 62),(R u62 (R u56 Z2783 56) 62)⟩,⟨Z3886,Z7273,Z3886,Z3886⟩⟩⟩,⟨⟨⟨Z141,(R (R Z4284 u90 90) u109 109),(R Z7520 u52 52),Z141⟩,⟨(R (R Z942 u23 23) u51 51),(R (R Z5118 u84 84) u107 107),(R (R Z942 u23 23) u51 51),(R (R Z942 u23 23) u51 51)⟩,⟨(R u100 Z1865 100),Z5878,(R u100 Z1865 100),(R u100 Z1865 100)⟩,⟨Z3319,(R (R Z6845 u28 28) u47 47),Z3319,Z3319⟩⟩,⟨⟨(R u7 Z343 7),(R (R Z4660 u53 53) u117 117),(R Z7727 u47 47),(R u7 Z343 7)⟩,⟨(R u71 Z1172 71),(R (R Z5264 u53 53) u117 117),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u57 Z2102 57),Z6212,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨Z3517,Z6988,Z3517,Z3517⟩⟩,⟨⟨Z599,(R (R Z4854 u51 51) u76 76),Z599,Z599⟩,⟨Z1461,Z5436,Z1461,Z1461⟩,⟨(R Z2501 u110 110),Z6512,(R Z2501 u110 110),(R Z2501 u110 110)⟩,⟨Z3727,Z7175,Z3727,Z3727⟩⟩,⟨⟨Z770,(R (R Z4987 u53 53) u117 117),Z770,Z770⟩,⟨(R u1 Z1663 1),(R (R Z5604 u53 53) u117 117),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u57 Z2941 57),Z6750,(R u57 Z2941 57),(R u57 Z2941 57)⟩,⟨(R Z3999 u76 76),(R Z7322 u28 28),(R Z3999 u76 76),(R Z3999 u76 76)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4023 u76 76),(R Z7357 u28 28),(R u1 Z4 1)⟩,⟨Z777,(R Z5007 u51 51),Z777,Z777⟩,⟨(R u65 Z1692 65),(R Z5623 u107 107),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u121 Z2954 121),Z6755,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R Z164 u36 36),(R (R (R Z4297 u53 53) u90 90) u117 117),(R (R Z7529 u28 28) u52 52),(R Z164 u36 36)⟩,⟨Z961,(R (R (R Z5123 u53 53) u84 84) u117 117),Z961,Z961⟩,⟨(R u100 Z1870 100),Z5956,(R u100 Z1870 100),(R u100 Z1870 100)⟩,⟨Z3325,Z6858,Z3325,Z3325⟩⟩,⟨⟨(R u71 Z364 71),(R Z4702 u51 51),(R Z7737 u28 28),(R u71 Z364 71)⟩,⟨(R u56 Z1197 56),(R (R (R Z5281 u53 53) u107 107) u117 117),(R u56 Z1197 56),(R u56 Z1197 56)⟩,⟨(R u106 Z2171 106),Z6236,(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨Z3528,(R (R Z6998 u28 28) u47 47),Z3528,Z3528⟩⟩,⟨⟨Z620,(R (R Z4876 u76 76) u109 109),Z620,Z620⟩,⟨Z1487,(R Z5456 u109 109),Z1487,Z1487⟩,⟨Z2507,(R Z6536 u28 28),Z2507,Z2507⟩,⟨Z3737,(R Z7185 u47 47),Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z4068,Z7418,(R u65 Z23 65)⟩,⟨Z808,(R (R Z5043 u53 53) u117 117),Z808,Z808⟩,⟨(R u106 Z1743 106),(R (R (R Z5721 u53 53) u107 107) u117 117),(R u106 Z1743 106),(R u106 Z1743 106)⟩,⟨(R u57 Z3021 57),Z6780,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z267,(R (R Z4356 u53 53) u117 117),Z7583,Z267⟩,⟨(R (R Z1047 u23 23) u53 53),(R (R Z5173 u51 51) u84 84),(R (R Z1047 u23 23) u53 53),(R (R Z1047 u23 23) u53 53)⟩,⟨Z1931,Z6016,Z1931,Z1931⟩,⟨Z3378,Z6885,Z3378,Z3378⟩⟩,⟨⟨(R u65 Z421 65),(R (R (R Z4752 u76 76) u84 84) u90 90),(R Z7791 u47 47),(R u65 Z421 65)⟩,⟨(R u57 Z1248 57),(R (R Z5319 u90 90) u109 109),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2252,(R Z6312 u28 28),Z2252,Z2252⟩,⟨Z3575,Z7044,Z3575,Z3575⟩⟩,⟨⟨Z657,(R Z4908 u84 84),Z657,Z657⟩,⟨(R u63 Z1566 63),(R (R Z5490 u53 53) u117 117),(R u63 Z1566 63),(R u63 Z1566 63)⟩,⟨Z2599,Z6636,Z2599,Z2599⟩,⟨Z3828,Z7210,Z3828,Z3828⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4139 u84 84),(R Z7466 u52 52),(R u1 Z39 1)⟩,⟨(R u65 Z851 65),(R (R Z5073 u84 84) u90 90),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R (R (R Z1790 u36 36) u39 39) u51 51),(R (R Z5794 u107 107) u109 109),(R (R (R Z1790 u36 36) u39 39) u51 51),(R (R (R Z1790 u36 36) u39 39) u51 51)⟩,⟨Z3114,Z6799,Z3114,Z3114⟩⟩,⟨⟨(R u7 Z304 7),(R Z4450 u51 51),(R Z7624 u47 47),(R u7 Z304 7)⟩,⟨(R Z1098 u30 30),(R Z5206 u90 90),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨(R Z1972 u110 110),Z6076,(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨Z3430,Z6905,Z3430,Z3430⟩⟩,⟨⟨Z497,(R (R (R Z4791 u76 76) u90 90) u109 109),Z497,Z497⟩,⟨(R Z1364 u28 28),(R (R (R Z5369 u53 53) u90 90) u117 117),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u62 Z2356 62),Z6376,(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨Z3632,(R Z7080 u52 52),Z3632,Z3632⟩⟩,⟨⟨Z695,(R Z4941 u90 90),Z695,Z695⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z5535,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R Z2661 u119 119),Z6717,(R Z2661 u119 119),(R Z2661 u119 119)⟩,⟨Z3874,(R Z7252 u28 28),Z3874,Z3874⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4234 u51 51),(R Z7499 u52 52),(R u65 Z71 65)⟩,⟨Z909,(R (R (R Z5098 u53 53) u84 84) u117 117),Z909,Z909⟩,⟨(R u100 Z1854 100),(R Z5826 u109 109),(R u100 Z1854 100),(R u100 Z1854 100)⟩,⟨(R u126 Z3203 126),(R Z6829 u28 28),(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R u71 Z332 71),(R (R Z4630 u51 51) u109 109),(R Z7691 u28 28),(R u71 Z332 71)⟩,⟨Z1123,(R Z5238 u107 107),Z1123,Z1123⟩,⟨Z2058,Z6148,Z2058,Z2058⟩,⟨Z3475,(R Z6943 u47 47),Z3475,Z3475⟩⟩,⟨⟨Z550,(R Z4827 u76 76),Z550,Z550⟩,⟨Z1391,(R (R (R (R Z5408 u51 51) u53 53) u90 90) u117 117),Z1391,Z1391⟩,⟨(R (R Z2475 u47 47) u64 64),Z6460,(R (R Z2475 u47 47) u64 64),(R (R Z2475 u47 47) u64 64)⟩,⟨Z3675,Z7141,Z3675,Z3675⟩⟩,⟨⟨(R u71 Z740 71),(R Z4970 u107 107),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1649,Z5570,Z1649,Z1649⟩,⟨(R u62 Z2792 62),Z6737,(R u62 Z2792 62),(R u62 Z2792 62)⟩,⟨(R (R Z3979 u76 76) u84 84),(R Z7284 u47 47),(R (R Z3979 u76 76) u84 84),(R (R Z3979 u76 76) u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R (R (R Z4033 u53 53) u76 76) u117 117),(R Z7380 u47 47),(R u1 Z11 1)⟩,⟨Z782,(R Z5023 u107 107),Z782,Z782⟩,⟨(R u65 Z1700 65),(R (R (R Z5628 u53 53) u109 109) u117 117),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u121 Z2958 121),(R Z6761 u47 47),(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨Z194,(R Z4306 u90 90),(R Z7543 u47 47),Z194⟩,⟨(R Z968 u84 84),(R Z5141 u84 84),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R (R Z1894 u39 39) u53 53),Z5972,(R (R Z1894 u39 39) u53 53),(R (R Z1894 u39 39) u53 53)⟩,⟨Z3337,Z6864,Z3337,Z3337⟩⟩,⟨⟨(R u71 Z368 71),(R (R Z4716 u53 53) u117 117),(R (R Z7746 u28 28) u52 52),(R u71 Z368 71)⟩,⟨(R Z1203 u23 23),(R (R (R Z5288 u53 53) u109 109) u117 117),(R Z1203 u23 23),(R Z1203 u23 23)⟩,⟨(R (R u106 Z2186 106) u122 122),Z6252,(R (R u106 Z2186 106) u122 122),(R (R u106 Z2186 106) u122 122)⟩,⟨Z3545,(R Z7020 u52 52),Z3545,Z3545⟩⟩,⟨⟨Z626,(R (R Z4881 u76 76) u109 109),Z626,Z626⟩,⟨Z1498,(R (R Z5460 u53 53) u117 117),Z1498,Z1498⟩,⟨(R u121 Z2541 121),(R (R Z6560 u28 28) u47 47),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3758,Z7191,Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R Z4105 u53 53) u117 117),(R Z7434 u28 28),(R u65 Z27 65)⟩,⟨(R u1 Z814 1),(R (R Z5057 u84 84) u90 90),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u100 Z1750 100),(R (R (R Z5728 u53 53) u109 109) u117 117),(R u100 Z1750 100),(R u100 Z1750 100)⟩,⟨(R u57 Z3034 57),Z6785,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z287,(R Z4388 u107 107),(R Z7589 u28 28),Z287⟩,⟨Z1060,(R Z5181 u84 84),Z1060,Z1060⟩,⟨Z1945,Z6029,Z1945,Z1945⟩,⟨Z3385,Z6889,Z3385,Z3385⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4762 u76 76) u84 84),(R Z7810 u52 52),(R u65 Z428 65)⟩,⟨(R u121 Z1276 121),(R (R Z5332 u90 90) u109 109),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u106 (R u100 Z2279 100) 106),Z6328,(R u106 (R u100 Z2279 100) 106),(R u106 (R u100 Z2279 100) 106)⟩,⟨Z3608,(R Z7050 u47 47),Z3608,Z3608⟩⟩,⟨⟨Z665,(R Z4915 u84 84),Z665,Z665⟩,⟨Z1584,Z5497,Z1584,Z1584⟩,⟨(R Z2608 u122 122),(R Z6661 u47 47),(R Z2608 u122 122),(R Z2608 u122 122)⟩,⟨Z3833,Z7216,Z3833,Z3833⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4163 u84 84),(R Z7480 u47 47),(R u1 Z43 1)⟩,⟨Z859,(R (R (R Z5080 u84 84) u90 90) u109 109),Z859,Z859⟩,⟨(R u100 Z1797 100),(R Z5800 u107 107),(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨(R Z3118 u122 122),(R Z6803 u47 47),(R Z3118 u122 122),(R Z3118 u122 122)⟩⟩,⟨⟨(R u71 Z319 71),Z4530,(R (R Z7630 u47 47) u52 52),(R u71 Z319 71)⟩,⟨Z1103,Z5216,Z1103,Z1103⟩,⟨(R u71 Z2007 71),(R Z6092 u47 47),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨Z3445,Z6911,Z3445,Z3445⟩⟩,⟨⟨Z506,(R Z4799 u76 76),Z506,Z506⟩,⟨Z1370,(R (R (R (R Z5386 u53 53) u90 90) u107 107) u117 117),Z1370,Z1370⟩,⟨(R u62 Z2368 62),Z6404,(R u62 Z2368 62),(R u62 Z2368 62)⟩,⟨Z3642,Z7091,Z3642,Z3642⟩⟩,⟨⟨(R Z703 u110 110),(R (R (R Z4948 u53 53) u90 90) u117 117),(R Z703 u110 110),(R Z703 u110 110)⟩,⟨Z1633,(R (R Z5551 u107 107) u109 109),Z1633,Z1633⟩,⟨(R Z2665 u119 119),Z6723,(R Z2665 u119 119),(R Z2665 u119 119)⟩,⟨Z3878,Z7258,Z3878,Z3878⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4254 u90 90),(R Z7512 u28 28),(R u7 (R u1 Z99 1) 7)⟩,⟨(R (R Z914 u84 84) u90 90),(R (R Z5106 u84 84) u107 107),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R u100 Z1858 100),(R (R Z5839 u53 53) u117 117),(R u100 Z1858 100),(R u100 Z1858 100)⟩,⟨(R (R u63 (R (R Z3234 u47 47) u61 61) 63) u64 64),Z6835,(R (R u63 (R (R Z3234 u47 47) u61 61) 63) u64 64),(R (R u63 (R (R Z3234 u47 47) u61 61) 63) u64 64)⟩⟩,⟨⟨(R u7 Z336 7),(R (R (R Z4636 u53 53) u109 109) u117 117),(R (R Z7695 u28 28) u52 52),(R u7 Z336 7)⟩,⟨Z1127,(R Z5242 u51 51),Z1127,Z1127⟩,⟨(R u100 Z2074 100),Z6180,(R u100 Z2074 100),(R u100 Z2074 100)⟩,⟨Z3501,(R Z6968 u47 47),Z3501,Z3501⟩⟩,⟨⟨Z557,(R Z4832 u76 76),Z557,Z557⟩,⟨(R (R (R Z1441 u76 76) u84 84) u90 90),(R Z5422 u107 107),(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R (R Z1441 u76 76) u84 84) u90 90)⟩,⟨Z2485,Z6476,Z2485,Z2485⟩,⟨Z3691,Z7163,Z3691,Z3691⟩⟩,⟨⟨(R u71 Z748 71),(R (R Z4975 u53 53) u117 117),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1653,(R (R (R Z5577 u51 51) u53 53) u117 117),Z1653,Z1653⟩,⟨(R (R Z2821 u117 117) u120 120),Z6742,(R (R Z2821 u117 117) u120 120),(R (R Z2821 u117 117) u120 120)⟩,⟨(R (R Z3986 u76 76) u90 90),Z7293,(R (R Z3986 u76 76) u90 90),(R (R Z3986 u76 76) u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4042 u76 76),Z7398,(R u1 Z15 1)⟩,⟨Z788,(R Z5030 u109 109),Z788,Z788⟩,⟨Z1706,(R (R Z5634 u53 53) u117 117),Z1706,Z1706⟩,⟨(R u121 Z2962 121),Z6768,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4337 u109 109),(R Z7559 u52 52),(R u7 (R u1 Z207 1) 7)⟩,⟨Z976,(R (R (R Z5157 u84 84) u107 107) u109 109),Z976,Z976⟩,⟨(R Z1919 u109 109),Z5988,(R Z1919 u109 109),(R Z1919 u109 109)⟩,⟨Z3353,Z6870,Z3353,Z3353⟩⟩,⟨⟨Z387,(R Z4737 u76 76),(R (R Z7757 u28 28) u52 52),Z387⟩,⟨(R (R Z1230 u84 84) u120 120),(R (R Z5294 u53 53) u117 117),(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,⟨Z2198,Z6276,Z2198,Z2198⟩,⟨Z3550,(R (R Z7034 u47 47) u52 52),Z3550,Z3550⟩⟩,⟨⟨Z646,(R Z4887 u76 76),Z646,Z646⟩,⟨(R u126 Z1536 126),(R Z5479 u107 107),(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨(R Z2556 u117 117),Z6580,(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3763,Z7198,Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4123 u84 84),(R Z7444 u28 28),(R u65 Z31 65)⟩,⟨(R u1 Z827 1),(R Z5062 u84 84),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R u100 Z1754 100),(R (R Z5734 u53 53) u117 117),(R u100 Z1754 100),(R u100 Z1754 100)⟩,⟨(R (R Z3069 u107 107) u127 127),Z6789,(R (R Z3069 u107 107) u127 127),(R (R Z3069 u107 107) u127 127)⟩⟩,⟨⟨Z291,(R (R Z4406 u53 53) u117 117),(R Z7593 u28 28),Z291⟩,⟨(R Z1074 u117 117),(R Z5194 u90 90),(R Z1074 u117 117),(R Z1074 u117 117)⟩,⟨Z1954,Z6044,Z1954,Z1954⟩,⟨Z3405,Z6893,Z3405,Z3405⟩⟩,⟨⟨Z443,(R Z4773 u76 76),(R Z7825 u52 52),Z443⟩,⟨(R Z1282 u90 90),(R Z5346 u90 90),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2304,(R Z6340 u47 47),Z2304,Z2304⟩,⟨Z3613,(R Z7058 u28 28),Z3613,Z3613⟩⟩,⟨⟨(R Z675 u30 30),Z4923,(R Z675 u30 30),(R Z675 u30 30)⟩,⟨Z1600,Z5510,Z1600,Z1600⟩,⟨Z2642,(R Z6680 u47 47),Z2642,Z2642⟩,⟨Z3860,(R Z7224 u47 47),Z3860,Z3860⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R (R Z4176 u53 53) u84 84) u117 117),(R (R Z7486 u47 47) u52 52),(R u65 Z63 65)⟩,⟨Z875,(R (R (R (R Z5084 u53 53) u84 84) u90 90) u117 117),Z875,Z875⟩,⟨(R u100 Z1846 100),(R (R Z5809 u51 51) u107 107),(R u100 Z1846 100),(R u100 Z1846 100)⟩,⟨(R Z3123 u122 122),Z6811,(R Z3123 u122 122),(R Z3123 u122 122)⟩⟩,⟨⟨(R u71 Z324 71),(R (R Z4592 u107 107) u109 109),(R Z7643 u28 28),(R u71 Z324 71)⟩,⟨Z1109,Z5222,Z1109,Z1109⟩,⟨(R u71 Z2018 71),Z6116,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z3454,Z6918,Z3454,Z3454⟩⟩,⟨⟨Z519,(R (R Z4808 u51 51) u76 76),Z519,Z519⟩,⟨Z1375,(R (R (R Z5392 u51 51) u90 90) u109 109),Z1375,Z1375⟩,⟨(R (R Z2451 u109 109) u127 127),Z6424,(R (R Z2451 u109 109) u127 127),(R (R Z2451 u109 109) u127 127)⟩,⟨Z3649,Z7103,Z3649,Z3649⟩⟩,⟨⟨(R u7 Z710 7),(R Z4958 u109 109),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1638,(R Z5557 u107 107),Z1638,Z1638⟩,⟨(R u100 Z2706 100),(R Z6728 u47 47),(R u100 Z2706 100),(R u100 Z2706 100)⟩,⟨Z3882,Z7267,Z3882,Z3882⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z4278 u90 90) u107 107),Z7517,(R u71 (R u65 Z125 65) 71)⟩,⟨Z919,(R (R Z5110 u51 51) u84 84),Z919,Z919⟩,⟨(R u100 Z1862 100),(R (R (R Z5853 u51 51) u53 53) u117 117),(R u100 Z1862 100),(R u100 Z1862 100)⟩,⟨(R (R Z3315 u120 120) u127 127),(R Z6841 u28 28),(R (R Z3315 u120 120) u127 127),(R (R Z3315 u120 120) u127 127)⟩⟩,⟨⟨(R u7 Z340 7),(R Z4654 u51 51),Z7723,(R u7 Z340 7)⟩,⟨(R u71 Z1163 71),(R Z5260 u109 109),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u57 Z2097 57),(R Z6196 u28 28),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨Z3509,(R Z6979 u47 47),Z3509,Z3509⟩⟩,⟨⟨(R Z567 u28 28),(R (R Z4851 u76 76) u109 109),(R Z567 u28 28),(R Z567 u28 28)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R Z5427 u53 53) u117 117),(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨Z2498,Z6500,Z2498,Z2498⟩,⟨Z3719,(R (R Z7170 u47 47) u52 52),Z3719,Z3719⟩⟩,⟨⟨Z758,Z4984,Z758,Z758⟩,⟨Z1657,Z5601,Z1657,Z1657⟩,⟨(R (R u56 (R Z2904 u52 52) 56) u64 64),(R Z6746 u52 52),(R (R u56 (R Z2904 u52 52) 56) u64 64),(R (R u56 (R Z2904 u52 52) 56) u64 64)⟩,⟨(R Z3994 u76 76),Z7311,(R Z3994 u76 76),(R Z3994 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4058 u90 90),(R Z7408 u47 47),(R u65 Z19 65)⟩,⟨Z804,Z5036,Z804,Z804⟩,⟨(R (R Z1736 u36 36) u42 42),(R (R Z5648 u53 53) u117 117),(R (R Z1736 u36 36) u42 42),(R (R Z1736 u36 36) u42 42)⟩,⟨(R u62 (R u57 Z2970 57) 62),Z6773,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4350 u51 51),(R Z7568 u28 28),(R u71 (R u65 Z233 65) 71)⟩,⟨(R (R Z996 u28 28) u52 52),(R (R (R (R Z5161 u53 53) u84 84) u107 107) u117 117),(R (R Z996 u28 28) u52 52),(R (R Z996 u28 28) u52 52)⟩,⟨(R (R Z1923 u109 109) u117 117),Z6004,(R (R Z1923 u109 109) u117 117),(R (R Z1923 u109 109) u117 117)⟩,⟨Z3372,(R Z6878 u47 47),Z3372,Z3372⟩⟩,⟨⟨(R u1 Z401 1),(R (R Z4746 u51 51) u76 76),(R (R Z7763 u28 28) u47 47),(R u1 Z401 1)⟩,⟨(R (R Z1234 u84 84) u120 120),Z5301,(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,⟨(R Z2215 u47 47),Z6296,(R Z2215 u47 47),(R Z2215 u47 47)⟩,⟨Z3568,Z7040,Z3568,Z3568⟩⟩,⟨⟨(R Z651 u109 109),(R (R (R Z4899 u53 53) u76 76) u117 117),(R Z651 u109 109),(R Z651 u109 109)⟩,⟨Z1553,(R (R (R Z5484 u53 53) u109 109) u117 117),Z1553,Z1553⟩,⟨(R Z2584 u52 52),(R Z6592 u47 47),(R Z2584 u52 52),(R Z2584 u52 52)⟩,⟨Z3780,Z7203,Z3780,Z3780⟩⟩⟩,⟨⟨⟨Z35,(R Z4131 u84 84),(R (R Z7450 u28 28) u47 47),Z35⟩,⟨(R u65 Z843 65),(R Z5067 u84 84),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u106 Z1758 106),(R (R Z5748 u53 53) u117 117),(R u106 Z1758 106),(R u106 Z1758 106)⟩,⟨(R (R Z3094 u28 28) u64 64),Z6794,(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨Z295,(R Z4434 u107 107),(R Z7609 u47 47),Z295⟩,⟨Z1079,(R Z5201 u90 90),Z1079,Z1079⟩,⟨Z1963,Z6060,Z1963,Z1963⟩,⟨Z3422,Z6897,Z3422,Z3422⟩⟩,⟨⟨(R u106 Z473 106),(R (R (R Z4780 u53 53) u76 76) u117 117),(R Z7843 u47 47),(R u106 Z473 106)⟩,⟨(R (R Z1314 u28 28) u30 30),(R (R Z5365 u90 90) u109 109),(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨(R (R Z2319 u47 47) u61 61),Z6360,(R (R Z2319 u47 47) u61 61),(R (R Z2319 u47 47) u61 61)⟩,⟨Z3617,(R Z7072 u28 28),Z3617,Z3617⟩⟩,⟨⟨Z680,Z4930,Z680,Z680⟩,⟨(R Z1604 u127 127),(R Z5516 u51 51),(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨Z2649,(R (R Z6704 u47 47) u52 52),Z2649,Z2649⟩,⟨Z3864,Z7243,Z3864,Z3864⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4199,Z7495,(R u65 Z67 65)⟩,⟨Z882,(R Z5091 u84 84),Z882,Z882⟩,⟨(R u100 Z1850 100),(R (R (R Z5819 u53 53) u109 109) u117 117),(R u100 Z1850 100),(R u100 Z1850 100)⟩,⟨(R u126 Z3195 126),(R Z6816 u52 52),(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨(R u71 Z328 71),(R (R (R Z4607 u53 53) u107 107) u117 117),(R (R Z7685 u47 47) u52 52),(R u71 Z328 71)⟩,⟨Z1115,Z5229,Z1115,Z1115⟩,⟨(R u56 Z2044 56),(R Z6132 u28 28),(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨Z3470,(R Z6929 u47 47),Z3470,Z3470⟩⟩,⟨⟨(R (R Z544 u76 76) u107 107),(R (R Z4818 u76 76) u109 109),(R (R Z544 u76 76) u107 107),(R (R Z544 u76 76) u107 107)⟩,⟨Z1384,(R (R (R Z5399 u53 53) u90 90) u117 117),Z1384,Z1384⟩,⟨Z2465,(R Z6440 u47 47),Z2465,Z2465⟩,⟨Z3665,(R Z7128 u28 28),Z3665,Z3665⟩⟩,⟨⟨(R u7 Z722 7),(R (R Z4962 u53 53) u117 117),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1642,(R Z5564 u109 109),Z1642,Z1642⟩,⟨(R u62 (R u56 Z2786 56) 62),Z6733,(R u62 (R u56 Z2786 56) 62),(R u62 (R u56 Z2786 56) 62)⟩,⟨(R Z3939 u107 107),(R Z7275 u47 47),(R Z3939 u107 107),(R Z3939 u107 107)⟩⟩⟩,⟨⟨⟨Z155,(R Z4286 u90 90),(R Z7522 u28 28),Z155⟩,⟨(R (R Z943 u23 23) u51 51),(R (R Z5119 u84 84) u109 109),(R (R Z943 u23 23) u51 51),(R (R Z943 u23 23) u51 51)⟩,⟨(R u100 Z1866 100),Z5890,(R u100 Z1866 100),(R u100 Z1866 100)⟩,⟨Z3320,(R (R Z6846 u28 28) u52 52),Z3320,Z3320⟩⟩,⟨⟨(R u7 Z344 7),(R Z4674 u51 51),(R Z7728 u52 52),(R u7 Z344 7)⟩,⟨(R Z1177 u119 119),(R (R Z5277 u107 107) u109 109),(R Z1177 u119 119),(R Z1177 u119 119)⟩,⟨(R u121 (R u106 Z2117 106) 121),Z6216,(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,⟨Z3519,(R Z6989 u47 47),Z3519,Z3519⟩⟩,⟨⟨Z606,(R (R (R Z4855 u53 53) u76 76) u117 117),Z606,Z606⟩,⟨(R (R Z1469 u30 30) u61 61),Z5437,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R Z2502 u110 110),Z6513,(R Z2502 u110 110),(R Z2502 u110 110)⟩,⟨Z3729,(R Z7178 u28 28),Z3729,Z3729⟩⟩,⟨⟨Z771,Z4989,Z771,Z771⟩,⟨(R u1 Z1666 1),(R (R Z5617 u107 107) u109 109),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u57 Z2945 57),Z6751,(R u57 Z2945 57),(R u57 Z2945 57)⟩,⟨(R (R Z4014 u76 76) u107 107),(R Z7329 u47 47),(R (R Z4014 u76 76) u107 107),(R (R Z4014 u76 76) u107 107)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4026 u76 76),(R (R Z7359 u28 28) u47 47),(R u1 Z5 1)⟩,⟨Z779,(R (R Z5008 u53 53) u117 117),Z779,Z779⟩,⟨(R u65 Z1694 65),(R Z5625 u109 109),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u121 Z2955 121),Z6757,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R Z165 u36 36),(R (R (R Z4298 u53 53) u90 90) u117 117),Z7535,(R Z165 u36 36)⟩,⟨(R Z964 u84 84),(R Z5125 u84 84),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1871,Z5960,Z1871,Z1871⟩,⟨Z3326,Z6859,Z3326,Z3326⟩⟩,⟨⟨(R u71 Z365 71),(R (R Z4713 u53 53) u117 117),(R (R Z7738 u28 28) u47 47),(R u71 Z365 71)⟩,⟨Z1199,(R Z5283 u107 107),Z1199,Z1199⟩,⟨(R u106 Z2177 106),Z6240,(R u106 Z2177 106),(R u106 Z2177 106)⟩,⟨Z3530,(R (R Z6999 u28 28) u52 52),Z3530,Z3530⟩⟩,⟨⟨Z621,(R (R Z4877 u76 76) u109 109),Z621,Z621⟩,⟨Z1495,Z5457,Z1495,Z1495⟩,⟨(R u57 Z2515 57),(R Z6544 u28 28),(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3739,(R Z7186 u52 52),Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),(R Z4088 u107 107),Z7419,(R u65 Z24 65)⟩,⟨(R Z809 u76 76),Z5045,(R Z809 u76 76),(R Z809 u76 76)⟩,⟨Z1744,(R Z5725 u109 109),Z1744,Z1744⟩,⟨(R u57 Z3022 57),Z6782,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z268,Z4362,Z7584,Z268⟩,⟨(R (R Z1049 u23 23) u53 53),(R (R (R Z5174 u53 53) u84 84) u117 117),(R (R Z1049 u23 23) u53 53),(R (R Z1049 u23 23) u53 53)⟩,⟨Z1935,(R Z6017 u47 47),Z1935,Z1935⟩,⟨Z3380,Z6886,Z3380,Z3380⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4755 u76 76) u84 84),Z7798,(R u65 Z422 65)⟩,⟨(R u57 Z1253 57),(R Z5320 u90 90),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z2261,Z6316,Z2261,Z2261⟩,⟨Z3589,Z7047,Z3589,Z3589⟩⟩,⟨⟨Z659,(R Z4910 u84 84),Z659,Z659⟩,⟨(R u63 Z1569 63),Z5492,(R u63 Z1569 63),(R u63 Z1569 63)⟩,⟨Z2602,(R Z6641 u47 47),Z2602,Z2602⟩,⟨Z3829,Z7211,Z3829,Z3829⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4146 u84 84),Z7475,(R u1 Z40 1)⟩,⟨(R u65 Z853 65),(R (R Z5075 u84 84) u90 90),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R (R Z1791 u39 39) u51 51),(R Z5796 u107 107),(R (R Z1791 u39 39) u51 51),(R (R Z1791 u39 39) u51 51)⟩,⟨Z3115,Z6800,Z3115,Z3115⟩⟩,⟨⟨(R u7 Z308 7),(R (R Z4455 u53 53) u117 117),(R Z7625 u52 52),(R u7 Z308 7)⟩,⟨(R Z1100 u30 30),Z5211,(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨(R Z1974 u110 110),Z6080,(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨Z3433,Z6906,Z3433,Z3433⟩⟩,⟨⟨Z499,(R (R Z4792 u76 76) u90 90),Z499,Z499⟩,⟨(R Z1365 u28 28),(R (R (R Z5382 u90 90) u107 107) u109 109),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u62 Z2358 62),Z6380,(R u62 Z2358 62),(R u62 Z2358 62)⟩,⟨Z3633,Z7082,Z3633,Z3633⟩⟩,⟨⟨(R Z700 u110 110),(R (R Z4944 u90 90) u109 109),(R Z700 u110 110),(R Z700 u110 110)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z5536,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R Z2662 u119 119),Z6718,(R Z2662 u119 119),(R Z2662 u119 119)⟩,⟨Z3875,(R Z7253 u28 28),Z3875,Z3875⟩⟩⟩,⟨⟨⟨Z87,(R (R Z4239 u53 53) u117 117),Z7503,Z87⟩,⟨(R (R Z911 u84 84) u90 90),(R Z5100 u84 84),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R u100 Z1855 100),(R (R (R (R Z5828 u51 51) u53 53) u109 109) u117 117),(R u100 Z1855 100),(R u100 Z1855 100)⟩,⟨(R u126 Z3208 126),Z6832,(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R u71 Z333 71),(R (R (R Z4633 u53 53) u109 109) u117 117),(R Z7692 u28 28),(R u71 Z333 71)⟩,⟨Z1124,(R Z5239 u109 109),Z1124,Z1124⟩,⟨(R u100 Z2061 100),(R Z6160 u47 47),(R u100 Z2061 100),(R u100 Z2061 100)⟩,⟨Z3488,Z6955,Z3488,Z3488⟩⟩,⟨⟨Z551,(R (R Z4829 u76 76) u107 107),Z551,Z551⟩,⟨Z1392,(R (R (R Z5413 u53 53) u90 90) u117 117),Z1392,Z1392⟩,⟨(R (R Z2477 u47 47) u64 64),Z6464,(R (R Z2477 u47 47) u64 64),(R (R Z2477 u47 47) u64 64)⟩,⟨Z3677,Z7153,Z3677,Z3677⟩⟩,⟨⟨(R u71 Z742 71),(R Z4971 u109 109),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1650,(R Z5572 u51 51),Z1650,Z1650⟩,⟨(R u126 Z2815 126),(R Z6738 u28 28),(R u126 Z2815 126),(R u126 Z2815 126)⟩,⟨(R (R Z3980 u76 76) u84 84),(R Z7287 u47 47),(R (R Z3980 u76 76) u84 84),(R (R Z3980 u76 76) u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R (R Z4034 u53 53) u76 76) u117 117),Z7383,(R u1 Z12 1)⟩,⟨Z783,(R (R (R Z5025 u53 53) u107 107) u117 117),Z783,Z783⟩,⟨(R u65 Z1701 65),(R Z5630 u109 109),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u121 Z2959 121),(R Z6762 u52 52),(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z4314,(R Z7549 u47 47),(R u7 (R u1 Z195 1) 7)⟩,⟨Z969,(R Z5142 u84 84),Z969,Z969⟩,⟨(R (R Z1895 u39 39) u53 53),Z5976,(R (R Z1895 u39 39) u53 53),(R (R Z1895 u39 39) u53 53)⟩,⟨Z3341,(R Z6866 u47 47),Z3341,Z3341⟩⟩,⟨⟨(R u71 Z369 71),(R (R Z4733 u76 76) u84 84),(R Z7749 u28 28),(R u71 Z369 71)⟩,⟨Z1210,(R Z5290 u109 109),Z1210,Z1210⟩,⟨(R (R (R u106 Z2187 106) u110 110) u122 122),(R Z6256 u28 28),(R (R (R u106 Z2187 106) u110 110) u122 122),(R (R (R u106 Z2187 106) u110 110) u122 122)⟩,⟨Z3546,(R Z7024 u47 47),Z3546,Z3546⟩⟩,⟨⟨Z628,(R Z4883 u76 76),Z628,Z628⟩,⟨Z1499,(R (R Z5473 u107 107) u109 109),Z1499,Z1499⟩,⟨(R u121 Z2542 121),(R (R Z6564 u28 28) u52 52),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3759,(R Z7192 u28 28),Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z4107 u53 53) u117 117),Z7440,(R u65 Z28 65)⟩,⟨(R u1 Z817 1),(R Z5058 u84 84),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u100 Z1751 100),(R Z5730 u109 109),(R u100 Z1751 100),(R u100 Z1751 100)⟩,⟨(R u121 Z3046 121),Z6786,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z288,Z4396,(R Z7590 u28 28),Z288⟩,⟨Z1070,(R (R (R (R Z5183 u51 51) u53 53) u84 84) u117 117),Z1070,Z1070⟩,⟨Z1948,Z6032,Z1948,Z1948⟩,⟨Z3386,Z6890,Z3386,Z3386⟩⟩,⟨⟨(R u65 Z431 65),(R (R (R (R Z4764 u53 53) u76 76) u84 84) u117 117),(R Z7812 u47 47),(R u65 Z431 65)⟩,⟨(R u121 Z1277 121),(R Z5333 u90 90),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u106 Z2280 106),Z6332,(R u106 Z2280 106),(R u106 Z2280 106)⟩,⟨Z3609,(R Z7051 u52 52),Z3609,Z3609⟩⟩,⟨⟨Z667,(R (R Z4916 u51 51) u84 84),Z667,Z667⟩,⟨Z1585,(R (R (R Z5499 u51 51) u53 53) u117 117),Z1585,Z1585⟩,⟨(R Z2610 u122 122),(R Z6664 u47 47),(R Z2610 u122 122),(R Z2610 u122 122)⟩,⟨Z3854,(R Z7217 u28 28),Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4166 u84 84),(R Z7481 u52 52),(R u1 Z44 1)⟩,⟨Z864,(R (R Z5081 u84 84) u90 90),Z864,Z864⟩,⟨Z1803,(R (R (R Z5803 u53 53) u107 107) u117 117),Z1803,Z1803⟩,⟨(R Z3119 u122 122),(R Z6804 u52 52),(R Z3119 u122 122),(R Z3119 u122 122)⟩⟩,⟨⟨(R u71 Z320 71),(R (R Z4537 u53 53) u117 117),Z7638,(R u71 Z320 71)⟩,⟨Z1105,(R Z5217 u51 51),Z1105,Z1105⟩,⟨(R u71 Z2010 71),Z6104,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨Z3446,Z6912,Z3446,Z3446⟩⟩,⟨⟨Z514,(R Z4800 u76 76),Z514,Z514⟩,⟨Z1372,(R (R Z5388 u90 90) u107 107),Z1372,Z1372⟩,⟨(R (R (R Z2448 u107 107) u109 109) u127 127),Z6408,(R (R (R Z2448 u107 107) u109 109) u127 127),(R (R (R Z2448 u107 107) u109 109) u127 127)⟩,⟨Z3644,Z7096,Z3644,Z3644⟩⟩,⟨⟨(R Z704 u110 110),Z4952,(R Z704 u110 110),(R Z704 u110 110)⟩,⟨Z1634,(R Z5552 u107 107),Z1634,Z1634⟩,⟨Z2694,Z6725,Z2694,Z2694⟩,⟨Z3879,Z7261,Z3879,Z3879⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4256 u90 90),Z7513,(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z915 u90 90),(R (R Z5107 u84 84) u109 109),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R u100 Z1859 100),Z5841,(R u100 Z1859 100),(R u100 Z1859 100)⟩,⟨(R u126 Z3302 126),(R Z6836 u47 47),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R u7 Z337 7),(R Z4641 u109 109),Z7700,(R u7 Z337 7)⟩,⟨Z1128,(R (R Z5243 u53 53) u117 117),Z1128,Z1128⟩,⟨(R Z2080 u120 120),Z6184,(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨Z3503,(R Z6969 u52 52),Z3503,Z3503⟩⟩,⟨⟨Z559,(R (R Z4833 u51 51) u76 76),Z559,Z559⟩,⟨(R (R Z1443 u76 76) u90 90),(R Z5423 u109 109),(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,⟨Z2487,(R Z6484 u47 47),Z2487,Z2487⟩,⟨Z3696,(R Z7164 u47 47),Z3696,Z3696⟩⟩,⟨⟨(R u71 Z749 71),Z4980,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1654,(R (R Z5582 u53 53) u117 117),Z1654,Z1654⟩,⟨(R u56 (R u55 Z2881 55) 56),Z6743,(R u56 (R u55 Z2881 55) 56),(R u56 (R u55 Z2881 55) 56)⟩,⟨(R (R Z3988 u76 76) u90 90),Z7294,(R (R Z3988 u76 76) u90 90),(R (R Z3988 u76 76) u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4052 u84 84),Z7400,(R u1 Z16 1)⟩,⟨Z794,(R (R Z5031 u51 51) u109 109),Z794,Z794⟩,⟨Z1712,Z5636,Z1712,Z1712⟩,⟨(R u121 Z2963 121),(R Z6769 u28 28),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4338 u109 109),(R Z7561 u47 47),(R u71 (R u65 Z221 65) 71)⟩,⟨Z982,(R (R Z5158 u84 84) u107 107),Z982,Z982⟩,⟨(R Z1920 u117 117),(R Z5992 u28 28),(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨Z3355,Z6874,Z3355,Z3355⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4742 u76 76) u107 107),(R Z7759 u28 28),(R u1 Z389 1)⟩,⟨(R (R Z1231 u84 84) u120 120),Z5296,(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨Z2204,Z6280,Z2204,Z2204⟩,⟨Z3563,Z7037,Z3563,Z3563⟩⟩,⟨⟨(R Z647 u109 109),(R (R Z4889 u51 51) u76 76),(R Z647 u109 109),(R Z647 u109 109)⟩,⟨(R u126 Z1541 126),(R Z5481 u109 109),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2560,Z6584,Z2560,Z2560⟩,⟨Z3775,(R Z7199 u47 47),Z3775,Z3775⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4126 u84 84) u90 90),(R Z7447 u28 28),(R u65 Z32 65)⟩,⟨(R u1 Z828 1),(R (R Z5064 u84 84) u107 107),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨(R u106 Z1755 106),(R Z5738 u51 51),(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨Z3071,(R Z6790 u47 47),Z3071,Z3071⟩⟩,⟨⟨Z292,(R (R Z4407 u53 53) u117 117),(R (R Z7594 u28 28) u47 47),Z292⟩,⟨(R Z1075 u117 117),(R Z5195 u90 90),(R Z1075 u117 117),(R Z1075 u117 117)⟩,⟨Z1957,Z6048,Z1957,Z1957⟩,⟨Z3412,Z6894,Z3412,Z3412⟩⟩,⟨⟨Z452,(R (R Z4775 u76 76) u107 107),(R Z7827 u47 47),Z452⟩,⟨(R (R Z1310 u28 28) u30 30),(R (R Z5347 u51 51) u90 90),(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨Z2313,(R Z6344 u52 52),Z2313,Z2313⟩,⟨Z3614,Z7064,Z3614,Z3614⟩⟩,⟨⟨(R Z676 u30 30),Z4924,(R Z676 u30 30),(R Z676 u30 30)⟩,⟨(R Z1601 u127 127),(R Z5513 u109 109),(R Z1601 u127 127),(R Z1601 u127 127)⟩,⟨Z2643,(R Z6684 u52 52),Z2643,Z2643⟩,⟨Z3861,Z7227,Z3861,Z3861⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4182 u84 84),Z7489,(R u65 Z64 65)⟩,⟨Z877,(R (R Z5086 u84 84) u90 90),Z877,Z877⟩,⟨(R u100 Z1847 100),(R (R (R Z5812 u53 53) u107 107) u117 117),(R u100 Z1847 100),(R u100 Z1847 100)⟩,⟨(R u126 (R u121 Z3157 121) 126),Z6812,(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨(R u71 Z325 71),(R Z4595 u107 107),(R (R Z7649 u28 28) u47 47),(R u71 Z325 71)⟩,⟨Z1112,Z5224,Z1112,Z1112⟩,⟨(R u71 Z2021 71),Z6120,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z3456,Z6919,Z3456,Z3456⟩⟩,⟨⟨(R Z540 u76 76),(R (R (R Z4809 u53 53) u76 76) u117 117),(R Z540 u76 76),(R Z540 u76 76)⟩,⟨Z1376,(R (R (R (R Z5393 u53 53) u90 90) u109 109) u117 117),Z1376,Z1376⟩,⟨(R (R Z2452 u107 107) u127 127),Z6428,(R (R Z2452 u107 107) u127 127),(R (R Z2452 u107 107) u127 127)⟩,⟨Z3651,Z7114,Z3651,Z3651⟩⟩,⟨⟨(R u7 Z713 7),Z4959,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1639,(R Z5559 u109 109),Z1639,Z1639⟩,⟨(R (R Z2714 u84 84) u120 120),(R Z6729 u52 52),(R (R Z2714 u84 84) u120 120),(R (R Z2714 u84 84) u120 120)⟩,⟨Z3883,(R Z7269 u47 47),Z3883,Z3883⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z4280 u90 90) u107 107),Z7518,(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z938 u23 23),(R (R (R Z5111 u53 53) u84 84) u117 117),(R Z938 u23 23),(R Z938 u23 23)⟩,⟨(R u100 Z1863 100),(R (R Z5858 u53 53) u117 117),(R u100 Z1863 100),(R u100 Z1863 100)⟩,⟨Z3317,(R Z6843 u28 28),Z3317,Z3317⟩⟩,⟨⟨(R u7 Z341 7),(R (R Z4658 u53 53) u117 117),(R Z7724 u47 47),(R u7 Z341 7)⟩,⟨(R u71 Z1167 71),Z5261,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u57 Z2099 57),Z6200,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨Z3512,(R Z6980 u52 52),Z3512,Z3512⟩⟩,⟨⟨(R Z569 u28 28),(R Z4852 u76 76),(R Z569 u28 28),(R Z569 u28 28)⟩,⟨Z1447,Z5429,Z1447,Z1447⟩,⟨Z2499,Z6504,Z2499,Z2499⟩,⟨Z3722,Z7173,Z3722,Z3722⟩⟩,⟨⟨Z762,Z4985,Z762,Z762⟩,⟨Z1658,Z5602,Z1658,Z1658⟩,⟨(R u57 Z2939 57),Z6748,(R u57 Z2939 57),(R u57 Z2939 57)⟩,⟨(R Z3996 u76 76),Z7315,(R Z3996 u76 76),(R Z3996 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4060 u90 90),(R Z7409 u52 52),(R u65 Z20 65)⟩,⟨(R Z805 u76 76),(R Z5037 u51 51),(R Z805 u76 76),(R Z805 u76 76)⟩,⟨(R u100 Z1739 100),(R (R Z5717 u107 107) u109 109),(R u100 Z1739 100),(R u100 Z1739 100)⟩,⟨(R u62 (R u57 Z2972 57) 62),Z6775,(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨Z247,(R (R Z4353 u53 53) u117 117),(R Z7578 u28 28),Z247⟩,⟨Z1023,(R (R Z5165 u84 84) u109 109),Z1023,Z1023⟩,⟨Z1924,Z6008,Z1924,Z1924⟩,⟨Z3373,(R Z6879 u52 52),Z3373,Z3373⟩⟩,⟨⟨Z410,(R (R (R Z4747 u53 53) u76 76) u117 117),(R (R Z7764 u28 28) u52 52),Z410⟩,⟨Z1235,(R (R (R Z5303 u51 51) u53 53) u117 117),Z1235,Z1235⟩,⟨Z2242,Z6300,Z2242,Z2242⟩,⟨Z3569,Z7041,Z3569,Z3569⟩⟩,⟨⟨Z652,(R Z4904 u84 84),Z652,Z652⟩,⟨Z1554,(R Z5486 u109 109),Z1554,Z1554⟩,⟨Z2585,(R Z6596 u52 52),Z2585,Z2585⟩,⟨Z3783,Z7204,Z3783,Z3783⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4135 u84 84),(R (R Z7451 u28 28) u52 52),(R u1 Z36 1)⟩,⟨(R u65 Z845 65),(R (R Z5068 u51 51) u84 84),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1765,(R (R Z5789 u107 107) u109 109),Z1765,Z1765⟩,⟨(R (R (R Z3097 u28 28) u52 52) u64 64),Z6795,(R (R (R Z3097 u28 28) u52 52) u64 64),(R (R (R Z3097 u28 28) u52 52) u64 64)⟩⟩,⟨⟨Z296,(R Z4437 u109 109),Z7613,Z296⟩,⟨Z1082,(R Z5202 u90 90),Z1082,Z1082⟩,⟨Z1966,(R Z6064 u28 28),Z1966,Z1966⟩,⟨Z3425,(R Z6898 u47 47),Z3425,Z3425⟩⟩,⟨⟨(R u106 Z484 106),(R Z4782 u76 76),(R Z7844 u52 52),(R u106 Z484 106)⟩,⟨Z1341,(R Z5366 u90 90),Z1341,Z1341⟩,⟨(R Z2320 u61 61),(R Z6364 u28 28),(R Z2320 u61 61),(R Z2320 u61 61)⟩,⟨Z3618,Z7077,Z3618,Z3618⟩⟩,⟨⟨Z683,Z4931,Z683,Z683⟩,⟨(R Z1605 u127 127),(R (R Z5517 u53 53) u117 117),(R Z1605 u127 127),(R Z1605 u127 127)⟩,⟨Z2655,Z6713,Z2655,Z2655⟩,⟨Z3866,Z7244,Z3866,Z3866⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4203,Z7496,(R u65 Z68 65)⟩,⟨Z885,(R Z5095 u84 84),Z885,Z885⟩,⟨(R u100 Z1851 100),(R Z5821 u109 109),(R u100 Z1851 100),(R u100 Z1851 100)⟩,⟨(R u126 Z3197 126),Z6818,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R u71 Z329 71),(R (R (R Z4608 u53 53) u107 107) u117 117),(R Z7688 u28 28),(R u71 Z329 71)⟩,⟨Z1118,(R (R Z5231 u53 53) u117 117),Z1118,Z1118⟩,⟨(R u56 Z2050 56),Z6136,(R u56 Z2050 56),(R u56 Z2050 56)⟩,⟨Z3471,Z6932,Z3471,Z3471⟩⟩,⟨⟨(R Z545 u107 107),(R Z4819 u76 76),(R Z545 u107 107),(R Z545 u107 107)⟩,⟨Z1388,(R (R Z5403 u51 51) u90 90),Z1388,Z1388⟩,⟨Z2467,(R Z6444 u52 52),Z2467,Z2467⟩,⟨Z3668,(R Z7132 u28 28),Z3668,Z3668⟩⟩,⟨⟨(R u71 Z733 71),Z4964,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1643,Z5566,Z1643,Z1643⟩,⟨(R u62 (R u56 Z2787 56) 62),Z6734,(R u62 (R u56 Z2787 56) 62),(R u62 (R u56 Z2787 56) 62)⟩,⟨(R Z3974 u76 76),Z7278,(R Z3974 u76 76),(R Z3974 u76 76)⟩⟩⟩,⟨⟨⟨Z158,(R Z4290 u90 90),(R Z7526 u28 28),Z158⟩,⟨Z954,(R Z5120 u84 84),Z954,Z954⟩,⟨(R u100 Z1867 100),Z5898,(R u100 Z1867 100),(R u100 Z1867 100)⟩,⟨Z3321,Z6852,Z3321,Z3321⟩⟩,⟨⟨(R u71 Z361 71),(R (R Z4679 u53 53) u117 117),(R (R Z7730 u47 47) u52 52),(R u71 Z361 71)⟩,⟨Z1182,(R Z5278 u107 107),Z1182,Z1182⟩,⟨(R u121 (R u106 Z2119 106) 121),Z6220,(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,⟨Z3521,(R Z6990 u52 52),Z3521,Z3521⟩⟩,⟨⟨Z609,(R (R Z4869 u76 76) u107 107),Z609,Z609⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z5438 u51 51),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R Z2503 u110 110),Z6516,(R Z2503 u110 110),(R Z2503 u110 110)⟩,⟨Z3732,Z7179,Z3732,Z3732⟩⟩,⟨⟨Z773,(R Z5004 u109 109),Z773,Z773⟩,⟨(R u1 Z1672 1),(R Z5618 u107 107),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u57 Z2946 57),Z6752,(R u57 Z2946 57),(R u57 Z2946 57)⟩,⟨(R (R Z4018 u76 76) u109 109),Z7344,(R (R Z4018 u76 76) u109 109),(R (R Z4018 u76 76) u109 109)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z4030 u51 51) u76 76),(R Z7367 u47 47),(R u1 Z6 1)⟩,⟨Z780,Z5010,Z780,Z780⟩,⟨(R u65 Z1695 65),(R Z5626 u109 109),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u121 Z2956 121),Z6759,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R Z166 u36 36),(R (R (R Z4299 u53 53) u90 90) u117 117),(R Z7536 u47 47),(R Z166 u36 36)⟩,⟨(R Z966 u84 84),(R (R Z5139 u84 84) u107 107),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1876,Z5964,Z1876,Z1876⟩,⟨Z3333,(R Z6860 u47 47),Z3333,Z3333⟩⟩,⟨⟨(R u71 Z366 71),(R (R Z4714 u53 53) u117 117),(R (R Z7739 u28 28) u52 52),(R u71 Z366 71)⟩,⟨(R u56 Z1200 56),(R Z5285 u109 109),(R u56 Z1200 56),(R u56 Z1200 56)⟩,⟨(R (R (R u106 Z2183 106) u110 110) u122 122),Z6244,(R (R (R u106 Z2183 106) u110 110) u122 122),(R (R (R u106 Z2183 106) u110 110) u122 122)⟩,⟨Z3531,Z7017,Z3531,Z3531⟩⟩,⟨⟨Z623,(R (R (R Z4878 u51 51) u76 76) u109 109),Z623,Z623⟩,⟨Z1496,Z5458,Z1496,Z1496⟩,⟨(R u57 Z2516 57),(R Z6548 u28 28),(R u57 Z2516 57),(R u57 Z2516 57)⟩,⟨Z3741,Z7188,Z3741,Z3741⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z4098,(R Z7421 u52 52),(R u65 Z25 65)⟩,⟨(R Z810 u76 76),(R (R (R Z5047 u51 51) u53 53) u117 117),(R Z810 u76 76),(R Z810 u76 76)⟩,⟨(R u106 Z1746 106),(R Z5726 u109 109),(R u106 Z1746 106),(R u106 Z1746 106)⟩,⟨(R u63 (R u57 Z3030 57) 63),(R Z6783 u28 28),(R u63 (R u57 Z3030 57) 63),(R u63 (R u57 Z3030 57) 63)⟩⟩,⟨⟨Z269,Z4371,(R Z7586 u52 52),Z269⟩,⟨Z1051,(R (R Z5178 u51 51) u84 84),Z1051,Z1051⟩,⟨Z1937,(R Z6020 u47 47),Z1937,Z1937⟩,⟨Z3382,Z6887,Z3382,Z3382⟩⟩,⟨⟨(R u65 Z424 65),(R (R (R Z4759 u76 76) u84 84) u107 107),(R Z7800 u47 47),(R u65 Z424 65)⟩,⟨(R u57 Z1254 57),(R Z5321 u90 90),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R (R Z2263 u36 36) u42 42),Z6320,(R (R Z2263 u36 36) u42 42),(R (R Z2263 u36 36) u42 42)⟩,⟨Z3591,Z7048,Z3591,Z3591⟩⟩,⟨⟨Z661,(R (R Z4913 u84 84) u109 109),Z661,Z661⟩,⟨(R Z1574 u23 23),(R Z5494 u51 51),(R Z1574 u23 23),(R Z1574 u23 23)⟩,⟨Z2605,(R Z6644 u47 47),Z2605,Z2605⟩,⟨Z3830,(R Z7212 u47 47),Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4154 u84 84) u107 107),(R Z7476 u47 47),(R u1 Z41 1)⟩,⟨(R u65 Z854 65),(R (R Z5077 u84 84) u90 90),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u100 Z1792 100),(R (R Z5797 u51 51) u107 107),(R u100 Z1792 100),(R u100 Z1792 100)⟩,⟨Z3116,Z6801,Z3116,Z3116⟩⟩,⟨⟨(R (R (R u7 Z317 7) u23 23) u39 39),Z4462,(R Z7627 u47 47),(R (R (R u7 Z317 7) u23 23) u39 39)⟩,⟨(R Z1101 u30 30),(R Z5214 u109 109),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R Z1975 u110 110),Z6084,(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨Z3437,(R Z6907 u28 28),Z3437,Z3437⟩⟩,⟨⟨Z500,(R (R Z4793 u76 76) u90 90),Z500,Z500⟩,⟨Z1368,(R (R Z5383 u90 90) u107 107),Z1368,Z1368⟩,⟨(R u62 Z2362 62),Z6384,(R u62 Z2362 62),(R u62 Z2362 62)⟩,⟨Z3635,Z7084,Z3635,Z3635⟩⟩,⟨⟨(R Z701 u110 110),(R Z4945 u90 90),(R Z701 u110 110),(R Z701 u110 110)⟩,⟨(R (R Z1630 u30 30) u64 64),(R Z5537 u51 51),(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,⟨Z2663,Z6719,Z2663,Z2663⟩,⟨Z3876,(R (R Z7254 u28 28) u47 47),Z3876,Z3876⟩⟩⟩,⟨⟨⟨Z88,(R (R Z4240 u53 53) u117 117),Z7508,Z88⟩,⟨(R (R Z912 u84 84) u90 90),(R Z5102 u84 84),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R u100 Z1856 100),(R (R (R Z5833 u53 53) u109 109) u117 117),(R u100 Z1856 100),(R u100 Z1856 100)⟩,⟨(R u126 (R (R Z3210 u110 110) u122 122) 126),Z6833,(R u126 (R (R Z3210 u110 110) u122 122) 126),(R u126 (R (R Z3210 u110 110) u122 122) 126)⟩⟩,⟨⟨Z334,(R (R (R Z4634 u53 53) u109 109) u117 117),(R Z7693 u28 28),Z334⟩,⟨Z1125,Z5240,Z1125,Z1125⟩,⟨(R u100 Z2067 100),Z6172,(R u100 Z2067 100),(R u100 Z2067 100)⟩,⟨Z3498,(R Z6957 u52 52),Z3498,Z3498⟩⟩,⟨⟨Z553,(R (R Z4830 u76 76) u109 109),Z553,Z553⟩,⟨Z1393,Z5418,Z1393,Z1393⟩,⟨(R (R Z2478 u47 47) u64 64),Z6468,(R (R Z2478 u47 47) u64 64),(R (R Z2478 u47 47) u64 64)⟩,⟨Z3689,(R Z7155 u47 47),Z3689,Z3689⟩⟩,⟨⟨(R u71 Z745 71),Z4972,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1651,(R (R Z5573 u53 53) u117 117),Z1651,Z1651⟩,⟨(R u126 Z2816 126),Z6739,(R u126 Z2816 126),(R u126 Z2816 126)⟩,⟨(R Z3982 u76 76),(R Z7288 u52 52),(R Z3982 u76 76),(R Z3982 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R (R (R Z4035 u53 53) u76 76) u117 117),(R Z7389 u47 47),(R u1 Z13 1)⟩,⟨Z784,(R Z5027 u107 107),Z784,Z784⟩,⟨(R u65 Z1703 65),Z5632,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u121 Z2960 121),Z6764,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z4316,Z7557,(R u7 (R u1 Z205 1) 7)⟩,⟨Z971,(R (R Z5143 u51 51) u84 84),Z971,Z971⟩,⟨(R (R Z1897 u39 39) u53 53),Z5980,(R (R Z1897 u39 39) u53 53),(R (R Z1897 u39 39) u53 53)⟩,⟨Z3351,(R Z6867 u52 52),Z3351,Z3351⟩⟩,⟨⟨(R u71 Z370 71),(R Z4734 u76 76),(R (R Z7751 u28 28) u47 47),(R u71 Z370 71)⟩,⟨Z1222,Z5292,Z1222,Z1222⟩,⟨(R (R (R u106 Z2188 106) u110 110) u122 122),Z6260,(R (R (R u106 Z2188 106) u110 110) u122 122),(R (R (R u106 Z2188 106) u110 110) u122 122)⟩,⟨Z3547,(R Z7028 u47 47),Z3547,Z3547⟩⟩,⟨⟨Z631,(R (R Z4884 u51 51) u76 76),Z631,Z631⟩,⟨(R u126 Z1530 126),(R Z5475 u107 107),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨(R u121 Z2547 121),Z6572,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3760,Z7193,Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z4108 u53 53) u117 117),(R Z7441 u47 47),(R u65 Z29 65)⟩,⟨(R u1 Z823 1),(R Z5059 u84 84),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u106 (R u100 Z1752 100) 106),Z5732,(R u106 (R u100 Z1752 100) 106),(R u106 (R u100 Z1752 100) 106)⟩,⟨(R u121 Z3048 121),Z6787,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z289,(R Z4402 u51 51),(R Z7591 u28 28),Z289⟩,⟨(R Z1072 u117 117),(R (R (R Z5188 u53 53) u84 84) u117 117),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨Z1950,Z6036,Z1950,Z1950⟩,⟨Z3388,(R Z6891 u28 28),Z3388,Z3388⟩⟩,⟨⟨Z436,(R (R Z4768 u76 76) u90 90),Z7818,Z436⟩,⟨(R u121 Z1279 121),(R (R (R Z5336 u53 53) u90 90) u117 117),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u106 (R u100 Z2282 100) 106),Z6336,(R u106 (R u100 Z2282 100) 106),(R u106 (R u100 Z2282 100) 106)⟩,⟨Z3610,Z7054,Z3610,Z3610⟩⟩,⟨⟨Z670,(R (R (R Z4917 u53 53) u84 84) u117 117),Z670,Z670⟩,⟨Z1590,(R Z5501 u51 51),Z1590,Z1590⟩,⟨(R Z2611 u122 122),(R Z6668 u52 52),(R Z2611 u122 122),(R Z2611 u122 122)⟩,⟨Z3858,Z7222,Z3858,Z3858⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4170 u51 51) u84 84),(R Z7483 u47 47),(R u1 Z45 1)⟩,⟨Z866,(R (R Z5082 u84 84) u90 90),Z866,Z866⟩,⟨(R Z1817 u107 107),(R Z5805 u107 107),(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R Z3120 u122 122),Z6807,(R Z3120 u122 122),(R Z3120 u122 122)⟩⟩,⟨⟨(R u71 Z321 71),(R (R Z4539 u53 53) u117 117),Z7639,(R u71 Z321 71)⟩,⟨Z1106,(R (R Z5218 u53 53) u117 117),Z1106,Z1106⟩,⟨(R u71 Z2012 71),Z6108,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨Z3447,(R Z6914 u47 47),Z3447,Z3447⟩⟩,⟨⟨Z515,(R Z4802 u76 76),Z515,Z515⟩,⟨Z1373,(R (R Z5390 u90 90) u109 109),Z1373,Z1373⟩,⟨(R (R Z2449 u107 107) u109 109),(R Z6412 u28 28),(R (R Z2449 u107 107) u109 109),(R (R Z2449 u107 107) u109 109)⟩,⟨Z3645,(R Z7097 u28 28),Z3645,Z3645⟩⟩,⟨⟨Z705,Z4953,Z705,Z705⟩,⟨Z1635,(R Z5553 u107 107),Z1635,Z1635⟩,⟨(R u100 Z2695 100),Z6726,(R u100 Z2695 100),(R u100 Z2695 100)⟩,⟨Z3880,(R Z7262 u47 47),Z3880,Z3880⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4259 u90 90),Z7515,(R u7 (R u1 Z101 1) 7)⟩,⟨(R (R Z916 u84 84) u90 90),(R Z5108 u84 84),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R u100 Z1860 100),(R (R (R Z5843 u51 51) u53 53) u117 117),(R u100 Z1860 100),(R u100 Z1860 100)⟩,⟨(R u126 Z3303 126),(R Z6837 u52 52),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R u7 Z338 7),(R Z4642 u109 109),(R Z7709 u47 47),(R u7 Z338 7)⟩,⟨(R u71 Z1158 71),Z5245,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2083,Z6188,Z2083,Z2083⟩,⟨Z3505,Z6976,Z3505,Z3505⟩⟩,⟨⟨Z561,(R (R (R Z4834 u53 53) u76 76) u117 117),Z561,Z561⟩,⟨(R (R (R Z1444 u76 76) u84 84) u90 90),Z5425,(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R (R Z1444 u76 76) u84 84) u90 90)⟩,⟨Z2488,(R Z6488 u52 52),Z2488,Z2488⟩,⟨Z3716,(R Z7165 u52 52),Z3716,Z3716⟩⟩,⟨⟨(R u71 Z751 71),(R Z4982 u107 107),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1655,(R Z5599 u107 107),Z1655,Z1655⟩,⟨(R u56 (R u55 Z2882 55) 56),Z6744,(R u56 (R u55 Z2882 55) 56),(R u56 (R u55 Z2882 55) 56)⟩,⟨(R Z3990 u76 76),(R Z7297 u28 28),(R Z3990 u76 76),(R Z3990 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4054,Z7406,(R u1 Z17 1)⟩,⟨Z798,(R (R (R Z5032 u53 53) u109 109) u117 117),Z798,Z798⟩,⟨(R (R Z1734 u36 36) u42 42),(R (R Z5639 u53 53) u117 117),(R (R Z1734 u36 36) u42 42),(R (R Z1734 u36 36) u42 42)⟩,⟨(R (R u121 Z2964 121) u122 122),Z6770,(R (R u121 Z2964 121) u122 122),(R (R u121 Z2964 121) u122 122)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4340 u109 109),(R Z7562 u52 52),(R u71 (R u65 Z231 65) 71)⟩,⟨(R (R Z992 u28 28) u52 52),(R (R Z5159 u84 84) u107 107),(R (R Z992 u28 28) u52 52),(R (R Z992 u28 28) u52 52)⟩,⟨(R (R Z1921 u109 109) u117 117),Z5996,(R (R Z1921 u109 109) u117 117),(R (R Z1921 u109 109) u117 117)⟩,⟨Z3357,(R Z6875 u47 47),Z3357,Z3357⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4743 u76 76) u109 109),(R (R Z7760 u28 28) u47 47),(R u1 Z392 1)⟩,⟨(R Z1232 u120 120),(R Z5298 u51 51),(R Z1232 u120 120),(R Z1232 u120 120)⟩,⟨(R Z2212 u47 47),(R Z6284 u47 47),(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨Z3564,Z7038,Z3564,Z3564⟩⟩,⟨⟨(R Z649 u109 109),(R (R (R Z4890 u53 53) u76 76) u117 117),(R Z649 u109 109),(R Z649 u109 109)⟩,⟨(R u126 Z1542 126),(R Z5482 u109 109),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R Z2581 u52 52),Z6588,(R Z2581 u52 52),(R Z2581 u52 52)⟩,⟨Z3776,(R Z7200 u52 52),Z3776,Z3776⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z4128 u84 84) u90 90),(R Z7448 u28 28),(R u65 Z33 65)⟩,⟨(R u1 Z830 1),(R (R Z5065 u84 84) u109 109),(R u1 Z830 1),(R u1 Z830 1)⟩,⟨(R u106 Z1756 106),(R (R Z5739 u53 53) u117 117),(R u106 Z1756 106),(R u106 Z1756 106)⟩,⟨(R (R Z3092 u52 52) u64 64),(R Z6791 u52 52),(R (R Z3092 u52 52) u64 64),(R (R Z3092 u52 52) u64 64)⟩⟩,⟨⟨Z293,(R (R Z4408 u53 53) u117 117),(R (R Z7595 u28 28) u52 52),Z293⟩,⟨Z1076,(R Z5197 u90 90),Z1076,Z1076⟩,⟨Z1960,Z6052,Z1960,Z1960⟩,⟨Z3413,Z6895,Z3413,Z3413⟩⟩,⟨⟨Z461,(R Z4777 u76 76),(R Z7837 u47 47),Z461⟩,⟨(R (R Z1311 u28 28) u30 30),(R (R (R Z5348 u53 53) u90 90) u117 117),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨(R (R Z2316 u47 47) u61 61),Z6352,(R (R Z2316 u47 47) u61 61),(R (R Z2316 u47 47) u61 61)⟩,⟨Z3615,Z7068,Z3615,Z3615⟩⟩,⟨⟨(R Z677 u30 30),Z4926,(R Z677 u30 30),(R Z677 u30 30)⟩,⟨(R Z1602 u127 127),Z5514,(R Z1602 u127 127),(R Z1602 u127 127)⟩,⟨Z2647,(R Z6689 u47 47),Z2647,Z2647⟩,⟨Z3862,Z7234,Z3862,Z3862⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4190 u90 90),(R Z7491 u28 28),(R u65 Z65 65)⟩,⟨Z878,(R Z5088 u84 84),Z878,Z878⟩,⟨(R u100 Z1848 100),(R Z5817 u109 109),(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨(R u62 Z3191 62),Z6814,(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨(R u71 Z326 71),(R Z4598 u107 107),(R (R Z7650 u28 28) u52 52),(R u71 Z326 71)⟩,⟨Z1113,(R Z5227 u109 109),Z1113,Z1113⟩,⟨(R Z2024 u119 119),Z6124,(R Z2024 u119 119),(R Z2024 u119 119)⟩,⟨Z3458,(R Z6922 u28 28),Z3458,Z3458⟩⟩,⟨⟨(R (R Z541 u76 76) u107 107),(R Z4813 u76 76),(R (R Z541 u76 76) u107 107),(R (R Z541 u76 76) u107 107)⟩,⟨Z1377,(R (R Z5395 u90 90) u109 109),Z1377,Z1377⟩,⟨(R (R (R Z2453 u107 107) u109 109) u127 127),Z6432,(R (R (R Z2453 u107 107) u109 109) u127 127),(R (R (R Z2453 u107 107) u109 109) u127 127)⟩,⟨Z3661,(R Z7118 u28 28),Z3661,Z3661⟩⟩,⟨⟨(R u7 Z716 7),Z4960,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1640,(R (R Z5561 u51 51) u109 109),Z1640,Z1640⟩,⟨Z2772,Z6731,Z2772,Z2772⟩,⟨Z3885,(R Z7270 u52 52),Z3885,Z3885⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z4282 u90 90) u109 109),(R Z7519 u47 47),(R u71 (R u65 Z127 65) 71)⟩,⟨(R (R Z940 u23 23) u51 51),(R Z5116 u84 84),(R (R Z940 u23 23) u51 51),(R (R Z940 u23 23) u51 51)⟩,⟨(R u100 Z1864 100),(R (R (R Z5864 u51 51) u53 53) u117 117),(R u100 Z1864 100),(R u100 Z1864 100)⟩,⟨Z3318,(R Z6844 u28 28),Z3318,Z3318⟩⟩,⟨⟨(R u7 Z342 7),(R (R Z4659 u53 53) u117 117),(R Z7725 u52 52),(R u7 Z342 7)⟩,⟨(R u71 Z1169 71),Z5262,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u57 Z2100 57),Z6208,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨Z3515,(R Z6982 u28 28),Z3515,Z3515⟩⟩,⟨⟨(R Z572 u28 28),(R Z4853 u76 76),(R Z572 u28 28),(R Z572 u28 28)⟩,⟨Z1459,(R Z5435 u109 109),Z1459,Z1459⟩,⟨Z2500,Z6508,Z2500,Z2500⟩,⟨Z3725,Z7174,Z3725,Z3725⟩⟩,⟨⟨Z765,(R Z4986 u51 51),Z765,Z765⟩,⟨Z1659,(R Z5603 u51 51),Z1659,Z1659⟩,⟨(R u57 Z2940 57),Z6749,(R u57 Z2940 57),(R u57 Z2940 57)⟩,⟨(R Z3998 u76 76),Z7316,(R Z3998 u76 76),(R Z3998 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4062,Z7412,(R u65 Z21 65)⟩,⟨(R Z806 u76 76),(R (R Z5038 u53 53) u117 117),(R Z806 u76 76),(R Z806 u76 76)⟩,⟨(R u106 (R u100 Z1740 100) 106),(R Z5718 u107 107),(R u106 (R u100 Z1740 100) 106),(R u106 (R u100 Z1740 100) 106)⟩,⟨Z3018,(R Z6776 u47 47),Z3018,Z3018⟩⟩,⟨⟨Z263,(R (R Z4354 u53 53) u117 117),Z7581,Z263⟩,⟨(R Z1044 u23 23),(R (R (R (R Z5168 u53 53) u84 84) u109 109) u117 117),(R Z1044 u23 23),(R Z1044 u23 23)⟩,⟨Z1925,Z6009,Z1925,Z1925⟩,⟨Z3375,(R (R Z6881 u47 47) u52 52),Z3375,Z3375⟩⟩,⟨⟨(R u65 Z415 65),(R Z4749 u76 76),(R (R (R Z7766 u28 28) u47 47) u52 52),(R u65 Z415 65)⟩,⟨(R u57 Z1239 57),(R (R Z5308 u53 53) u117 117),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2248,Z6304,Z2248,Z2248⟩,⟨Z3570,Z7042,Z3570,Z3570⟩⟩,⟨⟨Z653,(R (R Z4905 u84 84) u90 90),Z653,Z653⟩,⟨(R u63 Z1557 63),Z5488,(R u63 Z1557 63),(R u63 Z1557 63)⟩,⟨(R Z2586 u52 52),Z6604,(R Z2586 u52 52),(R Z2586 u52 52)⟩,⟨Z3823,(R Z7205 u28 28),Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4136 u84 84),Z7457,(R u1 Z37 1)⟩,⟨(R u65 Z847 65),(R (R (R Z5069 u53 53) u84 84) u117 117),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R (R Z1787 u36 36) u39 39),(R (R Z5790 u107 107) u109 109),(R (R Z1787 u36 36) u39 39),(R (R Z1787 u36 36) u39 39)⟩,⟨Z3104,(R Z6796 u28 28),Z3104,Z3104⟩⟩,⟨⟨Z297,(R Z4439 u109 109),(R Z7615 u47 47),Z297⟩,⟨Z1088,(R (R Z5203 u51 51) u90 90),Z1088,Z1088⟩,⟨Z1969,Z6068,Z1969,Z1969⟩,⟨Z3427,(R Z6899 u52 52),Z3427,Z3427⟩⟩,⟨⟨(R (R Z487 u76 76) u90 90),(R (R Z4788 u76 76) u90 90),(R (R Z7846 u47 47) u52 52),(R (R Z487 u76 76) u90 90)⟩,⟨Z1358,(R Z5367 u90 90),Z1358,Z1358⟩,⟨(R (R Z2321 u47 47) u61 61),Z6368,(R (R Z2321 u47 47) u61 61),(R (R Z2321 u47 47) u61 61)⟩,⟨Z3619,Z7078,Z3619,Z3619⟩⟩,⟨⟨Z689,(R (R Z4933 u53 53) u117 117),Z689,Z689⟩,⟨Z1606,Z5519,Z1606,Z1606⟩,⟨Z2659,Z6715,Z2659,Z2659⟩,⟨Z3868,(R Z7245 u47 47),Z3868,Z3868⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4227,Z7497,(R u65 Z69 65)⟩,⟨Z887,(R Z5096 u84 84),Z887,Z887⟩,⟨(R u100 Z1852 100),(R (R Z5823 u51 51) u109 109),(R u100 Z1852 100),(R u100 Z1852 100)⟩,⟨(R u126 Z3199 126),Z6825,(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨(R u71 Z330 71),(R Z4614 u107 107),(R Z7689 u28 28),(R u71 Z330 71)⟩,⟨Z1119,Z5233,Z1119,Z1119⟩,⟨(R (R Z2052 u36 36) u39 39),Z6140,(R (R Z2052 u36 36) u39 39),(R (R Z2052 u36 36) u39 39)⟩,⟨Z3472,Z6933,Z3472,Z3472⟩⟩,⟨⟨Z547,(R Z4820 u76 76),Z547,Z547⟩,⟨Z1389,(R (R (R Z5404 u53 53) u90 90) u117 117),Z1389,Z1389⟩,⟨Z2469,Z6452,Z2469,Z2469⟩,⟨Z3670,(R Z7133 u28 28),Z3670,Z3670⟩⟩,⟨⟨(R u71 Z736 71),Z4966,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1644,(R Z5567 u51 51),Z1644,Z1644⟩,⟨(R u62 Z2789 62),Z6735,(R u62 Z2789 62),(R u62 Z2789 62)⟩,⟨(R Z3976 u76 76),Z7279,(R Z3976 u76 76),(R Z3976 u76 76)⟩⟩⟩,⟨⟨⟨Z162,(R (R Z4294 u51 51) u90 90),(R Z7527 u28 28),Z162⟩,⟨Z956,(R Z5121 u84 84),Z956,Z956⟩,⟨(R u100 Z1868 100),Z5918,(R u100 Z1868 100),(R u100 Z1868 100)⟩,⟨Z3322,(R Z6853 u47 47),Z3322,Z3322⟩⟩,⟨⟨(R u71 Z362 71),Z4686,(R Z7734 u28 28),(R u71 Z362 71)⟩,⟨Z1193,(R Z5279 u107 107),Z1193,Z1193⟩,⟨(R u106 Z2164 106),(R Z6224 u47 47),(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨Z3522,(R Z6992 u28 28),Z3522,Z3522⟩⟩,⟨⟨Z615,(R (R Z4870 u76 76) u107 107),Z615,Z615⟩,⟨(R (R Z1471 u30 30) u61 61),(R (R Z5439 u53 53) u117 117),(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨(R Z2504 u110 110),(R Z6521 u47 47),(R Z2504 u110 110),(R Z2504 u110 110)⟩,⟨Z3733,Z7183,Z3733,Z3733⟩⟩,⟨⟨Z774,Z5005,Z774,Z774⟩,⟨(R u1 Z1675 1),(R Z5619 u107 107),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R u57 Z2947 57),Z6753,(R u57 Z2947 57),(R u57 Z2947 57)⟩,⟨(R (R Z4020 u76 76) u109 109),Z7348,(R (R Z4020 u76 76) u109 109),(R (R Z4020 u76 76) u109 109)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39149 ok39149)
