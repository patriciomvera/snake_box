import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1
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
private def s25812 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 105562176487476) (lf 57349) (lf 57349)) (node (lf 94569074278532) (lf 123157516566568) (lf 94569074278532) (lf 94569074278532)) (node (lf 1695823) (lf 1008926176989364300) (lf 1695823) (lf 1695823)) (node (lf 3195139) (lf 828752501724708890) (lf 3195139) (lf 3195139))) (node (node (lf 352267) (lf 981890277923356683) (lf 352267) (lf 352267)) (node (lf 8707655931444491223180) (lf 7527136367765052981292) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 189121973370952) (lf 127556905820234) (lf 189121973370952) (lf 189121973370952)) (node (lf 3522861) (lf 127554489401382) (lf 3522861) (lf 3522861))) (node (node (lf 10403094675) (lf 126452897726564) (lf 10403094675) (lf 10403094675)) (node (lf 12953526455) (lf 126450683002932) (lf 12953526455) (lf 12953526455)) (node (lf 1603345245797105700) (lf 891813890416492552) (lf 1603345245797105700) (lf 1603345245797105700)) (lf 3391845)) (node (node (lf 1279072873654468628) (lf 8633913981795782049820) (lf 1279072873654468628) (lf 1279072873654468628)) (node (lf 98531217821735768159698950) (lf 102261292974138) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 16040911055) (lf 7969885229540465754124) (lf 16040911055) (lf 16040911055)) (lf 85770967482396))) (node (node (node (lf 1335429) (lf 126450682724363) (lf 1335429) (lf 1335429)) (node (lf 22542605918217) (lf 105559827677224) (lf 22542605918217) (lf 22542605918217)) (node (lf 14966972619) (lf 136354475212886) (lf 14966972619) (lf 14966972619)) (node (lf 3244301) (lf 7969930273233320935450) (lf 3244301) (lf 3244301))) (node (node (lf 112711552966797) (lf 1035937872303685643) (lf 112711552966797) (lf 112711552966797)) (node (lf 11879702695) (lf 1008926174841880620) (lf 11879702695) (lf 11879702695)) (node (lf 52232909840411) (lf 6493920521460625080328) (lf 52232909840411) (lf 52232909840411)) (node (lf 3309887) (lf 936849889374634032) (lf 3309887) (lf 3309887))) (node (node (lf 1286293) (lf 819740897712603164) (lf 1286293) (lf 1286293)) (node (lf 846779546229620890) (lf 1117021358502264884) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 128108608413863) (lf 7969930263337716285448) (lf 128108608413863) (lf 128108608413863)) (lf 3342703)) (node (node (lf 1302679) (lf 1008918477186629660) (lf 1302679) (lf 1302679)) (node (lf 14027399367) (lf 9150639005135377612858) (lf 14027399367) (lf 14027399367)) (node (lf 811059) (lf 7674638249566820237332) (lf 811059) (lf 811059)) (lf 100059182333963))) (node (node (node (lf 1409392645) (lf 123157517230134) (lf 1409392645) (lf 1409392645)) (node (lf 102816082649251) (lf 126450683002920) (lf 102816082649251) (lf 102816082649251)) (node (lf 1008921229322191048) (lf 128657893703780) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 3227927) (lf 7305703376888051138596) (lf 3227927) (lf 3227927))) (node (node (lf 1302667) (lf 15033090059) (lf 1302667) (lf 1302667)) (node (lf 105564995960976) (lf 100062269456436) (lf 105564995960976) (lf 105564995960976)) (node (lf 6241755165) (lf 6272586614173472079880) (lf 6241755165) (lf 6241755165)) (node (lf 3162443) (lf 936857586492899398) (lf 3162443) (lf 3162443))) (node (node (lf 1220745) (lf 8043555121041219354652) (lf 1220745) (lf 1220745)) (node (lf 1581121) (lf 8633995060882726027318) (lf 1581121) (lf 1581121)) (node (lf 1925227) (lf 7674512144379207122956) (lf 1925227) (lf 1925227)) (lf 3506553)) (node (node (lf 1581201) (lf 1117015863360159772) (lf 1581201) (lf 1581201)) (node (lf 58829040083011) (lf 9150566950839874437184) (lf 58829040083011) (lf 58829040083011)) (node (lf 7986798679) (lf 1044953870738587668) (lf 7986798679) (lf 7986798679)) (lf 9328951336))) (node (node (node (lf 319495) (lf 981886979388424203) (lf 319495) (lf 319495)) (node (lf 1351104630041640972) (lf 918828887084269612) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 1728661) (lf 765696606900404250) (lf 1728661) (lf 1728661)) (node (lf 3211559) (lf 828755801064947750) (lf 3211559) (lf 3211559))) (node (node (lf 5436219409) (lf 1053962168901124186) (lf 5436219409) (lf 5436219409)) (node (lf 1387172460461588500) (lf 1053947873035026484) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 15101321425) (lf 7305658325498614562824) (lf 15101321425) (lf 15101321425)) (node (lf 3227993) (lf 1044953874094030918) (lf 3227993) (lf 3227993))) (node (node (lf 120407194837147) (lf 1053928081825628188) (lf 120407194837147) (lf 120407194837147)) (node (lf 1859779) (lf 1035927976699265078) (lf 1859779) (lf 1859779)) (node (lf 1071986469458690218) (lf 828753600296828940) (lf 1071986469458690218) (lf 1071986469458690218)) (lf 774704900767711243)) (node (node (lf 12013854883) (lf 1053936877918584872) (lf 12013854883) (lf 12013854883)) (node (lf 8634058124478159274122) (lf 1008926176720928840) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 136905708339384) (lf 7305703369191469744150) (lf 136905708339384) (lf 136905708339384)) (lf 94567328825388)))) (node (node (node (node (lf 548869) (lf 5771788299) (lf 548869) (lf 548869)) (node (lf 1368103) (lf 864793387331960872) (lf 1368103) (lf 1368103)) (node (lf 7449747535) (lf 9150566957436944203852) (lf 7449747535) (lf 7449747535)) (node (lf 3350935) (lf 7674593216869081333786) (lf 3350935) (lf 3350935))) (node (node (lf 1400971) (lf 105562445217856) (lf 1400971) (lf 1400971)) (node (lf 1433647) (lf 9150449846254446313516) (lf 1433647) (lf 1433647)) (node (lf 16711950553) (lf 5460866824533992112136) (lf 16711950553) (lf 16711950553)) (node (lf 3473717) (lf 8191327237512327004198) (lf 3473717) (lf 3473717))) (node (node (lf 14161207443) (lf 128649974808587) (lf 14161207443) (lf 14161207443)) (node (lf 136352328261814) (lf 119853479051316) (lf 136352328261814) (lf 136352328261814)) (node (lf 56631493189671) (lf 999900281473581064) (lf 56631493189671) (lf 56631493189671)) (lf 3539301)) (node (node (lf 10537361549) (lf 8043645193033766928412) (lf 10537361549) (lf 10537361549)) (node (lf 8486430125394151096454) (lf 981886980059775034) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 24696963152) (lf 7969930265536739541004) (lf 24696963152) (lf 24696963152)) (lf 1035913683047514123))) (node (node (node (lf 1335431) (lf 136348770959412) (lf 1335431) (lf 1335431)) (node (lf 1333091880732491784) (lf 981894675969933352) (lf 1333091880732491784) (lf 1333091880732491784)) (node (lf 16040845519) (lf 1117019159478976598) (lf 16040845519) (lf 16040845519)) (node (lf 3162383) (lf 828753601907441700) (lf 3162383) (lf 3162383))) (node (node (lf 7527046286980976582794) (lf 1117002668079775816) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 16040452263) (lf 9150566939844758159404) (lf 16040452263) (lf 16040452263)) (node (lf 104576584825608357357895706) (lf 7674512142180183867400) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3440961) (lf 891809487940730928) (lf 3440961) (lf 3440961))) (node (node (lf 10256632915856606773254) (lf 918820090991149084) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 12685107357) (lf 7379562420672666271798) (lf 12685107357) (lf 12685107357)) (node (lf 9076870068535266394310) (lf 8781623031379431981064) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3457393)) (node (node (lf 14966579351) (lf 123155771998236) (lf 14966579351) (lf 14966579351)) (node (lf 128107132035271) (lf 900825485301841984) (lf 128107132035271) (lf 128107132035271)) (node (lf 2023603) (lf 936849887495585812) (lf 2023603) (lf 2023603)) (lf 102263909990440))) (node (node (node (lf 10000343173) (lf 100064887078966) (lf 10000343173) (lf 10000343173)) (node (lf 6862972516324592599178) (lf 1035947767908483112) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 1008921229322158224) (lf 1117019159478976612) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 3162395) (lf 8191147092427720228900) (lf 3162395) (lf 3162395))) (node (node (lf 1433735) (lf 126452897726550) (lf 1433735) (lf 1433735)) (node (lf 3959857203) (lf 918836583665713204) (lf 3959857203) (lf 3959857203)) (node (lf 1576312102422429726) (lf 7969687068957837836296) (lf 1576312102422429726) (lf 1576312102422429726)) (node (lf 3391821) (lf 936859785516154954) (lf 3391821) (lf 3391821))) (node (node (lf 1777801) (lf 8633850931400998748188) (lf 1777801) (lf 1777801)) (node (lf 106115557171377) (lf 1035927976699150390) (lf 106115557171377) (lf 106115557171377)) (node (lf 13355992209000575549482) (lf 8781316788803793485836) (lf 13355992209000575549482) (lf 13355992209000575549482)) (lf 3375485)) (node (node (lf 1008911880251736208) (lf 9150620974244193681436) (lf 1008911880251736208) (lf 1008911880251736208)) (node (lf 99740291233317385788735498) (lf 1117015865776078912) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16712130791) (lf 6125057705276382412822) (lf 16712130791) (lf 16712130791)) (lf 128651921014824))) (node (node (node (lf 1368199) (lf 102261292744715) (lf 1368199) (lf 1368199)) (node (lf 95119232770189) (lf 94564711301164) (lf 95119232770189) (lf 95119232770189)) (node (lf 52232775721031) (lf 792723702625468452) (lf 52232775721031) (lf 52232775721031)) (node (lf 3408169) (lf 7453277330577507614758) (lf 3408169) (lf 3408169))) (node (node (lf 14026940557) (lf 15033204743) (lf 14026940557) (lf 14026940557)) (node (lf 11437512784544503578662) (lf 109957874253876) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 6913040483) (lf 1044926382142177288) (lf 6913040483) (lf 6913040483)) (node (lf 3359067) (lf 1044953874765119568) (lf 3359067) (lf 3359067))) (node (node (lf 120407194820755) (lf 819740899860201500) (lf 120407194820755) (lf 120407194820755)) (node (lf 14161633475) (lf 9150620988537844842550) (lf 14161633475) (lf 14161633475)) (node (lf 15906726093) (lf 7969741114352389636108) (lf 15906726093) (lf 15906726093)) (lf 85771235524636)) (node (node (lf 8338730055520019054755) (lf 109955995041832) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 12249052440094493458444) (lf 9150566955237920948296) (lf 12249052440094493458444) (lf 12249052440094493458444)) (node (lf 1007675) (lf 891813891356016662) (lf 1007675) (lf 1007675)) (lf 123156846141484)))) (node (node (node (node (lf 548875) (lf 15032811527) (lf 548875) (lf 548875)) (node (lf 88859811120685952352403462) (lf 981886979388424232) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 6375989319) (lf 1117004865827799116) (lf 6375989319) (lf 6375989319)) (node (lf 3178761) (lf 7453250302382673575962) (lf 3178761) (lf 3178761))) (node (node (lf 80999653353768227677749252) (lf 1053947873035026443) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 7449485359) (lf 900814490185564204) (lf 7449485359) (lf 7449485359)) (node (lf 2040025) (lf 6493884492663606050824) (lf 2040025) (lf 2040025)) (node (lf 3359035) (lf 7969786166841337839658) (lf 3359035) (lf 3359035))) (node (node (lf 1220629) (lf 1053968763756265483) (lf 1220629) (lf 1220629)) (node (lf 11585104751532957909034) (lf 15033204788) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 13208400242012121219110) (lf 972852292208803848) (lf 13208400242012121219110) (lf 13208400242012121219110)) (lf 3457383)) (node (node (lf 1302559) (lf 7527172387765978988572) (lf 1302559) (lf 1302559)) (node (lf 1646665) (lf 123157785378874) (lf 1646665) (lf 1646665)) (node (lf 958547) (lf 7969669061156398088212) (lf 958547) (lf 958547)) (lf 1116978477548142603))) (node (node (node (lf 1597579) (lf 900819990092513334) (lf 1597579) (lf 1597579)) (node (lf 90067113590792198824411146) (lf 1117002666804314152) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 5436448785) (lf 1117015867520909402) (lf 5436448785) (lf 5436448785)) (node (lf 3293455) (lf 7969741127546529169444) (lf 3293455) (lf 3293455))) (node (node (lf 385055) (lf 112156897542155) (lf 385055) (lf 385055)) (node (lf 3288703017) (lf 1117015864433901612) (lf 3288703017) (lf 3288703017)) (node (lf 122610245066907) (lf 6051207670890045292552) (lf 122610245066907) (lf 122610245066907)) (node (lf 3162439) (lf 1044943977012838448) (lf 3162439) (lf 3162439))) (node (node (lf 84023517546408279781031942) (lf 85768618180636) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 35738356244535) (lf 900819986804178998) (lf 35738356244535) (lf 35738356244535)) (node (lf 9076870068535266164902) (lf 6051198665889813790732) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3424627)) (node (node (lf 1843359) (lf 1116978477548617756) (lf 1843359) (lf 1843359)) (node (lf 14027399305) (lf 918839883811356736) (lf 14027399305) (lf 14027399305)) (node (lf 135255098540210) (lf 8191246162823429537812) (lf 135255098540210) (lf 135255098540210)) (lf 109960223064104))) (node (node (node (lf 11074117765) (lf 1053942375476805643) (lf 11074117765) (lf 11074117765)) (node (lf 1417261) (lf 128657893703720) (lf 1417261) (lf 1417261)) (node (lf 5839151171) (lf 936823497136144392) (lf 5839151171) (lf 5839151171)) (node (lf 3293467) (lf 891802890870964260) (lf 3293467) (lf 3293467))) (node (node (lf 1695919) (lf 136348502523990) (lf 1695919) (lf 1695919)) (node (lf 12282388643) (lf 102261292744756) (lf 12282388643) (lf 12282388643)) (node (lf 123710025195679) (lf 7305649318299359805448) (lf 123710025195679) (lf 123710025195679)) (node (lf 3539277) (lf 999917876880851032) (lf 3539277) (lf 3539277))) (node (node (lf 1269787) (lf 864776894657495068) (lf 1269787) (lf 1269787)) (node (lf 106115490054320) (lf 981884781036519478) (lf 106115490054320) (lf 106115490054320)) (node (lf 131407546245291) (lf 6272586616372495335436) (lf 131407546245291) (lf 131407546245291)) (lf 3473789)) (node (node (lf 3422855203) (lf 864785690750451752) (lf 3422855203) (lf 3422855203)) (node (lf 129206375243971) (lf 9150639008433912496192) (lf 129206375243971) (lf 129206375243971)) (node (lf 16577781943) (lf 7969732112650693017622) (lf 16577781943) (lf 16577781943)) (lf 136348770959400))) (node (node (node (lf 9740205138888510980100) (lf 1053944576715079738) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 103915728511141) (lf 819749695953223724) (lf 103915728511141) (lf 103915728511141)) (node (lf 47834326425623) (lf 101166210834470) (lf 47834326425623) (lf 47834326425623)) (node (lf 3195179) (lf 101166210334758) (lf 3195179) (lf 3195179))) (node (node (lf 1450129) (lf 126458870685798) (lf 1450129) (lf 1450129)) (node (lf 101717107859607) (lf 123158993141812) (lf 101717107859607) (lf 101717107859607)) (node (lf 7181459491) (lf 7674611221371986198536) (lf 7181459491) (lf 7181459491)) (lf 3490139)) (node (node (lf 8043492070650799079562) (lf 8486322014807327686684) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 1679561) (lf 9150449853951027707962) (lf 1679561) (lf 1679561)) (node (lf 1957999) (lf 7305703363693911605260) (lf 1957999) (lf 1957999)) (lf 837755301926486044)) (node (node (lf 29140078370853) (lf 15032811560) (lf 29140078370853) (lf 29140078370853)) (node (lf 114912724082829) (lf 1035937872303915080) (lf 114912724082829) (lf 114912724082829)) (node (lf 1933500) (lf 127555698081814) (lf 1933500) (lf 1933500)) (lf 1035922479140667403)))) (node (node (node (node (lf 77978150488493595035746308) (lf 9060515892) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1035927981061849222) (lf 1116994970222805032) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 14027448519) (lf 1053962166686400598) (lf 14027448519) (lf 14027448519)) (node (lf 3293449) (lf 7674737332057157451802) (lf 3293449) (lf 3293449))) (node (node (lf 95118293082253) (lf 123158725189704) (lf 95118293082253) (lf 95118293082253)) (node (lf 4228243495) (lf 1008918478260371500) (lf 4228243495) (lf 4228243495)) (node (lf 16711885001) (lf 7969624018563054534664) (lf 16711885001) (lf 16711885001)) (node (lf 3506491) (lf 1044953872214982698) (lf 3506491) (lf 3506491))) (node (node (lf 1243008891726479364) (lf 1117021359509012586) (lf 1243008891726479364) (lf 1243008891726479364)) (node (lf 102816351084699) (lf 126450683117620) (lf 102816351084699) (lf 102816351084699)) (node (lf 135805726957799) (lf 8191246156226359771144) (lf 135805726957799) (lf 135805726957799)) (lf 3441003)) (node (node (lf 4228112407) (lf 900805694092541980) (lf 4228112407) (lf 4228112407)) (node (lf 48933703852041) (lf 1035930175722520634) (lf 48933703852041) (lf 48933703852041)) (node (lf 974899) (lf 7305658332095684329492) (lf 974899) (lf 974899)) (lf 94567328481320))) (node (node (node (lf 7158066364012550996100) (lf 100061329932299) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 129204361732267) (lf 1053954470104891432) (lf 129204361732267) (lf 129204361732267)) (node (lf 123709085573321) (lf 8634112174264247173210) (lf 123709085573321) (lf 123709085573321)) (node (lf 3227925) (lf 7305676355290286866468) (lf 3227925) (lf 3227925))) (node (node (lf 1187975) (lf 1117004865827602443) (lf 1187975) (lf 1187975)) (node (lf 106114751783085) (lf 9150638997438796218412) (lf 106114751783085) (lf 106114751783085)) (node (lf 122060489179290) (lf 7305586267904576503816) (lf 122060489179290) (lf 122060489179290)) (node (lf 3293511) (lf 1071984266475061296) (lf 3293511) (lf 3293511))) (node (node (lf 1237129) (lf 774704901304713244) (lf 1237129) (lf 1237129)) (node (lf 96111964126363120197550110) (lf 9150485880549023481910) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 16644907238) (lf 828743704692031500) (lf 16644907238) (lf 16644907238)) (lf 3408249)) (node (node (lf 1843357) (lf 8634058096983858167836) (lf 1843357) (lf 1843357)) (node (lf 8560262142083443769480) (lf 1008926176184057920) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 2023543) (lf 7969930269934786052116) (lf 2023543) (lf 2023543)) (lf 119856096297000))) (node (node (node (lf 1351813) (lf 864793392096739386) (lf 1351813) (lf 1351813)) (node (lf 26941055082509) (lf 1117019159478976552) (lf 26941055082509) (lf 26941055082509)) (node (lf 1728659) (lf 693631316683603980) (lf 1728659) (lf 1728659)) (node (lf 3490077) (lf 7969930278730879074340) (lf 3490077) (lf 3490077))) (node (node (lf 3288473613) (lf 119856096378970) (lf 3288473613) (lf 3288473613)) (node (lf 837769598262853778) (lf 918839882200645684) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 14967070879) (lf 8191093033839028895752) (lf 14967070879) (lf 14967070879)) (node (lf 3342673) (lf 972891874627551294) (lf 3342673) (lf 3342673))) (node (node (lf 85231410240267290920763402) (lf 981870486713958428) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 6644392003) (lf 123157516943414) (lf 6644392003) (lf 6644392003)) (node (lf 131407411962027) (lf 7969687071156861091852) (lf 131407411962027) (lf 131407411962027)) (lf 100064618266635)) (node (node (lf 11476967587) (lf 981879282806915112) (lf 11476967587) (lf 11476967587)) (node (lf 8043708269824413548682) (lf 123158724788296) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 1693419988264583256) (lf 7674593214670058078230) (lf 1693419988264583256) (lf 1693419988264583256)) (lf 837764098019508268))) (node (node (node (lf 900799099506311300) (lf 900825487650652224) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 103915460010125) (lf 8043618180232095678508) (lf 103915460010125) (lf 103915460010125)) (node (lf 103367511432038939215151174) (lf 15570763899) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 3391789) (lf 972878685722574886) (lf 3391789) (lf 3391789))) (node (node (lf 1543675923) (lf 136354475212807) (lf 1543675923) (lf 1543675923)) (node (lf 1107986675685277846) (lf 1117004865827602484) (lf 1107986675685277846) (lf 1107986675685277846)) (node (lf 15772442819) (lf 7674638242969750470664) (lf 15772442819) (lf 15772442819)) (lf 3318163)) (node (node (lf 15944730714125) (lf 7527109337371195686940) (lf 15944730714125) (lf 15944730714125)) (node (lf 56630687899719) (lf 900822186766958650) (lf 56630687899719) (lf 56630687899719)) (node (lf 16040943847) (lf 972878683977744396) (lf 16040943847) (lf 16040943847)) (lf 85770967367708)) (node (node (lf 55528894341157) (lf 900819985864507432) (lf 55528894341157) (lf 55528894341157)) (node (lf 14027432077) (lf 9150639012831959007304) (lf 14027432077) (lf 14027432077)) (node (lf 2015454) (lf 7969930271034297679894) (lf 2015454) (lf 2015454)) (lf 100064618266676))))) (node (node (node (node (node (lf 90117) (lf 105557411659787) (lf 90117) (lf 90117)) (node (lf 11074289796) (lf 100062269456424) (lf 11074289796) (lf 11074289796)) (node (lf 5436465227) (lf 981896875664425036) (lf 5436465227) (lf 5436465227)) (node (lf 3252619) (lf 1044925283838492698) (lf 3252619) (lf 3252619))) (node (node (lf 614411) (lf 123158188318784) (lf 614411) (lf 614411)) (node (lf 8707709976289488486540) (lf 8043645201829859950636) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 1549304248486510664) (lf 127557308473424) (lf 1549304248486510664) (lf 1549304248486510664)) (node (lf 3375413) (lf 7674737338654227218470) (lf 3375413) (lf 3375413))) (node (node (lf 12013707411) (lf 126450683117579) (lf 12013707411) (lf 12013707411)) (node (lf 136902151184567) (lf 128649974693940) (lf 136902151184567) (lf 136902151184567)) (node (lf 195720855199780) (lf 909828288926007304) (lf 195720855199780) (lf 195720855199780)) (lf 3424613)) (node (node (lf 1279072873654468620) (lf 9150422815860589019164) (lf 1279072873654468620) (lf 1279072873654468620)) (node (lf 127007083520195) (lf 1035930175722405946) (lf 127007083520195) (lf 127007083520195)) (node (lf 16040911023) (lf 8191246158425383026700) (lf 16040911023) (lf 16040911023)) (lf 85768618082315))) (node (node (node (lf 1597573) (lf 128649974415371) (lf 1597573) (lf 1597573)) (node (lf 26940786663433) (lf 1053947873035026472) (lf 26940786663433) (lf 26940786663433)) (node (lf 16040714443) (lf 126450683117654) (lf 16040714443) (lf 16040714443)) (node (lf 3260685) (lf 1044953871141240858) (lf 3260685) (lf 3260685))) (node (node (lf 6346382602072256233604) (lf 1053952271081603083) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 16040468655) (lf 981879283478380588) (lf 16040468655) (lf 16040468655)) (node (lf 50033349713947) (lf 828743704423596040) (lf 50033349713947) (lf 50033349713947)) (node (lf 3350935) (lf 972878686393663536) (lf 3350935) (lf 3350935))) (node (node (lf 1220741) (lf 837755296490520604) (lf 1220741) (lf 1220741)) (node (lf 102816283967642) (lf 1008908583326662710) (lf 102816283967642) (lf 102816283967642)) (node (lf 131407143526567) (lf 1044949471886704648) (lf 131407143526567) (lf 131407143526567)) (lf 3375473)) (node (node (lf 1826975) (lf 918820092602056732) (lf 1826975) (lf 1826975)) (node (lf 14564270279) (lf 900825484362317888) (lf 14564270279) (lf 14564270279)) (node (lf 111830139851395718072385586) (lf 7969786154746709934100) (lf 111830139851395718072385586) (lf 111830139851395718072385586)) (lf 100064886702120))) (node (node (node (lf 2483134469) (lf 123157516566539) (lf 2483134469) (lf 2483134469)) (node (lf 129204361715875) (lf 136347495612456) (lf 129204361715875) (lf 129204361715875)) (node (lf 8265082710607389065360) (lf 136354475212900) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 3277079) (lf 7453277329477995986980) (lf 3277079) (lf 3277079))) (node (node (lf 1433739) (lf 9060515926) (lf 1433739) (lf 1433739)) (node (lf 105564995944592) (lf 1053942375476805684) (lf 105564995944592) (lf 105564995944592)) (node (lf 1826911) (lf 7305604282303086018568) (lf 1826911) (lf 1826911)) (node (lf 3195211) (lf 972886383511928902) (lf 3195211) (lf 3195211))) (node (node (lf 1515669) (lf 1008900885000323100) (lf 1515669) (lf 1515669)) (node (lf 175926223028272) (lf 9150503894947532996662) (lf 175926223028272) (lf 175926223028272)) (node (lf 61030076604459) (lf 7969660049559096819724) (lf 61030076604459) (lf 61030076604459)) (lf 3539321)) (node (node (lf 1843345) (lf 1035913683048103964) (lf 1843345) (lf 1843345)) (node (lf 58829979623499) (lf 123158188032064) (lf 58829979623499) (lf 58829979623499)) (node (lf 7986798647) (lf 6051225692985136201750) (lf 7986798647) (lf 7986798647)) (lf 126452897726504))) (node (node (node (lf 581639) (lf 981886982677020730) (lf 581639) (lf 581639)) (node (lf 1351106279510409228) (lf 94563771777068) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 1777813) (lf 765696607303057434) (lf 1777813) (lf 1777813)) (node (lf 3227943) (lf 7674611237864660615206) (lf 3227943) (lf 3227943))) (node (node (lf 9731940489) (lf 1117012563415990362) (lf 9731940489) (lf 9731940489)) (node (lf 1499191) (lf 1116998268757737524) (lf 1499191) (lf 1499191)) (node (lf 15101272273) (lf 7453232278088559411208) (lf 15101272273) (lf 15101272273)) (node (lf 3277145) (lf 7969930299621600002122) (lf 3277145) (lf 3277145))) (node (node (lf 102814874558611) (lf 1116978477548339228) (lf 102814874558611) (lf 102814874558611)) (node (lf 13624729795) (lf 1053942375477182518) (lf 13624729795) (lf 13624729795)) (node (lf 1071986469458493610) (lf 7305658327697637818380) (lf 1071986469458493610) (lf 1071986469458493610)) (lf 774704907143184412)) (node (node (lf 15235080355) (lf 1116987273641295912) (lf 15235080355) (lf 15235080355)) (node (lf 1679437) (lf 981894676641169480) (lf 1679437) (lf 1679437)) (node (lf 136905708208312) (lf 7969786155846221561878) (lf 136905708208312) (lf 136905708208312)) (lf 981879282806915083)))) (node (node (node (node (lf 155655) (lf 119855827861556) (lf 155655) (lf 155655)) (node (lf 56628540153895) (lf 900822184887795752) (lf 56628540153895) (lf 56628540153895)) (node (lf 5302214727) (lf 123158993338444) (lf 5302214727) (lf 5302214727)) (node (lf 3449251) (lf 6494019610548032061466) (lf 3449251) (lf 3449251))) (node (node (lf 1663115) (lf 1035933476472012864) (lf 1663115) (lf 1663115)) (node (lf 3288719403) (lf 900814489246040108) (lf 3288719403) (lf 3288719403)) (node (lf 1843417) (lf 5682227753418909384712) (lf 1843417) (lf 1843417)) (node (lf 3506485) (lf 1044953871946547238) (lf 3506485) (lf 3506485))) (node (node (lf 12013756563) (lf 136348502524004) (lf 12013756563) (lf 12013756563)) (node (lf 1531963) (lf 1035947767908483124) (lf 1531963) (lf 1531963)) (node (lf 65428391780423) (lf 127555697967112) (lf 65428391780423) (lf 65428391780423)) (lf 3359079)) (node (node (lf 86322065875085) (lf 864776897073512476) (lf 86322065875085) (lf 86322065875085)) (node (lf 1035937878814244998) (lf 8486484160886587736122) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 24696963120) (lf 8191327223218675843084) (lf 24696963120) (lf 24696963120)) (lf 1053928081825431563))) (node (node (node (lf 1597575) (lf 837769595577647158) (lf 1597575) (lf 1597575)) (node (lf 1400875) (lf 123158724673576) (lf 1400875) (lf 1400875)) (node (lf 1712209) (lf 1117021358502264918) (lf 1712209) (lf 1712209)) (node (lf 3211535) (lf 7305658340891777351716) (lf 3211535) (lf 3211535))) (node (node (lf 7527046286980775231620) (lf 981896878281670732) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 1450033) (lf 123156845854764) (lf 1450033) (lf 1450033)) (node (lf 104576584816600607743361050) (lf 7969660047360073564168) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 3473729) (lf 127555160490032) (lf 3473729) (lf 3473729))) (node (node (lf 10256777031044682629126) (lf 85767678656540) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 12953559213) (lf 8043645207327418089526) (lf 12953559213) (lf 12953559213)) (node (lf 9076870068535266394278) (lf 1071984263790706696) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3482023)) (node (node (lf 1302685) (lf 85768618557468) (lf 1302685) (lf 1302685)) (node (lf 114912455614601) (lf 8633977051981774651456) (lf 114912455614601) (lf 114912455614601)) (node (lf 1859795) (lf 127555698065428) (lf 1859795) (lf 1859795)) (lf 105562176487464))) (node (node (node (lf 11074084997) (lf 1035927978913873974) (lf 11074084997) (lf 11074084997)) (node (lf 8633859947400709554314) (lf 1053962166686400552) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 1008921229187940496) (lf 1117021358502264932) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 3195163) (lf 1044931881579446308) (lf 3195163) (lf 3195163))) (node (node (lf 1695879) (lf 126450683002891) (lf 1695879) (lf 1695879)) (node (lf 3557187603) (lf 102260353220660) (lf 3557187603) (lf 3557187603)) (node (lf 1576312102153994270) (lf 6272631650169745866760) (lf 1576312102153994270) (lf 1576312102153994270)) (node (lf 3440973) (lf 972891881070067792) (lf 3440973) (lf 3440973))) (node (node (lf 1777849) (lf 9150359765465805717532) (lf 1777849) (lf 1777849)) (node (lf 12953559225) (lf 1053942375477067830) (lf 12953559225) (lf 12953559225)) (node (lf 13355992209000575352874) (lf 7305586270103599759372) (lf 13355992209000575352874) (lf 13355992209000575352874)) (lf 3391869)) (node (node (lf 1335331) (lf 9150638988642703196188) (lf 1335331) (lf 1335331)) (node (lf 120410416455883) (lf 1053947873035321408) (lf 120410416455883) (lf 120410416455883)) (node (lf 16712130743) (lf 6272631657866327261206) (lf 16712130743) (lf 16712130743)) (lf 128652189450280))) (node (node (node (lf 1630343) (lf 102263910334522) (lf 1630343) (lf 1630343)) (node (lf 130303739125925) (lf 1035922479140732972) (lf 130303739125925) (lf 130303739125925)) (node (lf 52232775720983) (lf 127554355683364) (lf 52232775720983) (lf 52232775720983)) (node (lf 3457321) (lf 7674638259462424887334) (lf 3457321) (lf 3457321))) (node (node (lf 1187977) (lf 15033491556) (lf 1187977) (lf 1187977)) (node (lf 11437512784544503578646) (lf 1117002666804314164) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 7181475939) (lf 6494019600652427411464) (lf 7181475939) (lf 7181475939)) (lf 3391835)) (node (node (lf 120409073901723) (lf 8043600157037493141532) (lf 120409073901723) (lf 120409073901723)) (node (lf 15235375299) (lf 9150639002936354357302) (lf 15235375299) (lf 15235375299)) (node (lf 15906726061) (lf 7453250294686092181516) (lf 15906726061) (lf 15906726061)) (lf 819740903148535836)) (node (node (lf 1351717) (lf 112155286732840) (lf 1351717) (lf 1351717)) (node (lf 1495245658989871116) (lf 123158724902984) (lf 1495245658989871116) (lf 1495245658989871116)) (node (lf 1007709) (lf 936849887629803542) (lf 1007709) (lf 1007709)) (lf 123156845395979)))) (node (node (node (node (lf 286739) (lf 15033491508) (lf 286739) (lf 286739)) (node (lf 127005875298467) (lf 123157785034792) (lf 127005875298467) (lf 127005875298467)) (node (lf 7449731143) (lf 9150621000632472748108) (lf 7449731143) (lf 7449731143)) (node (lf 3211529) (lf 7674638252865355120666) (lf 3211529) (lf 3211529))) (node (node (lf 81000833945388945089052676) (lf 1116998269764829248) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 3154468903) (lf 9150485875051465343020) (lf 3154468903) (lf 3154468903)) (node (lf 136904298930377) (lf 828739306377019400) (lf 136904298930377) (lf 136904298930377)) (node (lf 3391803) (lf 936849888971980842) (lf 3391803) (lf 3391803))) (node (node (lf 29139004465171) (lf 1117019159478976519) (lf 29139004465171) (lf 29139004465171)) (node (lf 11585104751532957909018) (lf 126458870415412) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 131407277777123) (lf 7453376393276635529224) (lf 131407277777123) (lf 131407277777123)) (lf 3539303)) (node (node (lf 2080595991) (lf 900805693153017884) (lf 2080595991) (lf 2080595991)) (node (lf 48933703852103) (lf 1035951072080609338) (lf 48933703852103) (lf 48933703852103)) (node (lf 1007735) (lf 6493992585651732906004) (lf 1007735) (lf 1007735)) (lf 1116978478823964700))) (node (node (node (lf 1335443) (lf 918834388602028086) (lf 1335443) (lf 1335443)) (node (lf 90068884478223274941366282) (lf 981896874993221672) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 5436416017) (lf 1035947767908565082) (lf 5436416017) (lf 5436416017)) (node (lf 3326223) (lf 8191102056431446442020) (lf 3326223) (lf 3326223))) (node (node (lf 647215) (lf 1035940073541779532) (lf 647215) (lf 647215)) (node (lf 4362477613) (lf 1035922479141126188) (lf 4362477613) (lf 4362477613)) (node (lf 122610245001371) (lf 6124994647185017716744) (lf 122610245001371) (lf 122610245001371)) (node (lf 3211591) (lf 7969930285327948841008) (lf 3211591) (lf 3211591))) (node (node (lf 12282159251) (lf 1035913683047612444) (lf 12282159251) (lf 12282159251)) (node (lf 35738356211759) (lf 8043681236124437119030) (lf 35738356211759) (lf 35738356211759)) (node (lf 9076870067985174806694) (lf 6124985642184786214924) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3473779)) (node (node (lf 15101075615) (lf 1008926173768138780) (lf 15101075615) (lf 15101075615)) (node (lf 15638143177) (lf 9150503900445091135552) (lf 15638143177) (lf 15638143177)) (node (lf 991349) (lf 1044943975133790228) (lf 991349) (lf 991349)) (lf 109960491499560))) (node (node (node (lf 1155205) (lf 1053942377691824182) (lf 1155205) (lf 1155205)) (node (lf 26941055131685) (lf 136354475212840) (lf 26941055131685) (lf 26941055131685)) (node (lf 5839151123) (lf 972852294557827080) (lf 5839151123) (lf 5839151123)) (node (lf 3375389) (lf 7674737337554715590692) (lf 3375389) (lf 3375389))) (node (node (lf 7600842271574581133446) (lf 136347495612427) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 12282388627) (lf 1053944574500094004) (lf 12282388627) (lf 12282388627)) (node (lf 15101321423) (lf 7453223270889304653832) (lf 15101321423) (lf 15101321423)) (node (lf 3178833) (lf 127558248497246) (lf 3178833) (lf 3178833))) (node (node (lf 50029859676187) (lf 900805692213329948) (lf 50029859676187) (lf 50029859676187)) (node (lf 1597507) (lf 8486484158687564480566) (lf 1597507) (lf 1597507)) (node (lf 130307900334283) (lf 6493947545257412608012) (lf 130307900334283) (lf 130307900334283)) (lf 3506557)) (node (node (lf 6644080675) (lf 900814488306286632) (lf 6644080675) (lf 6644080675)) (node (lf 129207314784459) (lf 8043699260418551283784) (lf 129207314784459) (lf 129207314784459)) (node (lf 2039929) (lf 6494001593950499291158) (lf 2039929) (lf 2039929)) (lf 94561490010123))) (node (node (node (lf 79791760605864921497911300) (lf 1116994971229945914) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 97318390243469) (lf 1008906383632285740) (lf 97318390243469) (lf 97318390243469)) (node (lf 65427317907527) (lf 127554489901094) (lf 65427317907527) (lf 65427317907527)) (node (lf 3244331) (lf 891813892429758502) (lf 3244331) (lf 3244331))) (node (node (lf 1712273) (lf 126458870415371) (lf 1712273) (lf 1712273)) (node (lf 135802102669479) (lf 112156897542196) (lf 135802102669479) (lf 135802102669479)) (node (lf 15772475619) (lf 828759097586614280) (lf 15772475619) (lf 15772475619)) (lf 3539291)) (node (node (lf 8043618172539944263818) (lf 8633895967397272535068) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 1646725) (lf 900822185827434554) (lf 1646725) (lf 1646725)) (node (lf 7449960551) (lf 7674638245168773726220) (lf 7449960551) (lf 7449960551)) (lf 864776894657298443)) (node (node (lf 55528357437477) (lf 6711312424) (lf 55528357437477) (lf 55528357437477)) (node (lf 15906480331) (lf 1053952271081832520) (lf 15906480331) (lf 15906480331)) (node (lf 16577847519) (lf 891795194289569814) (lf 16577847519) (lf 16577847519)) (lf 1053936877918584843)))) (node (node (node (node (lf 1106053) (lf 6711312395) (lf 1106053) (lf 1106053)) (node (lf 1035927981531652230) (lf 900825483422728232) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 14966989007) (lf 1117012562409111638) (lf 14966989007) (lf 14966989007)) (node (lf 3326217) (lf 1044943975536443418) (lf 3326217) (lf 3326217))) (node (node (lf 112711552868493) (lf 123158724673547) (lf 112711552868493) (lf 112711552868493)) (node (lf 7449468967) (lf 123156845740076) (lf 7449468967) (lf 7449468967)) (node (lf 1794139) (lf 5534689829625983565832) (lf 1794139) (lf 1794139)) (node (lf 3522875) (lf 101166881423408) (lf 3522875) (lf 3522875))) (node (node (lf 1220755) (lf 1117021358502264843) (lf 1220755) (lf 1220755)) (node (lf 103366643826858) (lf 128649974808628) (lf 103366643826858) (lf 103366643826858)) (node (lf 131407277777095) (lf 1044943974328483848) (lf 131407277777095) (lf 131407277777095)) (lf 3457387)) (node (node (lf 6375596055) (lf 8486403079600620503068) (lf 6375596055) (lf 6375596055)) (node (lf 1477229061658452038) (lf 1053944574500438074) (lf 1477229061658452038) (lf 1477229061658452038)) (node (lf 1007715) (lf 7674593213570546450452) (lf 1007715) (lf 1007715)) (lf 3489988619))) (node (node (node (lf 872488965) (lf 981884783385329718) (lf 872488965) (lf 872488965)) (node (lf 102815948431523) (lf 1117004865827602472) (lf 102815948431523) (lf 102815948431523)) (node (lf 123709085556937) (lf 9150621008329054142554) (lf 123709085556937) (lf 123709085556937)) (node (lf 3326229) (lf 7969759141945038684196) (lf 3326229) (lf 3326229))) (node (node (lf 1302673) (lf 1117004867103031372) (lf 1302673) (lf 1302673)) (node (lf 106114751766673) (lf 900819985864507444) (lf 106114751766673) (lf 106114751766673)) (node (lf 120410617757850) (lf 7674521149379438624776) (lf 120410617757850) (lf 120410617757850)) (node (lf 3342663) (lf 108863999754302) (lf 3342663) (lf 3342663))) (node (node (lf 1515671) (lf 7379472334386467536924) (lf 1515671) (lf 1515671)) (node (lf 11732417495893935505438) (lf 8043699250522946633782) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 15638249672) (lf 666609714825691148) (lf 15638249672) (lf 15638249672)) (lf 3424633)) (node (node (lf 12953297041) (lf 9150566931048665137180) (lf 12953297041) (lf 12953297041)) (node (lf 1663051) (lf 981890278594658368) (lf 1663051) (lf 1663051)) (node (lf 8121147495) (lf 8191291198819703324692) (lf 8121147495) (lf 8121147495)) (lf 15033491496))) (node (node (node (lf 1105927) (lf 864793387331960843) (lf 1105927) (lf 1105927)) (node (lf 1351106279510458404) (lf 1117021358502264872) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 14698569923) (lf 127552745070604) (lf 14698569923) (lf 14698569923)) (node (lf 3522845) (lf 8191327236412815376420) (lf 3522845) (lf 3522845))) (node (node (lf 5435957261) (lf 1035947770123173978) (lf 5435957261) (lf 5435957261)) (node (lf 1387172460461703204) (lf 981890277923356724) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 1008928926708908190) (lf 1044925282630533128) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3359063) (lf 127557845057598) (lf 3359063) (lf 3359063))) (node (node (lf 85232590831888008332066826) (lf 123155771719708) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 1630403) (lf 1035951071812173878) (lf 1630403) (lf 1630403)) (node (lf 131407411765419) (lf 738667308863750156) (lf 131407411765419) (lf 131407411765419)) (lf 9060401163)) (node (node (lf 12013838499) (lf 123156845396008) (lf 12013838499) (lf 12013838499)) (node (lf 8634004080183119200394) (lf 109957874368584) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 206716307144792) (lf 7969741119849947774998) (lf 206716307144792) (lf 206716307144792)) (lf 864785690750451723))) (node (node (node (lf 1138699) (lf 105562176667712) (lf 1138699) (lf 1138699)) (node (lf 130303739076749) (lf 837764095402262572) (lf 130303739076749) (lf 130303739076749)) (node (lf 1777753) (lf 15570264126) (lf 1777753) (lf 1777753)) (node (lf 3440941) (lf 999900283486847014) (lf 3440941) (lf 3440941))) (node (node (lf 1812111379) (lf 136354475335800) (lf 1812111379) (lf 1812111379)) (node (lf 9076626847213796245654) (lf 119852807929908) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 15772442787) (lf 7969786148149640167432) (lf 15772442787) (lf 15772442787)) (lf 3342687)) (node (node (lf 51129237069845) (lf 1008908581581832220) (lf 51129237069845) (lf 51129237069845)) (node (lf 98530627489893313900199942) (lf 9150485882748046737466) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 131407411994831) (lf 127555697999884) (lf 131407411994831) (lf 131407411994831)) (lf 85767678558219)) (node (node (lf 88255274378863047984037892) (lf 918834384642424872) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 130306155323533) (lf 123158993223756) (lf 130306155323533) (lf 130306155323533)) (node (lf 1949918) (lf 6125057707475405668378) (lf 1949918) (lf 1949918)) (lf 100059182432267))))) (node (node (node (node (node (lf 155653) (lf 109960223064116) (lf 155653) (lf 155653)) (node (lf 94569074278532) (lf 1053942375476805672) (lf 94569074278532) (lf 94569074278532)) (node (lf 5436465223) (lf 8486484170782192386124) (lf 5436465223) (lf 5436465223)) (node (lf 3260675) (lf 6272640667264605274138) (lf 3260675) (lf 3260675))) (node (node (lf 1155211) (lf 105562176782400) (lf 1155211) (lf 1155211)) (node (lf 8707709974640019669132) (lf 864785693166534700) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 189124053770312) (lf 127557845344344) (lf 189124053770312) (lf 189124053770312)) (node (lf 3391797) (lf 7969885243834116915238) (lf 3391797) (lf 3391797))) (node (node (lf 14161191059) (lf 126453166162020) (lf 14161191059) (lf 14161191059)) (node (lf 16711622839) (lf 136347495612468) (lf 16711622839) (lf 16711622839)) (node (lf 1892455) (lf 936849886690279432) (lf 1892455) (lf 1892455)) (lf 3457381)) (node (node (lf 10478164980977407000588) (lf 7379562406379015110684) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 127007486189767) (lf 1116994970223034426) (lf 127007486189767) (lf 127007486189767)) (node (lf 1076488969238724782) (lf 7674755338759085572108) (lf 1076488969238724782) (lf 1076488969238724782)) (lf 85771235917852))) (node (node (node (lf 1138823) (lf 136348502523956) (lf 1138823) (lf 1138823)) (node (lf 26940786647049) (lf 1116998268757737512) (lf 26940786647049) (lf 26940786647049)) (node (lf 14966972615) (lf 128649974808662) (lf 14966972615) (lf 14966972615)) (node (lf 3293453) (lf 6272640672762163413028) (lf 3293453) (lf 3293453))) (node (node (lf 7526974222789667537028) (lf 1117002667811340360) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 11745452199) (lf 8486484153190006341676) (lf 11745452199) (lf 11745452199)) (node (lf 104576584825608357357961290) (lf 7305577260705321746440) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 3375425) (lf 127555698294832) (lf 3375425) (lf 3375425))) (node (node (lf 10537312389) (lf 864776894657396764) (lf 10537312389) (lf 10537312389)) (node (lf 12953559227) (lf 837769592960401462) (lf 12953559227) (lf 12953559227)) (node (lf 135805726941351) (lf 8191327221019652587528) (lf 135805726941351) (lf 135805726941351)) (lf 3408241)) (node (node (lf 10671579287) (lf 8633995046589074866204) (lf 10671579287) (lf 10671579287)) (node (lf 15638012103) (lf 8043681241621995257920) (lf 15638012103) (lf 15638012103)) (node (lf 2023651) (lf 1044931880505704468) (lf 2023651) (lf 2023651)) (lf 102263641554984))) (node (node (node (lf 2483200005) (lf 123157517262902) (lf 2483200005) (lf 2483200005)) (node (lf 129205167055019) (lf 123159932780584) (lf 129205167055019) (lf 129205167055019)) (node (lf 941365585509941392) (lf 1117019166458445926) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 3293463) (lf 7674638258362913259556) (lf 3293463) (lf 3293463))) (node (node (lf 1695883) (lf 6711590923) (lf 1695883) (lf 1695883)) (node (lf 1466419) (lf 1116992771199516724) (lf 1466419) (lf 1466419)) (node (lf 52232909938767) (lf 7453178234893030866952) (lf 52232909938767) (lf 52232909938767)) (node (lf 3244363) (lf 999907981276201030) (lf 3244363) (lf 3244363))) (node (node (lf 1777813) (lf 774704904525938716) (lf 1777813) (lf 1777813)) (node (lf 21475369022) (lf 123157516828726) (lf 21475369022) (lf 21475369022)) (node (lf 58830516477995) (lf 8191020978444014092300) (lf 58830516477995) (lf 58830516477995)) (lf 3187075)) (node (node (lf 1843393) (lf 1053928081826021404) (lf 1843393) (lf 1843393)) (node (lf 99739700883462732043010058) (lf 1035951072483262528) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 7986667575) (lf 6272586621870053474326) (lf 7986667575) (lf 7986667575)) (lf 126450682626059))) (node (node (node (lf 1122439) (lf 123157785665594) (lf 1122439) (lf 1122439)) (node (lf 97318390292645) (lf 981879282806980652) (lf 97318390292645) (lf 97318390292645)) (node (lf 14497235092) (lf 909811795379175450) (lf 14497235092) (lf 14497235092)) (node (lf 3260711) (lf 828759099599880230) (lf 3260711) (lf 3260711))) (node (node (lf 1187981) (lf 1117012562409111563) (lf 1187981) (lf 1187981)) (node (lf 34638307680279) (lf 981894675969933364) (lf 34638307680279) (lf 34638307680279)) (node (lf 123709958062288) (lf 7674593206973476683784) (lf 123709958062288) (lf 123709958062288)) (node (lf 3293529) (lf 8191327257303536304202) (lf 3293529) (lf 3293529))) (node (node (lf 120407060603027) (lf 7379517370382741323804) (lf 120407060603027) (lf 120407060603027)) (node (lf 14161600707) (lf 1116992771199893558) (lf 14161600707) (lf 14161600707)) (node (lf 1062978719843958954) (lf 7453232280287582666764) (lf 1062978719843958954) (lf 1062978719843958954)) (lf 85770967089180)) (node (node (lf 12013887651) (lf 100059182432296) (lf 12013887651) (lf 12013887651)) (node (lf 44535388921869) (lf 8486484168583169130568) (lf 44535388921869) (lf 44535388921869)) (node (lf 1007723) (lf 1044931880639922198) (lf 1007723) (lf 1007723)) (lf 981879286095626284)))) (node (node (node (node (lf 155659) (lf 119852807651339) (lf 155659) (lf 155659)) (node (lf 88858040197222780681601030) (lf 918836583665713192) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 6375989323) (lf 1053965471798083660) (lf 6375989323) (lf 6375989323)) (node (lf 3482023) (lf 828755800259641370) (lf 3482023) (lf 3482023))) (node (node (lf 1155085) (lf 1035933474257109003) (lf 1155085) (lf 1155085)) (node (lf 3288719399) (lf 8043681230626878980140) (lf 3288719399) (lf 3288719399)) (node (lf 16711885001) (lf 6051162634893771505672) (lf 16711885001) (lf 16711885001)) (node (lf 3522869) (lf 1071984265803972646) (lf 3522869) (lf 3522869))) (node (node (lf 14161240211) (lf 136347495727115) (lf 14161240211) (lf 14161240211)) (node (lf 34638576115755) (lf 1053962166686400564) (lf 34638576115755) (lf 34638576115755)) (node (lf 61029808136231) (lf 1071957875511640072) (lf 61029808136231) (lf 61029808136231)) (lf 3408231)) (node (node (lf 12684861581) (lf 8486367050803601473564) (lf 12684861581) (lf 12684861581)) (node (lf 1035941177416278150) (lf 8634058113476532584506) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 24696717360) (lf 1044953870201716748) (lf 24696717360) (lf 24696717360)) (lf 1053928084040663068))) (node (node (node (lf 1204363) (lf 864791193073483830) (lf 1204363) (lf 1204363)) (node (lf 58826892337187) (lf 109957874253864) (lf 58826892337187) (lf 58826892337187)) (node (lf 5436465229) (lf 123159932862554) (lf 5436465229) (lf 5436465229)) (node (lf 3244303) (lf 7453232293481722200100) (lf 3244303) (lf 3244303))) (node (node (lf 253969) (lf 123158993141771) (lf 253969) (lf 253969)) (node (lf 26941189365801) (lf 1035951071141085228) (lf 26941189365801) (lf 26941189365801)) (node (lf 104576584825607806998102042) (lf 8191020976244990836744) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 3522881) (lf 7674737344151785357360) (lf 3522881) (lf 3522881))) (node (node (lf 10256777044238822162438) (lf 981870486713860124) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 12953559197) (lf 864791190724673590) (lf 12953559197) (lf 12953559197)) (node (lf 8781695141208057757862) (lf 5534689831825006821388) (lf 8781695141208057757862) (lf 8781695141208057757862)) (lf 3359091)) (node (node (lf 15100797085) (lf 1035913683047989276) (lf 15100797085) (lf 15100797085)) (node (lf 14564335817) (lf 9150485886046581620800) (lf 14564335817) (lf 14564335817)) (node (lf 1859763) (lf 7674737328758622568468) (lf 1859763) (lf 1859763)) (lf 105557411561483))) (node (node (node (lf 1122437) (lf 1035927976698888203) (lf 1122437) (lf 1122437)) (node (lf 8633913991695816810634) (lf 1117012562409111592) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 1728595) (lf 9150639029324633423974) (lf 1728595) (lf 1728595)) (node (lf 3244315) (lf 936849888569327652) (lf 3244315) (lf 3244315))) (node (node (lf 1433759) (lf 128649974693899) (lf 1433759) (lf 1433759)) (node (lf 3959873587) (lf 981886979388424244) (lf 3959873587) (lf 3959873587)) (node (lf 123710025195727) (lf 6493992579054663139336) (lf 123710025195727) (lf 123710025195727)) (node (lf 3457357) (lf 999913478834339920) (lf 3457357) (lf 3457357))) (node (node (lf 14564139145) (lf 819740897712701468) (lf 14564139145) (lf 14564139145)) (node (lf 12953559217) (lf 1116992771199778870) (lf 12953559217) (lf 12953559217)) (node (lf 13355992207350703931434) (lf 7969669056758351577100) (lf 13355992207350703931434) (lf 13355992207350703931434)) (lf 3416479)) (node (node (lf 2617548835) (lf 94561490010152) (lf 2617548835) (lf 2617548835)) (node (lf 129206509478091) (lf 1116998268758032448) (lf 129206509478091) (lf 129206509478091)) (node (lf 2023655) (lf 6493992586751244533782) (lf 2023655) (lf 2023655)) (lf 136348502523944))) (node (node (node (lf 40134926016521) (lf 1035930175722176523) (lf 40134926016521) (lf 40134926016521)) (node (lf 103915460059277) (lf 1053936877918650412) (lf 103915460059277) (lf 103915460059277)) (node (lf 48934106488855) (lf 792724802137096230) (lf 48934106488855) (lf 48934106488855)) (node (lf 3522857) (lf 7969786164642314584102) (lf 3522857) (lf 3522857))) (node (node (lf 11879456905) (lf 15033204747) (lf 11879456905) (lf 11879456905)) (node (lf 11437512780695877238806) (lf 112155958018100) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 7181492323) (lf 828755799051681800) (lf 7181492323) (lf 7181492323)) (lf 3440987)) (node (node (lf 120409073868947) (lf 1008906382558543900) (lf 120409073868947) (lf 120409073868947)) (node (lf 1646787) (lf 7379562422871689527354) (lf 1646787) (lf 1646787)) (node (lf 15906480301) (lf 7969759128750899150860) (lf 15906480301) (lf 15906480301)) (lf 819740903416971292)) (node (node (lf 29140078338083) (lf 5771788328) (lf 29140078338083) (lf 29140078338083)) (node (lf 1495245659191222284) (lf 1053965471529648200) (lf 1495245659191222284) (lf 1495245659191222284)) (node (lf 208915397509212) (lf 972878684648833046) (lf 208915397509212) (lf 208915397509212)) (lf 123156846174252)))) (node (node (node (node (lf 548883) (lf 15032811531) (lf 548883) (lf 548883)) (node (lf 819750800901554310) (lf 102261292744744) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 7449862223) (lf 123159932780630) (lf 7449862223) (lf 7449862223)) (node (lf 3227913) (lf 936849887898239002) (lf 3227913) (lf 3227913))) (node (node (lf 81000834017446539126980612) (lf 1116998268757737483) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 4228243499) (lf 918828887755554860) (lf 4228243499) (lf 4228243499)) (node (lf 15101272265) (lf 7305541231908302716936) (lf 15101272265) (lf 15101272265)) (node (lf 3440955) (lf 127555698245674) (lf 3440955) (lf 3440955))) (node (node (lf 29139004465157) (lf 1117019159478976523) (lf 29139004465157) (lf 29139004465157)) (node (lf 11585104749883086422042) (lf 128657893703732) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 128108608643271) (lf 7674737322161552801800) (lf 128108608643271) (lf 128108608643271)) (lf 3359083)) (node (node (lf 4228112411) (lf 8043681221830785957916) (lf 4228112411) (lf 4228112411)) (node (lf 44535120453641) (lf 1053965470590124090) (lf 44535120453641) (lf 44535120453641)) (node (lf 974947) (lf 7674584206371291693076) (lf 974947) (lf 974947)) (lf 94567060045864))) (node (node (node (lf 1597587) (lf 918834388870463542) (lf 1597587) (lf 1597587)) (node (lf 90068884532267569981440010) (lf 123158993141800) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 12396576851988690042896) (lf 1053962166686482522) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 3178773) (lf 1044926384021225508) (lf 3178773) (lf 3178773))) (node (node (lf 81605370723245044590002182) (lf 1035940071326973963) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 4362477609) (lf 1116987273641754668) (lf 4362477609) (lf 4362477609)) (node (lf 122060489244874) (lf 6493929528659879837704) (lf 122060489244874) (lf 122060489244874)) (node (lf 3227975) (lf 8191327243009885143088) (lf 3227975) (lf 3227975))) (node (node (lf 819742003734659206) (lf 1053928081825529884) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 35738356211743) (lf 1008916279908171830) (lf 35738356211743) (lf 35738356211743)) (node (lf 136904835915977) (lf 6272559594774731063308) (lf 136904835915977) (lf 136904835915977)) (lf 3252619)) (node (node (lf 1286289) (lf 981870487385358364) (lf 1286289) (lf 1286289)) (node (lf 15638012041) (lf 123158187917376) (lf 15638012041) (lf 15638012041)) (node (lf 958565) (lf 7674755343157132083220) (lf 958565) (lf 958565)) (lf 112155286634507))) (node (node (node (lf 11074183301) (lf 1116992772206690358) (lf 11074183301) (lf 11074183301)) (node (lf 26941055131661) (lf 128649974808616) (lf 26941055131661) (lf 26941055131661)) (node (lf 1794259) (lf 666609718516678668) (lf 1794259) (lf 1794259)) (node (lf 3440925) (lf 7969885242734605287460) (lf 3440925) (lf 3440925))) (node (node (lf 1187857) (lf 123159932780555) (lf 1187857) (lf 1187857)) (node (lf 12550824099) (lf 1116994970222805044) (lf 12550824099) (lf 12550824099)) (node (lf 15101321375) (lf 7674584199774221926408) (lf 15101321375) (lf 15101321375)) (node (lf 3211601) (lf 130857454469230) (lf 3211601) (lf 3211601))) (node (node (lf 50031738724379) (lf 918820090991247388) (lf 50031738724379) (lf 50031738724379)) (node (lf 5033746499) (lf 8634058111277509328950) (lf 5033746499) (lf 5033746499)) (node (lf 130307900137643) (lf 828747003226963980) (lf 130307900137643) (lf 130307900137643)) (lf 3539325)) (node (node (lf 2886000675) (lf 918828887084204072) (lf 2886000675) (lf 2886000675)) (node (lf 120410416439491) (lf 1008918480139419720) (lf 120410416439491) (lf 120410416439491)) (node (lf 1693419988264583256) (lf 828753600967917590) (lf 1693419988264583256) (lf 1693419988264583256)) (lf 819749699509993516))) (node (node (node (lf 9740205152083120300038) (lf 1116994970222805003) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 130304007577765) (lf 819749696892747820) (lf 130304007577765) (lf 130304007577765)) (node (lf 52232641372183) (lf 909820591472197674) (lf 52232641372183) (lf 52232641372183)) (node (lf 3309867) (lf 909828290939273254) (lf 3309867) (lf 3309867))) (node (node (lf 14027202705) (lf 128657893941354) (lf 14027202705) (lf 14027202705)) (node (lf 828762948696850582) (lf 1035940071326974004) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 15504007363) (lf 7305703361494888349704) (lf 15504007363) (lf 15504007363)) (lf 3162463)) (node (node (lf 8043618172539877081226) (lf 9150404801462079504412) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 1679493) (lf 8043681238323460374586) (lf 1679493) (lf 1679493)) (node (lf 61030076833839) (lf 7969786150348663422988) (lf 61030076833839) (lf 61030076833839)) (lf 864776899690758172)) (node (node (lf 55528894308389) (lf 128649974415400) (lf 55528894308389) (lf 55528894308389)) (node (lf 13758980237) (lf 1117002666804543560) (lf 13758980237) (lf 13758980237)) (node (lf 16510730462) (lf 7674737329858134196246) (lf 16510730462) (lf 16510730462)) (lf 1116987273641295883)))) (node (node (node (node (lf 1138821) (lf 9328951348) (lf 1138821) (lf 1138821)) (node (lf 8486322024707295297670) (lf 918839882200645672) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 16040730831) (lf 15033204822) (lf 16040730831) (lf 16040730831)) (node (lf 3178765) (lf 7674755346455666966554) (lf 3178765) (lf 3178765))) (node (node (lf 95118293049477) (lf 109960223293512) (lf 95118293049477) (lf 95118293049477)) (node (lf 7449600047) (lf 94564711579692) (lf 7449600047) (lf 7449600047)) (node (lf 52233044189211) (lf 5682263782215928414216) (lf 52233044189211) (lf 52233044189211)) (node (lf 3244351) (lf 891813893100847152) (lf 3244351) (lf 3244351))) (node (node (lf 10537312403) (lf 1117021359777448042) (lf 10537312403) (lf 10537312403)) (node (lf 103366643826842) (lf 136347495727156) (lf 103366643826842) (lf 103366643826842)) (node (lf 131407277777063) (lf 7674755336560062316552) (lf 131407277777063) (lf 131407277777063)) (lf 3285391)) (node (node (lf 6375858207) (lf 8633977032190565351452) (lf 6375858207) (lf 6375858207)) (node (lf 1477229061188665352) (lf 1116994970223149114) (lf 1477229061188665352) (lf 1477229061188665352)) (node (lf 1007667) (lf 7969741118750436147220) (lf 1007667) (lf 1007667)) (lf 9328558120))) (node (node (node (lf 1409359877) (lf 981884780365135883) (lf 1409359877) (lf 1409359877)) (node (lf 129204227498147) (lf 119852807929896) (lf 129204227498147) (lf 129204227498147)) (node (lf 123709085556881) (lf 9150639022727563657306) (lf 123709085556881) (lf 123709085556881)) (node (lf 3162391) (lf 828759099465662500) (lf 3162391) (lf 3162391))) (node (node (lf 1433745) (lf 119855827861590) (lf 1433745) (lf 1433745)) (node (lf 105564995961004) (lf 100061329932340) (lf 105564995961004) (lf 105564995961004)) (node (lf 6241869901) (lf 7969669054559328321544) (lf 6241869901) (lf 6241869901)) (node (lf 3457353) (lf 118759604551742) (lf 3457353) (lf 3457353))) (node (node (lf 1777815) (lf 7527046286976412385308) (lf 1777815) (lf 1777815)) (node (lf 11732417495893667069982) (lf 1008918478931460150) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 136355080093896) (lf 7305577262904345001996) (lf 136355080093896) (lf 136355080093896)) (lf 3449251)) (node (node (lf 15100780689) (lf 123155772112924) (lf 15100780689) (lf 15100780689)) (node (lf 50033081294923) (lf 8486484164185122619456) (lf 50033081294923) (lf 50033081294923)) (node (lf 8121147479) (lf 1044949472692011028) (lf 8121147479) (lf 8121147479)) (lf 9060515880))) (node (node (node (lf 73735) (lf 102263641784378) (lf 73735) (lf 73735)) (node (lf 11068262641749675245580) (lf 819749693805723692) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 14698569875) (lf 101165137092630) (lf 14698569875) (lf 14698569875)) (node (lf 3178789) (lf 1044953871812329508) (lf 3178789) (lf 3178789))) (node (node (lf 3288473609) (lf 1035947767908483083) (lf 3288473609) (lf 3288473609)) (node (lf 1387172460461703188) (lf 123158187737140) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 123710025179345) (lf 6494001586253917896712) (lf 123710025179345) (lf 123710025179345)) (node (lf 3178841) (lf 7674755370644922777670) (lf 3178841) (lf 3178841))) (node (node (lf 85232590957989897410068490) (lf 85768618278940) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 1663171) (lf 1053965470321688630) (lf 1663171) (lf 1663171)) (node (lf 129207851638955) (lf 7969732107153134878732) (lf 129207851638955) (lf 129207851638955)) (lf 15033491467)) (node (node (lf 15235063971) (lf 94564711235624) (lf 15235063971) (lf 15235063971)) (node (lf 8634058124478226456714) (lf 1035937872303800392) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 136904835801273) (lf 1044926383081701398) (lf 136904835801273) (lf 136904835801273)) (lf 900814488306286603))) (node (node (node (lf 106507) (lf 105558888153099) (lf 106507) (lf 106507)) (node (lf 6936768500368374268044) (lf 8633913990591875072044) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 66526426882121) (lf 936857581996605510) (lf 66526426882121) (lf 66526426882121)) (node (lf 3457325) (lf 127555698212902) (lf 3457325) (lf 3457325))) (node (node (lf 1812127763) (lf 136354475212811) (lf 1812127763) (lf 1812127763)) (node (lf 1107986675685179542) (lf 15033090100) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 1053968771877191842) (lf 1044931879700398088) (lf 1053968771877191842) (lf 1053968771877191842)) (lf 3514795)) (node (node (lf 51129237020685) (lf 837755299309240348) (lf 51129237020685) (lf 51129237020685)) (node (lf 98531217785703672605851654) (lf 918836585276473402) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16040943823) (lf 7453376395475658784780) (lf 16040943823) (lf 16040943823)) (lf 981870486713761803)) (node (node (lf 94569074278532) (lf 100061329932328) (lf 94569074278532) (lf 94569074278532)) (node (lf 15906480269) (lf 112156897624140) (lf 15906480269) (lf 15906480269)) (node (lf 3162371) (lf 6272631660065350516762) (lf 3162371) (lf 3162371)) (lf 102258474123275))))) (node (node (node (node (node (lf 286725) (lf 9060401204) (lf 286725) (lf 286725)) (node (lf 11544076420) (lf 1116992771199516712) (lf 11544076420) (lf 11544076420)) (node (lf 6376005711) (lf 8634058123372137234508) (lf 6376005711) (lf 6376005711)) (node (lf 3318163) (lf 828753601236353050) (lf 3318163) (lf 3318163))) (node (node (lf 1269899) (lf 105559827677195) (lf 1269899) (lf 1269899)) (node (lf 8707709976289488437388) (lf 8633941012189639344172) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 15101272265) (lf 130857453969518) (lf 15101272265) (lf 15101272265)) (node (lf 3424565) (lf 7969930279830390702118) (lf 3424565) (lf 3424565))) (node (node (lf 10403111059) (lf 128651921014884) (lf 10403111059) (lf 10403111059)) (node (lf 16711688377) (lf 123159932780596) (lf 16711688377) (lf 16711688377)) (node (lf 61029808365639) (lf 972878683709308936) (lf 61029808365639) (lf 61029808365639)) (lf 3506533)) (node (node (lf 10537361557) (lf 7527136358968959959068) (lf 10537361557) (lf 10537361557)) (node (lf 927851487757353094) (lf 1008926175781404730) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 7449747505) (lf 8781559983183671934988) (lf 7449747505) (lf 7449747505)) (lf 1035913685262712860))) (node (node (node (lf 1204359) (lf 136347495333899) (lf 1204359) (lf 1204359)) (node (lf 1333091880732508196) (lf 109956934729768) (lf 1333091880732508196) (lf 1333091880732508196)) (node (lf 16040714439) (lf 136347495727190) (lf 16040714439) (lf 16040714439)) (node (lf 3326221) (lf 6494001601647080685604) (lf 3326221) (lf 3326221))) (node (node (lf 7527046280383705464964) (lf 1117002666804314123) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 16040452267) (lf 8634058105779951190060) (lf 16040452267) (lf 16040452267)) (node (lf 104576584825608357357961242) (lf 7453151213295266594824) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3408193) (lf 1071957878195994672) (lf 3408193) (lf 3408193))) (node (node (lf 47832447049751) (lf 900805692213231644) (lf 47832447049751) (lf 47832447049751)) (node (lf 12685107373) (lf 8633913996089433210934) (lf 12685107373) (lf 12685107373)) (node (lf 131407143297191) (lf 1044953869933281288) (lf 131407143297191) (lf 131407143297191)) (lf 3441009)) (node (node (lf 14966579355) (lf 9150503880653881835548) (lf 14966579355) (lf 14966579355)) (node (lf 13490512009) (lf 1008916280579260480) (lf 13490512009) (lf 13490512009)) (node (lf 2023635) (lf 891813891221798932) (lf 2023635) (lf 2023635)) (lf 102258474024971))) (node (node (node (lf 9463472261) (lf 100064618643510) (lf 9463472261) (lf 9463472261)) (node (lf 129205167022243) (lf 119853479051304) (lf 129205167022243) (lf 129205167022243)) (node (lf 1008921229322190992) (lf 1117021365481701482) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 3326231) (lf 7969786163542802956324) (lf 3326231) (lf 3326231))) (node (node (lf 1302663) (lf 9328951382) (lf 1302663) (lf 1302663)) (node (lf 3691421747) (lf 900822184887795764) (lf 3691421747) (lf 3691421747)) (node (lf 12913148743045081579550) (lf 7674539163777948139528) (lf 12913148743045081579550) (lf 12913148743045081579550)) (node (lf 3342667) (lf 127556637884486) (lf 3342667) (lf 3342667))) (node (node (lf 1515657) (lf 8486276978811053899804) (lf 1515657) (lf 1515657)) (node (lf 21475369008) (lf 100062269718582) (lf 21475369008) (lf 21475369008)) (node (lf 13355992209000575549514) (lf 1044916486805815308) (lf 13355992209000575549514) (lf 13355992209000575549514)) (lf 3219847)) (node (node (lf 15101075601) (lf 1116978477548732444) (lf 15101075601) (lf 15101075601)) (node (lf 99740291179273090748661770) (lf 1053965470992777280) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 2040055) (lf 828747003898052630) (lf 2040055) (lf 2040055)) (lf 126453166161960))) (node (node (node (lf 1237127) (lf 123157785698362) (lf 1237127) (lf 1237127)) (node (lf 97318390292621) (lf 123156845461548) (lf 97318390292621) (lf 97318390292621)) (node (lf 48934106587207) (lf 936833392740794394) (lf 48934106587207) (lf 48934106587207)) (node (lf 3309863) (lf 7305703377987562766374) (lf 3309863) (lf 3309863))) (node (node (lf 11879456909) (lf 1117012563684425818) (lf 11879456909) (lf 11879456909)) (node (lf 34638307581975) (lf 123158724673588) (lf 34638307581975) (lf 34638307581975)) (node (lf 1859683) (lf 7969741112153366380552) (lf 1859683) (lf 1859683)) (node (lf 3342681) (lf 8191327260602071187536) (lf 3342681) (lf 3342681))) (node (node (lf 120409073885339) (lf 7527091322972686172188) (lf 120409073885339) (lf 120409073885339)) (node (lf 15235342531) (lf 8634112154473037873206) (lf 15235342531) (lf 15235342531)) (node (lf 1071985919098699946) (lf 7674593209172499939340) (lf 1071985919098699946) (lf 1071985919098699946)) (lf 85765396856843)) (node (node (lf 15235113123) (lf 105557411659816) (lf 15235113123) (lf 15235113123)) (node (lf 1495245659191222346) (lf 8634058121173113978952) (lf 1495245659191222346) (lf 1495245659191222346)) (node (lf 1007707) (lf 101165136592918) (lf 1007707) (lf 1007707)) (lf 123156845395975)))) (node (node (node (node (lf 286731) (lf 119856096297012) (lf 286731) (lf 286731)) (node (lf 88859811084653856798556166) (lf 102260353220648) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 7449731147) (lf 1117015866581385292) (lf 7449731147) (lf 7449731147)) (node (lf 3383707) (lf 765696603209416730) (lf 3383707) (lf 3383707))) (node (node (lf 42334217805837) (lf 1053947874981527616) (lf 42334217805837) (lf 42334217805837)) (node (lf 4228259887) (lf 1008916279237083180) (lf 4228259887) (lf 4228259887)) (node (lf 1777865) (lf 6272523563778688778248) (lf 1777865) (lf 1777865)) (node (lf 3359031) (lf 828759099868315690) (lf 3359031) (lf 3359031))) (node (node (lf 7748434236364146507923) (lf 136348770959460) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 34638576050203) (lf 1117012562409111604) (lf 34638576050203) (lf 34638576050203)) (node (lf 13208400242012121219142) (lf 891787497708175368) (lf 13208400242012121219142) (lf 13208400242012121219142)) (lf 3424615)) (node (node (lf 846763051944411276) (lf 9150449837458353291292) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 1035941177349128326) (lf 9150566947541339553850) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 1007733) (lf 7305586274501646270484) (lf 1007733) (lf 1007733)) (lf 1116978478555529244))) (node (node (node (lf 1335435) (lf 864791188308672523) (lf 1335435) (lf 1335435)) (node (lf 58827831877675) (lf 1053952271081603112) (lf 58827831877675) (lf 58827831877675)) (node (lf 5436448841) (lf 1053965472737607770) (lf 5436448841) (lf 5436448841)) (node (lf 3260687) (lf 7674593222366639472676) (lf 3260687) (lf 3260687))) (node (node (lf 647185) (lf 112159246549068) (lf 647185) (lf 647185)) (node (lf 35737416605737) (lf 1053965469650599980) (lf 35737416605737) (lf 35737416605737)) (node (lf 122610245066955) (lf 1044916486537379848) (lf 122610245066955) (lf 122610245066955)) (node (lf 3547567) (lf 7969885249331675054128) (lf 3547567) (lf 3547567))) (node (node (lf 10256777044239291965446) (lf 123155771621404) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 12684992669) (lf 8633941017687197483062) (lf 12684992669) (lf 12684992669)) (node (lf 9076843046387410583718) (lf 5682263784414951669772) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3391859)) (node (node (lf 1581215) (lf 1053928081825906716) (lf 1581215) (lf 1581215)) (node (lf 15638077641) (lf 8043699256020504772672) (lf 15638077641) (lf 15638077641)) (node (lf 1728691) (lf 7969885233938512265236) (lf 1728691) (lf 1728691)) (lf 105562444922920))) (node (node (node (lf 10000375941) (lf 1053942375476805639) (lf 10000375941) (lf 10000375941)) (node (lf 8633913991695749628042) (lf 15033204776) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 6107619411) (lf 891787500862357512) (lf 6107619411) (lf 6107619411)) (node (lf 3277083) (lf 127555698196516) (lf 3277083) (lf 3277083))) (node (node (lf 1695903) (lf 128652189450326) (lf 1695903) (lf 1695903)) (node (lf 12550856883) (lf 123157785034804) (lf 12550856883) (lf 12550856883)) (node (lf 15101321435) (lf 828752500516749320) (lf 15101321435) (lf 15101321435)) (node (lf 3490125) (lf 127557308973136) (lf 3490125) (lf 3490125))) (node (node (lf 972878684649324680) (lf 837755296490618908) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 12953526449) (lf 1008926175512969270) (lf 12953526449) (lf 12953526449)) (node (lf 131407546245323) (lf 6051225687487578062860) (lf 131407546245323) (lf 131407546245323)) (lf 3441021)) (node (node (lf 2885984291) (lf 819749693805658152) (lf 2885984291) (lf 2885984291)) (node (lf 120410282221763) (lf 9150620994035402981440) (lf 120410282221763) (lf 120410282221763)) (node (lf 2023607) (lf 7305649325995941199894) (lf 2023607) (lf 2023607)) (lf 136347495235595))) (node (node (node (lf 9740061023700435124228) (lf 1053944574500093963) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 130303739125901) (lf 1116987273641361452) (lf 130303739125901) (lf 130303739125901)) (node (lf 52232641470535) (lf 101166210785318) (lf 52232641470535) (lf 52232641470535)) (node (lf 3162411) (lf 1044931881713664038) (lf 3162411) (lf 3162411))) (node (node (lf 14026940553) (lf 15033524324) (lf 14026940553) (lf 14026940553)) (node (lf 101717107957927) (lf 981896874993221684) (lf 101717107957927) (lf 101717107957927)) (node (lf 7181459523) (lf 7305676339897124077576) (lf 7181459523) (lf 7181459523)) (lf 3473755)) (node (node (lf 6862900449933387776138) (lf 819740900799725596) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 1679555) (lf 8043645209526441345082) (lf 1679555) (lf 1679555)) (node (lf 130307833036972) (lf 828759097855049740) (lf 130307833036972) (lf 130307833036972)) (lf 837755296490422283)) (node (node (lf 55528894275619) (lf 119852807651368) (lf 55528894275619) (lf 55528894275619)) (node (lf 14027432139) (lf 1117015866312949832) (lf 14027432139) (lf 14027432139)) (node (lf 1941693) (lf 999900282413105174) (lf 1941693) (lf 1941693)) (lf 94564711235595)))) (node (node (node (node (lf 548899) (lf 15033524276) (lf 548899) (lf 548899)) (node (lf 1035923583015338118) (lf 1053944574500093992) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 14027448523) (lf 119853479051350) (lf 14027448523) (lf 14027448523)) (node (lf 3260681) (lf 127555698114586) (lf 3260681) (lf 3260681))) (node (node (lf 81000834017453136196747268) (lf 109956934729739) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 7449468971) (lf 8043699245025388494892) (lf 7449468971) (lf 7449468971)) (node (lf 16711950553) (lf 7674476113383164837896) (lf 16711950553) (lf 16711950553)) (node (lf 3473723) (lf 7674755355251759988778) (lf 3473723) (lf 3473723))) (node (node (lf 10182836931262867980292) (lf 1117019160754192486) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 103916399583387) (lf 136354475212852) (lf 103916399583387) (lf 103916399583387)) (node (lf 128108608643239) (lf 7969885227341442498568) (lf 128108608643239) (lf 128108608643239)) (lf 3391851)) (node (node (lf 6375596059) (lf 1008916278163341340) (lf 6375596059) (lf 6375596059)) (node (lf 48933166964745) (lf 1117015865373425722) (lf 48933166964745) (lf 48933166964745)) (node (lf 974931) (lf 828753600833699860) (lf 974931) (lf 974931)) (lf 94560953106443))) (node (node (node (lf 1597603) (lf 100064618528822) (lf 1597603) (lf 1597603)) (node (lf 102816082665643) (lf 112156897542184) (lf 102816082665643) (lf 102816082665643)) (node (lf 123709085573325) (lf 1117012562409193562) (lf 123709085573325) (lf 123709085573325)) (node (lf 3195157) (lf 765702100767555620) (lf 3195157) (lf 3195157))) (node (node (lf 1187979) (lf 1053954470104891403) (lf 1187979) (lf 1187979)) (node (lf 4362477585) (lf 9150620983040286703660) (lf 4362477585) (lf 4362477585)) (node (lf 122060489244826) (lf 828744803935240200) (lf 122060489244826) (lf 122060489244826)) (node (lf 3260743) (lf 1044953872617635888) (lf 3260743) (lf 3260743))) (node (node (lf 1237141) (lf 1116978477548240924) (lf 1237141) (lf 1237141)) (node (lf 34638576148527) (lf 900819987743703094) (lf 34638576148527) (lf 34638576148527)) (node (lf 136355080093896) (lf 6493920523659648335884) (lf 136355080093896) (lf 136355080093896)) (lf 3375481)) (node (node (lf 1581213) (lf 8486484144393913319452) (lf 1581213) (lf 1581213)) (node (lf 128107668971721) (lf 105559827857472) (lf 128107668971721) (lf 128107668971721)) (node (lf 958517) (lf 7969903248337021779988) (lf 958517) (lf 958517)) (lf 9060401192))) (node (node (node (lf 1220741) (lf 1116992772475125814) (lf 1220741) (lf 1220741)) (node (lf 24741897609229) (lf 136347495727144) (lf 24741897609229) (lf 24741897609229)) (node (lf 1728707) (lf 666609718919331852) (lf 1728707) (lf 1728707)) (node (lf 3473693) (lf 1044943976207532068) (lf 3473693) (lf 3473693))) (node (node (lf 1140957193) (lf 119853479051275) (lf 1140957193) (lf 1140957193)) (node (lf 12550824083) (lf 900825483422728244) (lf 12550824083) (lf 12550824083)) (node (lf 14967070927) (lf 7969732104954111623176) (lf 14967070927) (lf 14967070927)) (node (lf 3244369) (lf 972886377069330494) (lf 3244369) (lf 3244369))) (node (node (lf 50031738740763) (lf 85767678754844) (lf 50031738740763) (lf 50031738740763)) (node (lf 6644359235) (lf 9150566945342316298294) (lf 6644359235) (lf 6644359235)) (node (lf 131407411962059) (lf 7453178237092054122508) (lf 131407411962059) (lf 131407411962059)) (lf 3383707)) (node (node (lf 11208532131) (lf 94563771711528) (lf 11208532131) (lf 11208532131)) (node (lf 129207314768067) (lf 918844281857867848) (lf 129207314768067) (lf 129207314768067)) (node (lf 206716307161204) (lf 7305658333195195957270) (lf 206716307161204) (lf 206716307161204)) (lf 837764092583575563))) (node (node (node (lf 13490069641) (lf 1116994971498381370) (lf 13490069641) (lf 13490069641)) (node (lf 130304007577741) (lf 8633895976193365557292) (lf 130304007577741) (lf 130304007577741)) (node (lf 65426780905495) (lf 127554758336554) (lf 65426780905495) (lf 65426780905495)) (node (lf 3375405) (lf 936849888703545382) (lf 3375405) (lf 3375405))) (node (node (lf 1204243) (lf 128657893703691) (lf 1204243) (lf 1204243)) (node (lf 1107986675685277862) (lf 1053954470104891444) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 15504007331) (lf 7453277314084833198088) (lf 15504007331) (lf 15504007331)) (lf 3211615)) (node (node (lf 1286173) (lf 7379535384781250838556) (lf 1286173) (lf 1286173)) (node (lf 112163609395332) (lf 1008916280176607290) (lf 112163609395332) (lf 112163609395332)) (node (lf 13503516619794991923246) (lf 936849886958714892) (lf 13503516619794991923246) (lf 13503516619794991923246)) (lf 900805696709787676)) (node (node (lf 29140078338053) (lf 136347495333928) (lf 29140078338053) (lf 29140078338053)) (node (lf 15906513101) (lf 9150620998433449492552) (lf 15906513101) (lf 15906513101)) (node (lf 2015470) (lf 7969885235038023893014) (lf 2015470) (lf 2015470)) (lf 1116987274916986924)))) (node (node (node (node (lf 1204357) (lf 126452897726516) (lf 1204357) (lf 1204357)) (node (lf 26940786663461) (lf 981890277923356712) (lf 26940786663461) (lf 26940786663461)) (node (lf 13893198023) (lf 128657893703766) (lf 13893198023) (lf 13893198023)) (node (lf 3195149) (lf 7969903251635556663322) (lf 3195149) (lf 3195149))) (node (node (lf 112711552835717) (lf 109957874253835) (lf 112711552835717) (lf 112711552835717)) (node (lf 11879702699) (lf 1116987273641639980) (lf 11879702699) (lf 11879702699)) (node (lf 51133398212635) (lf 6272559592575707807752) (lf 51133398212635) (lf 51133398212635)) (node (lf 3277119) (lf 909828291610361904) (lf 3277119) (lf 3277119))) (node (node (lf 10537312389) (lf 85765396955164) (lf 10537312389) (lf 10537312389)) (node (lf 103366643761306) (lf 1117019159478976564) (lf 103366643761306) (lf 103366643761306)) (node (lf 135805324288167) (lf 7969903241739952013320) (lf 135805324288167) (lf 135805324288167)) (lf 3309935)) (node (node (lf 1302683) (lf 9150485866255372320796) (lf 1302683) (lf 1302683)) (node (lf 1477229061658451976) (lf 9150620990736868098106) (lf 1477229061658451976) (lf 1477229061658451976)) (node (lf 811091) (lf 7305703368091958116372) (lf 811091) (lf 811091)) (lf 100064618266664))) (node (node (node (lf 2483101701) (lf 981884783653765174) (lf 2483101701) (lf 2483101701)) (node (lf 129205167038635) (lf 6711590952) (lf 129205167038635) (lf 129205167038635)) (node (lf 123709085524113) (lf 126458870415460) (lf 123709085524113) (lf 123709085524113)) (node (lf 3211543) (lf 792723698531827748) (lf 3211543) (lf 3211543))) (node (node (lf 1695889) (lf 15033491542) (lf 1695889) (lf 1695889)) (node (lf 97318457409680) (lf 123157516566580) (lf 97318457409680) (lf 97318457409680)) (node (lf 6241869853) (lf 8191029983444245594120) (lf 6241869853) (lf 6241869853)) (node (lf 3490121) (lf 15570763838) (lf 3490121) (lf 3490121))) (node (node (lf 14564139159) (lf 774704903586414620) (lf 14564139159) (lf 14564139159)) (node (lf 11732412989545260630046) (lf 918834386253217846) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 16644907208) (lf 7453151215494289850380) (lf 16644907208) (lf 16644907208)) (lf 3473785)) (node (node (lf 15101075613) (lf 1053965468576858140) (lf 15101075613) (lf 15101075613)) (node (lf 58829174317131) (lf 8634058116775067467840) (lf 58829174317131) (lf 58829174317131)) (node (lf 8121147447) (lf 8191327227616722354196) (lf 8121147447) (lf 8121147447)) (lf 6711214091))) (node (node (node (lf 188423) (lf 102260353220619) (lf 188423) (lf 188423)) (node (lf 1351106279510458380) (lf 864785690750517292) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 1777875) (lf 127553416159254) (lf 1777875) (lf 1777875)) (node (lf 3162407) (lf 1071984265669754916) (lf 3162407) (lf 3162407))) (node (node (lf 5435957257) (lf 1053962166686400523) (lf 5435957257) (lf 5435957257)) (node (lf 11363716796102272647188) (lf 105559827677236) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 15101321433) (lf 828753600028393480) (lf 15101321433) (lf 15101321433)) (node (lf 3211609) (lf 1044949476047454278) (lf 3211609) (lf 3211609))) (node (node (lf 102815008792731) (lf 1035913683047710748) (lf 102815008792731) (lf 102815008792731)) (node (lf 1728707) (lf 1117015865104990262) (lf 1728707) (lf 1728707)) (node (lf 1071986469458690250) (lf 6272640659568023879692) (lf 1071986469458690250) (lf 1071986469458690250)) (lf 85771235426332)) (node (node (lf 11476983971) (lf 1035922479140667432) (lf 11476983971) (lf 11476983971)) (node (lf 8634058123378647646346) (lf 1117002666804428872) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 136905708339416) (lf 828759098526138390) (lf 136905708339416) (lf 136905708339416)) (lf 918828887084204043))) (node (node (node (lf 221195) (lf 981890280943468608) (lf 221195) (lf 221195)) (node (lf 8707709976289488486564) (lf 9150422824656682041388) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 1549304248486510664) (lf 127556637384774) (lf 1549304248486510664) (lf 1549304248486510664)) (node (lf 3506477) (lf 1071957877524906022) (lf 3506477) (lf 3506477))) (node (node (lf 10134659219) (lf 136354475368568) (lf 10134659219) (lf 10134659219)) (node (lf 1107986125593821334) (lf 6711590964) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 195720855199842) (lf 101164197068808) (lf 195720855199842) (lf 195720855199842)) (lf 3375461)) (node (node (lf 10478164980977407000588) (lf 8486340029205837201436) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 98531217821735768226848774) (lf 9150503897146556252218) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 16040943791) (lf 7674737324360576057356) (lf 16040943791) (lf 16040943791)) (lf 123155771523083)) (node (node (lf 11544076450) (lf 981884780365135912) (lf 11544076450) (lf 11544076450)) (node (lf 1062963875027697804) (lf 1117004865827684428) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 3187075) (lf 6493992588950267789338) (lf 3187075) (lf 3187075)) (lf 102263909990452))))))
set_option maxRecDepth 524288 in
private def p25812 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2ae04280aa814f0214053421580d208521edc08b07b50f7e04583de843b01a410e421980d2086210bc069042d086e034821a849f0224127424981120922125c08904953c160448f049e0f0224783438980d60e2209ac0670269029604280a48147021405140a9810a02a203cc06500f13bde0438ef682e3021c0b8416f810e05ba1c5c06b07150e36035838c9e5f0d8c7974f2180963c82777c0691ddd18de30987470c6e04627fbc4f900713fd6344867d8e5619f27cdc0dd1f353fce1fd85f09f7b0cac77e46418ce61cd4320819500c20b9c7de4f2b89c23caa1c7c06b071d3fc6193831e8d431be435046c78d461b1a324c7450c913fbe0fa8f029fdb068406946718266043a11ac67104690936044824c8c5f019402580788947128c24f8f08816b18bc05a4feb81ea10640694fe9889e3c3a7f3c41b01a5187630e80949f9b0a8c160462d80ba02d402e862d0e6a19047e681289fcb02047d04fe38d621842303c05d0106181c7e94fe180d20ea4290838c87930d541e44f7385263dca361c7470d853e26044829f01a50f7604583dc8d6b02d47c4812a8c5302d4314862d0e8a1cd430886b500e200241bd43e181160f827efc0690542034a7edc19500fe3f6a7eec0bf01a20afa30cc2e70c313f6e07e82e71f413f6601d80949faf02fc1604fd3880601741aa8fd29fab01747e9c39506f93f4605a862d0c2a01ca7e7c4e3089118ce31980b48793150c1e44fcd85c60852301c05d0c053f2e31480b4840f081c1074f8f9f9602d2397c74d0e5e168a7bfc05d044200fc0374667832202ec066833d06820b0230cc05d0c321be4333820d0026001c7bf461980ba18643228f8e9f9718bc34fc71d0d3d3f267c5864c8ccb006405a86650c0119d637c86749f8f076414146bb8d461aea30ec61d01693f160ec81fc8c5718ac05a4fc39f660d1a7e0c05d01ae02440388fbf8c2a18827dec0fd025108c618782309edf01a47b74fb7819a3eda7ddc08104613ee615783468d271d343494fb781760b02313c6d90d46189a1c3c06b08320d6c1c346258cea1be43124fb585420b027c9c08501ce09cc7c94fb38e761aa27d8c2a104293ebe2eb8fad8bda1ce43a6874a8cd71a24395866a9edf0a847b746eb8e9a1baa348c2b50685183e30786908e771cf439d46318c6202d27d5c5b705920b727d4c2c905b53e9e20e80d29eb316dc1648f589f4b08cc338c0b50cca19c2337c7450cdd3e8e0ea850d0421198e39a86628c2b1cd430a4f9b80c2088c7cd4fa180be02d47c481309eb30b6c7ac83129f3f1d5c3484f9d8b6e0b6c7b385d69f3700f4037461f8e8e187a784c5a30bda3c243964f778b463ddc37f4f9380a2028a7c2c7470ce1197e0308f928c3b18a43a2861c8c13251c4af81f91385181e35d80b50c1218ca2ffc65f0cce17fc30386110d723e127ccc62d0169180e05a86290c5a17fc30186110d6a3e167c280729f2f02d41be862d1f2b1cd435a4f9383aa083a7c8c35508ea0e027c7c06f000a04a27c6c08b082e034a7c3cf8701693e2e39a86409f13190439a862c9f0f18bc79d81289f0b00241be463d8e8a18f27b8c06f016a3dc4308464f8e3a193a7bdcf7b0cbd3e0e0c981289f031d1432f464b8e8e192a358c7450d6119963a3862a82e7021c0b946438c861c743324f7f825201bc7bec63d1ef71d143084f798e8e18da7bbc7570e593dd630386668e2f1d3438b42078cce02d4303863083ff07fc01082069ee707541064f718e8a18a27b7c1d704291ca62c5860d8c1a1ca27b6c06b06b60e2a077c04d01dd1d263a485ec82eb021c0ba4f599eb21a420f1c1e103c616c27b5c48d1ed314d42ef418182aa06027b3c7390d0b1d34342460b8e76182c35483429ecb17041bc84789ec711542324f618b960c0c2f146a59e6200e2307c60f0d4a0d127afc34505d63d76352868f8eae1a3a7adc2b51e291a1e34383450c161aa27acc7570d053d5e16e8f338bda3ccc34347318e62168a7aac5c70bed3d4e37886fd0d311ba63ab86e89ea3129c2d186ed0e7a1cc236dc7570db53d3e18e831f05aa092a27ec4fd0b61195632a8f4d8e7a1a1a27ec033006a13f27a5c1e7054e092a7a4c2a50495112e24485de8883110405f844a9e330d8c78c4f47864e0c827a2c1a909b53d0e19585f09e830e4c68d4f3f80d60e1a000c009000a0004202839308da0dec0958f3d8d6e3cee38e86429e73031406580389e6f16d42818f358bda1c0c799c73d0e9d3cc60ed81dd0b613cbe035841f070d3cb603585df0b920e3a795c41b1e53068c26d46f58e8a1bd2793c0b9018e0722792c5c70bc53c8e270841b08913c8603280ed00f13c7e03283b500f13c76078834f05813c6e2e385cd0a6d3c66045841f07b13c5e045835d1e2d03be03280ef076201e278bc3ef082e0f621d5c41907560e1a78ac5ed06861d2c3a686a69e2715b4788c32f0be13c3e25e85e707863c362528f0b8bda1ba4784c7570e913c1e2a8824d854e0932782c1df04913c0e2d985d70a023c0639c87018e9a1c0277fc5ed0cfa1cac3a84efd8ada17c221fc5e7097a0f0c2554439887210fc0694efb860a3be624b85e29def04340b845d98b6616fc2ec4ef588ae116401c4ef385661632778c5e9059a0cc41884eef83be0a9410e4eed968a11f459a45d58b661752775c42f181d) (q (ReplayFast.packedGroup 6 0x6940838134857b0b0c05e82bca0f73d343545079859e0c6a83bc4e90a0141ce38586fea0db04040b7505b860e178a82cc7030e313ece399860d0b19245607480a692230b1c34682da920701f4040907491e7059c0c748dd8e661c6c2a648cb8e2a19da45ac6951e9a3eaa446c3d3096921b60b384b68fe3059c3e2c455096d1b2636486ef0e361f1448189108f8b1b2437786f30d3619f443687c50ad61fc2436c07f00fa02042f8886d0fe2097c159905b111921b603f8081064e41623e2c6c90dde19f403e808104be0ac43e2484d9f660d12410c1bd035a034a3c4c12108c91b2647988cb00fe0204364906d1042237483988b509821e2422a84b702ce21b442686c911e6232c836882111ba41cc45a8455096a13043c486950d2e1cec33e9077122a17c42a785f4922b16e42e385d7122941de03e8081065a0cbc44687f120eb0acc12f507387a641c645084b4904301fc03e8081097e12f43c488b50ad22082465c07f0106130c26788dd119641be22784aca0db24442fc85b90b8e24542eb87390e2e240a835c56d20c70c9c2f8484d862a0b342fc85cf10991b2683186c911b9419e368868104c122862d385f88d9323cc2678455096a419c2dc85c7122a175c39c86c9114222d42d983d31222179448190698e361cca481d04f12052286041807d07d210ac21784e5090e2282833c8f320cb133c2fc506380fe020c255844f1195418611f8560904317c4197832910421fc443682c9062a1a5c33e826103e21f1282fc3250be1417611f831aa0b70c9482cc86d1042415e1648314a0ab0764125504f8106020482750538e761c62828cfad0ba9413e275854c8caf1b3432b504d80c21ae47ca8f751f32003c107440f8106103c360504b810a0394069504986b60e8c79f45a38a221c442d1504780a60292822c35d07c1410e02a8202a02703cc809504181be035c06e8d72a07f0df47f180729fcf068c0798fe69e7b017c23a87451e7a04c281ec4f30abd40ee7f180709b0f361c2868d7ca073011c0525037834a041c0b7503589623bda819c0ed1e3f013478f503183320b9c09443b386ee0ecc232502f8202067c0c3816ea05b03d415f4ff789f63fda815c49b09b50d9e22a84ba84ef09dc1a6436586ce0d942d8423581020a541878234a053138c220434d869a17c2813c18d0be1409620c8388850309dc1404f7b839a3dfc7bd820ca04703d41605021874a0e2280fc3490be140767df8092a03715a42b24f5d9eba0d0a80cc2a3057d405e187833a9fdb019c7f65015852e3e62809c4e103914046187819502b1403e2798564a01b15ac14240ff81fe04d2805c425071d4026212838ca00f109479f47558076035c3aa431185920c42802c5050a75400e0bc8118a0030b6c34286a706853ffe1d28f3e9ffb04ac32182109ff704ac79d801885fb039417e427b84f609e42f84ff39f3e1d227f5c35b1e7d3f6e01b83769fb31b0431986110d7601cc004837a9eb315a47ac4fd5825618f431a4fcb88ea04c27e0cf3104093e8e30a80729f2305dc08c43fb8c0a1a0a140c3fb014d09f614085ef04f93d660fe81dd0ac9014602880e504f206340514f418ad217c23a8c0910c431d4431047578ad60a0a3aac0910c4a08ca31cc6210c7204621b0c5ed0d5a0d121afc36106be16c23a9c05104f60ff405347518c2a01ba3a6c6cf0e9d0bf67f9844485eb0bd42d482fc8c5b01a4316461d80fa1872103c061040d181e20586068bff018c2ff4231810208c21e4c08307911d2e14c8fda8e8f018c7d14745881a3e4239ec07d1f811cd60358fea8e6310147ea472b80fa3f62390c5e91eb11c7e1cc8f4080e70174039406f80ba01ba038c05d00e101d602e80748a9717942a5454d8bca15322a4c5e50a91151e2f28546895b179c25644a98bce12a2252c5e70949056603f8158841b0184106409580fa025204bc07d012d08ce040823282b701fc0ad415d80fe05721bec06306f9024603e8090878f020c1e3437b80c60dea1c0c06307010dfe031837e84230184108420f80c2083a098c05f026104ae02f812a825b017c096412f80be04ba094c05f02510f1604183c4812701f404942df8b6e0b7a16ec5b705b90b862db82e085b716dc16d45d78b66175a188c5e9062112ae2f384aa894f179c25343158bd20c52189c5e90625176e2d985da8a0716d428144ff8b6a13fa280c5b50a011c7639e87308e1f1cf438747038e7a1c0a37ec74d0e951b263a686c88cf31d3433c46e18e6a1b8231cc7350c711b063a28fca8bfb1d142fe46af8e8a1b02356c6af0d591a6e357869a8d1b1abc34646818d5e1a02336c6af0cd9196e357865a8de31bf437846cf8dfa1b3a35fc6fd0d7d196637e86588e371cac38d47118e561c42366c72b0d991af639586bc8e0b1cac38246058eae181238ac7570e291c2e3ab870a8d471a8c39046fb8d461bea373c6a30dcd1b6635186d88df31be438f46e38e3a1b8a300c7470c0117b63aa85ec8e9f1d4c2f6474b8e9617b2399c7510bd91cb63a785ec8b471ccc2d146058e5a168a00cc6050031180630080188bfb17f400c4339861e065414a83389ee701847b94f8381fa017c7c14fe188323f827d8c0691f613ea62db8fa89ed717247b54f4b81123d2a7a4c0891e913fe602c8f1e875701ac1d54f2381e63c8a1ecc08b07b1) (ReplayFast.packedGroup 6 0x6c01491070a6a0b0410191091dae4414887c21f044233ea76bced70f85443683b910b90c60b6a76bc79f0f7a01ac033910b1bee0b9c76b510b89d214342c48dc59b8a1c92884c069075e3a1a882c06519ae396411191049a5301ac0328d290a1a345a76cc0671db237e2883c0cb019202e4034806700ca0b042248d211bf23a1c75982230f3e3b661738ed8a20b032400d80292046080c7235103858239b2880c2c119f543fe06580b90a6a112275ad0231d6943f618390f4a1f72104478820b0f7543e62e385f8a1ef0ad443d50f589223c92464c8c9106e082c3db50f3843e33f2878c01b005215b410250ef86f21eda876c0c901720b02875c06900ce0b3c17f50e980d2019466f8e65044a38a2873c223044238f274ec06b00ca34041118e9ca1cb006c0148202a1c7032c05c8448a1c3185c35b839506f6437e00480708bff17fc1074f5f832606547af50dd8b5616bc0f450db859e4366193831c9f4710d47d186d6a1af109c1c450d589e6159a869c57b09e614a2868c3f5219f0d741ec50cd8b9e17da312c29101b23e62311c4b102e9024618782550122056400280130c490246328864f0cea188c11880070121432e19485f08c4b0a2c31250c9832603f4098436b86d616c2862c0570071403e14982108213042409a4faf893605dc185815502e6331a7acc0e300f13d46211855706d60f6a799c7330e36151a77cc71b0ddd3a6e19290789c0701a410b802f01a5380625f85e7059a05547a84dfb8b9a17d26efc5bb0ba9372e232845706ed371e27584fe9ab7173c2fc47078d9e1c1a6aac57309da151a141c32f0ada02841414c6189163d8a45dc053015520a60458089201d1f662db8dca8fab1c2433682268f27398473a85431cfd1a56381872683fb1a540fe882b0fb2431406180b7005e1ea41588215057e377c73282e71d351a560fe87d50d2a1d7e2e38ef88d2b1f540df875f0d2a07f43fb8793117637ec3fb81bf0f260b340aa84bf1052318448e48298fee022c042801d011200bc0438569121e0ffc2b2843b09e614dc414820503f2380a45dc085010e22ec0478dc31aaa239a3eac6950faa23fa6aac1551aa922ae2e184ed1e11214e0f98502908b10bc2c4483f89d216d478448358116021c25c47d58b8e07f43c6c4910bc51db601782148ebf21140fe8d5b037e1db40aa878d0fa91a560fe8695036e1d7c3b68dc3107e05543c6c08b010a007404480871c1a3554117808f04ae214c41a8f591c011d7e86281fd0d2a06dc2df875f1156370c407878d11b122ae2d980c3005e021c25f8155059a17a46e385ed0d360c4c17382151c0d1e360fc90988ee316cc2f48fae8e43136c2fd469583fa030c0178dc30fca085439087d5059a16fc862808702aa371c70382e70d291c860db876283fb0c1c39081fd0ee21e343ea81b70ec616fc2f48dc31aa61f9240ec2dd0d1a1d0c2ea478d90ce0aac3c685e9103a1db445584bf1ab7370c41f48ab8b6638dc37e85b90e4a162c42bc5710bed2076017881c8f1b00bc3c6881d90ae410c40e478d8b7e17a42d98d5b0ada15ac3c68dc311563eba71fc7390bad22ae26084bf11551e362df87850f1a383e2eb8e0b89d6381639c8dc58e0213fa6adc32b010a0074044802f04060a12433c085011242fc13e48638e0a1a223b8c3070e4220ac43387710b7e370c43185e71aa712fc71b4d4f858e0b72433c1bf10cd20761958085010e063a0fec3070e4207f441587a90b7e1ffc0f887a3858e3e7234ac695062507f68628251003a00bc1a7814703fa353c061802f042a02240438dc51c0a382c7078cc105ce1e8a0fec1c503f91e8e11187a283fb0d3c061802f042a0944042801d03fa21146a9830f103a356a6e5cf331f51354e128801d005e07f4044881d1b95353e6a981fd1a9d354e042808704ae094c6a94d5b9ab6095471f475f8ebe1da42df81f1216a3ea240ec81d03e207e43e0481d8f3a07cc40e4c61845e3182863c5bf1c6f16cc7d74e258116021c26784b88d2b1a546ffc73b0bad372e71b8dcb05ce38926fec3c309491c8643b90c50e4206dc3c981551bf7239c6e1c08b010e0d9a6a7c0850112021c6a78dfd04aa37fa42bc08501120d3c13e472190ae030c00e802f0e4208543e888290406021c48781f51bf60b9c6e147218fa220a439081f5121d4316060802d0269144e28985b098c317a40448087062a31847f950c38b6a1ca63948732a1831ccc38284fea17f00740178202a17b17a437e50b58d1a42d285dc44907fd3efe01d80711f7e1caa85cc5b30baa1ce485bc7010dfa166c28050b58e86175a859c2a503be085a858c2a12155029e02980a6a15f16542cf847883cf07940f385b0a15b02041458630a157075c10b4915922a0cbc05250a980c207342fe502186b64082206c083081a1b02853c0dd01be3912852c3f30be1428e07890a18346034a84fc29f057d427620c8444a13735ec0208daaa133140c78085d6a12f13ac28050958b16424e306873ea07740ec1bd50918ace15a41ec508f81e603946a0508d80760f94049462584aa18926afc28b051a357a312c0910c4a3eea845c19301fa0562844c5690ac1421e07c80fd1a5d42160858174a107180430946b580be1ad27e4c0f902f2064c0ac8fc90255420602c8202a0ff016401c507d8516073c12982328587))) (q (q (ReplayFast.packedGroup 6 0x343a35fc39d00ca01ac0338cb909c2138c68c846b1a2d0e766c7848311f616f42ea86bf0739363e23e8caf890623ea652c28d052633aa651c2590129114639f85da86930d242318349194632bc22884e31b7911461a48ca508a132be651845107220d2465280cb01724402651cca3072a11440328caf194a0d22651c4510692328c0358db3194b17746cd4ca388c60d22649c0c7004e05d43adc32902e1187635f839a88a311441c883490997032c05c8fce88a30d24035806508c6328c6d383951b510d3632386fb09950d2e2de85d486930d24629814306990d26033834b0eb618741cb8349028636421a4c4510c3a11d41a4834b0eb60e5c65281431926368a652c0690286367230ec75b00d601a430e81431b3118763ad806b00ce18740a18d8e8c3b0d243ad806b0c3a050c6cf461d8696088c228875b0c3a3292683c5d71ece0b72652c06b028636ba3adc34b00d60d24228806900ce1d6c7618ded1cf23a8c23a8c9384461eda3adc06b08a201a403383971bd239cc74e861d88d61eda1a5c34908a20e4406580b900d601a40338065069633cc6808cdf196e341c2088469051a066c6ca844507f2324c1f1875b00b6071443d82b3056e187400286b48697050c1a48451072201ac0338065194232946518c9b08ea36fc1a590f70f6d0d2e1a585f086930d241a683911a0b032405c90231b7e3d0c15f434d80d60d346828daf073236b2682c39719530e546dc434d80d601946548ca4869334141a68c53069243b21a6c5ef01920d348114d058722050c8758c5380d634146298397072a3b2a629cec307323b0223bc397072a3ba2228ce451c560e5c1ca845118a6420c228847718a63914715839709c2050c768512383f20b84879c8630a0543ae6df85f0a107050c7654e2b88a2314c722806b1c56420c1cc81431d81420e03581431d85197e149865e9c5711dc22884e1210536fe06580b91b7d358e1108f7a8c43438c06e806b00d238ac6b1803f04b2188439550e38556088c76b50af84563bc2841c06b02863b1275aceb51dcd391662984511c8a050c682c06b00ca340468383931a093916228847709c23912821d0b51a9d3b7e2bc85f69c8b01940a18d089b7f0fdc2224db184aa1872694c2cf063932b62e790ea88ef11dc629c46308a111de656848311f601ac0348477072a0e5c6df88f1117e16f42ea87390e7e1c0430690f30b9a14cc2b8858888ef32b424188fb0b66114403380651b62349465e8c5308c236fc47888bf08e211dc69485d500d601a439c870121e614cc2d88579058a23d439784eb11d536fe1bc88be9b370e4429f4cad88a201ac0328029195a10ac231875d1b62366a656c451019602e41c88449195936ee2cc82dc9b63120c6d888fa995b01ac034806500523a0c68a8463195936c623e88be9b37345c656d0431b7e11e23aec06b00d23a147228e8288f339541cc8e5288a73b7c1cc8ee088a332b40358065194a366c6d68db31b4e0e646d785dd08a623ec3ae80df00d2366402d88bf08a223aa229ccad00d6366c6d88dac88a316f42ea87390e6e1c0436d90af08f214042288453007e07348418f7e9b6301ac0328ca50732122c6d74d9b80d632b46d884e11b2b0e448714cad995a0e446dd90e3072a366c8728d949b3701a46cd8dbf84421eea6ddccad072e0e546dd84e1091636e26ddcdbf09c636ea890c0cb0172111288fc5d5223b181439b4ca999560e4c6544cad80ca32b40338c9b1946052c655839308da32a427088bea1e7139c27f88ea99d31adc7ca8f3b1f3200340954741a1e633a235fc6bf0e81446e3618660a23313a427f511785321862880c4491b7914c634282e08a5b14c42d2852ca1d3439c87443c586aa0f12694c06900ca339c0338cbd0b9e17cc2e68d292202344288ac73922271a1416d510983ea3ea2882c1f90a05440e31c8092a07f005c003903e8bc3171c2f044838922120a880c2e7109543fe2e583030bc138be2e385de8907120c79283070f76032405c806900ca006c01482031c5e339c66b821f220138be06480b900d2006c01482031c5e38c411291029c5f032405c822104460b0472344838f76120c464c3071e49120e24185e38b960c142f144839c5e10ac0358065003600a424190ff077214d41019105220e444c0fa80b901920b0403580671c82373423688c8a0030b1c80050ff890638bc06480b900d6019400d8029040622641c9839919a2087c1608cf4a1c30ad41a34dc988da372266ec80103ea2212241ce2f0ba6032405c806900ce019400d802904060b0476b84831966337423690f689073b5c2028e4500d2019c06f90ff1b9211b424186e321c143fe0348067044a00fc6e9807108da185c37184829daf01ac034806519c239ae71582251ccd3916035806900ca0e4c1cc8ce09c5f124487a85c721fa177c1828ed70f76391400d8029040639ac06580c901720b042248e2e9cd7006c01482030196032405c82c11c5e0dc42234e2f80d201946728e2f044a39aa722c01b0052080c06480b900d6019c16091090442088c7208dcd1c8a11b487f88c8a21302e406482c100ca006c01482032212333466a90ff2227444410582b51115444615a882ca213019410f8cf921fe44140fa9107908e082c48051058ff2082c40f4ed7a1ea0c142e384910bbe43f406480b900ca) (ReplayFast.packedGroup 6 0x206a12ec07d010215ac3e9881b03e6097268cd04f103534460f990769a130a8410d4d058066007c10146298c52000c008903a9a03075c10c4cffa0a6175265fd0910ac1324e2c690930bb50bee2d782fa8e3f108c153855b0b0917fe81f85fe88ef0754807445388a6348c38f8d2688a711dc229475180761d42629c5030d2a162a311c10d0c4524560e682990419038e0719038917b09947e2485d834e41b20c0c4bf03011de62d8835f0ebb13dc01c47598a36435a3a9c1df1e911d4606b875084db39ac111826c8d7f15a427c83d10abd18d611f827e87fb16942d581e307e70a8410b439d80a6028a1a4c07f01fa064c33240518b7613a4028405b858e3c22028ce050bad00ae015805b00a20d24033806907e60e5c6ed90e51ba207341c883951bf234146f1828d04463e6c1ce861087e7019c032839100d232f465983931976341465a8d9509c232fc23490e51962087c3db439d9f0243bc107434d8312029217ec4dd205509de259817081973eec33a90ac80b7016c015c14b0055016e028806900b60e5c1ca80cb04ee3a1c0e290ed1d660374111828d21ca396476c8f7a84ef0d2408880cb038a13841c8805100b603e420682fd04ee01441ca8349007a0e5c06480691d12362c7728eb500fa0d547cd86112152439472d4277833610440c6c475069a11e2065c391019602e4224805100b60e541cb83490222032c06388bf08ea3b9c7b184da80b7014402d846d117e014402d839304ee0d242368111031a031c05c8065004e006c45e81b90ef205c47d78cc710ba3f2464b80a320d6029213bc3490222365427088a108c9016e01580510692019413b8d21080a0fcc1fe839d00b60664688405b81f2019402d81291f0e18fc03e808300063de464c8d1f07ea1d4a1cec065019203841ce43fd80ca01a467382e71a210fce034806519ce0324146839d9e3a33ea13bc05106920e4406580b9089203e406380b900ca009c00d84e11a4a066c208847508f2191c0dc86fb0ef2131c24d8171199205e42508c991a3e0fc4052402b80ca00ac0338cb700a209dc23a806500ce32dc0348cdf05ea33fc173883684ef00ac03286bf18a601a40338d0909be18d40328067196e01a466f82e719fd00ae01580dd01ae01441ca839104ee3a8417e8d6e84ef00ac06b8051072e0e4406580b904ee111422483f909c635e213bc051072a00ac06b8d77019202e41608277057d00ae028839500d200ac1ce8e771efe4394726439d869200f4015806f0722341487290e884030fbc222402b8c2218f43098051072a0d2403386bf18a637ac07c839d0056137c23c8ecc80570d2402883950722187c01e802b00360ddc063802707c60fcc1fa8d77012605dc0bc8f27040238521cec34900a20e540338deb01f201a473b86131ef2184401e839100b600ac00d8ec901060d54854839d1c9a3a4c1bb811902ee0ff487883fe8d7f0e4406580b91f9e01941a481110c43019c0a74479833611d40954201a0be05ba028c20100a20d24033806b1bd203e41c8847909963b0406f862109be3b140cd840700ce01ac6f480691ce6016c17a8ebb05320b9c3ac8f868c43080403580671bd201a4739862105ce18d617a88408c4301ac75d44798692019c10080650222053a100c051072201ac680814b04023abc1cc8ead00d60bf46b880d700d6019c6f080691cce439431a8e410d7e3dec1738ea88403052c1c8834900a201ac100862105fa1d74111828d1f3618447c090e508f20734802820e8ea702e400d8f910149188603580b90036324c2298d19122a17c2206cf631e2d080610080dd1a0200f41c8806b081a1d747cd86110c2618f430f90e50c4235fc1cc8d808c4300ac00d87531a95103606580b9088a10348728634881b0fbc1f180dd007a01bc30886130c7a187c8728621051a352c791840c9a97328c6c8440d80d6016c6c18d7d03361032100c0dd007a01ac1c8806900ce006c0148dd71bee088c1cc8df500de184c30f82fd1a9644841f1809504a209641008dce85fb032c05c801b05fa0fe448a4d9180d6019c6e78e5101f240c26c7c2b3068d34661c8806b1b7e114a680c34f21d932560cc911699270fe4229475387c60dda35fc06b051a0a647544635a1c601ac76b826d84423902028c06b00ca0d24680805104d90ff605c801b04d2028a1cec08103aa1802136c06b00ca09b40a58d1684db01940358111018e009c0c6826d192a0e74661818902e10e76032806b022206341368c950172006c1ce80a5014615b43bc88bd02aa418c42e439d80ca01ac0338cb901f2064c095863f1ef209b464a81770232011466880b90ea6409a136c06500d6019c65c80f904da330c0c98fd51b1d09b6020806500d6019c65c80f900d23384063802702e205dc08c86350c7a34620c6c47b1ec501461a4806500d6340408883910d7e0e741fe8d0f00a2330c7b18c9280a301940358067197203e40348ce1206218fc7bc818d1f0a0a6405c801b1b1e325402880a304da33441288cef039a08c26c7c04120050636032806b00ce32e407c8177031a04640208c9487fb01a4035806519c2019c65c80c91e3a33d414683fd0332343a1fec06500d6345408880c900b6006c01485f11e3a33d46e580e11dfa0f8c2b490a507fa092c6898c9519de100c0208db0873b122c1ce4d19a062)) (q (ReplayFast.packedGroup 6 0x3b9678085d49db33d8c1ae805706ed22f66d6872d0b3222f2768c1f1149d3b360f989f09d972704764c4c1181d3b0e23d8ec31a9d3b1624784649d8704447b14ec1898224ba75acc0b098226f2754c5d10ef13a8e57884c112b53a862db89109d3b3d346e74e9386023492305c60b0bad3a2616783229cd70aac1a34e5b83ea40024e8c1f903ea2742728cf351b8d39163468e449c9b0b1c88f4e458b320b6a462c8c50a8d390e0b587c49c5713a42dd8f029c2b0b1c2e186049c0b218c1704df996be37445584df7858e44542ea4de38ea634926f0c5c70be9376e2fa85710a8d375e2dd85d69ba307e46e7c2c705b50c86194832086d70da41b54911922217b26e5c3251a5136fe20b84e49b7b10ac2724dbb83ea41da6d9c5a90d9536c620b83da9b5b16dc82847838f0617e26d3cf350a01368e2f284eb1e65367e2e485329b3b022c77a846506ba047401c4671823619c26cdc5b30b6a2c726ccc47d183d235e19888d6914b00ac4524879805621e26cac5b30b6e20926c8c29f049d362e0a890569b07063c08882dc9afb06ac0694d1988460a9c68c4d798b9a14ca6a5c57121993466127803707c133fe2dd8cff1aa906960d2810702e133de079844899a744542ed46878d0e353a651c6fd0e5a1ce47a68dbb0bad31d627490c098cb13ac4114c6383ea296a62cc02304052b4e1bc850e921314cc29585351e7d237634682dc91af21342ec48c58b420b7245ecf4d05b920160158804914f0a7c16047f38b6a1fca44fc1df054a093a38fc5fb0bf2173438f47f38bca13ac46e47df8bd2179456947dd81be3e8a048c28f01210ece02c83b2846b065411a462580fa18923dac19b1e79181e06f86068c6b15ac31a40438086328a3c6c0f5213908c614a82308793102c1e44747852e1d1a3a2c0630e891cf601d873c8f17016445e4277834e09da3a6c3070f191cae0d19012850303a414046d181ae1caa365c3250639188e0d3862287fb145c1fe4047808e3d6233fc1a7206915662ac8f4a8bff0a94782459f898222b22a5c54b00fa02043f588ed0fbe23da2a6c35d07b5152e3f581f911d912e628685fe87d3059c25c432182ce12dc2d7832084bb01fc0409056836710a415380d282ff05fc66982231c8505fe10f822119ed02a612e80a907d2152c03f8083098606cc0bf84a90fb905fe2a5807f00fa1bcc32d867f037e05fa1f4c25d0b3e179c2a6825d07d202a22a6c56b00fa02043f188d703f2419c2a643e98a960fa22cfc25d0b6e1d3412e854d810601f41f587b4836716dc2a681b30ad6167c2f6874f0d02240c6a5459f8a961ed42a681b30ad619fc041807d0bce0fac36886811206167a0d9c1b30a961e2c36585e70fbb0fa446f46cb8b6e01fc03e85ed0cb6060a0d9c54b0f6a16dc041807d03661f742b5807f00fa02042f385e911be21bc0b38c6304de31620d9c54d0a9606cc3f989030cfa0fa445341b38a9a1ed42db808300fa1b2c48181b30fbb1ccc32bc6cd07d506ce2f385e90cae1f8c0b381b28d97152c26185b700fe020c33d86770d021c0c37485ed0952166c33f84cf0fc6235c0fc85008caf01fc041808118ca1554631454d8a96130c03f8083112215ac6bc86770dd212a444083e9899e19fa054c25d01521534462854b0f6a020c03e83e90da21b34340889e87d30fa4484867e8a9b1ed4041807d0fba346432b856b0b6e020c04086cb0da21b3439d86811af21ccc481854d0bea153c2a88c749af301f404087db1aef098444347dd8a9619fa32bc54b0f1619fc3da807f010601f43ee84e508560fa432b8182918b1fc4462854b0cfe1ed42db808300fa237c2f387330d9a34661f4890988561f7427248c580fe020c03e80810bf6153c2a88d6b03123842453c5b711be179c39940a984ba152c054867e913f228c44f856b10dd228e2db85e90e65227e2db87330bd206ca3c1c5a9063506ce03e808110d209843eb40a984ba152c3da807f010601f43ee84e5085603cc0d981bf07d21b4432d80a902ff060c3c540a9810601f43da842b07d21b44340865b07c601fc040856b0152227c088817f0f061d84130c1f904c1227e03f808300fa11947b18ef71e2e355a44bc9090fdd1f7623d854b0f6a020c03e84870912228c44f856b0fba10bc1f486cb0e761c0c46247dd914e225c3ee85bd03f242e2462c4ff0a0616540fc85d50fe9227e041807d113e2434462842f0b7a0fa468c85d49147020c03e88a3123610bc1f485db1a331cec36549098ad6242233fc7b5010601f404088f70ad61fac47681f904c2346433f4d71890e13926a5c4c300fe020c37884a91ae1167e26787e28a9b16e42e385d70fe9152e3da85b7010602046a5904f0a9635542a685710d92167c6fd84c31e1e235c26788ec9ae31f8c26787ea9adf075c10a4d4b8bca16dc83448b19dfe097a3dac7b50b6e22c42b489090bca41a445bc0830102152c6aa85710d9217342fb47df84c2232c82747b59a961f7c2b5856d116e413c27587190e06208c3da4d4b810201f40fc82610cf63d3434085b705b616742f647df8fbe15a43f9904f09d61c6438188230f2d349616782f6904707d4280425d8f36097415887d30ad6206c411904f09d61c64691c70309fd346636783ea84bb1e6c68c88230ad609743e9881b0cf607cc38185029a33346438c87031b8e) (ReplayFast.packedGroup 6 0x1d460af831e8adf15ac7a1454b889a152a125d0f305b5090612c8750830f2adc0fc8b1e804b349419485f10ade09042d7846506ea0dbc0c38024848305641949115086e0c6c125824106ea0dbc871424b849607dc27284d310413496245815895a713ac2a3424b8052092a54cc4bd202521b6267886c94e715cc56948e9a2721d2245ed16f04c5124e2e484931ed1125e24b905a8fe33ddc83b44378652057c18e43fba1220c6a0fbc43d086e034a0acd14b07f6310c475815903ee11ec3278c0b097a30b422a8167230e3d8c25d82d5024a3672327cc1d08fa22f20fbc3fb02b223bc47581f722d6302c25e8c2d07f623ac477832902ce45b487b41f787f605648c38c2d097a302c555914b065207dc5ac8e9320d2173c1b88bc31a4a0acc09f82bd0a7e3ada0fbc3fb230e30b460e844f2296310c5888c410bca0b1c6ef8c3f0b9a3c2a0acc7f108f60fec62085e502b216bc1628a99162105661fd9187185a1fc46208aab2296310c194830b162205646f18b5882b316cc2f285ed0d1a1d24374872d11da23a40bb85bf058e193c7ab82db089a07b40fb8c1d02b211f460588bd86e22faa3f8c3fb188217948a58c43162222f460e464f858e3e8c809454b822211921fdd14b07f60b14167854b162a311c5578b5d03f20b6c34687430b7e175a2a5c3fb0b5e414c76687f11bee13ac1fd82cf0b6a0c2c2a590b914e62a843278a9aa17307e48c54df7a2962c5c6fb8ab0a0a711ec3c44fa388f62a6654c84649df3151c77c84a89e170ca47a785f9228e17da6fbc3fb058a45923f8c3fb0b5e0ca43f881670976135c090818f07ea1532488c4bd18190fee78583fb155e07e48a58c47230e462460f85bd16ba24446fb8d9906e22fb279ec5e5097a414a54cc1111ead1f9e7d1850087f70fec78584eb1e7a2a6c2de8fef13b5193e22787e70bca05dc3278e4d153211f41b88a8e9e7b3c2c0fc83fb09d646248418f028ebb13d43ae43fba296461c6188f0b09d61794610844f23120fea785cb15231e46342da85e5230e2bf4583844f08fa2b9c1b88f3d2172054478590eaa31f2c54766d18d14ce2bf42de8ecca31b452c58b4cd38b6a334a8c5c4510a0146261948de2a30f059c85c4cd383f2334a228c70508a13c0678085da81970a2c0654ecd9d9a4612726c5bf1c9937e611585710a910fee2da8b5f07f637e28c2c5d51e033c0484b517d8376034a8b6c16708aa42e425d837522d9193e2f284bd058e3d5c22785c50c9d3cd67688dce9d9b07e47664d25859e3cd4692515b8e02456a8a5d17d2296460e0af917ea30328d425e8a44a2ff43e48aa84da87f7171416383faa2fb42e42d79170a2f71c0c83b4f0583ea3c1274ec1f91d391c7616385c50e3945360fc914ca2f313a43975177856a162a8bac6fd22e71a9c6c7517182421244232516983ea45a2728c5e51ca145be3408708a2db0f3c86b48b1856622c28b5c37506de435a8b4cdcf10c6425a8b3c5e70bca2a9a8b2c1f92217442c84b51638e5a3d3438182db22c3168428046958d2a16328afc2b322bb1bf48adc725201f403c7aa51598bce179461a4ab389da2aca8a5d14b02ce11546e184bb06ea0f3c24190d72171455e27685c30ae614461058510a2ab3d5421490f8a2a7108426d51519df2151a1b3c16706cd453e0fa914d858e44328a5c3290ade17c28a4c60d0d551c8606882a70e41451e0af91458852136a8a1c5711ea94506849858ca27f0acc1588a1ea27b0ac42c5513b85661ca289cc6e9094d44de15a89d8a26b014c0c751338ae23782898c2b30b151c8e3858722a25f10841ed512d8e7e1c442884ddb8986376a895c2c71ead193e2db85e70e5a3d346e78045058e1d3c378805b09e205662f38f0f0e3a10fc0cb84ef003303ec0ac864f00313a4e74d87530b9e3a4a894c5e70bca30ba893c59d05b54476159860a9bbf16cc2dd84ed223a377a892c2b104b5448616385bf05d10096194831d063e009416a90e2a23f0abc1a150bb810a022c05b80c521750096043802521d143be86b831aa1c743bc8715115810e0c72880c4911c5d43de09081b5014e063a1eec3dd1fab10847ea50f18bce17945864abd8b7e16f455e50ef8192092a875cb0715e210fc58a50e9863a0c7c04490d6a1cb021c044831ea1c70ca486b803902c60c726f1c5cf20d20c6c09d8de2a1af0b5416b80389e9f0c7c18e80890b523d3a7abc5b71ead36ce6d985f8a1730ca418e50a98bce179461e50a58bce17945aa4cd38bb61cec669859d0e59427614f824a9e9f3d3c18f9091854e17da841c5bd0b7e2d12834c2cf0b9e3cd417f5067863615642d850538e921ba421f5051885e0f9a81fc1f105b540ee297852b2073109c79f4bfb897a2fea81acb4f097a2cf2818c1f11b9d404e2df8daca01f15c42c55003a20a1a5477947798b9a1de27eac4231bc11c7e192871f0f0522f62de8dac903b22f42c9859d10393f2678187390b42444a7d7c1f9213244147d1c5992215028e02780a298c7318c6e749118b6e30bc5578c41181a2d742f381f9097a24427cdc86320ed3e460fc81f513b53dee61884bd181d3d9e2e88f5989ee16c27a5c1f903ea278a7a4cc31097e270279ecaf1097a2c1a79ac75306353cce4ad84bf160d22f62d988bc9e13302c25e8c2c9e0b07e44ec4ee98b664142773c5ad0635)))) (q (q (q (ReplayFast.packedGroup 6 0x33aa294c5cd09e614a28e2c2c104f90b6601b803505b1470e2f284c10df93d662e68f5891bb371c70787090b3223728e0c5bd170d46fe01a845b1dcb12ec8af84b4970f3b946e3497b970e12fc4bd50e9864e43a411d90eea1d300e40b690e8899b0f2c26684b49223244461751bd847e0c9c31a91bb850a039c05251b9937e12fc61742dd863216c2165c5e51dd1044e165811305b946de1e6855ea2c3108c25a51138e02458488951b589663ca27c8c0f902591e8e2df87a29da327c458881f314cd1c1e7c88ed115550fb61f687070a05449e2d082da9e6f140c384868d224e3cda8d9cfe311f546c611f8e9a9eef3ddc27f51af839a0a3410751ad87f2411a8d5c19921c521362df884ca353174417f4ef9878612f477c51a785920c5611783148a23170c28851559cfa37c41738ebe8cd719ac82d4db38346067c6d95139a2aa43e47aa83252271469618c867f20cd468e2bc8560a3431794275805a9ca71cfc2eb485d8976217425a45298af214a266accd5072e394a7edc0211fb5447e0fa87e69d5315e48664e6f885e163271ac429223d1a5634a850299b73e8c75447419c6a1d0466d4e359c6a088c1108e4a9c6b38d41128e6ea33f017402f8063197119c622a82cf02da19c26fec44f1bf909de2b5823f063e0c6c2d6810b04ee15928cec089054e2142749c5a71d2512e620984b8a337035c03951998b0a10a42fc5197854e093a174c5c304160ba28cac0f309c927de52b89f703f2278a8c9c1f103e62c7252eca5d158207c453a4a5d83ea07cc52e476d8eda034a1d0c03f0741464601f8070a31f09d40ff518d8436085c17981e2a313079c12444c9893613228c3c421219d45be2e9853e87430894037438787420e1a8b6c35508160df285ad0b51f5545ae01d8070966316fc2de8b30a1f7105c2a6416f82de007c87d4313859a0c4a8afc1a702dd4506040807f1aa143ee01a83769bef00dc01a8df69d7739cc1738ebaa16f15ac2f850a583be0a9410a5061883e0d8c1c7505d8022005c1034fef897612dc1ae912e85db017c03082ec9fa30f4c25d4fc9899e12da6dfc2a9043525ce2668dbf0969195625f8972830319540c047e79f9216543f34fc99f92175a726c5b71c993f2e21083d88def131c0ad864b0ded187630e85d49f4f01646b64f8f9ea6129a7c3c50d1d8d3bee0cf816e9daf15b415e4ec580ba3f42740c089010a09f43cc4e678a424082657c089054a034a47dc40b06aa0dea47ac10704ed23c60cd8fca9083210435348eb83ea443245fc4f31131220e1dd855e90cb156c1ed48418d261fa2409c1211d891fa616483128f77019c1738dee8a5f424c2eb42e585ca1eea174c2cd06620ba2238c5d10a5e16b417f42e59026120c47d88eb03ea0b9447a84eb212e3fbc38485bf0d1a21047d48cad10c90b96238857905c914b6193905c8a0f0aac0f5821f1dad11c6478881311d613a40fa88230e121a347d48865195a373c42042e5995e01a42d985d3110623c42dd85d70e72433487d8efb05ca14e474042e58ae623d429690cd108222fc2b780c9017201ac0348067057e1fa41588e671ba631b4283847105ca1cba77dd0cd21f601a429c8e8c9d73226411f8ee6913315ac830488380d201ac4758d79219a139c42085bf1df514b6034806b110635e427988f511d614b401588990a6a23ec45f8eb18b7a383a441c883056a02e406482c111e23ac424185389d6301ac0348eb91d6214347374efb9fde204a6cdc527202534662ad8d188c6b0c9c31a404381b2010a3c6c3a90f1933a62db8d9a96cf172c77d405b8b6e016a455c5e51155199e14e866696c7017c7c34b5580be33a25a5c5b50df92d062da90b685770aec15c80d2965f12f43964b278e0a214a351c6330d4615da561c5cd0b0617da53bd1410bad25ce0aa84a682a72d8c0a985f890a303cc7d3484f891213920a9c15316d62d2c2de85d702a62dac2678b55214a1ce442781b912e5213e2d983bd897e1bf20a9c153038a2cba19fc5f7054e0fec18f810b02e1054e5a584cf16aa113c85284c3037225cc25f8851109e2b0c2db874f22be1bf459386f114ee1a9c25384a50ada0d141a3815502a62d04147833f056e0ef47c74b27897e1d3c8af86f114ee129c8318155164d2d8e2e38b6b0b9a2d8c5b3514b8222451e245846496c701445b1484d909a175a89cc351223f0a8c85150f7810e022c25d410f8b4e16a4087409181b20242292c5250b6114be2e8852ea1d7067c0ba50e793de0f0c4f5425b845e096a83dc12118c13a460f8907a9c77094c1a14d6d8116439a6aecd5d1d2235d412b8e469abb357412982591ad935766ae82551c75439e1ae8038a1c703e409550918a8608ca1b4c36907b104fe17b813f05fd41ee88f907b1f51059622e8165212242e689784baa12312d425b83db02ca3ce20b0c161096d058e0b1813d021d41a62e88fa30b6133ce01e8070999f33cc66790e71c51416e0f88226a0a707c47d44fa385a2414a679cfa319e5414e16980388887106c22150138552085a7d1c225043e337a785cd0b1d4a3b361118e7c823b3bd401c811d08c906ae0c781ab02e93a4e2d782f699e739948738cf29bef0b641af462980c618a2082c103020a16c26bec14b08c906d60da8d7c9bc70c1417b4ddf94a6082c6224d9d86624002692c56b1e21) (ReplayFast.packedGroup 6 0xbe22bbc5051a76351c28e8d490a2e15dc90bc38f1a7a104c37cd1e51a5a01fc0c9862b81ee481c5b14577871e34f46a4841323ca34b40c9807f00be481c07b803500660b8c3288d370cce0854852862b0c62034469a864b0df20c3c0ae849b197e0f842bb8d3e871f485c8f28d2d071e4034699438fa4360e3a90ed1e51a5a00b40369222871f00d490e838ea44703d469d8fdf05ce34ca90ed1e51a5a481c07b8401084a107c20c8d451a7e35040cd808303221ad48f28d2d084a351401a846b07160e8c6a15217a42e10946a291e51a5a10040cd84191a82064407b9207083e34fc0418b62a42f00d48648f3e800f01c400382109ccf399c6a346438c8611da328c2a100664872326cfa106730b8c10c42af8ca21a8433a864d0cc607541738231041a0abc19c45578aae48462f985b0a417009c016806d01aa0644069841d1a81481e903922f1a91481e8f782890066481a292c5230a4947fe86c8753064547be6998299853234ea86fc037071643261d28d46a16314e46a35091853611d428690c8a05b0a8c06984291ab5366e85592228a33066402f8191205a418430886150d6218f4094800d002a3ffc6a48d9b1a7a101439892010a0a1462830c19106be01c41c883951a7a351c290838aa05b066402f819100060024002803f025234c43238f8b21621aec28287311a7a149c6a48fff88120a747cc4b559a72245669d8199027634b234fc51b20c109c613885f0816b02d434ec19d1a7502d61ca81910826018c14b8081016a1b043198f3b0c221aec34f869d0a1a34cc8588d091a620b8c01f8073242e34b423a91d711e11a7604082970826018c0c886330d761b0430883950d391a7e03181910c661aec3608611072a141434ed0df0e6115de2a18576867b0a5c84842358a0a08d469982a11a120b0429c83031a7108d628284050322018c036850d1a9210a415185850a8234ec19e8f8901a634d404381d5046a34ba19ec29900ce34b40cc82e721da0d0419e869d0d3e3e2c90880b48e972d541bd44159eea11da036c06d1a8d099628d902080db01b469e80cf06b63ffa0c8c0df01f901b691581911a8210140368d3323e2067c0d18c891a5e351469d80df08ea1d2a0c8c0fd1a7648ac0368d3305ce10540368d3305ce0a640c880cd0c8a1a847ba8265044634dc8118341067909960368d3305ce06440669117122a3dcc06e8d311a6a34dc132902ca10f184403a500d85ce34ea333c0dd01f910560d0819f23de34b207ed1f1191101b60d091f11a5a322469d81a31a8a067c69780cd00da085491682e31a923e0c20a829d0c8a03f435080dd0ccd01b669d819f1a5e01b40f081df1a6a0c8c18781b1142504be9128d3080db04bc036421b8c8e1aec1bf412f81763c7c6a3406d83220334644806d215642cc10d8d31201a34d4171822523fe352404082971a6e34b409790231a82482c06f819f210e2d8a036c06d24570684696406d9a8e14746a485211a7a104c644922b00da068c6a2522b991202ec066821503ae34c41128d37058204be6448d39044a0d3c69b406d9a7a11d46a4850503220b8c09786470d7648ac1c0806d002200545b1922f853a34ea916c0cd240f481c10b500d9a6208946a3900d1a6d199e3338d36a45711d41bf4fcf876e3f3a914c39708be350a806c0cf0176033428e901905821614859832b2019489e0088d3507021414859522583ae4202911c3a11a61488685280811a69487e13282be81fb03f403f8191019a18b290ec2e30429486e2908d46a4330a3c14e8d371a9203d420e8fdea42f0a84858821b23fe34c290ac0f11fd9484e15484270b0948460068128a15b14149088d41054a34d41508d370552352402f828901a202f485692010df23e542bb85431a8e34fc2908d3d06fe0e441005211854234dc15491f6a41f066402f82e71ffa3e647d08663002608427fec00d001e3ff2906c289054234cc69d81d505ce432610886432191083e0e782930442083a905c403080a34fc8308d3ca41311d409a51fb833634b409c91fb1911481e28e8d46a40b0e541cb8d4109ba350a901c6d90869480604082951f3147a62028403081234f469f8d4923d241828ffc2211a720bc4699507f86be41fa8fecd3905e234b28fdc14d1a6e0384112803f00e6184435891f91a9210a42118d451a7e23ec23a84691a5a04f46a151f98b0e34da8f9c0eb211e32240a68225007e47ca09ac1351a5947de2c38d48a3eb161c6a051f381be01ca8f8c1471a7105361ca8393029a32228f7cf831a5d47b61d3804c829b350c0a68d38a1f70fbc87d51eb833a06546a284b31a5d47a628d8d46a3cf3cbc69f46198c3234b28f2c13b1a7114668598d348a2714642894759874a1d628f1c12120d94786232878920d947762f291dca3bf0c9c18d51dd8bce17a45c64d9b884e366c2938037071d3efe06b8fbea3b728c40fa8aeaa3b31ad45aa91d7802a0dea8eace4f1cfa088468551d393ce274451051d181da01360268078a39f022c0448087064616bc25d51518786454425251cd864a44526d1c5b51b454356045808921a907f6195832503f9472e22784a6a393022404382cf1e8d332e0428089191b332c8e48c8d04a632428e4c25504ae3332744c089010e3a228e3c089010e33aa7f8c089010e3fc2675c325063d332e6478ccb04b2)) (q (ReplayFast.packedGroup 6 0x14146a390b31a6a01b41f98d4901fa34f48f88c89016a08d46a243f38542380c0628d0900d240b207ec2a101f90e3e0f18216867347f4904430d9a6e34c417ec29f243d094e15f8251067905361558d49084634fc2148d45029a0d5404181cb00c606442008c5518ae08240eb81df1a6234d4145825323f618c47cc80cb0cea3e5483e837b06fa1514239846f0b460c3469d42659a1203d46a082199a720b8c17882f305de34b428c8d3a826334b40cc861880e700fc1488667097201cc699861100d219bc036829120fa12e469a8caf1a6504360868d371a8e34e420e806d23e203cc6448131044634cc0aec2a90a3a380a098c2af1a8603cc333841d02ba099469a86110cde086469982a902610abe079841d1f9d09968f88c89083a01d41cb82651a7908667c08f7302764034696415da3e23224079841d00da0224153919d1fda01ac0158d2d1a7a08646a1846d00ea3f8c0ae4219876e132a0aec8fb1a7e156c87d413180da01a428e8caf2156161469a8d310a8241f2087c35b0eb104366a3841d01ea0a8c1d784451a7203d4811901f0ada0afa085c52101fb437c10b402d806a0e3c69e810f1a5e042c086802d0802104c208840b1a92351469f84b30aae0f82016c027005a01b40ae8d4502620ce46a4842901a6423c1c78d3d029a0ce46a4815d1a8a03f48f88c8923ca34b4903805f05fa04c410c82af0c863f6207ec3391a9203f4699815d1a8a009c01691f11c6a32241118d36867304c40ae8d4505fa479469680fd1a660864903838f067234f2098c2fd01fa34cc1c78d3d23ca34b4903813107e60ce46a4413181a20bf407e8d33071e34f48f28d2d01ee02b40c886671a8234dc90e82a3053e04c46a48d350c8a143420a43f385fa03f469991e51a5a481c07b82a71a7634d40cc82e71fc90ce628683f285fb03f4699815d1a8a0e3c69e91e51a5a01b42368d4305fa064433382191a8234dc06884dd243a0a8c14f84db1a9234d4286847722360ce217ed1e51a5a190c69d91e51a5a03f4699920701ee0b9c17e855d1a920abc5b1455da3ca34b490380f716c60e3c69e80fd1a6614342b8815d1a8a043c69780350102020c3648d351a7e108425983e10aba35e217ec0fd1a6605746a2810f1a5e0e3c69e803501a20bf404080831a6a34fc15384b307c235242ae850d1af21b2217ed1e50c5634b207ec15d1a8a0e3c69e91e51a5a017c903806d01fa034415282a1055234d469d8d371a9202040cc86670c661b1c19c82fd08da136c26f8d4285fb0bf48f28d2d01fa0a8469b86671a7606648564339821e34bc1c78d3d093612cc1e48d3e85fb03f41528d350102481c1508d370cce4794696805f1a76066431986c705523524068815d1a8a043c697838f1a7a0bf42368d4309be15dc7948d3f09360f2217ec0fd054234dc33391e51a5a34ec0cc82a51a6a020490380f70066193207ec0fd23ca34b417e815d1a8a086490380f700660ce43168643833234ea2bbc42123690ce61c78d3d072a05746a2810f1a5e00d404180031a7e01c421084b307b2186c1f1920285fb05746a28027005a3f9c6a04219804e00b403680d50322034c20d8d4082bb057469980331a76086417e86671a6e0a8419c8505042d0bf669d82fd071e34f407b91e51a5a086447886470d763e2c0ae8d33033611d40878d2f0216017c90380331f4248040088d3507020a94282821d0b9e0be217ec38f1a7a03dc8f28d2d043223c432386bb1f160574699819b08ea017c90382fd1f42480491342fd821e34bc08686671a6e0a848c68505067108660ae8d330ca234dc33382e323ca34b40cd838f1a7a11d40198219215a08520aed1e51a5a40340ae8d37071e34f417e8d490a1a15dc8f28d2d033611d490380f706723ff47d04577871e34f48f28d2d01ee0a7c69a8d3b05ce190c47843f3a41e34ea17ec15d1a6e4794696819b071e34f423a920701ee0a8c90586b5055f043c6978035006602040418d3505fa34fa0aec0fd0cce4794696819b071e34f423a810f1a5e481c01a8033044605742868d49055e02040418d351a7e0a9c17ec4230ab6093c0b683e0855f4794696920703360e3c69e847501ee1ad20aed04d20ba0e02087c15d05fa35240878d3323ca34b40c9807f071e34f490380f7004e00b403682a324160abc06980f51a8210148068b62855f0bf46a491e51a5a064c03f838f1a7a017c9038401084610a420e86331a7e35146a086bb06aa11d40a6837a82bb4794696810f1a66403469b815d0cce1be41c78d3d004e00b40368401080a423c069415d8cce0bf46a4810f1a6647946968193071e34f490380f7006a03441538d3b1a6a0b9c18782af0df20574205849b1a7e15fc1f042fd821e34cc8f28d2d05fa34dc33383f285fb15dc068838f1a7a043c699850d23ca34b40c980f700da0a7c69a8d3b03aa483418782e7212211b43a392171a8a350c33081910c96350417e815c8aef0e3c69e810f1a6614348f28d2d0aee403419c4577a3ca34b40878d3307e7403490b4339871e34f48f28d2d01ee009c016806d01aa06440698d410836105c6a287b51a7d043e019810f0672199c1f98d368673043c2bb803306721be22bbc38f1a7a009c016806d082610146a48d4105522142087d1e502a2043c01985770322199c6a08d371f620a8481182d3069e) (ReplayFast.packedGroup 6 0xc405b91f1191201b469d828f243234dc6a08219001d000e018800323d2423a001d1e51a5a00c406a80bf23e2322402e8d3b0332000c69b80f51a82003469982e71ac6351c0028d30801b000c69b800d1a76003e8f88c891ede34c401f803104ca479469680f51a82066406a805d1f6242946a381e11a6a147c900861520c1000e00691f11912000c1128223021a34c40eb8d32800700c406a91f1191247946968d3b0332000c88b8d32800700348f88c89000600fc69881d7006202f410a4003a3ca34b469d819923e2322402e803101aa3dc40068d3b23ca34b401880bd0102000c0078d35002634c40ec810d005a18447c081291ade34ca094c2e70419043601880bd23e2322411182151a6500b601880d523e201bc6444013801a47946968d3b23e2322411280131a660b9c3d04013a44200368f28d2d1a76066401880d5017247c4644802d05c6004c699812f0102020c0068d351a7e077c7d38d31021a350407a8128821b00b40408d3503be020c69f803101723e9c698800d05c64794696819901aa47c4644810d025304a469b413189be15da094c1291efa0e82097c12f211e00c2097d1e51a5a06648f88c8900ba00c406a86c10c2202fc05c80b7005a043469b8d3905de0bcc0978d3123e6399c69e412f83ae41fa086d1f104323222009c2e323ca34b469d81990062035405f91f11912017488b8d63044634c46a38d3701ea3504002c10d0d823e645b186110cc60014009807104220e542828234821b02043c58d34816b0e447974031816a00c4699828d0cce47c4644822323ca04c469d410b882e0afa039c05d0d82421a018c0b500620aa46a491f500e60ebc6a340fd89c215da039cd4700e63f8469e407380620a9469a80811a760aa46a48289016a199c8f88c8900ba104c0398d3f21f60d741f78f170a820ddc8f580590c6234c433a907c80e700c41528d35055235242a180d1016a47c464480fd244a34c414c807281fb47c46448225025d00c603480b50cce47c4644805d00da03f46a08f8d1a7e020c0188d3d0216102c1aa82251a8e04346988d391a9242ac6b782f105de0bcc14885050a2e34ec69685b103323e647ca922906f900c607e8d4100d201b420c80d30062351c29083a92049042e07e8d4100d202d48f88c8900da042c6a2841b195e034c69a810d1a92150c09a839100e634c485590d50f9504d620d91f11912112490287b2821703f46a080b523e232240858397021a350c6a48135033604f4696413585220d5420580830cce47c4644805d005a01b47cc8f95026a1d1419c8380826b0a4433391f11912017420786110a0a366a085c40b010603f46a080b50cce47c4644810d1a920a4434e86031d8a141401f90ab1a6103f66a380b501fa14748fb40fd821634f405a82ab00da47e410b814d1c0502d669b8d4702ba02d469982a1021502d607e8d411a6e0574035806d041e02d420484031a9234fc151808b01a502d669b80b5040e34d414980fd1a8206448f88c8900ba2d540408f990cc611dc171802d00da04d469d420f840e34d40ea829323e2322407e8d41032234dc0ae805d01a21004212841f084e351469f8d490d3a0204318867504a5081e8f88c89040e0884186420781fa35040c88d3702ba01ac05a806d04e23e241078401084a107c2138d311a8a34fc6a481cd01060a6c34e820684e334e407e8d41032234dc0ae806b016a351c8f88c8900ba01b469a80810526197c3318f75053e09c40698401084a18c434e8d4484e334d404587c704e234fa14fcd35010206448f88c8900ba0a8c6a48d3b122a3ffa138c5150a36159c6a485430f95083e17e8d3681fb34dc0368d4702ba106414f8d3301fa01ac7c48d3503aa0ea40868d490f1a02d415e8ed704a2083c3308f85067a479a107c2bd23e2322410782711a610a7e15085211c0503f66a3815d01fa1e320aecd470572057414f83af088a03f61fb80fc853f0edc6a3815d05720a7c69f82bf875e080214fcd3d02ba04346a48413057202d41aa829906fa1acc7c282c1057a0a7c1288d3503aa0cf214cd1f119120e441cb844909c6350a0aec2b91a7a02d40368d41057e34fc0ae8d3501123e247ef8d3300ce34b48f88c890c860a64303415d9a7a02d46a0815d1a660d3c8f28d2c82bb0e241158d3d016a47c46448d41057e34fc7e986b30d860ae46a3806d00d20ff4150876d02ba3f7c2b38e9b1a92021c14b8543079234bc303815710e10e2615f8d3f1a7a35041c483b79f6a34ca1c4c0b523e232241498b550c0d0afe69e8d41080a47c4644819105720174016806d01163f7c69982bf071234d47e68d391a9234ec48a92010cc61d1c171813585ce04d21c4c06d21da3e221a7c40523e232240c8805d1a7234ec48a82e72402198c23b42bf869e34e215cc0d11e3a34e207ed01f1a7102d607e8fcd1a9202d4699850d1a7a14148648f6c81fb02d469985051a8e03f480c82bf1a9203442868235a04234f207ecd4701fa08d41d28d3c846b02d469982b9071235042828d47046a43e485840fd816a34cc15c83891a8214146a3853d01fa34f411a90f881fb351c282853d00da03f42129133084e352207ec06b01fa034a1c4c5051a8e01b40868d490a1a34f420c8735075203f60188388816b14146a382a11a1202d46a090230a7642c41db8f60816b))) (q (q (ReplayFast.packedGroup 6 0x188408882fa86af01ac0338de91bda11a46f742fb80d2019c17a90430f561dac17d85b31ae2133c41d85d70bce12fc7d642fb8ed61eac21d883309820ebc63c864283031eac1c890f500d601a40338065091e188408881211b2a209479388d10302215416385c51a9e1a0c17d870b18ba37a465b8dd51bda11a423384850f76181436e872b0a120d5c35887311bd50bee088848321ea1a1c42a418182421e3c4128111018e01a403382fb195a478c4398fc91f56060447147ab80d2019c17a87ab005620c40338065029e044487a88a50b7e410c40247ab89160b92385c70b00d601a475d82e708da39e2385c0670e16379c2368ebc8e1701ac03480671d7637ca37fc42b14ed120e06480b9003600a43d582c10406120c0348065199d1626274912c89071eac241889310f616f44428cdd2131141e25f90bc890721ec43c850709062214249888b019202e416085c10b12133c43f85e7089e200427485b510461bfc3028e15059220b22c4c06900ca006c014820319ba392466c82231c65141e3d588850b12222c27484c30a0e224c6f085711002337441186ff0e121c2c34685111f5220b64168cad10b1162643c85071ed6224a283c4c30b12222c57d888f0a0e15c46fd4afb80d601a457bc4f30af235e2283c8850f5613ac43d806900ce01942de8f03069e089410f850708ea32ca2c4c4c30b120b942b885f50b4e050c8a3458989860b9443c85bb0bae1cfc30684951b7a1622570c22519cd2b4e02b913494db1bfc3848f9f0d021a340184a3d88aa3bda4fac32521ca08ba41bc5bd0b7e20da4c7c4d70f891886032862092c3157c2b282a72311245616682c9157d242671e85dd1c8d23c68ab87238e46162a082c10508c2015245ecdc720b22b4a024c04900f11c1e3838ed08e97150c74f46278d02096a008d1d900221d2a257c07d0106355a1b4c4af08420da210dc21b0255025620183e5086a189c04a4865810201f40418d6a8827018c2098f9690a3117422d8038908316f471b47cb93c60acc512404b8096080a3e3c1a309c91ed625e84ed0ae645423d9c5ef20f237e42fb47a1805a108c44c478d95ce2fbc8418d068eaf15ac27d823d0ac10c8e193823f0ead03d607a83228f17108c43241b3811206ca3b6c0dd00ba0a442098f70889302ec06784488eb713e427d85448ea70c9418d474780be01846ee474597ae13044cc47359daa3e1c73e4141828205247b145538b56154c25d47218bee38d42fc471d81020a2c7cc46f983ea3e6c88446cb83ea092a363c5cf20c91ace19789c7065e258c1938983059224dc0fa91090d121a0c3828f9f221a208c35989c88c63054431846b3865e0c9c4c1832b131e17bc27384eb13963aa42bc8561215e25d2352c23d09f607a234ec0d90d6919d62f385e915990ba61988f5d05d1199e2da8e50825317bc0944663834e05ca307c3310c1e1862330c331056a396a32fc5bf1a0d19464cb864d897e2f82321c5b3194519062bc903c8c6321041a2462d88460f62315c08504f90c4e7c78312812305e4048461986620c4a303c2c90c0707d488545a3a0260bfa2aecf510969155e2178c008a8b046c862452f8266336a207c2a5081d0536169814c879f0f3c8df4277864e09da293c4bd1bf9059601981648a4303343904091832a02421e2c40b0789147e29392128a3b035c8b545198076466a28bc07d228103a607491ac8a2b17244844165803e0592271c1211af9132e2db871c89730c947a744b189b2390a24bc2d11ecd11ce072904688df16cc2db8b0e869b03941a6405580aa1a9220cc05306ba0fd41bb4417854e156c82a42fb8b4e0bea20ac5b30e661bf438287390bae165427f440f82b215b486544018b5e169c2fc84b10d950a6614c8b1487fb11543c443f788aa204a1c4c21303d10a661fb83891642125c8a18299099e2c340dc8961097e43c44fa8ae1056a430c58d43f78712171c59043f38b8e125a1f7c48908c90f362448b670793042407f8464876f122c3c443a1897e055447443898532133c58683a114da0e2457083b7097e06fc4b043b785322c0c2de84cf21e238da1d0c299099e2c3458185bd21e216cc2eb87390dfa12f425f8af71e2625821c4cb030b7a0df62eb83658e861ab46c7434fa12a175a19ed0fb20e10a6624584e5085643e42fc85fb164216e42b88298867316d463a430d88aa01647e042fda32a111427242f383f24432178c08f09823bfc131424f89e613dc12742ef81023e9216fc5791ea90afe702907685730c1487a42a58ad2432a117c22f0bf10a860fa828c853f0c941a842998a5e1622146c5b722c509c60fc911284cb003c2d58fd084a707d44eb424b8592092a11ac51d1b7d08c62e684d30b0217d2117c3511c6a17da10cc3651e7d08462e685f8841f0754320823082031cb42cd84fe814b04040b8404f809e0292106c4fb001d081e45e850083bf15ac11f8327050906462db8f1482bb3a3472f82211a5505366e58e9b020e42cc17f41358b363c0a059c5bd182e16f4059911f15f504be75f8e95061e385a094d04507fd04363a991a881eb1d6c18d40b38b7a28f2036c08b0842428201fc4f30a6d00c616481f9234e08bc130817905bd00b62b5823f0ac9004e01c84fb048e003e1e9901a801b101c0ce86c0800b0f342b4903c8007000c8f780030166) (ReplayFast.packedGroup 6 0x18863108bee8a230f4c288480583722faa400ce6b09251fe65738faf151d1fc63838e4e8f9b1f9c78082988f930cbc05081aa8f7b1ef45754353865e0d4a3e1c2d904311ef60fc8a92829b04142e78dcb1ab6053426a81708a13142457545338cfe05c416b9066820b133c299401b803604120d9c01b03651eee00d88508f6f006c4fa405580360152390c01b0e41151600d85448a5f006c297422f803608ba036c01b00d91d7600d875c8f63006c7d347ab803645f23d2c01b21d11e7e00d90688f2b006c87742bb80360aea3c7c01b1c6906d600d81b48f1b006c6b6411d803604720fbc01b03ed1e1e00d8fa28f03006c86b477980361de23b5c01b21451d9600d904a8eb7006c41040d38036034a21cc01b087100e600d80388e8f006c77a4205899e0812398c0ff113119c6267888c8cbf41ac313c2a500490d0e27485c10fe10a0e1a1822b05560a0a310cae7223e28aa2efc33106890bf6267906505fa169c4b945d995220cc47488a2c8b1f465c2fb45678ad2468a2aacae7145645a45f645118ad21902190c321212d14365fc857917ed14261508a3088273ebc54643e98b7a2f6a1a9c56d01420a12190c6270e110c662b88da2862f13cc2bc85668607173476f42ef847e3b9c016429f811e316a10ec725226108161f490cb0aaa0c82100c32911e5004e00d83771fa205b4009400f840a003c1818455228e3d8c248847b0a1217ac5f78beb040201640298ae703be334c5474201840a003c1818455228e370c2848201166a173c167867101fe16c2100c00f060611548a38beb1ec612445f7847b0bd6163c10085d8840b003c1818455228e1882100c7390e761c04080400f86061794007848317da05ae2e384910bbe14447aa40ff80363fda007c303001e02ae22a84cf091646544b9907104021392007c30308aa18840558731001e12ea055c01b0606370c310875b08aa14242f780ab09760c5c2b240ab803614241818dc3053e18843ad812308aa0f5c2a290d71eb216c42e7853d061231e2007c01b0606370c310875b024614240b5816708aa17943989071005a135c1a985b105aa0b3c18c80ff0ace003c220865f0af202ac102853701a6087462f8c8318d631dc62d8c7b190203543a381990806073c14a825705dd0d4e00d83030e6241c426b8dc30eb6048c284816b02da17ac2d485cf0b9a17cc07f838d0636157c12282471dde02a478d80d30072321c6398c7b18be31fc06a8353053a066428684128e63006c1818dc3024614241eb854521ae091c18d47238b3a164c683470b8af222fa2fac4cf0be91a1e2b590628607179c5f085e70606171c5f485cd17ca01445f1465f8afe17da2a8cd8f229244c2288c5790a750c0e2f3830317d215442f385e517ce15e45f2857116ce179c14f8ba5166628a42cd82b50e4614422a8c5e706063d545f4430390ae164c2f3829f174a0d3c15a8a28853f006c28485e50bce471c2a8829f099e13542698be7060617dc2bf81c701a50c0e2a8829f099e0c0c2f385090b52173c2e6875316662f947778a290a7a082c639429f8bce0a7c5f043038036179c2f28be70a12471c89c82df1eaa0c0c5f28dbf14522ccc105853b18e50a7e2a8850909ae188414f83070cbd0a7e00d91c713ea0a7c2d490a3048a1d4a32fc59d0602197c23d8f6302221e3232fc509238e154426b84d9003607040a580d3190a2b0c29e46218bca2fb22a8c5090bf60c943c185e50bce417c2a88be70a671c7c83845098bd22b1c31085e90a6614245bd46218bd22dda299c5e70bd22dd42f584550a66207423d8b770c0b3f240d891e08a67179c2f48b75022231845bb45098bce17a45ba8483899e43e2173c5791bf50b9625f88e88303179c786417f81e2229a064c5d52126211205cc4ed14e501ae2df82c70222341a00dc01b05c901a62f38e3680cb05fc7168e69044a338a00dc1c5003500ae1108dd2805315cc8984027866238ec778401b8302009c182802b00361f343de80510f85006e014801b0302009c101802b060a032405c806900ca0b0429c874080cf1c043429127104500ae0138181060a00ac3e687bd0f6e16f457d8e0f0f9100ae24182b500d2009c2e8806b00ce46a42d685330ae2060418282e7104a00ac40342e780d2009c2e8806b00ce46a42d685330ae206041828afb05ce246488f890685cf162c392870118ca242c461802b8b7a0d3a013c027005620c4402801b0052080c01587b10906032405c82c1056a0b9c0fa889c85cf01a40338dcd20020b9c713443b8bce2cba063c2c70cbd009e0c086050c4206040a1814b1ec60dc40138787116624043e188db0982179c150881e804f18840c08143018e02e40e491470b5e10ec0a58f6306e2009c0b880c901720b0403486870d4e1c0488c87810a12206445787bd220e13042db8c6d0df91a1e2418d8f068e0d1415a83310f2a43643d2462183720b92302cf6b0611142624182b50f79124e19780a10ada0a1a233c0ad00e110ee21d8309030110ee172849310961fe43cf9111108e0d5e0fa82fb89d2456c280418183021eac06380b9091e188409081c8830301a403382f503020d5c40387ab092a06e43108111106e0bea1abc0670f5612540dc818100d210ec1ab870b05ea1fe21abc7650b7a019c62e8357099e354c405443b830216f43d584950372)) (q (ReplayFast.packedGroup 6 0x44c2471c97d097e2e2246dd0c716b1234646189b9097a2692461c4bf0982301a459c9bf09823032457c5b30e5a38dc38185950b7a16fc27f8b4691532c446058a991859229e2df89fc8beb17d42d5c4c10b5522960e3889d9586034a44cc5cd20c9224e4498929097a24b2449c4c1111f12fc519487f90fe26f2445c931098228da442cb3f098225ba21cc21109aa2b0c21c487f897e30b243cc5bd0b7e2d1a439ca3d1e8d14263a3848f0a121192436c5bf0b762d8242ccfa91b9e2c9242ac5e90bca285a2d2c5bb0b49212e4b684c1167920ee7608a34906f2ec4260898a906728e426089348b4b16f42df8b488abb16942ae45338e8a3d8a082c3250b9a12e408285f90bee069c2994821898212fc59d45f5936a12f44d145ab897e300a2aec5ab099e15742fa48198b7a16ec58042f78b9e0c0417b450d8a1a134c2fc47f9924a28240aa8a1e8f7b173c0b585f705520bfa3d5c4bf098230122ecc5cf0bb11de624785091ec51dde1b6811c882b17a420a475d8f8a10843a2416f82de1f123a2c45510b9069678289ee821b372c74d81a50219198610987468cab11542d8464d82aa3cf22a2c62108ca0dbc2a2462186ea1d1a27ac4f70b5613d42a284648b07071c069455584622b0c28645159ab610a4866450d83621452284c36d0a89120e21487aa88af160c2c080d2882b17945cd4413826600e21f4c3271d710dde356880086cf115c0508804862715ec869841f207906a616781a9034e47fc17f4123834a0bfa08dc5b5218100c626d85f8801f046c87e800f0246046c1b3803106ee13041f4831317a90fa60e2811a86ef267c4a985bf1f5e24ec7a1856b1c1e2672018c00f0246046c1b3803110660c4e7de8820806300c46ad84cf109612fc42c8be915ca3ef42094031838a2cd2007c11b0246003c2da87330e0a17b434686810e923e7c1b38313133e00c459c8aeb058e476c16d403195d622a42e790cd06021edc17e8b7b06562a4c3de803120ee1432189c123001e105217ec5cf060208ba0b5d1990bed048e08d836713322fd417e84bf0e8a2fac5f1810508aa133c33890710c0a2fcc1dd847b042233fc5f8411b86ce046c0918ba9001e2b5c1508a1a8247261425f8ba701562e9208dc62106ce048c717853b02360c4c15c85c706ee419459a816b0aa90dde1bb84bf107628a4572916905be2f9a1bbc95312ca249c8b482df13390c4e4cc84bf17d6120c5f1411b8c42048c717853b0572046c00783130b6a21fc2f687330d1a18341bb89e91ba2274c3858e51145d0dde15a900e8627003c5748a2d0b6e0ad48ae412382360d9c091831306ee0fa44198bef20d61fe21f4c4bf01562fa442c8ae520d6104a1bbcce906260d9c08d8621001e1cb47a68377001e14240078e3715ce16f41508a2686ef003c399860d06ee3a242e788511ab6419426983e909aa0c9c19f85158386034a1f4c86d15250dde1bb8b3917be2bac6e885c510322a4c2269063234215ac5fc4377801e2cc471b431382460bf425f8beb01562f8a17ecbf5001e0fa471b412386ce267c4cc89531f5e24ec4cb811b0c4241ac17e8367001e267c4cc8953132626547d785bd1276215471b411b8c420d9c08d8ba9130a0c4c71782b9165214ec0918ba68627046c5d3811b175a0d9c4c28621001e18145d18873174907862278654824716d45b6860521f22e8c5d284c3089e171470084eb1eaa15e45d5411b86ce18843bb8e2f057214ec18982b90b8e21e45bb8beb0c9a11546e18f630236048c6fb87791dca1d742a2837703c20eec7ea83d30a2a15c445e8bec8c9b1934442431386ce181443c8313106e221425f883b15ca198451448858b6a003c3a48f9f10fe0cc430c8f5b02aa28a243fc00f15760a844fc4837801e2b1c505883705410c4e3028b7917b62cdc5f190f9089e0cc425f815509860c4a43cc9771332254c4b28661124d1dde310877717de18841b38777132e21e45bb84bf17b22f842de8f63022242d45734879801e38dc2de8bd88eef18141b388790eee21fc25f8be915ca447c514487f8b6a003c39687490e763e7c43f8b7b17be2fa40aa844f074218642618d5b167121fe2da800f1bae38dc2cb85bd01662dcc5ee83a110f7130c10847778b6a18140078977133e1ddc4c989950b7a113c71b85d7097a1ce44c8868512a60b247d78fab0e5e24ec08884eb09d211944ce899b06ea15e43ab874690f318141b3800f13322fd45ed8be310e716f46a9460588aa1812436c00f0b6a1bf43928e370b7a2cc44288a8a90b312fc2608bd290ab41ac25e899090a3352c89846218922122c3108bea9097267c4a9911f124d14a62bc8528908f0dd401c483b92ca12fc599483792ee12fc5ba4833932e13045ea45298d7e3cfc2944831892214fa416c1790e7920960d985f6900f057c15d47b38b9e1eca402cf6308ca11640d545d989aa17e21b3c1b706cd115e7b1846508b2115c875880686cf06e42ec8805081e12441b391710b5e10dc8bf43679db20d9a410c7f917dd207e0b38367131e1a1c2a6481d9b9e07ac4004819801e119420a81111a9e2ce2405c45510d9176640282b922e206e422b88190bb22db45d48ad713a2092a2eccae70bb2202c5bb45d996f2176459b4819865e3c4c87c8623100d202e12586cb03f2274a402c1b90c422012403cad306ed) (ReplayFast.packedGroup 6 0x14aa132c22b02a20992295c4f3211217fc29543c983420f2222dc8350f7612da1ebc16708b60f5c25d48e389d2143c8398500903f46ec13f455f8ad2406c40f855e91873bac5f748af8b6a369a454c57d0bf522962f385e9171d22662f385e917110f461e8901a870b0e142798cbe87370e6c3c940919d6e388c74c8edb1b8202446c6484d99f63acc1ca8eae9043208466f475d9a4e1d7474548219ce60e5473b481f854e092207fc5610ac6022c07f481d903a443c66b82231c8d20767368ae11c611d2e66b8e59072a395212bce291ac2095c730439b8e96088c1cd474b9d1e1d2c75347c78f8e33941c98ce08f8f0e5c1cc8e828f4b339c74283951d0d1db62d28ee88ebb088c75b46bd807a00ec001468f9a163b3c1ca8ec6887308c421c87c71149197615185848c3b187425e84c1136518764d084bf180107ee0fd84c11215182e30584c1097a2502305c93d097e2a5a2a5c54b175e12fc4c343f796fa13044be439f8b7a2fec059415388aa3fba014c92f097e2912013c0270052054c013802916b903264108967097a25aa014c39f0052009c3058907073e009c064802907ee02ae1b880aa8c1706e406443f7967e221425e907b16a10e7e01480c9004e06e470785b90b7a25a483284bf0165032606480270c160dc4776412783d61f9a064c0270052212c0908b450b7a40d47b1847b170e2d62014c5e5115d009e2df8127019200a414c82c71a0e04441cf80270c3a2714630915907ee30d230ec2c70b7e341c0888faf12923184553916707ef12fc4574027804a009a1cfc02901920a6462082eb9f5e2aba013c5bf0bae1ce434286930e6e1a3c3a186ad004d049e0148bcb005203245438faf0531032601480c905d6049c30e417b8c3205ec85e41278b7e175c39c86930e020a641638d0702221cec1b8865d024e31848a38375073e0fdc25f817b0c322e321cfc5af064e44544ca4127824e003c6cc88d71729049e093836f073e46e2348c5bf0203175c39c87010e76040232ec5bf0bae1ce434289c5132624d230ec299179616fc2eb87390d0a264c51142eb85d616fc2eb87390d0a00a414c8d4f0222032463085bf0bae1ce4380873b0b66187446183f787ee22ba30ec9a5087626e21fbc10122b10bae0648029181a049c26089be824f16fc2eb87390e02431c2cd84ff1881032601485bf0cba175c39c87430d0a1ab4064881d053103260dc8029181a16fc32e85d70e721a1401482991a9e1e8c02282c702421cdc347873f0d7a1a444888f6307ee307c62088f708f6003c0938993019210bc30e82eb19251a462df85d70e721c0439d90c70202105440f91588cbb00a40dc8bc68bfb022404282848a97130425e89888a870cc4348439b9a0634342a18cec83f7255425e8958805316fc2eb87390b6600a40fd81b9132e0e6c4b98aff08fa124e1b8800e873716fc2eb87390d0a17946a7811118c238dc2fa8371001e11f4165c9ab097e305a0fdc1fb12da0dc44f441fb88f616fc2eb87390e0217940908f631c1e26a41b8875d1c6d00a62df89010bae1cfc30687390d0a17941cd85fd03f6431c16584930222353c534895d005212fc44c8b188927122c2df85d718c211942d388f3128a12fc55142cb83720e6a0fdc5fd0736122c2df89010bae1cec39c85e50b6606e40fd897312ba1cb425f906b0c0a2c220fdc5bf059616fc2eb87390d0a353c0888c6104a21cdc34785f520d6238c0fd833109250e6e480839b0a9616fc2eb87430d5a363c555454b8a960e6e2fe8b11120216fc1cd85d70e86177e35690e0873724042fe85e5073625dc2df85d706de1d0c3568dad137a12fc61685df17220e7e1ba87a485d71db41cf4127866a049c175439b8f4616fc2eb87390d0a353c02282c70e861ab439f860d0d7a1a4c2f2881d11520fdc0078c0b11da21142178c9307360e7c40f876d17223d7c30c45fd8b7e2e1a2a5c5bf0e0e4612176c331109907ee24585bf0bae1cdc34787390d261a142f282c70f46353c2a582ed0222011427784f118c207ec471865d0c32097407d85fc8a97353c2a58e4c93d316fc4e9ce0f1353274c60e496d8b7e175c39c89970b6626f44b9896d181526662e689650b61262e1e183ea920326a44f4898b0b7e26640888c611c1e2edc5d4890108fa0b2a4ccc5bf0bae1ce43428998931716fc4c549999c1e26624c5c5d70e720dc47078adf131625b45d849f585aa24624f4c1b91351274e23e800e935316fc4d48e3e93a3115485c87c493531c046e38bc2933f16fc2f28e36933726a425f8c149333353c56f49978b7e383a4cac7470b5e246611d91de804f373c013849320622462013c9e1004e285a4c9c1f51b9d182e55f8b59140213ac0fa918a892716fc6e7860b043e44820bfc49302fe0d4a4c8c2851b220a1a4c7c9d123a607cc52f49859d46431a4bbceb5218d25ce4ae91c315e5226644c8b0892db16dc8e141358b2604d24b2c5a920c91de66e1877885df0c9c17749538bca0a620b2c03502c912be03f84ae874317a41d041018b6a040219fc0cd067d1bde0cb86f6927715ac8de492788fa4702492c5b71c291f662f487d88f4b3fc43d24795a1ca1e5205cc5c1017124661988a7c921712fc577475d9222371c78447458e8a0f6c067906d0eb9241e4b784bf16a124064c584bf177523ce39f860d10ae))))) (q (q (q (ReplayFast.packedGroup 6 0x5ee30584c1021a05bc3028027158205bc863817b0bce17a45848ad112ca14b46c78a688c1705bc302895d0c1617d4321c6430b59182e0b7896f021a009c305897d02de431c0bd85e7136a25942968d8f1289182e2d985e906620d82302c605021a05bc5db85bd106e173c2ae806917751816086816f106e2edc56f8b2d058e16f471b8d070bce04446308bba8b5b05bc063888507a1144e167852c804714b449d85ad004600b227cc5d90afa433224bc455092e1de20bdc5b30d4e1aa44bb86fc82df05bc0bd8af1223e20ec080417b82de05ec27c8723059e144c7d785cf0bb2157486681010c16152e193812321b20cfc8cc8ef70a49144e14c85e50c0913e60b7817b021a1c8c4d3854b09f229842e785128e4705bc0bd8723223e24a42e7855d111e0402391cac90bd218162e7855d15da07ec42044f99f5e173c2ae8a950b7a13e22a5cad91f5e2a020b7c16f02f6040426084bd0a961814751911f125d181625e86048a9705ec2e7810d134e152c7518faf1285152e2ae80b30a96175a348c5e70bca3062302c6c70166383c46844f38b2e173c2d986c701660f0c6ed8f0e82df05ec0b7911f0202130425e883b0b9e1574496448789e61e7a0b7c17b02023a8c0fd85d90c0a133c243816e8abb15744b286548a270c0c47988190bad05ee0bd911f09ef040475181fb12e6014427b417b8a2627ec2df810d143a24a401385b30bae1ce434989eb1f5e410c4ea89a702f62832289c513020220ec26084bd124224b42df90430c8711548a545138202130448f41018b6604042ca8593218113e67d7860b00d22a5a27bcaf50982257a1e8c7230c850c5e2e68316871313dc1c4438589f20f42172c5e705c90d9e2da8f7686870cbc1b342bb8b6a0d0a0d4c5e9067104360db810d06561a440d482bb10760f64419838487b30cac8e482fc857706a43488d5b0986433408685d90d8e1dc43d0872923ba0f642d985970b7a02cc49583a1141d06a615d911f0d22043428981a906563a8c85b87df070b43342b8832b0709144e15d86911ab6130c86685d90d8e1ca428947a1865615ac4d68089003a207a289d11f0b6619d40fd8e370b2e16f40598acb0742255a15dc691219a15c4086832b0ee23ad40d482bb0b260e161c282ab10ce0bf215dce370bd22e420d4c5151ab643342e791b123923a6c1678dcb03520aec11b81b30cfe466407585130a4a1d023b8cd5b098643342ec86c70bea1ca444c85b31c6e165c2de80b317020e844d547299d36071c0d94691821a0cac0e2877110761e843488729106742dc42a469190760cac0a68691140a1794394c7291c6d1a4641d86908f4320ec50190c70bd2179450a89a714a91dc608681c50ee2447c0e28abf038a20cc3d087df130920ce2b7810c8f4304340e28771223e0434195814d038a1dc414c8997157d1dc675a87710ade105443c8e368ee30cac0a68eb51882179446d43d99c6e383c41942f19c1e0a620a6c23f04ee1e0a086c2f1021a1dc488f8faf13b504363d082f10d8e04340a683d91f5e182c4eb896710810f6617887a10d8e043488f814d83f619d409a814d13da16f41ec414d83e62104531410d8d8e43340a6857902191e8617881c50ee2447c41d8faf0d22273a3b8c9f11d46299c0f9813487b307ec03489ee85e3071417890cd1096293c2b88eb511420f642c987a10e0e1f621ecc5d31d6a15c445083d90a7215e420a8e3687b33ad43b883d8914329a456882b11365212e6ad90cd0b9e0c9474d91a51b950bc60e285b31096164c2df8b3f140625bc53a8a5d05620bc2425ca4f1622212c55543f782963d8a086c2cf021a05321ecc3f707b228523d0ca7b05620e121ecca7b03e231ac71b402d805a1e841ec4807847e0bbc67583e90846201a09ac135114238da2ccc5990e4a1a1481f49c59b8e28e2431c863220926fe158826285b30b641b5454b8a9623cc3054883865241e204ac0db0129211642290510ae2220a3dec5cf059e43343de816b02660a9c07a49b99b322fb20b6c16d02a526ce2f48384848f091c07a474584da261c66840cd9ab6145406684da8a6714cc7b1835d0e89049600f812503550e261688388935b43342ec81c70af9058e3c0811d0e8e00e423181629097175c39c8685206240fc425859d1c6d269e49d805303bd266657e847d15cd0fae26083ea92ef164c6ff4123824643623e5c9770f95159e042881d13310c5e2798567062d2686245919493333574740431789e60c5c2d849958112021405b80c3238903362e780cd02d50c5e1738369062d137626e85f89313107420d85fa930f09b4670821f19e925de15a89768b1f304461b83c3189515f62bf857d01a50c56166831483cf079c2c7497785622a224b9c4550aba26624b6c96d137612f44d3496d898212fc60448a78606009a394c5bd114d0e162d9872887070e0c1c2496b82aa26b24b4c44f22f1170e2e18b4d0b822da22e1c5c30b8a30a2338c67120c9259e2f385e914f12526158834e83ef07dc1ff493da2f61cb242ec9c90982304a067c85d07b644bc067906d096d238e1bc88e29217179c2f48b6e87db10bc1f649018bd217945d0424d849a17da26cc173034e17e20b0c4d902c123b62de85bb184522862ca88ae8abf139c2af46718b4e40bc7e442658c32099477845ff899e2284338452b8b9a) (q (ReplayFast.packedGroup 6 0x201a00ec01d042900be321802e842b1154391917e81eb1d2c66a83990726334200ec01d0aa903166548dae818733241c98cc2818338641cb8e20805f28841588a84803b031422a85a7003a3ca42fc401d8ebe0c142d3844b003a00bc101848910321d7c0618f1d01820f347b5800f018a16bc10c8089062e116422a844d042a06e42b390f9003a00bc10180c3042a0304044808709863cac3e380f50eea1d8c1c98399197233bc6618d0f1996083a3b1c01d005e080c4ca87690ec51dd641587ff10e221ac8b487a88ed3021c425883a8ec71dd43c2876920061d8a425c3a102aa319a41dc80f11b2069412548338462176444e481f899e4654272907106ba06c46d8857d0bf520660758f1e900f1af403847f180c6020c2058f988fbf263c8e98adf03e22a123e1c2351ea91ef617580268f43021404583fe8f3f0dd4243438598762d5c1058a4c829b0c9c1c2814c887f13ac21f8d230dd91de60f587d88ee31f0c79f471d9fb64202136c0d90e39089631e86b108ea10448eb8478805700ac112826d043e261c2368cb284db33442368cb0844b09b411282231b911c8e0d190f880571c8c2368dcd005632d2397c0d11fad1ca61c98cf88e47261c72044fd85a613f2321c2b505662772320c23b071118ae2468f608c43176436387bc814b28f405291468c1713041b88c108c130f4c77245ff8b7a2bfa2d6c5391c95157e15e855e8b0711348a5455f8a7e392a295c3711ef513de26183a087bf0a640fa83de834b069478281f314c90f7e14c81f913c10dae1b583de8827145426d8d5a87f707e4471411d86de0dd408e42f7859e144c19383fb02d5078e16885cf03c60bda17cc56d04ea008a09fc5d10f0e04fc17c821308250c4e189852889bb173c26e4125813a0492266d0f7099a034a279c0890c55120e24181b9018d120e06383e305d605dc2e983090906094419780a102420dc40c782c30a7e37c46bd8dab213603e431c8096890707fc17585d306120dc429f87f0886f0cb421b83fb0bf2120c2fb4427884a109c2fd4385900e0c8a175c1b7018d099601b8c58848f15f41f441fd83fe0432093c5690afa46da063c06b03fa009c27b826505d60e142df85d7018e3ebc3d1811103d6027c2798101097e049c3f29147036216bc22c82470c4113ce39c87010ad217fc1e9864122322ab2009c36f08aa0dd40094385858e16fc2da85d71f5e1e8c39c81eb0e02027c1c289410bce24fc227872f09d20c0c4a343858ad20f4c3209119128d0bae1c2826509ee16fc0fe802700d6175c0638737022214ac27982ed020217ac25f897b114e451c5c5844d05d513ce2df81fd121638dc25f88a709e514ae2b485ff07a6190429582ed00a22e4a295c05117890e160fe84f7070a229c176852a870b07f445383848a5701444bf438580a22632132c4f70b7e07f42eb87430d5a01ac013856904ca0e142958583097e2b6c831855e8b0716fc2eb87430d5a1ce42da81350dfa07ac2f3809f15b6157e6c78a648a571ce438085690bfe0f4c320911916250e1613284f70b7e07f42eb87430d5a01ac013856912a2418c6c78938859b0144589426583fa13dc013806b059a16fc13286751c6e12fc56682ed15b509962df85d70e721a4c2ff8acf04ca2b72166c4f70b7e07f4013806b12a2253c2eb87390d26099445382cc813f0c9c11f81df013e0e143ca44f783fa13dc2958101097e229c0288b528a5707f403580270ad217fc1e9864100a22d6a27bc1fd114e01444b844f380a22ef2175c4e912490b9e2bc852a83fb01ac7de81fd132e0b9c0fe806b1f5e0dc4007892714e10b9e55e8e0f03fb01ac7de81fd09e60bac7d7806b0ad2417c27b83d305ce190438285a51ca513de093810089e707f403582990ad2417c0358abd0bae1ce438082e71e6613ca173c45507a63b94019855f09fd07f627b81fd1f5e447c4f041fd80d615a482f85ff1e8207f47d7896705ce16943f38e3700a2182425f8aa489ef0a64035856920be3d042ff81fd05ce2af42eb84f70e710b9e1738ac30462157626a858289ef19d455e8e37059a12fc0288b0a859b19d42da894f129a25644af8957059a25a2279c5b50dfa2d0433a81f912cd0a7e11b80d282df15c445f4127954212fc4a1406b89ee00fe093802382de008c605816f007e17d42ae816f007e17d422a802315e62cfc0359146807f05bc0118af307a204445fe8c610b7a01a4601402382de008c75a84f30b7a38dc2f28c4102de008c75a84f30b7a38dc2f38c2d02de008c75a85ad16220f4408884f30b7a38dc2f489bd1ec6173c2e98b91091e0b3c2898655155622ec01f829e8c0b23b471b45ad82de008c2d686050bce30b2302c16f10f23ad471b45ad82de008c0868eb5004e16b443c86050b3a17a42eb87390d0a0b6c5c889a70e0d18162d9872d1dd23d347618b588b5b05bc0118b1089e705bc60e802382de008c30285ad0046182c42084f28c1705bc2ae915889e705bc2d98c250bca1d2471b87150b2a13ca2d6c02302de16b4302c55d0be916b60b78605004616b42de85d71c6e179c2e7855d1132144c4798aa28abb173c2ae45ad918e05ee0e184f880471814305817b021a05bc013887909821c8c86385d70b5a179c08886431132008c8a38aa30b4e23ca321c64302f51c8e0b78e370b5a179c0888c6116a1) (ReplayFast.packedGroup 6 0x118c73c800d06e211841da83a519be39cc05b8d611026013a05bc0b708da04da05bc51d0c2e1b8c24040b18836111a02ec39708da46cc28e403b8546108c7f640178812101c73f878f1cf5003607580e51ac2017473d803b01620a140068e73002e39d201dc0f31cee017473d840701ca358407580f11cca39c4147803a80bb02dc05f80bd0ed6399405d87651ac203ac66f805d0b5216bc12280f31cee1474308866f03220f8c1f28e7506ba1d7c8978e070a82035439e81791b2e040c02b803900aa0794714907d1cc1035602e80bd016e094412c82551c5239840ed80590f02092201dccdf007601f402e824501aa3b1466781db2101017602e80e51ac1065e79f80ed874a39f202ec0ed016e02fc02e80bd0ed639940758cdf032309147df825104b209547148e6100b23f12083c4031ce903b605b80bf00ba02f43b58e6501e639dc07683e300ba03cc73b83e51cea0da47a8921080bb03cc73b8e7b080e091402e8e7301ca358407580f119be399401d80171cea0f940068095055a1f7200bc0eb19be00ec0788e65032203cc73b8407048a035400b84350fba1b54667861f0da2094412a81d2802f03c473280eb19be03cc73b8407048a02fc1f182e51cc20d7486783db0a82005c1418672802f0954145835d00c608cc83e81cb002e38a43d8845d061e09b40cb819b1c0e041c6ea430f9f2a18541bd831108ea0ecc09bc1371ba90b961f1835d0f15064673f819101e23992141c6150a39064607985871ced03b62c38e7e80bb39ec141805d1cea03b46b080e705ca3992076ce7b050603b40758cde81db017473a80b101e639dc203824501aa03b4308861b0dea1b6421a83e309923c62076c2450a3901760798e77080e091418786d70c2a017473280e701da06446b043119d9a1462187c24501e639dc06a843507ca35840738e6500bb0a4402e428381e639dc1428d6101ce0a0a172c0f31cee161c73f869f1cf90a160798e771cf6101c12280d5017e01f41428dd500be066c36086330da61bec21a83e307ca39d478c849b098e11ac8248e78850b03cc73b80bf017a02dc90a82839cca161c02ece7f021e39f2006ccdf00ba01f40798e77080e091406a83e5086a1b4c0068e70848b03cc73b80bf0722091473c83931fd639ca122c391106239f2102cfc51cc1010e7df804304a2095471481d3882e39820c8c51d19bd063e3ea8d10830f0ac40f983208303063c1158d8a82bb447c50940c58b96378a055c15d0b321d0202dc0c5195500660c38b9f00b60c9c00c89c9163e16dc0558c3b0bce12fc2f8906b216e30a46098c4d189210ec3a4844f09d61c5426587b316d102ae0c080ab122e207c622418189163112055c05b030e41ac5cf405b8032016c0558c4480b7296455b8785179e3ee455b8b1f0b6e1a9c342903f0b3a1bf200ccc45163e081461d85e70b6e061c5cf83291852113c0c080191a52356c0a884c311d100660c8820518760604614844f0f0a2f3c0c38b9f065205dc48986c9122e2da42e1833500b60c6c0e98283048a006426188a90eb50a0e0c38025173d074e0c38b9f047e31348d08c488303061c5cf8329097a1f1c141405b83221e145e78b69066a170c1028c3b1852113c0c38b9f065205dc48986c90b5217c42fc84c3003212f4141856d1825006616385e70b6e016c2f687491eae06041ac868d0dd20b6c25381d3008a0062102c18710162e7a0c8c785179e16dc142819118760d840c38b9f0bca081462641918bce1e145e7828503220ad452c4285850a0a0e0c38b9f05ca0a0c60942e5830e189c5cf4285830e2e7c19483110f8d0a0e25e880b1875061e3c28bcf163e061c1428b6906620b94622828318260c3c188c4bd20f630ea187c5b70bd20d82172cc4513921e145e7828516d202ac187861902a2055461d84cf0f8902ae4e4885d097e02ac61d4285850a272418884bf05ca3112188cb1f0bd2168a142c1871e26304c1428c45097a0b963638c3a850b1e145e78b1f0b6e17a41b085e9050a31346098b1f0b6e1d2437485cf188a18243b485f885070b940888fab0d061a147cf86a705060c42172c0a1065e18c40c74285850a1c7c58f82c90bd2272417287e9061e415c0a881551876228c7ab86cd02f2115425d8fd107760fac609430f963e16dc2f48ff2850b0a1438f89c905cb31142e78b1f0d8e17e46148c3b0986113c25f81550f52129a142c22b030e15ac58f8917061e1fa4172832f0fb207ac6228285013213e2172c5cf188a272458f85b70c1217e461d8c290986113c17247e98e3e272425f8c450c1230ea38fcd25030f2c7c3c28bcf156e31240c38fa90d1218341598d9d10a22da2304c785179e0cc43638b6885df1154304427785de09dc38f47c79dfa304a3d4cf530fd11e9622784ca8f0b07146224775a06207c4344867d137d1da62618c3b0a4e30a22d1cc49054229622b1c5a30ac51d8e7438eb304463482015c02b10391d7e2598fca8e972b741598a668b1316ec2c48dd68e5f020480a466b8f8e1e92321c64313ed197619282cf239a0bf2321c64323263d2c537464394ae464c55a45a18b6617b47228e368b331cbc32e43958562082c3359030805b0994016421d84e2087218bc9490b3244f210cc2b10431096e0fa91250cf63d34381903f0b42208a10cc1f104b63fd48294215872a))) (q (q (ReplayFast.packedGroup 6 0x15d4285862f1c52011430081d10092128c703404f83460034029404980c6002c73a80830012365c07c8355008a18040d186c3078a126c0068e7103320124027805383921cac26f8e77072639e2027c0091b2e01147bc861f02ee062408b8d6103da025a024c34106760c2c0db817280773754004803b1b2d010e0048d970d6e3cec01dd1ab1ce100566ea8e73001639d40048d9719be00f401d8043002a23ea021c03b0012365c66f803d0002375407c800b1cea39cc1aa840b00c6020c1c88821072e39e473e82af1cfe3c8c73d819b08f23fec31f864703961b0c35d83c7070215043c985750d6a037406b8e651ac2099c84e403b99be00046ea8e7308ea11b473d8e7900760e4479188208077137c0d180091b2e00f40058e751ce60d54205803b1cee037c03886110d621abc8b683c500860f1a01dce73001639d4795803b09360fe41e28d6105061b12021c5730936451473f403b89be003405840158d6e1aec79d861b08ce438a000cdd5000239dc1f18e73001a00546b0803b19be0ec40248e7b0336010a024c4e10885010e01d8cdf029239e423683b10012365c0058e750816018c00690e31f1639f48198e65088a189420e8e7e8077002c73a804300ba39e200acdd5000239dc1f1800b1cea39cc20580091b2e03a40c48e07032600ec73280ef19be00f406e80151cf2010e1d69028802b0e5c2368071002a184201dc0e900a60a04813400187c600246cb80f9001639d4739835500c6020c00683e51ac2014c23980a7069a05dc70381930076037c0708cdf1cca052413382731cf23984714846d0002073c7fd403b832600246cb80f91ce6002c73a803b0c7e3e2c32587f102b60a242508e7b03461d942148e7f05220a5c73282671cc100ee0c9842b0012365c0058e751ce6102c031808321c611b473c814919be208401e80710206184200bc087001a0a24069841d1cfe0a74738400b802e00246cb80431ac2022c739803b1cee002c06d81791c0e052466f8821100e184409e8dd5044a04c473d4043802e123c20c40179cf2010c004840d1cee041c00b404380f239ec0278e070086358473c83bb00ae39dc05b8e7301d205dc0244079808635841fa836900eb0024232404f808635840278e7b084212cc868406d8afa1cc2027c0431ac206240218d610776013c73b805707ea038a02bccdf01be01e2021ce790012365c0368cdf014639cc1cb851d00ae381c0bc80750086002a02bc06d0776035473d84b31e560eec03680d51cf6337c73c80a31ce60e5c06b8e77001605dc47a805681470eec03680d51cf6337c00480a31c0e03f4005817711ea053a051c3630012365c0bc80b5014501b6036800d23d901b673c80091ce6103473b83931ce639e473b80db0272015e6ea846d080a00246cb800d00ae39ec0368289002206647384057880a066c02b40d599be035c03c40b780120fc409040799cf239d40048d9719be00f401d8e77073201c430b86e300f239d420f81371ce501e673c803b1cee337c1cc84070012365c01e80710c361b6421a83e31ec6433a01dc00d021639f2005c00b1cca046466f807900b200246cb80b701f6381c07c8dd500761cf4128812a8077337c02c80871cee0e44410839906b639e41c582c308be14ba005c11901aa0944005839110420d6c7ee8f3e8017046466f807900b200246cb80b701f6381c04380f91baa002c07b8e7701b6010400680f30a3a0f8c1f286151cea0d743c6875f03b239ec7308407007639fc738819d0e5d046603c800d1ff239f203cce7d00f2003478f407980f2035666f80091b2e02dc07c8dd51cee1cf41cc813d1cf102de73b80091b2e010405b8e7901aa041c08c8cdf0c6e1472095c255040901e6128808d001a01e484f8256823300348f6811882433d8c78c41199cee02dc73c80d5020e00246cb80411ce604841f181190c761b9c0958e7b026f11a4240412b8282461a090ce7701b600246cb80412205041e1c980b51ce5035673b80db0012365c0208e7507ca440a05bce7701b600246cb80410292337c05b8e750c72423205bc14919be39dc06d80091b2e0104046808b1ce618dc10a40a38012365c020851d01e60f8c78c875f093601d4703408b87463cba03cccdf1c523994667824080eb00246cb817901f61844324815b032a39c202bc0f90319013e004840c809300246cb80fb082211a437b804389363c5a004c0431cee002473984631cf203bc66f839701a9010e0048e7308c639e41c98121001a010c66f80490dae18543708e7d0a3a12146b085d3009e0dc429f404988c639e41c98107016e3582021ce7308c639e41c98017801e0ed473e400988c639e40048cdf074e005c73b8049001d005e0048cdf06b60eaa004c009070e39da004c0091ac20d6c00b83e51cea107c0cb401788c639e41cc851d0c361b64309861f01ae10d420484031cfe39d40458043002e3992004c4631cf2048400680a3009e03a41fa83e31cee39d4201805719be037c1cc81070dae1b5430a86c3232201c403a8e2900123e4c13483c71e16043c1cd405780ae00341d38078820f04840748e77001a013c2318e7901be0e641f183f5020e10d2081c1930c7a19243608f8321160cdc73840f38a3a035c80e40e58852034a00ac6b10c7a0dec00a812a809300341cc804919bd03560078e7d0722) (ReplayFast.packedGroup 6 0x1c0439d8087162216d405a8b13005e205c04b872d1e66144406a40978bb61ce4380809701ab371c14c40978a220cbc2bc80970e161e7c3ab81250e8d024e58885b5016a2c4c01788170126165427585d705321ce42bc85110e161d5c58380530a0e04744ad409396220dc404940b7962202dc2418b16816f00bc2b6906300a602d458982df05322b7455f8b111b8e1c244f886ad0a8502d605a8b1700a22c4205acb1115ba27c4058c2b5015f456c88c40ad8b8e0bda043c02f0bd2254c2898052805f00bc3a58a67015e2c4c0438b1713e2456c6888b10805f27c40588ae7005e08240578b1314ce0ac45888707031d00be0438b17005e18ac55f402f815a02bc0178b12816307fc3838391015e299c15880b10a76392a058c391015e021c58b80ad016214ec87f40b1872202bc68491d1072202bc29d91d4815f021c58b80b50a6a2b9c05880ae816b021c58b85e1060e02d2057cb110e96021c58b82bd0e0e07fc05a8909001a02ba05ac74b057a1c1c0ff8e4a8163021c58b85c90e9902be4f88a6716221c1c11486690e02214a056c087060e2c5a053d1570e1e1c9c89e40a385722c5a043cb11059a2c4404382eb15ba120c57887bd0a822afc2df8a670a0a204440a874b223a29dc1a78333066a10b421886a2810f174c5888a6713e2001c043806f0532061c02940978af21afa045c08b0bad021e0438ea91625021e5888b170e0e38aa03cc0790ae23d5404340939332114427f4087962e021c045c5bd15f9021e2a082f080f313ac4f882b51b8a162a03ac07103f20acc13185b700ea0b840be917480eb1a148b940718cfa1aac6c7406f864a43942e685f7042215e425c81a70382115a031c67f05b9017e6d485dd1b7101760fa82b50452019c334405397222b3c0298b231426015e0fa90f31325014e02982b9172d014e567815d1721013e6308671099e3894258804f09ca46542fd857d0679013e0a28c60809307d45264043a2562d7a01ec65d05d500ee1678122806b29744f289cf03f2280a017c20b0001005e19780a103020d4a00ac2b50542456c2cd8822801b0e6434a400b83ea0a842ce910c801315cc15a88f0800f0af40ff800d002a00240058faf002e38f418482e30abe0e447258e2b0a06426462986950e120e941da85bd081219b47208ccd13da0dfc06f82270d721aec14d8f750c36001a00bc2b30562279a00ac00d0016002400a8017223e299a00bc1ff0012002c00680151c56005c18487e714be29ac15a855f0372125c49c8a65097e04d200bc1ff0012002c0068015057a38f415a87e714bd00563f389cc801b005c0ff80090e0e1f7c00682b3056a0af4740800b19d200bc39c8701002a120c1b7837506e201446e384ff0a7e277c1ef84e70ba2121c330903a802b00544ea402f8bae16f44eb40158e7610ec40f81a4801b00340058009002a3ebc129400d801216f4006401789161c1a00ac9ed03e6298a006c009001642642eb87430d5a0032005c00903fe0af4017800b002a14e429f850500760c241718017028604ec0a38d931b9a333401e846d006900f607c803d07223e4479d861700e202b405790a704360ea472040178012005400b853e807700bc15e81ff1c7a005e38381ff0372005a01ac3a51c81005e1b88022802b0af40178ea506120b8c0ff8e4b0fbe00241a386a90d56050c09d81470e7618346d28de519fa175c02280f90b7a04b479d8617002a277403780df1de5005615e802f1d4a04ec6f28309001207fc72587df05c6051c67e83470d521cec2eb85bd0286369407c812d1d5606647c5805f0d56183454e81f10aa23bcc40d80df1ffd002e01780090bb61d0c356800b001b0d1c3ef400b805e07fc15e855f091e391a004c2bd03fe1f2c321855f0b5a33a4004800d0f960af46348015002e31a4146800b15c5005e53782a113c5005600a87f70aa900563e582bd1c7a0c2417183910a0a00545128ae304e2005c33487251f0208a42c6861101be33cc8914015802a1f442aa4015892a391c17183910a0a005425f84850dca3dd400b8497161d005e138825b0cd211dc1134015802a06e44b1401584e245ca006c7cb03fe190c15e855f001233a455a8bcd0016182c0dc89c6801731a48ba4009857a07fc3e586431c7a157c18485ad00160024621400b892e14aa004c2bd03fe1f2c3218c69051a2c5a000c00901da0002004c00106b63cfc81c8f6d000210946fd4001800204f400081a100ea3a4c08440019ce6375400a800108da052473c4001802a00040048d971baa03e40058e751ce60d5420580630106010c47d803b0c7e1b0c30f83c5078e15040068e7b0942381c00b817703123584020809301b2025c3008e6504a2072c116909d1cc1005e0cf819b0012365c07c800b1cea102c04181491cf20e4c73b8e7d206603a400b8e650d3a3582006ce73001639d46ea8001008600ec31f86c3078a126c32286a10c3e192c47d800d034601240d98e6100a6013c73880571c0e05c4331801f006a0c943ca4057852a0d040c9901680a705dc02b80531c0d015e0bb80091b2e021c0c4878f1ac2399402080d90125014e0d1800d036639840048d9701f2404473840499ce6002c73a8355081637540008043070200ec31f86c3078e13b41e286450d4223ec1c880150012365c07c8063010600346378c711cfe)) (q (ReplayFast.packedGroup 6 0x2d9c41e40c580f6171c031802d00fe020c03e80a920c617e426180c50de612a43be880d10c2097434c865903050316054807b20c600b4090807f0cb61a6c09c80c504ba18645b387fa818b01fc03e81830edd018e0318097809e021a031c07b009e018c08f811d00fe01f40298327018a1a2c32c80971dfa167c0c240c5812e353a031c11d00f600b402785c700a6210c1938d2920f20b3c2898d5b00c608dc2fb80c50a4605aa08fc02d009e1dfa08ec07b009e021c09280978222025a068c4c10e9101ee03d804f11f901ee016879100fe01f447284bf030600b43c884bf00fe020c32986e9025500b6016811f0cee1ba408e88e51f3e04b443a807b0fea048444a80d1097a197c45c40d18bce01fc04180d10b2212aa08ec04f0239047e016807b0fea0484481889480f70474027802d00f622e4041807d11ca047c25e86570ddd01ee098802d023a048444a80a1121a01ec472811f0dda1bbc381871b0c1a413c48d81df03d61f3c83b917702de1b2203dc0a100f6059c0de84af0a2e06b41e5829e826300b443a802d023a04b434c86f1023e013c472411f805a01fc04188d3089e12ac25e8f131171047601688fc81a301f404088b0805b06e401688d501a2103c45684bd0152432a016c0d102ce00b40ac83d7065201ec2e385f10aa6047432a40d1a1f2047c068802d0b8e01fc04081311eaa05140a083051c19051628b854f204d050616c851707ea44ba098c5c7049a156c7aa411f81a215dc87c40d1805a034403f808301023d5408f8e111e0e409a08fd0f90c4645c2068c5c7010601f40408d6b095e093487c8f550c463c1c2ac8960805b43e4016811f026201fc03e808101a2069c2578d511a323d52068c11f005a04c48a985c7095e05d48428623006616c426d807d010602046b580d10852109412781410d9100b6207811f026205141ee81df07d23d4401641458262047c8c184ae8283361c10b8d64823f04c403d807f00fa02040a0816704021a1c2578d51047608dc2078165036a047c1ea8f38828304c419784550b8e42dc0f3851710ca15dc2fc4131865e02840988141216e054a0a0c13101420cbc03f808301023c4485b826f07ba384209cc85b04ba200a098c18b01420cbc2f8826f02621064220808301023a5c456842f113504c624680a91ec622b425e88d48247138487c407180e2240a090c12107e604e43fa8141123604c403f905f104e21d409191a6827304c47a1412b825612aa098c141123604c43c885ef104e02a426088b91dfa1fd409c890c8283209c09887910ade1fd40a085f1064a21d412e81238d2e19f40914141815215a426088b8827301f4040904f1196098209bc2611d3a19ea098c1bf024104b612e88268257113c4694125916a0972091c07d010209844864121a1fa23f2073cd25018d02762e9800680db08fc2b583290c6a077c29685fd01ce027416b875100d90476569878082333ebc04341178ef2008a021c043010d00de01b8202821703d4335821f04422074394874482133f1c1434037806e15ac27d823d0211040e88a8103007104262b0862d0ac9041e16d808681cb068c072410383b607648ef40fd81fa401a080d0a51a1209fa07ec425201614d479640fb90c6374206bcd0906a1028e19c8018811b439c14c4055811a0714051805501ae233c33388c681af028c046804f0d22023401385cf0bf2130c02780a300aa16cc71b874f0b2e16ec05986f1094e035c0e1883281af18845c181b912d5028e013808d00aa210402785e70bca477447085550c41023604687bd014631042f285bd00aa38da051c08d00aa2d144cf8c1e811b0234088805507a2021a046c055014607ac04680d68147021c23d8f63225201542d0408d86e2023423d8f6322520154011815923920dcc3bb864102021812046c08d08f63d8c8948055010e03ec051802281f701541b880d79372199c4d4408d88f63d8c8948055011a210408080d715fe28fc0f88a9c811b11ec3c484591ec644a402a85b30f920cbc402808d0e66210408086cd184a305c4c58bfc81af16842ff8e3680ab01540dc80fd01ae03ec2de847d0bae1ce43808103020e425c0f584930045041e46883711339040e23e84bf1d6223441b88be681f703f406b80fb020612fc0598e0e820703f44ab911f125503f606b82cb01ae11f424985f481f726bc25f8c1881af013c02ac0fb00aa18744cd847d06e2194202ac0fb08f63d8c08880551372021c46e89a880ab11547b18dc306e20db406b88b3004605b475a80550b72383a07dc47b07fa03ec4dc80fd073e274a07ec0fb010e26e4327800f1b8e1f9c7d7847d036e1c240f58a9b06ee2ed207dc37112220e7c7078f0881f324c449181a91265019640e8745005611fc36e86b111f6019207bc51b200e3782079c2a31ea900c62e3803081db3ea402940e1a12e0a6206cd04101c2036464b40e38b923da206fc1f905f5035e1b88532816f179419c40a383d61682002c5290af60012044c0890acd025e2488f628127377c5af408b8c1a1b3438284ff09ce2112043c087005e01e4195881705f9021e588807905d643f458b4079810e0a6456e80791621021e04380931d46025c02980a3162e16cc85e87390115028e05a82df1625025e05a8b130e1600ba049cd25005d021e05b80a3016e024c23d85db0e72) (ReplayFast.packedGroup 6 0xdbc85d82df0f8603dc27a8d9f0b0200c41f080bb08923edc1ff804d04f2042c52240a38b8e1d345dc400d8076171c15c874d057a003450f8b2b150637445938688801b06942e3874d015e12440ff8e47001200348ad910513b100ee0048391092238bc01d853a807f456c281403b901e1554043400b804e173c2ec82cf21b6433401d8ef70a4a1882004c0b70012002c056800f01460dc406b81b9007d035e06b889922b2144c5a887a303d6027c036802281af035c5c48371037217d408b40d7864e3bf419388d90166035c85b802681af0c9c83c8d5b1c6e08dc269875b0be9028e61680ad223e2912005c0ad0656028c0f5832b0015028e3d187e711b20bf45a8400b9dfa0432004c0b7001600245f480d701460dc40df896c814715bc85488e7091e30dc21c80a281af0cac77e8009015a15bc8548c3d08de3dec3968703186e3194526406380c609da005c00917d202dc05680df149a15ac61b800b01ae17c2005c00b0542006438588a481bf00240568c3d186e2f045268c650bbe1c2206bc32f06e225b2067c5bf06f902de05b8009000d02de0568009001e02c60588aa9149a30dc158825b045609c4334905b041202dc5ab838522d230f42bc838315ed02de12d822b1d362e3c164821911d630f47548018816302c40d287e68163291c55181f1062e1e8c2b890cd16a102b600480ad161e27bc56d82b501663f0c2eb40ad961e02b41758b08815b14546ad81c5035e136a004c00f00123dac5858b09091a27bc46480b115b5002624688c91ed6002415580af015a291c52482b913fe0b1c88681eb019e0c9c31a8efd1496035c05b40cf9ed6292452384e914220dc406780d7912606e48c040cf8bd2046a056c2b5177a2eec47582c9058e02b2057d13f226e2a0a004cf6b001202bc8ad80cf154a30cc0f88502819f456c7b58009015e36ec551839505722d42057c0cf13b100267b58009148e02bc5244009891a23247b5800918662ef40fa801522b6425c61c8d25136e0dc43d54009891a23241ab8bbb05722d44174800917121a1c61a40ad96de02b459540cf948e037c524405d89322322006c2b503ea003402e40c584aa096471c40a981d60132025c1090095029e14c81f51895026622983b9001d024661e89cb17420784615408380fa01ea040c4d722c217ea03fc07f1f7a04342e3807b0b9a16a42d385f1216e09ec13582750a72341413280550ea606dc067814b1df6024203fc07f009e171c03d85cd010201540ff85390e0e052c72e40819e8207f203fc04f0b8e01ec2e6801900fe3d0467481ff0c8614e46358081127a310a040c5c70b4e138c765407f8b9a171c00c804f0b9e0204529807f01062b140538a6e81072ac41ca8b5e81030064040857300fd02062b98a5a80ff2dac14c8395157101f60a183f680f701ec2e685cf01ae171c29c9155027a0f2203dc07b0b9a173c06b800106a2171c03e8b65140e2b140fa85f10a72463c727407d809e173c2e682eb00f901ee0e285cd0b9e035c00083510556171c2dc807b098617ec2b8834f012501f661f8a4f04162d6203dc5cd0b9e035c2e7807d05d6173403d8c3e80fb171c2e6801900f7171c2e6853900f63b4c2138f2880f7171c2e685391da617cc39a4071864a0bf2031c32d029a00f611f878307d2026418f81a70af9005e0888016805b01c4016803d0e72175c2dd83030d9100f603e807100c6144c01e802d018a175a031c03d0d2600b42eb85bd1012097442f403d80fa01ec03187fd00c601fc349803d0c321fec2e7873f0c1a1e6c42b917680fb018c33c803d00fa020483a87d280c7020c349802d01521f9c03140a98d260974041806303ea1e9a041c07b007a00b41a0809c80f71a1c038c11f005a01ec038904e80f700b401e8341004e01fc04188f7009e01ec46f87390dd623340548d5a80e31c6439d8070823f01ec3a186ad007a43843df411d8bca1bf2062c11d005900f601680c5007a04762df85bd107100f6016803d0bad0316016803d00e23aa42eb85bb0d91018e40d825d10d100f639c80c5005a00f41758063023a094444b8f42823b1c5c45b4063805a0bac3f7802d05d61ce433c807d0102097c15887be807b00b439c8679018a01f4040811d007a3ebc031879a807b031439c811d0d261c5c827803d0cba15bc14c825d10dd00f6016803d0fae09743e9411d8e721a4c40d825d0cba21a2062c803018a1f6c03e8081023a1ce433c8d76818b047439c87170d26031409c85131122413c443411d805a175c2de887c818b200c417811d0fb60314443411d805a20bc2df80270bae1ce434986870271031603e8081026d01ee016807180aa176a031c2b104bd00b601681210f5a00b4090880300e220bc03187db00fa1dd2038c2b900f500b603180710fa6018c03887eb00e200b40318797009e1f8c2f384bf05421fba016c07b024200b43b980630ec201fc041807d010241d433b86e9023e1df42e385f90ef602a6261906e80c700b4062877f018a018c46a84bf01520314043807f0106230422784ab0de61a6c12e906300a50316031802d018a047440684bf0ecd047603d85c7018a17e42618063005a0474092832720d642dc46885f5209e13ac38c87031046224a092c76f097e218208ec07b024201fc041825d024a1a6408886f107de113425688810c1e)))) (q (q (q (ReplayFast.packedGroup 6 0x2cc03a8aa90ad603b44b68c090e66022c00440ed81d6014405880bb11ce008205dc0b901d6014405d8b57058e239c4dd80b3016242a461e848b186e01d42758aa918361714070896d0a8a03b408889f51a9e2e3c34283310d4e0d12076d147089a0d9a070d12b0b064682067c0ff000d02ee02880eb11ce02e405880bb038600844198621187a293461b8607171d02ee02880eb149a002402880eb181210bc4b680b90b6e02cc15a8e6f1f661c942ce90a9114a1a1481f8513155102e602880b100622c3a059c0bb00a203ac5e040518172031c05b873900a2008c0f5911303f604d2028c0bb0ba6001c05880b30172031c05b8739019e09c43f381eb01c21c040288dc7004201f461c40e18fca13cc2b682ab0dfe1e82067c0b9018e203c058848b0a8a03840f58101161603b4067410180a202e2076c2d1101e02c410986a500f9038605c80c7101e02c405b87390e02008407040cf8176027205ccb09136a02ec2e98007019e236405880ed016e1cfc3888c170012008461a807d017230ca07fc9190a8903de193810281db008c2d5807281d700c405840cf817602d40638b508163033c04380530bd230b40068c31016602c471b40cf819e003461640cf819e2d3c61880bb0169033e06782b91861033e2d980b70e7203ac2898087019e30b4033802881d702ec5508bb906ca02da067c11d185d02ee87e80578072015a033c1f500cd02c688f802880af02c419588e705fa015a058caa9161e015c00480b10cba2e3c05d8ea9187a086452640bb80ae00646ad8c1b201214f41bc83011d8d023e58781f9137625b4604808f07d9015e01c90fd186e2d5c5878057149902d617180c7013202d441b802300e62b7a05ac2e3018e02645e182e30132031c44480270043122c2a284fb006600842b481b10386049c2be80bb01a5026607585050ba614e417180eb013202d41b880c715fe14140078f6d06f211f4770848b162102d617180c7004e02643d181eb016a0bb45c0809f019e2a7205ac09906e202642e982e301d60dbc282800f07160de41848ec68133008c0f582e301d6031c2df85b30132175c3d1873901522c2402780b481d70b8c06380270b7e16cc2eb873901d61e8c0f5802301da24144e182ed06e22e6400980a9186503b617180270f4607ac01185690ba617341b8853f062503ae17180c7004e0c0c58c40df8ba6037a072cc9506c1037e128800681af00e42e98513000d0266063896f0f462572042c68700f500f619480850079020e20a86fc80fb08c4561856d0bb2013c419809b208a07da03dc039004d00fe01f807b00fa1eda03dc03f064a020a01fd1c7064a07040db81c51b66035c2d487530a42034c213898900f6052c0a380990b9a00fa06bd1c7064a17e42fb833f01c903365a68a9f229a309a05dc24301fd02a62f383bc80df16cc7d680b6807306dc01c40698bf210a42fb403980d2071401c81af082501a6175803900de02a40e2830310da21fc1c88069001102a60e280bb05d600e443f80a900de0e4400485e700aa1db205dc1c5015200e406640ad8e0e02ea054c03900de0e4400485e70b66084405484d500aa02b405b87390e021bf479980292372319443f40ad807201bc1c880090bce0bac43c887f1dd102a62e685f701520cac06b80ad08ad035e43390bf05f217f2056c5cd0bee16041088039038e136a054c06f06e207f2037c06f0e3a008a037cfbd038a01ba040c9070e5901be037808105d626a4175886d010e2aac5ac85d50e721a1479a4081838a020428a8cf681031454037916f071a003c18080a90d1d01be0e2806e80ff08c45618211238e1572037c5cd00de0bac01c887f0bee15e48ac88da80df4334754807f00de147c18082f480df173401c916f00de136403f8ea908e2227c180812f00a501be1ec806e80ff356c28a8f45007300e41958efd007206dc040807f00463414132915f0ade274201cc07f009e07f401c82eb06e221e44d485d50e721a1402989150e0e041a01cc1b700fe07f41e785cf219a370c22a81e3015a0c042a28375007204fc27e40ad88aa173c288857f05de0e3c09982d305fd020604080ad037620d42fc85fb0b4e05842be40ad8bf202b41958082815b02042d3888d0159020606b85f90b4e3ef425a80810a99035e03f8d5b05d6013c22a84b702a212d41dd85fb0ae2035c56185a500aa175439c8b5918822e443498717062a2acc2a340d7842217e42c285a7010101fe19291cf00fe10040a580c98286119203fc07f045d02ee076808680e707ac03940b78bb6015418180b711da175a05bc0b70bae16f42ed80550b763aa458040b78bb6015475485d70b7616f488f8a40815f1fb408c88ee815b07fc01140738b42164c2ce8f9c805b00b403940a3805a199202ec02d0d8101366808100807f14e402e853a807717041fd403180120e442e3844b0a76003446c81b10386115c7aa40159a2e177468d400d8b8e00241c8803b001a0ae43a684911c5e14ec0188303002a287c5959169177d00562e38009072206e415c8303046212440d88e2f002a41ac0e187c30ee200fc3dc84f508ae367a01fc1f5056a00fa00ac04d002a03248b488d0809b292c4498666806300241c884911c5e14ec006803b014600c42ab8a4503ea0ad434a4031892238bc2e3874d057200241c88efd0ada) (ReplayFast.packedGroup 6 0x1d42b88389041200242c480a912bd00361b780450ada016400f82d300b6117400683d31fa2121c11c90370b9e158a03ac23d0419019601c8483016e1ce4380804502fe01860f5850280bf3bf4022405d890602dc39c870101a9016e00f85b3016e1ce406b836f0e6e1b6c2e980090cea02a45a5837108b2255c007848708fa113c4af85371eda3d941bc85cf093a136470d405986de211a006c01f0ada0f4c3dd800d03ee026c26640458072027200dcdc306de0dd43c3801b09fd00be027802f0b6e011462388ff1562270402085e509d607e484b87090e0a29b434080530e663b240be836f06ea0984103878104560acc3a98bc8808b013c01c807b016e02bc22a85cf0e721d0c18687010d5a008c1b783750f0e16c427384ff1556363c5e14041988606e44e3804f001201045e68ce9008a2ad40549172808b013c0dc81b1014a0024613844f138e179c0228c1100822f34674890f00b22e740aa805b189603441d08f9f098618644d084f916c9016e0dc89c7009e0024613844f008a3044674864c80b330440278009097a179c58e8ce9064e436c3a490b716ca1ba4625858f058e22ac252805790f60062022cc430372310c0278009184e113c0228b9d138e013c004815500822f34674860f16ca13dc6ad40459886122c487854500820b540674041838a310a016c5b70e9100ae1928f41037e041200dc4e70ca900568e482cf06be00461ba8162800712247aa8041002a213c00188c90bc606e47928723001e38bc11a82bd003600442e381470386042c1ce8045005a1e6422b853a802b3d540208e2f0bc608d400d80111e4a23240018723027603bc00782bd0ae2070c29d8457011200543a2802b072e332c3f040419e4a23242f18e2f075e1c8c1da8391046a000c15e85710036004402785c70ba60dcc1e6884f06e2461c0e1814300ca01141f7801521ba1422016cd5d191a0e641cb8d7f018a3ab200dce2f021e0d6c07e8de0802b3a043ce87af043a1f02008c1ff0007048c0018489002a38bc13280fd0eb23782001c015091238bc46485c700b2080c79880030722007429d40038912015c00a80591c5e09942e3820303ae07640ed81dd1a0a42fc39181eb04a2013c004800f01c60dc401b836b00360f3413d8721005a05c407b80030082016c65d8d151a3a33946638cf908da102c652819301b2004202dd04100ba359c6b98d850446016a02ec05d1c3a20b46da405d80b601741118e631c123a0c6ec828b0326102c236862880bb36844168e1280b7224c0468f370fb22852020cee31b12388402f8763093e05e407c40038912005402b90bf00b2080c0ed81d904ca003c1b881dd0b8e006c13d802d0e421c8c1e6804f006e0dac0eb81cb1a0a094402d8002805b0cbc18d88048007013c0b880412082013c004850d0512000c39e802c80833264655805d1a3d000e8cf8061193201040014061a0821af401680951c3e05e46db402d9ad235d46ac8d4d1b02088c0c984050059016e02b801500b2099410181d703b2076c0ee81cb1a0a42fc3918251009e00242e385d3006e0dac427801b079a09ec261919f0e42016c0bb8171090a1b7c3718f850c2e0184820880680c3000c0208c911916323c6af81551f7501060bc8041012a3312001c003193a329c6508c9f1936036c0c981550806032a02dc057079a467c02d405d8082025202dc5d3090a1b7c36e86e31f0a185c00a827b0912003c027803701c6171c1018f31089a07640ed81cb1a0a099485f805703d6094400481b90a1a05c407b828900b6018402e89a51252255430389a280c3257c12589c280bb10b421887b500ba201c11981571981016e4bf89790f6a260202bc489028e3c9200ac01501e20054079848911920b0200ac5c7002a09f40e185f9008b13544124015891206e402785c721f213542698765017a011400a800f06e2411a022c327067d00561c8804716ce43e426984d51e4a38bc4648251009e171c26c87c30ee24344074810b0cd603d40a181c302761d944128289002a011402b80c3198d015e00485e70ff2016c1c98cf11a3a32ec628805680b7179c6778d131972313c02bc49f041e0d82022c0090bce0e641cb80c11d5a31f476e8df50ff2037424f80e4802b07340308391109a016c022801501ba3dfc3088f81200a46ba00ac0151a3e348465e8cc906aa102c2198348802f3ea47d581eb002d014602780088093033458240358ba600e40138031018e34940034031807200d45e18039006a00c459640358072009c0078049158221240288b4708fa0d2c39c8685006a15ac692906310b207ac0108022806b2d1c23e834b0e76013c00480270b66015c01a82a508762cfa01acac108fa0d2c39c8685006a216202bc04f0012179c2d9808080a32d64024c04900a226a446b405180a2012402980851555014601c80de809300e4018c1b901690036268816908b50026004800d001200c4616400980a2012400481b9185d00260288009037230b2004c00900ae01240138e0b016d01260288d2500ae001a004cb0f186e012461b80091e6e2c3a004c00900a206e47bd400980ea2e3c0288f1315522c3c1648009072230dc1799165003230f429f82e680eb197c028c0eb00a230dc05880bb00a203ac4738075114a0024010808f0d0e2aa203ac0bb01d601444dd80b90b6e)) (q (ReplayFast.packedGroup 6 0xc200ac011110608ec2e78014804f009c2f2844f0e5a132c0234011805e00f411d8ff1002100f601782371fe200a40158329007a013c004831d0b5217da027c5fb001608ac02784d30eb5013e01384eb0bca16d439687f30786013a01ec02f0456002c01484eb0bca00ac2da85710a921c6438a803d0012013c25e8748809f01c43d2806a807b002c01484eb005e08ac2b885490e323d340158329063a0b142f8826f1b0500be194831f0636057c00485af0b5217e403483b7205500a6128832902ee005c2b5870b00da144c11f803d009a14e485f832300c63edc18480011d2a35ec14981d50eaa342c0148077005d0106150800a801b00342324027897a019200fc02700560164027806f003e016c02b80870bd203447cf805102aa010202bc04f00de009c01580590bd2034437480130986021c0288155239601e200fc01f009e009c015805902aa01bc2b78299001601e4227843e809f021c01580590bd2004c01380511f7a055402d8079089e17b41d0869b0986010630c8d5b00ad003e1bc800e8013059c00440238a26008a01dc5b5127900d68e68436805f3fc4123402b864e3bf4043800b00de1a1c00b804f00120f0c01580190ae622f2015c06f0d0e005c02780090786002c01583190d0e005c037804f001233a46fd807909863fa2015c4bd003f025c004401b801633a472840138082007c00d8017002600d400580610c0e009a009c02b0025006e00d80130ad220a4010402b897e014200fc01b002641ac0158006803701040058371001e00bc00c80130bd6013c00484bf00ba007c013844f03f200ec15d8571058e433400d402f805e0106009804f012100be0178009097e15b404485f0805f013c009c00b0082006404a8083002641ac04786f900a9004e0208019012a020c1b880851b86012c0fc90770e121a347d482e1011e004c0174041801601040258083010a144400b809509d607e428087090d1a00bc1704041810641ac0478083010a02541648511002e0154301800b80160102024c00b0091024e00580928087002c02140198016006204cc00b0c8502560058b168123002c4b6408f80162e5a046c00b1185022e00589008113002c359408580163d22041c00b1d95020600588f880ff002c5a6407d80162e1203dc00b184101e60058b0480eb002c5b8407380162f22038c00b168501be0058af880d7002c5ff406780162eca032c00b181d0186005893680bf002c4e0405d8016252a02dc00b15c501660058ad480af002c56240558016294a025c00b1561011e0058b5e808b002c5bf4039801629fa01bc00b10ed00d600589828067002c50c4031801628ea016c00b1485009e0058962803f002c4d8401b801625d200bc00b0082296c0538c470016006c5e88299123a005c5d0807116d6453c03f8018802f002c027801705320c2c7d486890d061c1437480911b76015a00dc00b188e002c0278009003e0a6400d8017139612fc8668571215216dc011913b1571008e86685d9009e0b3c2e7854a803f002c623800b16d601040278009002e272c25f90a9053216dc2f6868d18c5006e0058c470016013c0048c2b089e002c00b89cb009e002425f8ba102aa0a6448085b7005a0e847cf84c30c32356c5b54017801606e4623400d88aa0022005c5d30072001c0068d250015003601180b7001a005c01c801f0035008e00f8039016a00345ac401f808a002c006804f003e00c4013802306e600da00fc045001600e400f817a8053011c790804a800b14fc002402786e200d2005c00b002e06e401c800d00f602dc00dc7430d5a006a005c07b016e1d0c3568039002e0034005801ba1c22f0a005c5d30072001c02a801f00f602dc39c85cf002e013c005801b06e215b42f8853f00d2013c013807d0bb2034c86682a3055215c4153802904fa04a431784dd0eb900a613c80470155009e05f809b087a04a200dc00d0b6617d404140178072006c0068931149e005c05b87390b66009c50a804f0a0e0022013c0270ba641ac0034027803600344f98023111601ca00dc017016e1cec00685d30b66006c01c80071e2628dc21d80508037003452740178072009c00685d31406001c0068a211a4a0262006c045001a039c3de400d801a00cc02a80b70e721c0400d8dc709fe0a642ca859b03ea36b425e805114a100360068029002e008a019c0550f9900a605b87390e02018200dc00d00d60114197801b216e1ef200dc0b70e721c0400b80d5016e1ce4380800d00ce271200bcd2500890036006906b008900461b78010801b120c05b87390e02006c006802923ba016a006c00d090602dc39c868500663ea40fa8693008a005c014870109fe002425f84eb126900ce006805903ea011424180b70e7200a401991dd00b6002425f892280b701bc24140598fce0032019c56d065e028402c81ab0066016c4c840598e0204442988dc700b100a60068029090602dc39c805b83d6444a014c045013e120c05b87390e0200a400dc5cf003500a60228039001a007c02d8483016e1ce434280090bce01747d481f516960084014405d801a120c05b87390b66019c054892280b7011401c817e80b307d450b400d8072003403c401fa17e2652006c483016e1ce438080610072011402f832700ca017424180b70e7216cc4ca800d0eae08f416884fb03d2) (ReplayFast.packedGroup 4 0x1704227883f00150046365805480130004003800905920714025800b05e60064754801480130714043400180020044004402391d6002a008c03f000d002600080450012016401c803303e23cdc0054009897a00ba000c001002e002402280530bca014425e8059008200ca004c03f002e009c01180090056004c2f28035005600242db80130bca17b434687330e361d3c3788d4f00e200ec1e180110a4e35542b884c31bf6006201dc0510085009e00b8023007600f403d80090056004c2f285b70e9e00ec01e85ed0d1a1ab437886cf02220204039805f008e3a841a28347022a044c1998335056e009c006848f011a0f9c1df83c1014607bc00540278b6e009c29384ef09e21314051403d8222002400980510786002c3f9822b228e06c42d788728077002401580130bca01ac03885c500ca03840054023801200ac2db8013002e179401187330e0a002c28181f500a900d6895807e80230f0c462802a8003000401a856b21961c2c00c8013134e07ac008800a806b00040058045097a01642f382a100650006028856b005e144c193870b009a15bc1848093000100be0288052805301a4815401581f6011a008c5e700750026865801500220ca4694800902a2173c1678035001600a427587b31ab617dc38b84c30ae21c9477c806722ee))) (q (q (ReplayFast.packedGroup 3 0x13a445782bf002604440a58342800b001400380159e260002002c00106e2001400580110b6a004c04587330e0a371c00b4011800241ac003c007001300047de8009002e002c00880250026199a008c1c50012005c0008fbd0132002c84b87090d1a02b2004c00106e200140e2853900023ef404c81ff010e006400584e900023ef428087090d1a0dc47d4836f0716395c00780490cba01f2000c0090022005c005800100a212f400d4001800201bc30380308023021c0008009002e0154303800a8013002c00480010022021a004c3030012349400a8ce9003d0056004800105920064692801300a2008c16485e9005a) (ReplayFast.packedGroup 2 0x1601485f88007000c000c00b000a00640038001002a004c0d4400180020dc400280071eda14dc00c801100fa003c63f85c10016002403a84e90b6a006c0f580170a1e1c3438986fd0d5a20040094017806e00042b980170042014a00dc00106e2001400c801100fa003c29b80071eda3b1c63f800b00b2)) (q (ReplayFast.packedGroup 1 0x12003c0090002002c00380c88027050c0044001a2020002003c001000e0072008c7230001003e2468000801717740004009a1ea0002003d0fd0001) (ReplayFast.packedGroup 0 0x7000214ec0078013001a11942d380030022))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25812 : (runProg 6 (evenMask 217) (s25812,get4 s25812 0) p25812).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1.H2 := by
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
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
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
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
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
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
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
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
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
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
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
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
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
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
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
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
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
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
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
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
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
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
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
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
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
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
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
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
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2751 := (m.upC 52 1 [53, 48, 36] (by decide))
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
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2934 := (m.upC 56 0 [57, 60] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2944 := (m.upC 56 0 [60, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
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
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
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
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3420 := (m.bitC 9 5 (by decide))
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
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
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
  have Z3572 := (m.bitC 26 0 (by decide))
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
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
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
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4122 := (m.poolC true [19, 21] [2] 1 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4134 := (m.poolC true [19, 28] [2] 1 0 (by decide))
  have Z4135 := (m.poolC true [19, 28] [4] 0 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4147 := (m.poolC true [19, 37] [4] 0 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4174 := (m.poolC true [19, 52] [2] 1 0 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4207 := (m.poolC true [21, 35] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4225 := (m.poolC true [21, 47] [2] 0 0 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4285 := (m.poolC true [25, 47] [2] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4326 := (m.poolC true [26, 37] [2] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4335 := (m.poolC true [26, 42] [4] 0 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4351 := (m.poolC true [26, 50] [4] 0 0 (by decide))
  have Z4353 := (m.poolC true [26, 52] [2] 0 0 (by decide))
  have Z4355 := (m.poolC true [26, 52] [4] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4370 := (m.poolC true [28, 31] [2] 1 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4438 := (m.poolC true [31, 44] [2] 1 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4454 := (m.poolC true [31, 52] [2] 1 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4479 := (m.poolC true [35, 42] [4] 0 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4499 := (m.poolC true [35, 52] [4] 0 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4507 := (m.poolC true [35, 59] [4] 0 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4534 := (m.poolC true [37, 50] [2] 1 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4649 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4665 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 52] [2] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4701 := (m.poolC true [50, 59] [2] 0 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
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
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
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
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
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
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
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
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z6001 := (m.poolC false [3, 34] [57] 0 0 (by decide))
  have Z6009 := (m.poolC false [3, 39] [57] 0 0 (by decide))
  have Z6015 := (m.poolC false [3, 43] [60] 0 0 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6039 := (m.poolC false [5, 12] [60] 0 0 (by decide))
  have Z6095 := (m.poolC false [5, 51] [60] 0 0 (by decide))
  have Z6195 := (m.poolC false [10, 27] [60] 0 0 (by decide))
  have Z6227 := (m.poolC false [10, 51] [60] 0 0 (by decide))
  have Z6245 := (m.poolC false [12, 20] [57] 0 0 (by decide))
  have Z6247 := (m.poolC false [12, 20] [60] 0 0 (by decide))
  have Z6271 := (m.poolC false [12, 36] [60] 0 0 (by decide))
  have Z6273 := (m.poolC false [12, 39] [57] 0 0 (by decide))
  have Z6359 := (m.poolC false [17, 23] [60] 0 0 (by decide))
  have Z6395 := (m.poolC false [17, 51] [60] 0 0 (by decide))
  have Z6407 := (m.poolC false [18, 23] [60] 0 0 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6443 := (m.poolC false [18, 51] [60] 0 0 (by decide))
  have Z6471 := (m.poolC false [20, 36] [60] 0 0 (by decide))
  have Z6487 := (m.poolC false [20, 51] [60] 0 0 (by decide))
  have Z6563 := (m.poolC false [27, 51] [60] 0 0 (by decide))
  have Z6595 := (m.poolC false [30, 51] [60] 0 0 (by decide))
  have Z6633 := (m.poolC false [34, 39] [57] 0 0 (by decide))
  have Z6647 := (m.poolC false [34, 51] [60] 0 0 (by decide))
  have Z6667 := (m.poolC false [36, 51] [60] 0 0 (by decide))
  have Z6683 := (m.poolC false [39, 51] [60] 0 0 (by decide))
  have Z6695 := (m.poolC false [43, 51] [60] 0 0 (by decide))
  have Z6711 := (m.poolC false [51, 54] [60] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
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
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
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
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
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
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 18, 39] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 39] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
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
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  intro h28 h30 h48 h52 h54 h56 h64 h76 h80 h84 h90 h95 h98 h106 h107 h110 h114 h120 h127 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u16 := (R u80 Z758 80)
  have u34 := (R u98 Z1712 98)
  have u42 := (R u106 Z2136 106)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u63 := (R u127 Z3211 127)
  have u122 := (R u126 (R u121 (R u106 Z2997 106) 121) 126)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have good : Claims4 f s25812 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4262 u90 90),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R (R Z913 u84 84) u114 114),(R (R Z5095 u48 48) u84 84),(R (R Z913 u84 84) u114 114),(R (R Z913 u84 84) u114 114)⟩,⟨Z1977,(R Z5725 u48 48),Z1977,Z1977⟩,⟨Z3319,(R Z7310 u28 28),Z3319,Z3319⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z4439,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1125,Z5236,Z1125,Z1125⟩,⟨(R (R (R Z2264 u12 12) u42 42) u48 48),(R Z6667 u52 52),(R (R (R Z2264 u12 12) u42 42) u48 48),(R (R (R Z2264 u12 12) u42 42) u48 48)⟩,⟨Z3534,(R (R Z7603 u52 52) u95 95),Z3534,Z3534⟩⟩,⟨⟨(R u65 Z418 65),(R Z4674 u114 114),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u76 Z1426 76),(R (R Z5385 u90 90) u107 107),(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨(R (R Z2582 u52 52) u54 54),(R Z6841 u28 28),(R (R Z2582 u52 52) u54 54),(R (R Z2582 u52 52) u54 54)⟩,Z3776⟩,⟨⟨(R (R Z675 u16 16) u30 30),Z4975,(R (R Z675 u16 16) u30 30),(R (R Z675 u16 16) u30 30)⟩,⟨Z1791,(R (R Z5553 u107 107) u114 114),Z1791,Z1791⟩,⟨(R u127 Z2868 127),Z7018,(R u127 Z2868 127),(R u127 Z2868 127)⟩,(R Z4098 u114 114)⟩⟩,⟨⟨⟨(R u65 Z22 65),(R Z4295 u90 90),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z973,(R (R Z5121 u84 84) u114 114),Z973,Z973⟩,⟨(R u71 Z2018 71),(R (R Z5800 u48 48) u107 107),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z3375,Z7388,Z3375,Z3375⟩⟩,⟨⟨Z293,Z4495,Z293,Z293⟩,⟨(R u71 Z1161 71),(R Z5285 u48 48),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2310,Z6737,Z2310,Z2310⟩,⟨Z3611,(R Z7692 u28 28),Z3611,Z3611⟩⟩,⟨⟨(R u106 (R u76 Z479 76) 106),(R Z4906 u84 84),(R u106 (R u76 Z479 76) 106),(R u106 (R u76 Z479 76) 106)⟩,⟨(R Z1498 u125 125),(R Z5413 u90 90),(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨Z2649,Z6874,Z2649,Z2649⟩,Z3825⟩,⟨⟨(R u80 (R u71 Z736 71) 80),(R Z5005 u48 48),(R u80 (R u71 Z736 71) 80),(R u80 (R u71 Z736 71) 80)⟩,⟨(R u98 Z1845 98),Z5582,(R u98 Z1845 98),(R u98 Z1845 98)⟩,⟨(R u57 Z2946 57),Z7123,(R u57 Z2946 57),(R u57 Z2946 57)⟩,(R Z4131 u84 84)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4342 u48 48),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1060,(R (R Z5160 u84 84) u107 107),Z1060,Z1060⟩,⟨(R Z2077 u120 120),(R (R Z5839 u48 48) u114 114),(R Z2077 u120 120),(R Z2077 u120 120)⟩,⟨Z3425,Z7515,Z3425,Z3425⟩⟩,⟨⟨(R u71 Z324 71),(R (R Z4595 u48 48) u107 107),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R (R Z1233 u84 84) u120 120),(R (R Z5321 u90 90) u114 114),(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨(R u62 Z2368 62),Z6767,(R u62 Z2368 62),(R u62 Z2368 62)⟩,⟨Z3661,(R Z7749 u28 28),Z3661,Z3661⟩⟩,⟨⟨(R u80 (R u76 Z583 76) 80),Z4929,(R u80 (R u76 Z583 76) 80),(R u80 (R u76 Z583 76) 80)⟩,⟨Z1606,Z5460,Z1606,Z1606⟩,⟨Z2719,Z6896,Z2719,Z2719⟩,Z3863⟩,⟨⟨(R u80 (R u76 Z801 76) 80),(R Z5040 u48 48),(R u80 (R u76 Z801 76) 80),(R u80 (R u76 Z801 76) 80)⟩,⟨Z1877,Z5630,Z1877,Z1877⟩,⟨(R u57 Z3032 57),(R Z7168 u52 52),(R u57 Z3032 57),(R u57 Z3032 57)⟩,(R (R Z4168 u84 84) u114 114)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4391,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R (R Z1101 u30 30) u54 54),(R Z5197 u90 90),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R u106 (R u98 Z2171 98) 106),Z6245,(R u106 (R u98 Z2171 98) 106),(R u106 (R u98 Z2171 98) 106)⟩,⟨Z3500,(R Z7568 u28 28),Z3500,Z3500⟩⟩,⟨⟨(R u7 Z344 7),Z4636,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R (R Z1314 u28 28) u30 30),(R Z5348 u90 90),(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨(R u80 Z2489 80),Z6811,(R u80 Z2489 80),(R u80 Z2489 80)⟩,⟨Z3727,(R Z7828 u52 52),Z3727,Z3727⟩⟩,⟨⟨Z629,(R Z4948 u90 90),Z629,Z629⟩,⟨(R u98 (R u65 Z1695 65) 98),(R Z5494 u114 114),(R u98 (R u65 Z1695 65) 98),(R u98 (R u65 Z1695 65) 98)⟩,⟨(R Z2767 u125 125),(R Z6961 u28 28),(R Z2767 u125 125),(R Z2767 u125 125)⟩,Z4055⟩,⟨⟨(R u65 Z851 65),(R Z5069 u84 84),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1923,(R Z5680 u48 48),Z1923,Z1923⟩,⟨(R (R Z3119 u122 122) u128 128),Z7241,(R (R Z3119 u122 122) u128 128),(R (R Z3119 u122 122) u128 128)⟩,(R Z4220 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),(R (R Z4279 u90 90) u107 107),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z917,(R Z5102 u84 84),Z917,Z917⟩,⟨(R u7 Z1987 7),Z5730,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z3328,Z7327,Z3328,Z3328⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4448 u114 114),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1129,Z5245,Z1129,Z1129⟩,⟨(R u106 Z2280 106),Z6713,(R u106 Z2280 106),(R u106 Z2280 106)⟩,⟨Z3568,Z7627,Z3568,Z3568⟩⟩,⟨⟨(R u65 Z428 65),(R Z4679 u114 114),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R (R Z1442 u84 84) u90 90),(R (R Z5391 u90 90) u114 114),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨Z2629,(R Z6845 u28 28),Z2629,Z2629⟩,Z3783⟩,⟨⟨(R u80 Z680 80),Z4983,(R u80 Z680 80),(R u80 Z680 80)⟩,⟨Z1814,(R Z5560 u114 114),Z1814,Z1814⟩,⟨(R (R u56 (R (R Z2899 u52 52) u54 54) 56) u64 64),Z7027,(R (R u56 (R (R Z2899 u52 52) u54 54) 56) u64 64),(R (R u56 (R (R Z2899 u52 52) u54 54) 56) u64 64)⟩,Z4103⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z4308 u90 90),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R (R Z996 u28 28) u52 52),(R Z5130 u84 84),(R (R Z996 u28 28) u52 52),(R (R Z996 u28 28) u52 52)⟩,⟨(R u71 Z2023 71),(R Z5809 u107 107),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z3382,(R Z7491 u28 28),Z3382,Z3382⟩⟩,⟨⟨Z297,Z4508,Z297,Z297⟩,⟨(R u71 Z1174 71),Z5290,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2319,Z6743,Z2319,Z2319⟩,⟨Z3616,(R Z7698 u95 95),Z3616,Z3616⟩⟩,⟨⟨(R Z514 u12 12),(R Z4910 u84 84),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨(R u126 Z1536 126),Z5431,(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨Z2660,Z6880,Z2660,Z2660⟩,Z3829⟩,⟨⟨(R u71 Z749 71),(R (R Z5022 u48 48) u107 107),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1850,(R Z5592 u114 114),Z1850,Z1850⟩,⟨(R u121 Z2957 121),(R Z7132 u28 28),(R u121 Z2957 121),(R u121 Z2957 121)⟩,(R Z4136 u84 84)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4348 u114 114),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1070,(R Z5167 u84 84),Z1070,Z1070⟩,⟨(R Z2081 u120 120),(R Z5855 u114 114),(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨Z3441,Z7519,Z3441,Z3441⟩⟩,⟨⟨(R u71 Z328 71),(R Z4602 u107 107),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u57 Z1242 57),(R Z5329 u90 90),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R (R Z2425 u48 48) u63 63),Z6775,(R (R Z2425 u48 48) u63 63),(R (R Z2425 u48 48) u63 63)⟩,⟨Z3672,(R Z7754 u28 28),Z3672,Z3672⟩⟩,⟨⟨(R u80 (R u76 Z590 76) 80),Z4933,(R u80 (R u76 Z590 76) 80),(R u80 (R u76 Z590 76) 80)⟩,⟨Z1643,(R Z5476 u107 107),Z1643,Z1643⟩,⟨(R Z2741 u54 54),Z6900,(R Z2741 u54 54),(R Z2741 u54 54)⟩,Z3873⟩,⟨⟨(R u80 Z808 80),Z5049,(R u80 Z808 80),(R u80 Z808 80)⟩,⟨Z1897,(R Z5636 u48 48),Z1897,Z1897⟩,⟨(R u121 Z3046 121),Z7202,(R u121 Z3046 121),(R u121 Z3046 121)⟩,(R Z4174 u84 84)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4399 u114 114),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1108,(R (R Z5202 u90 90) u114 114),Z1108,Z1108⟩,⟨Z2194,Z6359,Z2194,Z2194⟩,⟨Z3509,Z7582,Z3509,Z3509⟩⟩,⟨⟨(R u71 Z364 71),(R (R Z4649 u48 48) u114 114),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R Z1363 u28 28),(R (R Z5357 u90 90) u114 114),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u57 Z2509 57),(R Z6816 u52 52),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3733,(R Z7844 u52 52),Z3733,Z3733⟩⟩,⟨⟨Z638,(R Z4957 u107 107),Z638,Z638⟩,⟨(R u65 Z1703 65),Z5501,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u126 Z2806 126),Z6967,(R u126 Z2806 126),(R u126 Z2806 126)⟩,(R Z4060 u90 90)⟩,⟨⟨Z859,(R (R Z5076 u84 84) u90 90),Z859,Z859⟩,⟨(R Z1948 u54 54),Z5685,(R Z1948 u54 54),(R Z1948 u54 54)⟩,⟨(R u62 (R u57 Z3131 57) 62),(R Z7250 u28 28),(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩,(R Z4226 u48 48)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R Z4285 u48 48) u90 90),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z943,(R Z5107 u84 84),Z943,Z943⟩,⟨(R u7 Z1995 7),(R Z5741 u114 114),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z3351,Z7337,Z3351,Z3351⟩⟩,⟨⟨Z268,Z4455,Z268,Z268⟩,⟨(R u7 Z1139 7),(R Z5252 u114 114),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u106 (R u76 Z2284 76) 106),Z6720,(R u106 (R u76 Z2284 76) 106),(R u106 (R u76 Z2284 76) 106)⟩,⟨Z3589,Z7639,Z3589,Z3589⟩⟩,⟨⟨Z440,Z4695,Z440,Z440⟩,⟨(R Z1469 u30 30),(R (R (R Z5397 u48 48) u90 90) u114 114),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R Z2635 u52 52),(R Z6852 u95 95),(R Z2635 u52 52),(R Z2635 u52 52)⟩,Z3789⟩,⟨⟨Z705,Z4991,Z705,Z705⟩,⟨Z1818,(R (R Z5566 u48 48) u114 114),Z1818,Z1818⟩,⟨(R u57 Z2936 57),Z7049,(R u57 Z2936 57),(R u57 Z2936 57)⟩,Z4115⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4322,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1044,(R Z5136 u84 84),Z1044,Z1044⟩,⟨(R u56 Z2046 56),(R Z5821 u48 48),(R u56 Z2046 56),(R u56 Z2046 56)⟩,⟨Z3388,Z7497,Z3388,Z3388⟩⟩,⟨⟨(R u7 Z314 7),(R Z4531 u114 114),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u56 Z1195 56),(R Z5296 u48 48),(R u56 Z1195 56),(R u56 Z1195 56)⟩,⟨Z2334,Z6750,Z2334,Z2334⟩,⟨Z3642,(R Z7716 u52 52),Z3642,Z3642⟩⟩,⟨⟨Z519,(R (R Z4915 u84 84) u114 114),Z519,Z519⟩,⟨Z1554,(R Z5445 u107 107),Z1554,Z1554⟩,⟨Z2664,Z6887,Z2664,Z2664⟩,Z3837⟩,⟨⟨(R u80 (R u76 Z791 76) 80),(R Z5027 u107 107),(R u80 (R u76 Z791 76) 80),(R u80 (R u76 Z791 76) 80)⟩,⟨(R u98 Z1857 98),(R Z5602 u114 114),(R u98 Z1857 98),(R u98 Z1857 98)⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),Z7155,(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩,(R Z4142 u84 84)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4355,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1076,(R (R Z5174 u48 48) u84 84),Z1076,Z1076⟩,⟨(R u57 Z2097 57),Z6009,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨Z3447,(R Z7532 u95 95),Z3447,Z3447⟩⟩,⟨⟨(R u71 Z332 71),(R Z4614 u107 107),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u121 Z1276 121),(R (R Z5334 u90 90) u114 114),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2431,Z6799,Z2431,Z2431⟩,⟨Z3679,(R Z7763 u28 28),Z3679,Z3679⟩⟩,⟨⟨Z599,(R Z4939 u90 90),Z599,Z599⟩,⟨(R (R Z1654 u95 95) u128 128),(R Z5482 u114 114),(R (R Z1654 u95 95) u128 128),(R (R Z1654 u95 95) u128 128)⟩,⟨Z2749,Z6920,Z2749,Z2749⟩,Z3877⟩,⟨⟨(R u1 Z819 1),(R Z5060 u84 84),(R u1 Z819 1),(R u1 Z819 1)⟩,⟨Z1903,Z5648,Z1903,Z1903⟩,⟨(R u121 Z3059 121),Z7211,(R u121 Z3059 121),(R u121 Z3059 121)⟩,(R Z4184 u84 84)⟩⟩,⟨⟨⟨(R Z163 u12 12),Z4408,(R Z163 u12 12),(R Z163 u12 12)⟩,⟨Z1113,(R Z5213 u107 107),Z1113,Z1113⟩,⟨Z2204,(R Z6411 u28 28),Z2204,Z2204⟩,⟨Z3519,(R (R Z7588 u28 28) u95 95),Z3519,Z3519⟩⟩,⟨⟨(R u80 (R u71 Z368 71) 80),(R Z4654 u48 48),(R u80 (R u71 Z368 71) 80),(R u80 (R u71 Z368 71) 80)⟩,⟨Z1375,(R (R Z5366 u48 48) u90 90),Z1375,Z1375⟩,⟨(R u57 Z2525 57),Z6824,(R u57 Z2525 57),(R u57 Z2525 57)⟩,Z3739⟩,⟨⟨Z647,Z4961,Z647,Z647⟩,⟨(R u106 (R u98 Z1749 98) 106),Z5519,(R u106 (R u98 Z1749 98) 106),(R u106 (R u98 Z1749 98) 106)⟩,⟨Z2825,Z6985,Z2825,Z2825⟩,Z4068⟩,⟨⟨Z875,(R (R (R Z5081 u48 48) u84 84) u90 90),Z875,Z875⟩,⟨Z1954,(R Z5693 u114 114),Z1954,Z1954⟩,⟨(R (R u126 (R (R (R Z3210 u110 110) u122 122) u125 125) 126) u128 128),(R (R Z7255 u28 28) u52 52),(R (R u126 (R (R (R Z3210 u110 110) u122 122) u125 125) 126) u128 128),(R (R u126 (R (R (R Z3210 u110 110) u122 122) u125 125) 126) u128 128)⟩,Z4235⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4290 u90 90) u114 114),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z967 u84 84),(R Z5113 u84 84),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u71 Z2010 71),(R Z5792 u107 107),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨Z3357,Z7378,Z3357,Z3357⟩⟩,⟨⟨Z287,(R Z4486 u48 48),Z287,Z287⟩,⟨(R u7 Z1146 7),(R Z5261 u48 48),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u76 Z2288 76),Z6727,(R u76 Z2288 76),(R u76 Z2288 76)⟩,⟨Z3595,(R Z7683 u52 52),Z3595,Z3595⟩⟩,⟨⟨(R (R Z462 u12 12) u42 42),Z4714,(R (R Z462 u12 12) u42 42),(R (R Z462 u12 12) u42 42)⟩,⟨Z1490,(R (R Z5403 u90 90) u114 114),Z1490,Z1490⟩,⟨Z2644,Z6866,Z2644,Z2644⟩,Z3805⟩,⟨⟨(R u7 Z722 7),(R Z4996 u114 114),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1836,(R Z5572 u114 114),Z1836,Z1836⟩,⟨(R u57 Z2941 57),Z7100,(R u57 Z2941 57),(R u57 Z2941 57)⟩,(R Z4124 u84 84)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4335 u107 107),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1053,(R Z5144 u84 84),Z1053,Z1053⟩,⟨Z2061,Z5828,Z2061,Z2061⟩,⟨Z3415,Z7505,Z3415,Z3415⟩⟩,⟨⟨(R u71 Z319 71),Z4547,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1210,Z5308,Z1210,Z1210⟩,⟨(R (R Z2345 u110 110) u125 125),Z6757,(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,⟨Z3649,(R Z7732 u52 52),Z3649,Z3649⟩⟩,⟨⟨(R u80 (R u76 Z577 76) 80),(R Z4921 u90 90),(R u80 (R u76 Z577 76) 80),(R u80 (R u76 Z577 76) 80)⟩,⟨Z1574,Z5452,Z1574,Z1574⟩,⟨(R (R (R Z2714 u84 84) u114 114) u120 120),(R Z6891 u28 28),(R (R (R Z2714 u84 84) u114 114) u120 120),(R (R (R Z2714 u84 84) u114 114) u120 120)⟩,Z3859⟩,⟨⟨(R u80 (R u76 Z797 76) 80),Z5032,(R u80 (R u76 Z797 76) 80),(R u80 (R u76 Z797 76) 80)⟩,⟨Z1869,(R Z5625 u48 48),Z1869,Z1869⟩,⟨Z3018,Z7163,Z3018,Z3018⟩,(R Z4160 u84 84)⟩⟩,⟨⟨⟨(R u98 (R u65 Z71 65) 98),Z4370,(R u98 (R u65 Z71 65) 98),(R u98 (R u65 Z71 65) 98)⟩,⟨Z1088,(R Z5185 u84 84),Z1088,Z1088⟩,⟨(R u121 (R u106 Z2119 106) 121),Z6039,(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,⟨Z3456,Z7557,Z3456,Z3456⟩⟩,⟨⟨(R u7 Z337 7),(R Z4628 u114 114),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R Z1282 u90 90),(R Z5341 u90 90),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R u127 Z2443 127),Z6803,(R u127 Z2443 127),(R u127 Z2443 127)⟩,⟨Z3696,(R Z7787 u95 95),Z3696,Z3696⟩⟩,⟨⟨Z620,(R Z4944 u90 90),Z620,Z620⟩,⟨(R u1 Z1678 1),(R (R Z5488 u48 48) u114 114),(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨Z2758,Z6928,Z2758,Z2758⟩,Z3915⟩,⟨⟨(R u65 Z843 65),(R Z5065 u84 84),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1919,(R (R Z5673 u48 48) u107 107),Z1919,Z1919⟩,⟨(R (R Z3094 u28 28) u64 64),Z7222,(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩,Z4200⟩⟩,⟨⟨⟨(R Z190 u84 84),Z4422,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z1119,Z5227,Z1119,Z1119⟩,⟨Z2210,(R (R Z6563 u28 28) u52 52),Z2210,Z2210⟩,⟨Z3528,(R Z7593 u28 28),Z3528,Z3528⟩⟩,⟨⟨(R u1 Z389 1),(R Z4665 u48 48),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R Z1390 u95 95),(R Z5371 u90 90),(R Z1390 u95 95),(R Z1390 u95 95)⟩,⟨(R u121 Z2550 121),Z6834,(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3756⟩,⟨⟨Z657,Z4968,Z657,Z657⟩,⟨Z1773,(R Z5526 u114 114),Z1773,Z1773⟩,⟨(R u127 Z2862 127),(R Z6997 u28 28),(R u127 Z2862 127),(R u127 Z2862 127)⟩,(R Z4086 u107 107)⟩,⟨⟨Z882,(R Z5090 u84 84),Z882,Z882⟩,⟨(R u98 Z1963 98),Z5703,(R u98 Z1963 98),(R u98 Z1963 98)⟩,⟨(R (R u127 (R (R Z3260 u95 95) u125 125) 127) u128 128),Z7283,(R (R u127 (R (R Z3260 u95 95) u125 125) 127) u128 128),(R (R u127 (R (R Z3260 u95 95) u125 125) 127) u128 128)⟩,(R Z4254 u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4263 u90 90),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R (R (R Z914 u84 84) u90 90) u114 114),(R (R Z5096 u84 84) u114 114),(R (R (R Z914 u84 84) u90 90) u114 114),(R (R (R Z914 u84 84) u90 90) u114 114)⟩,⟨(R u7 Z1981 7),(R Z5726 u114 114),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z3322,(R Z7318 u52 52),Z3322,Z3322⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4442 u48 48),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1126,Z5239,Z1126,Z1126⟩,⟨(R (R Z2266 u12 12) u42 42),(R Z6683 u52 52),(R (R Z2266 u12 12) u42 42),(R (R Z2266 u12 12) u42 42)⟩,⟨Z3563,Z7613,Z3563,Z3563⟩⟩,⟨⟨(R u65 Z421 65),(R Z4675 u114 114),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1427,(R (R Z5386 u90 90) u107 107),Z1427,Z1427⟩,⟨(R (R (R Z2586 u34 34) u52 52) u54 54),(R Z6842 u28 28),(R (R (R Z2586 u34 34) u52 52) u54 54),(R (R (R Z2586 u34 34) u52 52) u54 54)⟩,Z3778⟩,⟨⟨(R (R Z676 u16 16) u30 30),Z4977,(R (R Z676 u16 16) u30 30),(R (R Z676 u16 16) u30 30)⟩,⟨Z1794,(R Z5554 u107 107),Z1794,Z1794⟩,⟨(R u127 Z2869 127),Z7019,(R u127 Z2869 127),(R u127 Z2869 127)⟩,(R Z4099 u114 114)⟩⟩,⟨⟨⟨(R u65 Z23 65),(R Z4299 u90 90),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z976,(R Z5123 u84 84),Z976,Z976⟩,⟨(R u71 Z2019 71),(R (R Z5802 u107 107) u114 114),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z3376,(R Z7393 u52 52),Z3376,Z3376⟩⟩,⟨⟨Z294,Z4499,Z294,Z294⟩,⟨(R u71 Z1165 71),(R Z5286 u114 114),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2313,(R Z6738 u28 28),Z2313,Z2313⟩,⟨Z3613,(R Z7693 u28 28),Z3613,Z3613⟩⟩,⟨⟨(R u106 (R u76 Z481 76) 106),(R Z4907 u84 84),(R u106 (R u76 Z481 76) 106),(R u106 (R u76 Z481 76) 106)⟩,⟨(R (R Z1499 u95 95) u125 125),(R Z5424 u48 48),(R (R Z1499 u95 95) u125 125),(R (R Z1499 u95 95) u125 125)⟩,⟨Z2652,(R Z6876 u52 52),Z2652,Z2652⟩,Z3826⟩,⟨⟨(R u80 (R u71 Z740 71) 80),(R Z5006 u114 114),(R u80 (R u71 Z740 71) 80),(R u80 (R u71 Z740 71) 80)⟩,⟨(R u98 Z1846 98),(R Z5589 u107 107),(R u98 Z1846 98),(R u98 Z1846 98)⟩,⟨(R u57 Z2948 57),Z7124,(R u57 Z2948 57),(R u57 Z2948 57)⟩,(R Z4132 u84 84)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4343 u48 48),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1062,(R (R Z5163 u84 84) u107 107),Z1062,Z1062⟩,⟨Z2078,(R (R Z5841 u48 48) u114 114),Z2078,Z2078⟩,⟨Z3427,Z7516,Z3427,Z3427⟩⟩,⟨⟨(R u71 Z325 71),(R (R Z4598 u107 107) u114 114),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R (R Z1234 u84 84) u120 120),(R Z5323 u90 90),(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,⟨Z2401,Z6772,Z2401,Z2401⟩,⟨Z3663,(R Z7750 u28 28),Z3663,Z3663⟩⟩,⟨⟨(R u80 (R u76 Z584 76) 80),(R Z4930 u48 48),(R u80 (R u76 Z584 76) 80),(R u80 (R u76 Z584 76) 80)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z5462,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2735,Z6897,Z2735,Z2735⟩,Z3864⟩,⟨⟨(R u80 (R u76 Z802 76) 80),(R Z5042 u114 114),(R u80 (R u76 Z802 76) 80),(R u80 (R u76 Z802 76) 80)⟩,⟨Z1879,(R (R Z5632 u48 48) u114 114),Z1879,Z1879⟩,⟨(R u57 Z3033 57),Z7174,(R u57 Z3033 57),(R u57 Z3033 57)⟩,(R Z4170 u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4392,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R (R Z1102 u30 30) u54 54),(R (R Z5199 u90 90) u107 107),(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨(R u106 (R u98 Z2177 98) 106),Z6247,(R u106 (R u98 Z2177 98) 106),(R u106 (R u98 Z2177 98) 106)⟩,⟨Z3501,Z7573,Z3501,Z3501⟩⟩,⟨⟨(R u71 Z361 71),Z4642,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1341,(R Z5350 u90 90),Z1341,Z1341⟩,⟨(R u80 Z2498 80),Z6812,(R u80 Z2498 80),(R u80 Z2498 80)⟩,⟨Z3729,Z7833,Z3729,Z3729⟩⟩,⟨⟨Z631,(R Z4950 u90 90),Z631,Z631⟩,⟨(R u65 Z1698 65),(R Z5495 u114 114),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R Z2769 u125 125),Z6964,(R Z2769 u125 125),(R Z2769 u125 125)⟩,Z4056⟩,⟨⟨(R u65 Z853 65),(R Z5071 u84 84),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1924,(R Z5681 u114 114),Z1924,Z1924⟩,⟨(R (R Z3120 u122 122) u128 128),Z7244,(R (R Z3120 u122 122) u128 128),(R (R Z3120 u122 122) u128 128)⟩,Z4223⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R Z4282 u90 90),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z926,(R Z5103 u84 84),Z926,Z926⟩,⟨(R u7 Z1990 7),(R (R Z5732 u48 48) u114 114),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z3333,Z7332,Z3333,Z3333⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4450,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u7 Z1132 7),(R Z5249 u107 107),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u106 (R u76 Z2281 76) 106),Z6715,(R u106 (R u76 Z2281 76) 106),(R u106 (R u76 Z2281 76) 106)⟩,⟨Z3569,(R Z7628 u52 52),Z3569,Z3569⟩⟩,⟨⟨(R u65 Z430 65),(R Z4686 u114 114),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1447,(R Z5392 u90 90),Z1447,Z1447⟩,⟨Z2630,(R (R Z6846 u28 28) u52 52),Z2630,Z2630⟩,Z3784⟩,⟨⟨Z683,(R Z4985 u114 114),Z683,Z683⟩,⟨(R Z1815 u107 107),Z5561,(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨(R (R u56 (R (R Z2900 u52 52) u54 54) 56) u64 64),Z7031,(R (R u56 (R (R Z2900 u52 52) u54 54) 56) u64 64),(R (R u56 (R (R Z2900 u52 52) u54 54) 56) u64 64)⟩,Z4107⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4316,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1023,(R (R Z5131 u48 48) u84 84),Z1023,Z1023⟩,⟨Z2030,(R Z5812 u107 107),Z2030,Z2030⟩,⟨Z3384,Z7494,Z3384,Z3384⟩⟩,⟨⟨Z298,Z4524,Z298,Z298⟩,⟨Z1182,(R (R Z5292 u48 48) u114 114),Z1182,Z1182⟩,⟨Z2320,Z6744,Z2320,Z2320⟩,⟨Z3617,(R (R Z7703 u52 52) u95 95),Z3617,Z3617⟩⟩,⟨⟨(R Z515 u12 12),(R (R Z4912 u84 84) u107 107),(R Z515 u12 12),(R Z515 u12 12)⟩,⟨(R u126 Z1541 126),Z5435,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2661,(R Z6883 u52 52),Z2661,Z2661⟩,Z3830⟩,⟨⟨(R u80 (R u76 Z785 76) 80),(R (R Z5023 u107 107) u114 114),(R u80 (R u76 Z785 76) 80),(R u80 (R u76 Z785 76) 80)⟩,⟨Z1851,Z5594,Z1851,Z1851⟩,⟨(R u121 Z2961 121),(R (R Z7135 u28 28) u52 52),(R u121 Z2961 121),(R u121 Z2961 121)⟩,(R Z4138 u84 84)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4350,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1072,(R Z5168 u84 84),Z1072,Z1072⟩,⟨(R Z2082 u120 120),(R Z5858 u114 114),(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨Z3443,(R Z7520 u52 52),Z3443,Z3443⟩⟩,⟨⟨(R u71 Z329 71),(R Z4603 u107 107),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u57 Z1245 57),(R (R Z5331 u90 90) u107 107),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R (R Z2426 u48 48) u63 63),Z6794,(R (R Z2426 u48 48) u63 63),(R (R Z2426 u48 48) u63 63)⟩,⟨Z3674,(R Z7759 u28 28),Z3674,Z3674⟩⟩,⟨⟨(R u80 (R u76 Z591 76) 80),Z4935,(R u80 (R u76 Z591 76) 80),(R u80 (R u76 Z591 76) 80)⟩,⟨(R u80 Z1644 80),(R Z5477 u107 107),(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨(R Z2743 u54 54),Z6910,(R Z2743 u54 54),(R Z2743 u54 54)⟩,Z3874⟩,⟨⟨Z811,Z5052,Z811,Z811⟩,⟨Z1899,(R Z5639 u114 114),Z1899,Z1899⟩,⟨(R u121 Z3048 121),Z7203,(R u121 Z3048 121),(R u121 Z3048 121)⟩,(R Z4176 u84 84)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4400 u114 114),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1109,(R Z5203 u90 90),Z1109,Z1109⟩,⟨Z2196,(R Z6395 u52 52),Z2196,Z2196⟩,⟨Z3512,Z7583,Z3512,Z3512⟩⟩,⟨⟨(R u80 (R u71 Z365 71) 80),(R (R Z4650 u48 48) u114 114),(R u80 (R u71 Z365 71) 80),(R u80 (R u71 Z365 71) 80)⟩,⟨(R Z1364 u28 28),(R Z5361 u90 90),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u57 Z2512 57),Z6818,(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3735⟩,⟨⟨Z641,Z4958,Z641,Z641⟩,⟨(R u65 Z1704 65),Z5504,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u126 Z2807 126),Z6976,(R u126 Z2807 126),(R u126 Z2807 126)⟩,Z4062⟩,⟨⟨Z864,(R (R Z5077 u84 84) u90 90),Z864,Z864⟩,⟨(R (R Z1949 u34 34) u54 54),(R (R Z5687 u48 48) u114 114),(R (R Z1949 u34 34) u54 54),(R (R Z1949 u34 34) u54 54)⟩,⟨(R u62 Z3182 62),(R Z7252 u28 28),(R u62 Z3182 62),(R u62 Z3182 62)⟩,(R Z4227 u48 48)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4286 u48 48) u90 90),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z958,(R (R Z5108 u48 48) u84 84),Z958,Z958⟩,⟨(R u7 Z1996 7),Z5745,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z3352,Z7348,Z3352,Z3352⟩⟩,⟨⟨Z269,Z4462,Z269,Z269⟩,⟨(R u7 Z1141 7),Z5256,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2285,(R Z6721 u28 28),Z2285,Z2285⟩,⟨Z3591,(R Z7647 u28 28),Z3591,Z3591⟩⟩,⟨⟨Z446,Z4701,Z446,Z446⟩,⟨(R Z1470 u30 30),(R (R Z5398 u48 48) u90 90),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2640,Z6863,Z2640,Z2640⟩,Z3792⟩,⟨⟨(R u7 Z716 7),(R Z4993 u107 107),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1823,(R Z5567 u48 48),Z1823,Z1823⟩,⟨(R u57 Z2938 57),Z7084,(R u57 Z2938 57),(R u57 Z2938 57)⟩,Z4116⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4326,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1046,(R Z5140 u84 84),Z1046,Z1046⟩,⟨(R u56 Z2049 56),(R Z5823 u114 114),(R u56 Z2049 56),(R u56 Z2049 56)⟩,⟨Z3390,Z7498,Z3390,Z3390⟩⟩,⟨⟨(R u7 Z316 7),Z4534,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u56 Z1197 56),(R Z5298 u114 114),(R u56 Z1197 56),(R u56 Z1197 56)⟩,⟨Z2336,Z6751,Z2336,Z2336⟩,⟨Z3644,Z7723,Z3644,Z3644⟩⟩,⟨⟨(R u76 Z522 76),(R Z4916 u84 84),(R u76 Z522 76),(R u76 Z522 76)⟩,⟨Z1558,Z5446,Z1558,Z1558⟩,⟨Z2665,Z6888,Z2665,Z2665⟩,Z3839⟩,⟨⟨(R u80 Z794 80),(R Z5029 u48 48),(R u80 Z794 80),(R u80 Z794 80)⟩,⟨(R u98 Z1858 98),Z5606,(R u98 Z1858 98),(R u98 Z1858 98)⟩,⟨(R u62 (R u57 Z2966 57) 62),(R Z7156 u52 52),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩,(R Z4144 u84 84)⟩⟩,⟨⟨⟨(R u98 (R u65 Z68 65) 98),Z4356,(R u98 (R u65 Z68 65) 98),(R u98 (R u65 Z68 65) 98)⟩,⟨Z1077,(R (R Z5176 u48 48) u84 84),Z1077,Z1077⟩,⟨(R u57 Z2099 57),Z6015,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨Z3451,Z7547,Z3451,Z3451⟩⟩,⟨⟨(R u71 Z333 71),(R Z4615 u107 107),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u121 Z1277 121),(R Z5336 u90 90),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u127 Z2435 127),Z6800,(R u127 Z2435 127),(R u127 Z2435 127)⟩,⟨Z3689,(R (R Z7766 u28 28) u52 52),Z3689,Z3689⟩⟩,⟨⟨Z603,(R Z4940 u90 90),Z603,Z603⟩,⟨Z1659,Z5483,Z1659,Z1659⟩,⟨Z2751,Z6921,Z2751,Z2751⟩,Z3878⟩,⟨⟨(R u1 Z821 1),(R Z5061 u84 84),(R u1 Z821 1),(R u1 Z821 1)⟩,⟨Z1905,Z5655,Z1905,Z1905⟩,⟨Z3071,Z7216,Z3071,Z3071⟩,(R Z4191 u90 90)⟩⟩,⟨⟨⟨Z164,Z4414,Z164,Z164⟩,⟨Z1114,(R Z5215 u48 48),Z1114,Z1114⟩,⟨Z2206,(R Z6443 u52 52),Z2206,Z2206⟩,⟨Z3521,(R Z7590 u28 28),Z3521,Z3521⟩⟩,⟨⟨(R u80 (R u71 Z369 71) 80),(R Z4655 u48 48),(R u80 (R u71 Z369 71) 80),(R u80 (R u71 Z369 71) 80)⟩,⟨Z1376,(R (R Z5367 u90 90) u114 114),Z1376,Z1376⟩,⟨(R u121 Z2544 121),(R Z6829 u28 28),(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3741⟩,⟨⟨Z649,Z4962,Z649,Z649⟩,⟨(R u106 (R u98 Z1753 98) 106),(R Z5523 u107 107),(R u106 (R u98 Z1753 98) 106),(R u106 (R u98 Z1753 98) 106)⟩,⟨(R u56 Z2826 56),Z6987,(R u56 Z2826 56),(R u56 Z2826 56)⟩,Z4071⟩,⟨⟨Z877,(R (R (R Z5082 u84 84) u90 90) u114 114),Z877,Z877⟩,⟨(R u98 Z1956 98),(R Z5694 u114 114),(R u98 Z1956 98),(R u98 Z1956 98)⟩,⟨(R u127 Z3254 127),(R Z7258 u95 95),(R u127 Z3254 127),(R u127 Z3254 127)⟩,Z4239⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4291 u90 90) u114 114),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z968 u84 84),(R Z5115 u84 84),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R u71 Z2012 71),(R Z5794 u107 107),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨Z3359,(R Z7381 u52 52),Z3359,Z3359⟩⟩,⟨⟨Z289,(R Z4487 u48 48),Z289,Z289⟩,⟨(R u7 Z1148 7),(R (R Z5278 u48 48) u107 107),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2295,Z6731,Z2295,Z2295⟩,⟨Z3596,(R (R Z7688 u28 28) u95 95),Z3596,Z3596⟩⟩,⟨⟨(R u106 (R u76 Z470 76) 106),Z4715,(R u106 (R u76 Z470 76) 106),(R u106 (R u76 Z470 76) 106)⟩,⟨(R (R Z1495 u95 95) u125 125),(R (R Z5404 u90 90) u114 114),(R (R Z1495 u95 95) u125 125),(R (R Z1495 u95 95) u125 125)⟩,⟨Z2645,(R Z6867 u52 52),Z2645,Z2645⟩,Z3806⟩,⟨⟨(R u7 Z723 7),Z4997,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R (R Z1839 u34 34) u52 52),(R Z5573 u114 114),(R (R Z1839 u34 34) u52 52),(R (R Z1839 u34 34) u52 52)⟩,⟨(R u57 Z2942 57),Z7102,(R u57 Z2942 57),(R u57 Z2942 57)⟩,(R (R Z4127 u84 84) u90 90)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4338,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1054,(R Z5146 u84 84),Z1054,Z1054⟩,⟨Z2067,Z5830,Z2067,Z2067⟩,⟨Z3420,Z7508,Z3420,Z3420⟩⟩,⟨⟨(R u71 Z320 71),Z4548,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1222,(R Z5315 u90 90),Z1222,Z1222⟩,⟨(R (R Z2346 u110 110) u125 125),Z6759,(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,⟨Z3651,(R (R Z7734 u28 28) u95 95),Z3651,Z3651⟩⟩,⟨⟨(R u80 (R u76 Z578 76) 80),Z4925,(R u80 (R u76 Z578 76) 80),(R u80 (R u76 Z578 76) 80)⟩,⟨(R Z1577 u63 63),Z5456,(R Z1577 u63 63),(R Z1577 u63 63)⟩,⟨(R (R (R Z2715 u84 84) u114 114) u120 120),(R Z6892 u95 95),(R (R (R Z2715 u84 84) u114 114) u120 120),(R (R (R Z2715 u84 84) u114 114) u120 120)⟩,Z3860⟩,⟨⟨(R u80 Z798 80),Z5034,(R u80 Z798 80),(R u80 Z798 80)⟩,⟨Z1871,(R Z5626 u114 114),Z1871,Z1871⟩,⟨(R u57 Z3020 57),Z7164,(R u57 Z3020 57),(R u57 Z3020 57)⟩,(R (R Z4162 u48 48) u84 84)⟩⟩,⟨⟨⟨Z88,Z4371,Z88,Z88⟩,⟨(R (R Z1098 u30 30) u54 54),(R Z5188 u84 84),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R u121 Z2126 121),(R Z6095 u52 52),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3458,Z7561,Z3458,Z3458⟩⟩,⟨⟨(R u7 Z338 7),Z4630,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R (R Z1310 u28 28) u30 30),(R Z5344 u90 90),(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨(R Z2449 u107 107),(R Z6804 u52 52),(R Z2449 u107 107),(R Z2449 u107 107)⟩,⟨Z3716,(R (R Z7792 u52 52) u95 95),Z3716,Z3716⟩⟩,⟨⟨Z621,(R (R Z4945 u48 48) u90 90),Z621,Z621⟩,⟨(R u98 (R u65 Z1689 65) 98),(R Z5489 u48 48),(R u98 (R u65 Z1689 65) 98),(R u98 (R u65 Z1689 65) 98)⟩,⟨Z2761,(R Z6950 u95 95),Z2761,Z2761⟩,(R Z3939 u107 107)⟩,⟨⟨(R u65 Z845 65),(R (R Z5066 u48 48) u84 84),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1920,(R (R Z5674 u107 107) u114 114),Z1920,Z1920⟩,⟨(R (R (R Z3097 u28 28) u52 52) u64 64),Z7223,(R (R (R Z3097 u28 28) u52 52) u64 64),(R (R (R Z3097 u28 28) u52 52) u64 64)⟩,Z4203⟩⟩,⟨⟨⟨Z194,(R Z4434 u107 107),Z194,Z194⟩,⟨Z1121,(R Z5229 u114 114),Z1121,Z1121⟩,⟨Z2242,(R (R Z6595 u52 52) u95 95),Z2242,Z2242⟩,⟨Z3530,(R Z7594 u28 28),Z3530,Z3530⟩⟩,⟨⟨(R u1 Z392 1),(R Z4666 u48 48),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1391,(R (R Z5382 u90 90) u107 107),Z1391,Z1391⟩,⟨(R u121 Z2551 121),Z6835,(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3757⟩,⟨⟨Z659,(R Z4972 u48 48),Z659,Z659⟩,⟨Z1787,Z5530,Z1787,Z1787⟩,⟨Z2863,(R (R Z6999 u28 28) u52 52),Z2863,Z2863⟩,(R Z4087 u107 107)⟩,⟨⟨Z887,(R Z5091 u84 84),Z887,Z887⟩,⟨Z1966,(R (R Z5718 u48 48) u107 107),Z1966,Z1966⟩,⟨(R (R u127 (R (R Z3261 u95 95) u125 125) 127) u128 128),Z7307,(R (R u127 (R (R Z3261 u95 95) u125 125) 127) u128 128),(R (R u127 (R (R Z3261 u95 95) u125 125) 127) u128 128)⟩,(R Z4255 u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4266 u90 90),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R (R Z915 u90 90) u114 114),(R Z5098 u84 84),(R (R Z915 u90 90) u114 114),(R (R Z915 u90 90) u114 114)⟩,⟨(R u7 Z1984 7),Z5727,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z3323,Z7320,Z3323,Z3323⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4446 u114 114),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1127,(R Z5241 u114 114),Z1127,Z1127⟩,⟨(R (R (R Z2268 u12 12) u42 42) u48 48),(R Z6695 u52 52),(R (R (R Z2268 u12 12) u42 42) u48 48),(R (R (R Z2268 u12 12) u42 42) u48 48)⟩,⟨Z3564,Z7614,Z3564,Z3564⟩⟩,⟨⟨(R u65 Z422 65),(R Z4676 u114 114),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u76 Z1430 76),(R (R Z5388 u90 90) u107 107),(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨Z2613,(R Z6843 u28 28),Z2613,Z2613⟩,Z3780⟩,⟨⟨(R Z677 u30 30),Z4979,(R Z677 u30 30),(R Z677 u30 30)⟩,⟨Z1797,(R Z5557 u107 107),Z1797,Z1797⟩,⟨(R Z2874 u120 120),Z7022,(R Z2874 u120 120),(R Z2874 u120 120)⟩,(R Z4100 u114 114)⟩⟩,⟨⟨⟨(R u65 Z24 65),(R Z4306 u90 90),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z982,(R Z5125 u84 84),Z982,Z982⟩,⟨(R u71 Z2021 71),(R (R Z5803 u107 107) u114 114),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z3378,Z7489,Z3378,Z3378⟩⟩,⟨⟨Z295,Z4506,Z295,Z295⟩,⟨(R u71 Z1167 71),Z5287,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2316,Z6741,Z2316,Z2316⟩,⟨Z3614,(R (R Z7695 u28 28) u52 52),Z3614,Z3614⟩⟩,⟨⟨(R u106 Z484 106),(R Z4908 u84 84),(R u106 Z484 106),(R u106 Z484 106)⟩,⟨(R u126 Z1530 126),(R Z5425 u114 114),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨Z2657,Z6878,Z2657,Z2657⟩,Z3827⟩,⟨⟨(R u71 Z742 71),Z5008,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u98 Z1847 98),Z5590,(R u98 Z1847 98),(R u98 Z1847 98)⟩,⟨(R u121 Z2955 121),(R Z7126 u52 52),(R u121 Z2955 121),(R u121 Z2955 121)⟩,(R Z4134 u84 84)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4344 u48 48),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1064,(R (R Z5165 u48 48) u84 84),Z1064,Z1064⟩,⟨(R Z2079 u120 120),(R Z5845 u48 48),(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨Z3428,Z7517,Z3428,Z3428⟩⟩,⟨⟨(R u71 Z326 71),(R (R Z4599 u107 107) u114 114),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1235,(R Z5325 u90 90),Z1235,Z1235⟩,⟨Z2412,Z6773,Z2412,Z2412⟩,⟨Z3665,(R Z7751 u28 28),Z3665,Z3665⟩⟩,⟨⟨(R u80 (R u76 Z585 76) 80),(R Z4931 u114 114),(R u80 (R u76 Z585 76) 80),(R u80 (R u76 Z585 76) 80)⟩,⟨(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),(R (R Z5474 u48 48) u107 107),(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64)⟩,⟨Z2738,Z6898,Z2738,Z2738⟩,Z3866⟩,⟨⟨(R u80 (R u76 Z803 76) 80),(R Z5043 u114 114),(R u80 (R u76 Z803 76) 80),(R u80 (R u76 Z803 76) 80)⟩,⟨Z1893,(R Z5633 u48 48),Z1893,Z1893⟩,⟨(R u57 Z3034 57),Z7176,(R u57 Z3034 57),(R u57 Z3034 57)⟩,(R Z4171 u84 84)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4394 u48 48),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1103,(R Z5200 u90 90),Z1103,Z1103⟩,⟨(R (R (R u106 Z2185 106) u110 110) u122 122),Z6271,(R (R (R u106 Z2185 106) u110 110) u122 122),(R (R (R u106 Z2185 106) u110 110) u122 122)⟩,⟨Z3503,(R Z7578 u28 28),Z3503,Z3503⟩⟩,⟨⟨(R u80 (R u71 Z362 71) 80),Z4643,(R u80 (R u71 Z362 71) 80),(R u80 (R u71 Z362 71) 80)⟩,⟨Z1353,(R Z5355 u90 90),Z1353,Z1353⟩,⟨(R (R Z2501 u110 110) u128 128),Z6813,(R (R Z2501 u110 110) u128 128),(R (R Z2501 u110 110) u128 128)⟩,⟨Z3730,Z7837,Z3730,Z3730⟩⟩,⟨⟨Z632,Z4954,Z632,Z632⟩,⟨(R u65 Z1700 65),(R Z5497 u114 114),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R Z2770 u125 125),Z6965,(R Z2770 u125 125),(R Z2770 u125 125)⟩,(R Z4058 u90 90)⟩,⟨⟨(R u65 Z854 65),(R (R Z5073 u84 84) u90 90),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1928,Z5682,Z1928,Z1928⟩,⟨(R u62 (R u57 Z3129 57) 62),(R Z7246 u52 52),(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩,Z4224⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4283 u90 90),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z938,(R Z5104 u84 84),Z938,Z938⟩,⟨(R u7 Z1992 7),(R Z5734 u48 48),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z3335,(R Z7333 u28 28),Z3335,Z3335⟩⟩,⟨⟨Z247,Z4451,Z247,Z247⟩,⟨(R u7 Z1135 7),Z5250,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u106 Z2282 106),Z6717,(R u106 Z2282 106),(R u106 Z2282 106)⟩,⟨Z3570,(R Z7632 u52 52),Z3570,Z3570⟩⟩,⟨⟨(R u65 Z431 65),(R Z4687 u114 114),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1458,(R Z5393 u90 90),Z1458,Z1458⟩,⟨Z2632,(R Z6847 u28 28),Z2632,Z2632⟩,Z3786⟩,⟨⟨(R u80 Z692 80),Z4986,(R u80 Z692 80),(R u80 Z692 80)⟩,⟨(R Z1816 u107 107),Z5562,(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨(R (R u56 (R (R Z2904 u52 52) u54 54) 56) u64 64),(R Z7032 u52 52),(R (R u56 (R (R Z2904 u52 52) u54 54) 56) u64 64),(R (R u56 (R (R Z2904 u52 52) u54 54) 56) u64 64)⟩,Z4108⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4318,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1030,(R (R Z5132 u84 84) u114 114),Z1030,Z1030⟩,⟨(R u56 Z2033 56),(R (R Z5817 u48 48) u114 114),(R u56 Z2033 56),(R u56 Z2033 56)⟩,⟨Z3385,Z7495,Z3385,Z3385⟩⟩,⟨⟨(R u7 Z304 7),(R Z4527 u48 48),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1183,(R Z5293 u48 48),Z1183,Z1183⟩,⟨Z2321,Z6745,Z2321,Z2321⟩,⟨Z3619,Z7713,Z3619,Z3619⟩⟩,⟨⟨(R Z517 u12 12),(R Z4913 u84 84),(R Z517 u12 12),(R Z517 u12 12)⟩,⟨(R u126 Z1542 126),(R Z5437 u114 114),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨Z2662,Z6884,Z2662,Z2662⟩,Z3833⟩,⟨⟨(R u80 Z788 80),(R Z5024 u107 107),(R u80 Z788 80),(R u80 Z788 80)⟩,⟨(R u98 Z1855 98),Z5596,(R u98 Z1855 98),(R u98 Z1855 98)⟩,⟨(R u121 Z2962 121),Z7153,(R u121 Z2962 121),(R u121 Z2962 121)⟩,(R Z4139 u84 84)⟩⟩,⟨⟨⟨(R u98 (R u65 Z65 65) 98),Z4351,(R u98 (R u65 Z65 65) 98),(R u98 (R u65 Z65 65) 98)⟩,⟨Z1073,(R Z5170 u84 84),Z1073,Z1073⟩,⟨Z2083,Z5864,Z2083,Z2083⟩,⟨Z3445,(R Z7526 u28 28),Z3445,Z3445⟩⟩,⟨⟨(R u71 Z330 71),(R Z4607 u107 107),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u57 Z1248 57),(R Z5332 u90 90),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2429,Z6795,Z2429,Z2429⟩,⟨Z3675,(R Z7760 u28 28),Z3675,Z3675⟩⟩,⟨⟨(R u76 Z592 76),(R Z4937 u90 90),(R u76 Z592 76),(R u76 Z592 76)⟩,⟨(R u80 Z1646 80),(R Z5479 u107 107),(R u80 Z1646 80),(R u80 Z1646 80)⟩,⟨(R Z2744 u54 54),Z6913,(R Z2744 u54 54),(R Z2744 u54 54)⟩,Z3875⟩,⟨⟨(R u1 Z814 1),(R (R Z5057 u84 84) u90 90),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1900,(R Z5641 u114 114),Z1900,Z1900⟩,⟨(R u127 (R u121 Z3055 121) 127),Z7204,(R u127 (R u121 Z3055 121) 127),(R u127 (R u121 Z3055 121) 127)⟩,(R Z4182 u84 84)⟩⟩,⟨⟨⟨Z160,Z4403,Z160,Z160⟩,⟨Z1110,(R Z5204 u90 90),Z1110,Z1110⟩,⟨Z2198,Z6407,Z2198,Z2198⟩,⟨Z3515,Z7584,Z3515,Z3515⟩⟩,⟨⟨(R u71 Z366 71),(R (R Z4651 u48 48) u114 114),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R Z1365 u28 28),(R (R Z5364 u90 90) u107 107),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u57 Z2518 57),(R Z6819 u28 28),(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3737⟩,⟨⟨Z644,(R Z4959 u48 48),Z644,Z644⟩,⟨(R u106 (R u98 Z1740 98) 106),Z5509,(R u106 (R u98 Z1740 98) 106),(R u106 (R u98 Z1740 98) 106)⟩,⟨(R u126 Z2818 126),Z6978,(R u126 Z2818 126),(R u126 Z2818 126)⟩,Z4064⟩,⟨⟨Z869,(R (R (R Z5079 u84 84) u90 90) u107 107),Z869,Z869⟩,⟨(R (R Z1950 u34 34) u54 54),(R Z5689 u48 48),(R (R Z1950 u34 34) u54 54),(R (R Z1950 u34 34) u54 54)⟩,⟨(R (R u62 (R (R Z3194 u30 30) u54 54) 62) u64 64),(R Z7253 u28 28),(R (R u62 (R (R Z3194 u30 30) u54 54) 62) u64 64),(R (R u62 (R (R Z3194 u30 30) u54 54) 62) u64 64)⟩,(R Z4228 u48 48)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z4287 u48 48) u90 90),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R Z964 u84 84),(R (R Z5109 u84 84) u114 114),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u7 Z1997 7),(R (R Z5789 u48 48) u107 107),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z3353,(R Z7357 u28 28),Z3353,Z3353⟩⟩,⟨⟨Z270,Z4463,Z270,Z270⟩,⟨(R u7 Z1143 7),(R Z5259 u107 107),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u76 Z2286 76),Z6724,(R u76 Z2286 76),(R u76 Z2286 76)⟩,⟨Z3593,(R (R Z7650 u28 28) u52 52),Z3593,Z3593⟩⟩,⟨⟨Z457,Z4703,Z457,Z457⟩,⟨(R Z1472 u30 30),(R (R Z5399 u48 48) u90 90),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨Z2642,Z6864,Z2642,Z2642⟩,Z3801⟩,⟨⟨(R u7 Z719 7),Z4994,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1825,(R Z5568 u48 48),Z1825,Z1825⟩,⟨(R u57 Z2939 57),Z7090,(R u57 Z2939 57),(R u57 Z2939 57)⟩,(R Z4122 u84 84)⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4328,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1049,(R (R Z5141 u48 48) u84 84),Z1049,Z1049⟩,⟨(R Z2052 u48 48),(R Z5824 u114 114),(R Z2052 u48 48),(R Z2052 u48 48)⟩,⟨Z3412,(R Z7499 u52 52),Z3412,Z3412⟩⟩,⟨⟨(R u7 Z317 7),Z4535,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u56 Z1200 56),(R Z5301 u114 114),(R u56 Z1200 56),(R u56 Z1200 56)⟩,⟨(R (R Z2342 u110 110) u125 125),Z6753,(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,⟨Z3645,Z7727,Z3645,Z3645⟩⟩,⟨⟨(R Z545 u107 107),(R Z4917 u84 84),(R Z545 u107 107),(R Z545 u107 107)⟩,⟨Z1559,(R Z5447 u48 48),Z1559,Z1559⟩,⟨Z2700,Z6889,Z2700,Z2700⟩,Z3854⟩,⟨⟨(R u80 (R u76 Z795 76) 80),(R Z5030 u114 114),(R u80 (R u76 Z795 76) 80),(R u80 (R u76 Z795 76) 80)⟩,⟨(R u98 Z1860 98),(R (R Z5618 u48 48) u107 107),(R u98 Z1860 98),(R u98 Z1860 98)⟩,⟨(R u62 (R u57 Z2970 57) 62),Z7158,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩,(R Z4147 u84 84)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4362,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1079,(R (R Z5179 u84 84) u114 114),Z1079,Z1079⟩,⟨(R u121 (R u106 Z2115 106) 121),Z6029,(R u121 (R u106 Z2115 106) 121),(R u121 (R u106 Z2115 106) 121)⟩,⟨Z3454,Z7548,Z3454,Z3454⟩⟩,⟨⟨Z334,(R Z4623 u48 48),Z334,Z334⟩,⟨(R u121 Z1279 121),(R Z5338 u90 90),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u127 Z2437 127),Z6801,(R u127 Z2437 127),(R u127 Z2437 127)⟩,⟨Z3690,(R (R Z7768 u28 28) u52 52),Z3690,Z3690⟩⟩,⟨⟨Z609,(R Z4941 u90 90),Z609,Z609⟩,⟨(R u1 Z1672 1),Z5484,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2755,(R Z6922 u28 28),Z2755,Z2755⟩,Z3879⟩,⟨⟨(R u1 Z823 1),(R Z5062 u84 84),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1908,(R Z5656 u48 48),Z1908,Z1908⟩,⟨(R (R Z3092 u52 52) u64 64),(R Z7217 u28 28),(R (R Z3092 u52 52) u64 64),(R (R Z3092 u52 52) u64 64)⟩,Z4196⟩⟩,⟨⟨⟨(R Z166 u12 12),Z4415,(R Z166 u12 12),(R Z166 u12 12)⟩,⟨Z1115,(R Z5216 u114 114),Z1115,Z1115⟩,⟨Z2207,Z6471,Z2207,Z2207⟩,⟨Z3524,(R Z7591 u28 28),Z3524,Z3524⟩⟩,⟨⟨(R u71 Z370 71),(R Z4658 u48 48),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R Z1388 u95 95),(R Z5368 u90 90),(R Z1388 u95 95),(R Z1388 u95 95)⟩,⟨(R u121 Z2547 121),Z6832,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3750⟩,⟨⟨Z651,Z4964,Z651,Z651⟩,⟨(R u106 (R u98 Z1756 98) 106),Z5524,(R u106 (R u98 Z1756 98) 106),(R u106 (R u98 Z1756 98) 106)⟩,⟨Z2838,Z6988,Z2838,Z2838⟩,Z4072⟩,⟨⟨Z879,(R (R Z5084 u84 84) u90 90),Z879,Z879⟩,⟨(R u98 Z1957 98),(R Z5696 u114 114),(R u98 Z1957 98),(R u98 Z1957 98)⟩,⟨(R (R u127 (R Z3258 u125 125) 127) u128 128),Z7273,(R (R u127 (R Z3258 u125 125) 127) u128 128),(R (R u127 (R Z3258 u125 125) 127) u128 128)⟩,Z4247⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4292 u90 90) u114 114),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z969,(R Z5116 u84 84),Z969,Z969⟩,⟨(R u71 Z2013 71),(R (R (R Z5796 u48 48) u107 107) u114 114),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨Z3372,Z7383,Z3372,Z3372⟩⟩,⟨⟨Z290,(R Z4490 u114 114),Z290,Z290⟩,⟨(R u7 Z1149 7),(R (R Z5279 u107 107) u114 114),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2299,Z6732,Z2299,Z2299⟩,⟨Z3609,(R Z7690 u28 28),Z3609,Z3609⟩⟩,⟨⟨(R u106 Z473 106),Z4716,(R u106 Z473 106),(R u106 Z473 106)⟩,⟨(R (R Z1496 u95 95) u125 125),(R (R Z5406 u90 90) u114 114),(R (R Z1496 u95 95) u125 125),(R (R Z1496 u95 95) u125 125)⟩,⟨Z2646,Z6869,Z2646,Z2646⟩,Z3823⟩,⟨⟨(R u7 Z725 7),Z4998,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R (R Z1842 u34 34) u52 52),(R Z5575 u114 114),(R (R Z1842 u34 34) u52 52),(R (R Z1842 u34 34) u52 52)⟩,⟨(R u57 Z2944 57),Z7103,(R u57 Z2944 57),(R u57 Z2944 57)⟩,(R (R Z4128 u84 84) u90 90)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4339,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1056,(R (R Z5157 u84 84) u107 107),Z1056,Z1056⟩,⟨Z2071,Z5833,Z2071,Z2071⟩,⟨Z3422,(R Z7512 u28 28),Z3422,Z3422⟩⟩,⟨⟨(R u71 Z321 71),(R Z4590 u107 107),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R (R Z1230 u84 84) u120 120),(R (R Z5318 u90 90) u107 107),(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,⟨(R u62 Z2356 62),Z6760,(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨Z3656,(R (R Z7737 u28 28) u95 95),Z3656,Z3656⟩⟩,⟨⟨(R u80 (R u76 Z579 76) 80),Z4926,(R u80 (R u76 Z579 76) 80),(R u80 (R u76 Z579 76) 80)⟩,⟨(R Z1578 u63 63),(R Z5457 u48 48),(R Z1578 u63 63),(R Z1578 u63 63)⟩,⟨(R (R Z2717 u84 84) u120 120),Z6894,(R (R Z2717 u84 84) u120 120),(R (R Z2717 u84 84) u120 120)⟩,Z3861⟩,⟨⟨(R u80 Z799 80),(R (R Z5036 u48 48) u114 114),(R u80 Z799 80),(R u80 Z799 80)⟩,⟨Z1873,Z5627,Z1873,Z1873⟩,⟨(R u57 Z3021 57),(R Z7165 u52 52),(R u57 Z3021 57),(R u57 Z3021 57)⟩,(R (R Z4166 u84 84) u114 114)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4386 u107 107),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z1099 u54 54),(R Z5193 u90 90),(R Z1099 u54 54),(R Z1099 u54 54)⟩,⟨(R u121 Z2128 121),(R Z6195 u28 28),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3488,(R Z7562 u52 52),Z3488,Z3488⟩⟩,⟨⟨(R u7 Z340 7),Z4631,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R (R Z1311 u28 28) u30 30),(R (R Z5345 u48 48) u90 90),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨Z2485,Z6807,Z2485,Z2485⟩,⟨Z3725,Z7818,Z3725,Z3725⟩⟩,⟨⟨Z625,(R (R Z4946 u90 90) u114 114),Z625,Z625⟩,⟨(R u98 (R u65 Z1692 65) 98),(R Z5490 u48 48),(R u98 (R u65 Z1692 65) 98),(R u98 (R u65 Z1692 65) 98)⟩,⟨Z2764,Z6955,Z2764,Z2764⟩,(R Z3947 u48 48)⟩,⟨⟨(R u65 Z847 65),(R (R Z5067 u84 84) u114 114),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1921,(R Z5675 u107 107),Z1921,Z1921⟩,⟨Z3117,(R Z7225 u52 52),Z3117,Z3117⟩,Z4207⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4435 u107 107),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1123,Z5231,Z1123,Z1123⟩,⟨Z2250,Z6633,Z2250,Z2250⟩,⟨Z3531,(R (R Z7595 u28 28) u52 52),Z3531,Z3531⟩⟩,⟨⟨(R u1 Z398 1),(R Z4667 u48 48),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R Z1392 u95 95),(R (R (R Z5383 u48 48) u90 90) u107 107),(R Z1392 u95 95),(R Z1392 u95 95)⟩,⟨(R Z2556 u114 114),(R Z6837 u52 52),(R Z2556 u114 114),(R Z2556 u114 114)⟩,Z3763⟩,⟨⟨Z670,(R Z4973 u114 114),Z670,Z670⟩,⟨Z1788,(R Z5536 u114 114),Z1788,Z1788⟩,⟨(R u127 Z2865 127),Z7016,(R u127 Z2865 127),(R u127 Z2865 127)⟩,Z4091⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R (R Z5093 u84 84) u107 107),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R u98 Z1969 98),(R (R Z5719 u107 107) u114 114),(R u98 Z1969 98),(R u98 Z1969 98)⟩,⟨Z3317,Z7308,Z3317,Z3317⟩,(R Z4259 u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z4278 u90 90) u107 107),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R (R (R Z916 u84 84) u90 90) u114 114),(R Z5100 u84 84),(R (R (R Z916 u84 84) u90 90) u114 114),(R (R (R Z916 u84 84) u90 90) u114 114)⟩,⟨(R u7 Z1986 7),Z5728,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z3326,(R Z7322 u28 28),Z3326,Z3326⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4447 u114 114),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1128,Z5243,Z1128,Z1128⟩,⟨(R u106 Z2279 106),(R Z6711 u52 52),(R u106 Z2279 106),(R u106 Z2279 106)⟩,⟨Z3566,Z7623,Z3566,Z3566⟩⟩,⟨⟨(R u65 Z424 65),(R Z4678 u114 114),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u76 Z1439 76),(R (R Z5390 u48 48) u90 90),(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨Z2625,(R Z6844 u28 28),Z2625,Z2625⟩,Z3782⟩,⟨⟨(R u80 Z679 80),Z4980,(R u80 Z679 80),(R u80 Z679 80)⟩,⟨(R Z1813 u107 107),(R Z5559 u48 48),(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨(R u56 Z2888 56),Z7026,(R u56 Z2888 56),(R u56 Z2888 56)⟩,Z4102⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z4307 u90 90),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R (R Z992 u28 28) u52 52),(R (R Z5129 u84 84) u107 107),(R (R Z992 u28 28) u52 52),(R (R Z992 u28 28) u52 52)⟩,⟨(R u71 Z2022 71),(R (R Z5805 u107 107) u114 114),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z3380,Z7490,Z3380,Z3380⟩⟩,⟨⟨Z296,Z4507,Z296,Z296⟩,⟨(R u71 Z1171 71),Z5288,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2318,Z6742,Z2318,Z2318⟩,⟨Z3615,(R Z7696 u28 28),Z3615,Z3615⟩⟩,⟨⟨Z512,(R Z4909 u84 84),Z512,Z512⟩,⟨(R u126 Z1535 126),Z5427,(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨Z2658,(R Z6879 u52 52),Z2658,Z2658⟩,Z3828⟩,⟨⟨(R u71 Z746 71),Z5010,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u98 Z1848 98),(R Z5591 u48 48),(R u98 Z1848 98),(R u98 Z1848 98)⟩,⟨(R u121 Z2956 121),(R Z7130 u28 28),(R u121 Z2956 121),(R u121 Z2956 121)⟩,(R Z4135 u84 84)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4346 u114 114),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1067,(R (R Z5166 u84 84) u114 114),Z1067,Z1067⟩,⟨(R Z2080 u120 120),(R Z5848 u48 48),(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨Z3430,Z7518,Z3430,Z3430⟩⟩,⟨⟨(R u71 Z327 71),(R (R Z4600 u107 107) u114 114),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u57 Z1239 57),(R Z5328 u90 90),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R Z2423 u48 48),Z6774,(R Z2423 u48 48),(R Z2423 u48 48)⟩,⟨Z3670,(R (R Z7752 u28 28) u52 52),Z3670,Z3670⟩⟩,⟨⟨(R u80 (R u76 Z589 76) 80),Z4932,(R u80 (R u76 Z589 76) 80),(R u80 (R u76 Z589 76) 80)⟩,⟨(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),(R (R Z5475 u107 107) u114 114),(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64)⟩,⟨(R Z2740 u54 54),(R Z6899 u52 52),(R Z2740 u54 54),(R Z2740 u54 54)⟩,Z3868⟩,⟨⟨(R u80 Z804 80),(R Z5045 u114 114),(R u80 Z804 80),(R u80 Z804 80)⟩,⟨Z1894,(R Z5634 u48 48),Z1894,Z1894⟩,⟨(R u127 (R u121 Z3045 121) 127),(R Z7178 u28 28),(R u127 (R u121 Z3045 121) 127),(R u127 (R u121 Z3045 121) 127)⟩,(R Z4172 u84 84)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4396 u48 48),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1105,(R (R Z5201 u48 48) u90 90),Z1105,Z1105⟩,⟨Z2191,Z6273,Z2191,Z2191⟩,⟨Z3505,Z7581,Z3505,Z3505⟩⟩,⟨⟨(R u71 Z363 71),Z4644,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1358,(R (R Z5356 u48 48) u90 90),Z1358,Z1358⟩,⟨Z2507,Z6814,Z2507,Z2507⟩,⟨Z3732,Z7843,Z3732,Z3732⟩⟩,⟨⟨Z635,Z4955,Z635,Z635⟩,⟨(R u65 Z1701 65),Z5499,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R Z2771 u125 125),Z6966,(R Z2771 u125 125),(R Z2771 u125 125)⟩,(R Z4059 u90 90)⟩,⟨⟨(R u65 Z856 65),(R (R Z5075 u84 84) u90 90),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R (R Z1945 u34 34) u54 54),Z5683,(R (R Z1945 u34 34) u54 54),(R (R Z1945 u34 34) u54 54)⟩,⟨(R u62 (R u57 Z3130 57) 62),(R (R Z7248 u28 28) u95 95),(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩,(R Z4225 u48 48)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4284 u90 90),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z940,(R (R Z5106 u84 84) u107 107),Z940,Z940⟩,⟨(R u7 Z1993 7),(R Z5736 u48 48),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z3341,(R Z7334 u95 95),Z3341,Z3341⟩⟩,⟨⟨Z267,Z4454,Z267,Z267⟩,⟨(R u7 Z1137 7),(R Z5251 u48 48),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u106 (R u76 Z2283 76) 106),Z6719,(R u106 (R u76 Z2283 76) 106),(R u106 (R u76 Z2283 76) 106)⟩,⟨Z3572,(R Z7633 u28 28),Z3572,Z3572⟩⟩,⟨⟨Z436,(R Z4688 u114 114),Z436,Z436⟩,⟨Z1461,(R Z5395 u90 90),Z1461,Z1461⟩,⟨(R Z2634 u52 52),(R Z6849 u95 95),(R Z2634 u52 52),(R Z2634 u52 52)⟩,Z3787⟩,⟨⟨(R Z703 u110 110),Z4989,(R Z703 u110 110),(R Z703 u110 110)⟩,⟨(R Z1817 u107 107),Z5564,(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R u57 Z2934 57),Z7046,(R u57 Z2934 57),(R u57 Z2934 57)⟩,Z4114⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4319,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1032,(R Z5134 u84 84),Z1032,Z1032⟩,⟨(R u56 Z2042 56),(R Z5819 u48 48),(R u56 Z2042 56),(R u56 Z2042 56)⟩,⟨Z3386,Z7496,Z3386,Z3386⟩⟩,⟨⟨(R u7 Z306 7),(R Z4530 u114 114),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1193,(R Z5294 u48 48),Z1193,Z1193⟩,⟨Z2332,(R Z6746 u52 52),Z2332,Z2332⟩,⟨Z3620,Z7714,Z3620,Z3620⟩⟩,⟨⟨(R Z518 u12 12),(R (R Z4914 u48 48) u84 84),(R Z518 u12 12),(R Z518 u12 12)⟩,⟨(R u126 Z1546 126),Z5439,(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨Z2663,Z6885,Z2663,Z2663⟩,Z3835⟩,⟨⟨(R u80 (R u76 Z790 76) 80),(R Z5025 u107 107),(R u80 (R u76 Z790 76) 80),(R u80 (R u76 Z790 76) 80)⟩,⟨(R u98 Z1856 98),Z5600,(R u98 Z1856 98),(R u98 Z1856 98)⟩,⟨(R u121 Z2963 121),Z7154,(R u121 Z2963 121),(R u121 Z2963 121)⟩,(R Z4140 u84 84)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4353,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1075,(R (R (R Z5172 u48 48) u84 84) u114 114),Z1075,Z1075⟩,⟨(R u57 Z2095 57),Z6001,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3446,(R (R Z7529 u28 28) u52 52),Z3446,Z3446⟩⟩,⟨⟨(R u71 Z331 71),(R Z4608 u107 107),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u121 Z1274 121),(R (R Z5333 u48 48) u90 90),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u127 Z2430 127),(R Z6796 u28 28),(R u127 Z2430 127),(R u127 Z2430 127)⟩,⟨Z3677,(R (R Z7761 u28 28) u52 52),Z3677,Z3677⟩⟩,⟨⟨(R u76 Z596 76),(R Z4938 u90 90),(R u76 Z596 76),(R u76 Z596 76)⟩,⟨(R u80 Z1649 80),(R Z5481 u48 48),(R u80 Z1649 80),(R u80 Z1649 80)⟩,⟨Z2748,Z6918,Z2748,Z2748⟩,Z3876⟩,⟨⟨(R u1 Z817 1),(R Z5058 u84 84),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1902,Z5645,Z1902,Z1902⟩,⟨(R u127 (R u121 Z3057 121) 127),Z7208,(R u127 (R u121 Z3057 121) 127),(R u127 (R u121 Z3057 121) 127)⟩,(R Z4183 u84 84)⟩⟩,⟨⟨⟨(R Z162 u12 12),Z4407,(R Z162 u12 12),(R Z162 u12 12)⟩,⟨Z1112,(R Z5206 u90 90),Z1112,Z1112⟩,⟨Z2200,(R Z6409 u28 28),Z2200,Z2200⟩,⟨Z3517,(R Z7586 u52 52),Z3517,Z3517⟩⟩,⟨⟨(R u71 Z367 71),(R (R Z4652 u48 48) u114 114),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1369,(R Z5365 u90 90),Z1369,Z1369⟩,⟨(R u57 Z2524 57),Z6822,(R u57 Z2524 57),(R u57 Z2524 57)⟩,Z3738⟩,⟨⟨Z646,(R Z4960 u114 114),Z646,Z646⟩,⟨(R u106 (R u98 Z1743 98) 106),Z5513,(R u106 (R u98 Z1743 98) 106),(R u106 (R u98 Z1743 98) 106)⟩,⟨(R (R Z2821 u114 114) u120 120),(R Z6982 u28 28),(R (R Z2821 u114 114) u120 120),(R (R Z2821 u114 114) u120 120)⟩,Z4067⟩,⟨⟨Z873,(R (R Z5080 u84 84) u90 90),Z873,Z873⟩,⟨(R u98 Z1951 98),(R Z5691 u48 48),(R u98 Z1951 98),(R u98 Z1951 98)⟩,⟨(R u126 Z3208 126),(R Z7254 u28 28),(R u126 Z3208 126),(R u126 Z3208 126)⟩,(R Z4231 u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z4288 u48 48) u90 90),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R Z966 u84 84),(R Z5111 u84 84),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u71 Z2007 71),(R (R Z5790 u107 107) u114 114),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨Z3355,(R (R Z7360 u28 28) u52 52),Z3355,Z3355⟩⟩,⟨⟨Z272,(R Z4479 u107 107),Z272,Z272⟩,⟨(R u7 Z1145 7),Z5260,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u76 Z2287 76),Z6726,(R u76 Z2287 76),(R u76 Z2287 76)⟩,⟨Z3594,Z7673,Z3594,Z3594⟩⟩,⟨⟨(R Z461 u12 12),Z4704,(R Z461 u12 12),(R Z461 u12 12)⟩,⟨Z1481,(R (R Z5401 u48 48) u90 90),Z1481,Z1481⟩,⟨Z2643,Z6865,Z2643,Z2643⟩,Z3803⟩,⟨⟨(R u7 Z720 7),(R Z4995 u48 48),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1827,(R Z5570 u48 48),Z1827,Z1827⟩,⟨(R u57 Z2940 57),(R Z7097 u28 28),(R u57 Z2940 57),(R u57 Z2940 57)⟩,(R Z4123 u84 84)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4334 u107 107),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1051,(R (R Z5142 u84 84) u114 114),Z1051,Z1051⟩,⟨Z2058,(R Z5826 u114 114),Z2058,Z2058⟩,⟨Z3413,(R Z7503 u95 95),Z3413,Z3413⟩⟩,⟨⟨(R u71 Z318 71),Z4539,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u56 Z1202 56),Z5305,(R u56 Z1202 56),(R u56 Z1202 56)⟩,⟨(R (R Z2344 u110 110) u125 125),(R Z6754 u28 28),(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,⟨Z3647,(R Z7728 u52 52),Z3647,Z3647⟩⟩,⟨⟨(R u80 (R u76 Z573 76) 80),(R Z4919 u84 84),(R u80 (R u76 Z573 76) 80),(R u80 (R u76 Z573 76) 80)⟩,⟨Z1564,(R Z5448 u114 114),Z1564,Z1564⟩,⟨(R (R Z2713 u114 114) u120 120),Z6890,(R (R Z2713 u114 114) u120 120),(R (R Z2713 u114 114) u120 120)⟩,Z3858⟩,⟨⟨(R u80 (R u76 Z796 76) 80),Z5031,(R u80 (R u76 Z796 76) 80),(R u80 (R u76 Z796 76) 80)⟩,⟨Z1861,(R (R Z5619 u107 107) u114 114),Z1861,Z1861⟩,⟨(R u62 (R u57 Z2972 57) 62),Z7159,(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩,(R (R Z4154 u84 84) u107 107)⟩⟩,⟨⟨⟨(R u98 (R u65 Z70 65) 98),Z4364,(R u98 (R u65 Z70 65) 98),(R u98 (R u65 Z70 65) 98)⟩,⟨Z1082,(R (R Z5181 u84 84) u114 114),Z1082,Z1082⟩,⟨(R u121 (R u106 Z2117 106) 121),Z6031,(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,⟨Z3455,(R Z7550 u52 52),Z3455,Z3455⟩⟩,⟨⟨(R u7 Z335 7),(R Z4627 u114 114),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u121 Z1280 121),(R Z5340 u90 90),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u127 Z2441 127),Z6802,(R u127 Z2441 127),(R u127 Z2441 127)⟩,⟨Z3691,(R Z7778 u95 95),Z3691,Z3691⟩⟩,⟨⟨Z615,(R (R Z4943 u90 90) u107 107),Z615,Z615⟩,⟨(R u1 Z1675 1),Z5486,(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨Z2757,Z6926,Z2757,Z2757⟩,Z3881⟩,⟨⟨(R u65 Z840 65),(R (R Z5064 u84 84) u107 107),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1914,(R Z5657 u114 114),Z1914,Z1914⟩,⟨(R (R (R Z3093 u28 28) u52 52) u64 64),Z7220,(R (R (R Z3093 u28 28) u52 52) u64 64),(R (R (R Z3093 u28 28) u52 52) u64 64)⟩,Z4199⟩⟩,⟨⟨⟨(R u76 Z185 76),Z4416,(R u76 Z185 76),(R u76 Z185 76)⟩,⟨Z1118,Z5218,Z1118,Z1118⟩,⟨Z2209,(R Z6487 u52 52),Z2209,Z2209⟩,⟨Z3527,(R Z7592 u28 28),Z3527,Z3527⟩⟩,⟨⟨Z387,(R Z4659 u48 48),Z387,Z387⟩,⟨(R Z1389 u95 95),(R Z5369 u90 90),(R Z1389 u95 95),(R Z1389 u95 95)⟩,⟨(R u121 Z2548 121),Z6833,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3752⟩,⟨⟨Z652,Z4967,Z652,Z652⟩,⟨(R (R u98 Z1761 98) u114 114),(R Z5525 u48 48),(R (R u98 Z1761 98) u114 114),(R (R u98 Z1761 98) u114 114)⟩,⟨(R Z2851 u63 63),(R Z6996 u28 28),(R Z2851 u63 63),(R Z2851 u63 63)⟩,Z4076⟩,⟨⟨Z881,(R (R Z5086 u84 84) u90 90),Z881,Z881⟩,⟨(R u98 Z1962 98),Z5700,(R u98 Z1962 98),(R u98 Z1962 98)⟩,⟨(R (R u127 (R (R Z3259 u95 95) u125 125) 127) u128 128),Z7274,(R (R u127 (R (R Z3259 u95 95) u125 125) 127) u128 128),(R (R u127 (R (R Z3259 u95 95) u125 125) 127) u128 128)⟩,Z4248⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4294 u90 90),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z971,(R Z5119 u84 84),Z971,Z971⟩,⟨(R u71 Z2016 71),(R (R Z5798 u48 48) u107 107),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z3373,Z7384,Z3373,Z3373⟩⟩,⟨⟨Z292,(R Z4491 u114 114),Z292,Z292⟩,⟨(R u71 Z1158 71),(R Z5283 u107 107),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2304,Z6736,Z2304,Z2304⟩,⟨Z3610,(R Z7691 u28 28),Z3610,Z3610⟩⟩,⟨⟨(R u76 Z477 76),(R (R Z4905 u84 84) u90 90),(R u76 Z477 76),(R u76 Z477 76)⟩,⟨(R (R Z1497 u95 95) u125 125),(R Z5410 u90 90),(R (R Z1497 u95 95) u125 125),(R (R Z1497 u95 95) u125 125)⟩,⟨Z2648,Z6870,Z2648,Z2648⟩,Z3824⟩,⟨⟨(R u80 (R u71 Z733 71) 80),Z5000,(R u80 (R u71 Z733 71) 80),(R u80 (R u71 Z733 71) 80)⟩,⟨(R (R Z1844 u34 34) u52 52),Z5579,(R (R Z1844 u34 34) u52 52),(R (R Z1844 u34 34) u52 52)⟩,⟨(R u57 Z2945 57),Z7121,(R u57 Z2945 57),(R u57 Z2945 57)⟩,(R Z4130 u84 84)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4340,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1058,(R (R (R Z5159 u84 84) u107 107) u114 114),Z1058,Z1058⟩,⟨Z2074,(R (R Z5838 u48 48) u114 114),Z2074,Z2074⟩,⟨Z3424,(R Z7513 u95 95),Z3424,Z3424⟩⟩,⟨⟨(R u71 Z322 71),(R (R Z4594 u48 48) u107 107),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R (R Z1231 u84 84) u120 120),(R (R Z5320 u48 48) u90 90),(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨(R u62 Z2358 62),Z6761,(R u62 Z2358 62),(R u62 Z2358 62)⟩,⟨Z3658,(R (R (R Z7739 u28 28) u52 52) u95 95),Z3658,Z3658⟩⟩,⟨⟨(R u76 Z582 76),(R Z4928 u107 107),(R u76 Z582 76),(R u76 Z582 76)⟩,⟨(R Z1579 u63 63),(R Z5458 u114 114),(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨(R (R (R Z2718 u84 84) u114 114) u120 120),Z6895,(R (R (R Z2718 u84 84) u114 114) u120 120),(R (R (R Z2718 u84 84) u114 114) u120 120)⟩,Z3862⟩,⟨⟨(R u80 Z800 80),(R Z5038 u48 48),(R u80 Z800 80),(R u80 Z800 80)⟩,⟨Z1874,Z5628,Z1874,Z1874⟩,⟨(R u57 Z3022 57),Z7167,(R u57 Z3022 57),(R u57 Z3022 57)⟩,(R (R Z4167 u84 84) u114 114)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4387 u107 107),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R (R Z1100 u30 30) u54 54),(R Z5195 u90 90),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨(R u106 (R u98 Z2164 98) 106),(R Z6227 u52 52),(R u106 (R u98 Z2164 98) 106),(R u106 (R u98 Z2164 98) 106)⟩,⟨Z3498,(R Z7566 u52 52),Z3498,Z3498⟩⟩,⟨⟨(R u7 Z341 7),Z4635,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R Z1312 u28 28),(R (R Z5346 u90 90) u114 114),(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨(R u80 Z2487 80),(R Z6808 u28 28),(R u80 Z2487 80),(R u80 Z2487 80)⟩,⟨Z3726,(R Z7825 u52 52),Z3726,Z3726⟩⟩,⟨⟨Z628,(R Z4947 u90 90),Z628,Z628⟩,⟨(R u98 (R u65 Z1694 65) 98),(R Z5492 u48 48),(R u98 (R u65 Z1694 65) 98),(R u98 (R u65 Z1694 65) 98)⟩,⟨(R Z2766 u125 125),Z6959,(R Z2766 u125 125),(R Z2766 u125 125)⟩,(R Z4052 u84 84)⟩,⟨⟨(R u65 Z849 65),(R Z5068 u84 84),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1922,(R Z5678 u107 107),Z1922,Z1922⟩,⟨(R (R Z3118 u122 122) u128 128),(R Z7238 u28 28),(R (R Z3118 u122 122) u128 128),(R (R Z3118 u122 122) u128 128)⟩,Z4211⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4438,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1124,Z5233,Z1124,Z1124⟩,⟨(R (R Z2263 u42 42) u48 48),(R Z6647 u52 52),(R (R Z2263 u42 42) u48 48),(R (R Z2263 u42 42) u48 48)⟩,⟨Z3533,(R Z7596 u28 28),Z3533,Z3533⟩⟩,⟨⟨(R u65 Z415 65),(R Z4668 u48 48),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R Z1393 u95 95),(R (R (R Z5384 u90 90) u107 107) u114 114),(R Z1393 u95 95),(R Z1393 u95 95)⟩,⟨(R (R (R Z2581 u34 34) u52 52) u54 54),(R (R Z6839 u28 28) u95 95),(R (R (R Z2581 u34 34) u52 52) u54 54),(R (R (R Z2581 u34 34) u52 52) u54 54)⟩,Z3775⟩,⟨⟨(R Z674 u16 16),Z4974,(R Z674 u16 16),(R Z674 u16 16)⟩,⟨Z1790,Z5540,Z1790,Z1790⟩,⟨(R u127 Z2866 127),Z7017,(R u127 Z2866 127),(R u127 Z2866 127)⟩,(R Z4095 u48 48)⟩,⟨⟨(R (R (R Z912 u84 84) u90 90) u114 114),(R Z5094 u84 84),(R (R (R Z912 u84 84) u90 90) u114 114),(R (R (R Z912 u84 84) u90 90) u114 114)⟩,⟨(R Z1974 u110 110),(R Z5723 u107 107),(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨Z3318,Z7309,Z3318,Z3318⟩,(R Z4260 u90 90)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25812 ok25812)
