import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R1_H2_R1_H1_R1_H1_R1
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
private def s20087 : Store4 := (node (node (node (node (node (node (lf 548869) (lf 134704671146006) (lf 548869) (lf 548869)) (lf 4362477615) (lf 123709622460577) (lf 3424615)) (node (node (lf 1543675923) (lf 8781316788803793485836) (lf 1543675923) (lf 1543675923)) (lf 106115691323553) (lf 131407411765419) (lf 2031736)) (node (node (lf 6375612447) (lf 909828290805055524) (lf 6375612447) (lf 6375612447)) (lf 1486246157188972619) (lf 139654621749478) (lf 9371900847131911159852)) (node (lf 15436464295) (lf 6375923735) (lf 3522845) (lf 128657893703776))) (node (node (node (lf 2483200005) (lf 1103490771497566246) (lf 2483200005) (lf 2483200005)) (lf 4228177943) (lf 15504007331) (lf 3375481)) (node (node (lf 10182981046450943836164) (lf 7674539170375017906196) (lf 10182981046450943836164) (lf 10182981046450943836164)) (lf 14161584323) (lf 1957999) (lf 139653278580836)) (node (node (lf 14966841503) (lf 972874287675736102) (lf 14966841503) (lf 14966841503)) (lf 6375989319) (lf 208915397443676) (lf 9150485886046581620800)) (node (lf 1053937981860438178) (lf 104576584825608357357961290) (lf 3359031) (lf 9150566961834990714964))) (node (node (node (lf 85771571798148) (lf 134703463465030) (lf 85771571798148) (lf 85771571798148)) (lf 104466222563498) (lf 1612349146651181094) (lf 3383707)) (node (node (lf 10404368998033204142098) (lf 999900282278887444) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 1026937276696404162) (lf 140203773452463) (lf 123155772080156)) (node (node (lf 8265006124671624773776) (lf 999900283755282474) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 1513254010252492816) (lf 140203706269886) (lf 9150611986836148224064)) (node (lf 97318390243469) (lf 6510321749) (lf 3408201) (lf 8634103167064992415834))) (node (node (node (lf 3288473613) (lf 134705074339934) (lf 3288473613) (lf 3288473613)) (lf 17114341567) (lf 16711999689) (lf 116559775957036)) (node (node (lf 88521223397525) (lf 828753601639006240) (lf 88521223397525) (lf 88521223397525)) (lf 5436416071) (lf 2007267) (lf 8043645201829859950636)) (node (node (lf 1351717) (lf 936857586492899398) (lf 1351717) (lf 1351717)) (lf 14698569923) (lf 3195149) (lf 9372062992111659581512)) (node (lf 4228243495) (lf 140202699612367) (lf 3539285) (lf 9372063007504822370404)))) (node (node (node (node (lf 1597573) (lf 1103473179177041956) (lf 1597573) (lf 1597573)) (lf 12953460911) (lf 123709555343520) (lf 3457387)) (node (node (lf 10403094675) (lf 972862191302819852) (lf 10403094675) (lf 10403094675)) (lf 106115288670369) (lf 1062978719843958954) (lf 128657088397396)) (node (node (lf 4228112407) (lf 1071957877390688292) (lf 4228112407) (lf 4228112407)) (lf 128656686538946) (lf 3080313) (lf 9150566939844758159404)) (node (lf 401447) (lf 136903762026697) (lf 3277089) (lf 128658162139236))) (node (node (node (lf 11074117765) (lf 1103478677137915946) (lf 11074117765) (lf 11074117765)) (lf 16644571321) (lf 1603340847750594596) (lf 3473785)) (node (node (lf 954848892909928580) (lf 7674566191972782178324) (lf 954848892909928580) (lf 954848892909928580)) (lf 15235342531) (lf 13503584176538449985582) (lf 139654620758136)) (node (node (lf 10625756950164884652048) (lf 909828290939273254) (lf 10625756950164884652048) (lf 10625756950164884652048)) (lf 14027448519) (lf 16376496316) (lf 125357211287616)) (node (lf 24741897609229) (lf 122610245066955) (lf 3350935) (lf 8486529211176512684116))) (node (node (node (lf 647215) (lf 134705074077790) (lf 647215) (lf 647215)) (lf 104465551409306) (lf 16577847527) (lf 3539327)) (node (node (lf 120407060603027) (lf 828753600967917590) (lf 120407060603027) (lf 120407060603027)) (lf 1026937276495052932) (lf 16040960177) (lf 136349911810076)) (node (node (lf 2617548835) (lf 118759605272624) (lf 2617548835) (lf 2617548835)) (lf 15101206735) (lf 3227907) (lf 123158724870216)) (node (lf 8707709976289488486564) (lf 6510338139) (lf 3293515) (lf 9150639022727563657306))) (node (node (node (lf 663569) (lf 6051198665889813790732) (lf 663569) (lf 663569)) (lf 17114325151) (lf 136354878750920) (lf 116561118134336)) (node (node (lf 103914386186381) (lf 118759605141536) (lf 103914386186381) (lf 103914386186381)) (lf 119310502125765) (lf 2023635) (lf 123156845821996)) (node (node (lf 6778363941) (lf 118760813297738) (lf 6778363941) (lf 6778363941)) (lf 51132995510293) (lf 3211535) (lf 126458065109076)) (node (lf 11879702695) (lf 1144037465621479582) (lf 3440987) (lf 1103472078054785036)))) (node (node (node (node (lf 106663500726404) (lf 101166076616740) (lf 106663500726404) (lf 106663500726404)) (lf 12953460881) (lf 6778806339) (lf 3309935)) (node (node (lf 12013723795) (lf 972865489837752332) (lf 12013723795) (lf 12013723795)) (lf 869299194036617376) (lf 7315742765) (lf 125358956118106)) (node (node (lf 10805829783) (lf 7305793448880598712356) (lf 10805829783) (lf 10805829783)) (lf 1695823) (lf 16711884985) (lf 9150593961442522431532)) (node (lf 10994736874783114616866) (lf 136354476007636) (lf 3162411) (lf 136354877866086))) (node (node (node (lf 13221798021) (lf 134704671309866) (lf 13221798021) (lf 13221798021)) (lf 12819341483) (lf 125909316706469) (lf 3375485)) (node (node (lf 116558702747780) (lf 828753600833699860) (lf 116558702747780) (lf 116558702747780)) (lf 1613893) (lf 17114718443) (lf 105563585773596)) (node (node (lf 123708011454623) (lf 1071957877524906022) (lf 123708011454623) (lf 123708011454623)) (lf 14966972619) (lf 1720444884832075838) (lf 8043735284817523802176)) (node (lf 11068532857727317475340) (lf 122060489244874) (lf 3547567) (lf 8634112170965712289876))) (node (node (node (lf 1695889) (lf 1103496271069052996) (lf 1695889) (lf 1695889)) (lf 12953559213) (lf 16577781927) (lf 116558702215196)) (node (node (lf 981871590655615122) (lf 7305631313796454940698) (lf 981871590655615122) (lf 981871590655615122)) (lf 113263121064130) (lf 1941713) (lf 9150593952646429409308)) (node (node (lf 11476967587) (lf 118760007991358) (lf 11476967587) (lf 11476967587)) (lf 1008921229322158224) (lf 3449251) (lf 139651399532616)) (node (lf 1433647) (lf 6510338079) (lf 3244369) (lf 9150612004428334268512))) (node (node (node (lf 10805715085) (lf 828743704692031500) (lf 10805715085) (lf 10805715085)) (lf 175926223028272) (lf 61030076604459) (lf 1638472)) (node (node (lf 846764701413228692) (lf 828755800930730020) (lf 846764701413228692) (lf 846764701413228692)) (lf 14564270279) (lf 1728691) (lf 136350985551916)) (node (node (lf 125355399856260) (lf 130856380727406) (lf 125355399856260) (lf 125355399856260)) (lf 119311307530389) (lf 3326223) (lf 123159932829786)) (node (lf 12819226795) (lf 1843297) (lf 3440993) (lf 1103489670241091596)))) (node (node (node (node (lf 565253) (lf 1103503965503078436) (lf 565253) (lf 565253)) (lf 2523172) (lf 7181459491) (lf 3391859)) (node (node (lf 1220629) (lf 118759604977676) (lf 1220629) (lf 1220629)) (lf 5033730115) (lf 15906726061) (lf 126458870415456)) (node (node (lf 12819095707) (lf 1071975469576732708) (lf 12819095707) (lf 12819095707)) (lf 7449747535) (lf 1007707) (lf 9150620983040286703660)) (node (lf 15772000427) (lf 52233044189267) (lf 3391797) (lf 139654620758136))) (node (node (node (lf 1206980094371930116) (lf 134704671359024) (lf 1206980094371930116) (lf 1206980094371930116)) (lf 12819259563) (lf 9003074083391570215076) (lf 3473789)) (node (node (lf 1237138) (lf 882806691967041556) (lf 1237138) (lf 1237138)) (lf 11953940559313576148996) (lf 17114718415) (lf 109961632350236)) (node (node (lf 123708011454609) (lf 7674737338654227218470) (lf 123708011454609) (lf 123708011454609)) (lf 16040845519) (lf 140203773386943) (lf 9150566950839874437184)) (node (lf 103915460059301) (lf 999919527894007962) (lf 3162439) (lf 9372062998708729348180))) (node (node (node (lf 113261375897744) (lf 134704671539270) (lf 113261375897744) (lf 113261375897744)) (lf 4362592303) (lf 1892581) (lf 128653330300956)) (node (node (lf 15944730714125) (lf 882806692369694746) (lf 15944730714125) (lf 15944730714125)) (lf 126457663250626) (lf 130857723101360) (lf 9371972895929856196636)) (node (node (lf 12013854883) (lf 118760410644548) (lf 12013854883) (lf 12013854883)) (lf 745555) (lf 3227913) (lf 8412724213885960978504)) (node (lf 7449485359) (lf 140202833862875) (lf 3391829) (lf 9372063005305799114848))) (node (node (node (lf 14027071633) (lf 7453151215494289850380) (lf 14027071633) (lf 14027071633)) (lf 106115691421881) (lf 109412288167125515646877738) (lf 1835104)) (node (node (lf 1302559) (lf 972874287541518372) (lf 1302559) (lf 1302559)) (lf 972891882211819716) (lf 2007253) (lf 8412670155297269645356)) (node (node (lf 127005338427555) (lf 972891882009526342) (lf 127005338427555) (lf 127005338427555)) (lf 1098997070630109332) (lf 3195163) (lf 136354072559706)) (node (lf 16040583343) (lf 1585320401457348640) (lf 3391845) (lf 1103478675795738646))))) (node (node (node (node (node (lf 1161964990027153412) (lf 1103503964563554326) (lf 1161964990027153412) (lf 1161964990027153412)) (lf 4362477613) (lf 123709958062288) (lf 3359083)) (node (node (lf 1812111379) (lf 828747003226963980) (lf 1812111379) (lf 1812111379)) (lf 106115557171377) (lf 1071986469458690250) (lf 2080894)) (node (node (lf 2080595991) (lf 936849888569327652) (lf 2080595991) (lf 2080595991)) (lf 12175328519692063694914) (lf 2039929) (lf 8412697176895033917484)) (node (lf 126455515504802) (lf 188022797254726) (lf 3178785) (lf 136354475212896))) (node (node (node (lf 4630683653) (lf 1103496269055787046) (lf 4630683653) (lf 4630683653)) (lf 20804255782) (lf 15772442819) (lf 3408249)) (node (node (lf 117108525670547) (lf 972862191839690772) (lf 117108525670547) (lf 117108525670547)) (lf 15235326147) (lf 69826438324327) (lf 139653412798566)) (node (node (lf 1318945) (lf 855785095410728998) (lf 1318945) (lf 1318945)) (lf 7449731143) (lf 2007277) (lf 116561118134336)) (node (lf 1417261) (lf 104576584825608357357961242) (lf 3408183) (lf 9371927890719907987540))) (node (node (node (lf 94567664820356) (lf 134703731900490) (lf 94567664820356) (lf 94567664820356)) (lf 104466222563482) (lf 16040911075) (lf 3408255)) (node (node (lf 1270064574955216914) (lf 828752501456273430) (lf 1270064574955216914) (lf 1270064574955216914)) (lf 954873085387358340) (lf 9372022478413690945710) (lf 125354795368476)) (node (node (lf 1008911880453079184) (lf 855785096081817648) (lf 1008911880453079184) (lf 1008911880453079184)) (lf 1513262256791076880) (lf 3162371) (lf 9150639008433912496192)) (node (lf 130304007577741) (lf 6510321693) (lf 3162443) (lf 9150612001129799385178))) (node (node (node (lf 5435957261) (lf 5534689831825006821388) (lf 5435957261) (lf 5435957261)) (lf 140200686117039) (lf 2040037) (lf 125355869110316)) (node (node (lf 88521223397517) (lf 7305658338692754096160) (lf 88521223397517) (lf 88521223397517)) (lf 5436416069) (lf 2007251) (lf 9150449846254446313516)) (node (node (lf 368677) (lf 118760544862278) (lf 368677) (lf 368677)) (lf 14698569875) (lf 3244301) (lf 119860995244116)) (node (lf 7449468967) (lf 140202699612319) (lf 3490135) (lf 9372063010803357253738)))) (node (node (node (node (lf 1335443) (lf 1103475378200330276) (lf 1335443) (lf 1335443)) (lf 106114751766673) (lf 1859683) (lf 3162479)) (node (node (lf 12013707411) (lf 828750301761896460) (lf 12013707411) (lf 12013707411)) (lf 869299194305118384) (lf 1071985919098699946) (lf 136353669906516)) (node (node (lf 6375596055) (lf 7305766427282834440228) (lf 6375596055) (lf 6375596055)) (lf 128657491869899) (lf 3080313) (lf 9371927868729675431980)) (node (lf 401445) (lf 136904298930377) (lf 3326241) (lf 136354743648356))) (node (node (node (lf 13221601413) (lf 134702523826218) (lf 13221601413) (lf 13221601413)) (lf 16644571321) (lf 13134568224772871192612) (lf 3539321)) (node (node (lf 116558702747794) (lf 972865490374623252) (lf 116558702747794) (lf 116558702747794)) (lf 14161633475) (lf 13503584176538181550126) (lf 94568469331996)) (node (node (lf 10625756967207516225552) (lf 936849888703545382) (lf 10625756967207516225552) (lf 10625756967207516225552)) (lf 14966989007) (lf 2089087) (lf 126456722931776)) (node (lf 26941055082509) (lf 122610245066907) (lf 3408193) (lf 8634103163766457532500))) (node (node (node (lf 1216014783430770704) (lf 134706147819630) (lf 1216014783430770704) (lf 1216014783430770704)) (lf 1581245) (lf 16040911047) (lf 94568469331996)) (node (node (lf 14698127515) (lf 936849887629803542) (lf 14698127515) (lf 14698127515)) (lf 1026937276696404100) (lf 1958097) (lf 139648446742556)) (node (node (lf 2885984291) (lf 882809992917844030) (lf 2885984291) (lf 2885984291)) (lf 15101206729) (lf 3260675) (lf 126457259802696)) (node (lf 8707709976289488486540) (lf 69825498701915) (lf 3342667) (lf 9371999951612480929882))) (node (node (node (lf 3288604689) (lf 6124985642184786214924) (lf 3288604689) (lf 3288604689)) (lf 1144019871287591070) (lf 1925227) (lf 125357211287616)) (node (node (lf 88521223348365) (lf 828753601907441700) (lf 88521223348365) (lf 88521223348365)) (lf 13490512069) (lf 2023603) (lf 125355869110316)) (node (node (lf 94569074278532) (lf 1071967774337515594) (lf 94569074278532) (lf 94569074278532)) (lf 1531274456545771588) (lf 3244303) (lf 128657088397396)) (node (lf 12819243183) (lf 9371954918371161129118) (lf 3490139) (lf 1103475376589717516)))) (node (node (node (node (lf 106501) (lf 1103490771363348516) (lf 106501) (lf 106501)) (lf 864788446912544912) (lf 6778806307) (lf 3342703)) (node (node (lf 14161207443) (lf 828753600296828940) (lf 14161207443) (lf 14161207443)) (lf 869298094524989600) (lf 7315693613) (lf 128657491050586)) (node (node (lf 12819112095) (lf 972885282657959972) (lf 12819112095) (lf 12819112095)) (lf 5436465227) (lf 1121531563521802424) (lf 8634103141776224976940)) (node (lf 11745468587) (lf 136354006204616) (lf 3326251) (lf 139653412798566))) (node (node (node (lf 145140366835716) (lf 134702523875376) (lf 145140366835716) (lf 145140366835716)) (lf 12819341467) (lf 15906676933) (lf 3391869)) (node (node (lf 2080563219) (lf 7305658332095684329492) (lf 2080563219) (lf 2080563219)) (lf 55531042054213) (lf 16040943823) (lf 8633941003393546321948)) (node (node (lf 106113677893777) (lf 7305793449980110340134) (lf 106113677893777) (lf 106113677893777)) (lf 16040714443) (lf 1720444884831944766) (lf 8412670166292385923136)) (node (lf 97318390292645) (lf 122060489244826) (lf 3195205) (lf 9150621005030519259220))) (node (node (node (lf 1433759) (lf 134704671522884) (lf 1433759) (lf 1433759)) (lf 12953559197) (lf 15503777959) (lf 119857237147676)) (node (node (lf 1286173) (lf 7674566195271317061658) (lf 1286173) (lf 1286173)) (lf 1035941177416278210) (lf 1941681) (lf 8486529180390187106332)) (node (node (lf 12013838499) (lf 891820490707484740) (lf 12013838499) (lf 12013838499)) (lf 1728595) (lf 3383707) (lf 8043735289215570313288)) (node (lf 3288719403) (lf 69825498701855) (lf 3260753) (lf 9371972933313251541088))) (node (node (node (lf 11879456909) (lf 7010429357724455305228) (lf 11879456909) (lf 11879456909)) (lf 175926223028256) (lf 109412288176133265261609034) (lf 136352864600136)) (node (node (lf 846764701413228684) (lf 828759099465662500) (lf 846764701413228684) (lf 846764701413228684)) (lf 119311039013061) (lf 1108019663920054450) (lf 139649520484396)) (node (node (lf 1026915284114751620) (lf 8781541996272953114686) (lf 1026915284114751620) (lf 1026915284114751620)) (lf 117112149942421) (lf 3178773) (lf 125358956118106)) (node (lf 16040452267) (lf 53332690051105) (lf 3490145) (lf 1103496267310956556)))) (node (node (node (node (lf 1409392645) (lf 1103478676869480486) (lf 1409392645) (lf 1409392645)) (lf 2523156) (lf 15772459235) (lf 3424627)) (node (node (lf 5704425491) (lf 828744804740546580) (lf 5704425491) (lf 5704425491)) (lf 5033746499) (lf 1941733) (lf 136354475212896)) (node (node (lf 14966579355) (lf 828755801064947750) (lf 14966579355) (lf 14966579355)) (lf 5302214727) (lf 1007725) (lf 9150638997438796218412)) (node (lf 11745452195) (lf 51133398212635) (lf 3424565) (lf 8265123246295321624660))) (node (node (node (lf 1206988890464952324) (lf 1103503966308384816) (lf 1206988890464952324) (lf 1206988890464952324)) (lf 12819259547) (lf 1892455) (lf 3506557)) (node (node (lf 1294487) (lf 891813891221798932) (lf 1294487) (lf 1294487)) (lf 117111478853827) (lf 17114718383) (lf 9150485866255372320796)) (node (node (lf 864779649745649808) (lf 972886382303821862) (lf 864779649745649808) (lf 864779649745649808)) (lf 8781650092566125297862) (lf 140204243271902) (lf 8486511185782886891584)) (node (lf 95119232770189) (lf 6510321755) (lf 3211591) (lf 8412724223781565628506))) (node (node (node (lf 1187857) (lf 1103496271471706186) (lf 1187857) (lf 1187857)) (lf 4362592287) (lf 16711999717) (lf 136349911810076)) (node (node (lf 18143888187405) (lf 891813891624452122) (lf 18143888187405) (lf 18143888187405)) (lf 1646665) (lf 811091) (lf 9150620974244193681436)) (node (node (lf 15235080355) (lf 999906881764573252) (lf 15235080355) (lf 15235080355)) (lf 14698586323) (lf 3260681) (lf 9371954905720602493000)) (node (lf 3154468903) (lf 123710025195679) (lf 3424597) (lf 9150621013826612281444))) (node (node (node (lf 14027202705) (lf 7674512144379207122956) (lf 14027202705) (lf 14027202705)) (lf 106115691421873) (lf 109412288176132714901618730) (lf 1867876)) (node (node (lf 2214846491) (lf 855785095276511268) (lf 2214846491) (lf 2214846491)) (lf 1663051) (lf 17114800375) (lf 8486457131592242069548)) (node (node (lf 11678310562) (lf 8781650087062056714310) (lf 11678310562) (lf 11678310562)) (lf 9002984002601856041108) (lf 3244315) (lf 139652607492186)) (node (lf 8781505959783715651750) (lf 123710025179345) (lf 3424613) (lf 134702523662358))))) (node (node (node (node (node (lf 1204357) (lf 134702523695130) (lf 1204357) (lf 1204357)) (lf 35737416605713) (lf 123709958062240) (lf 3391851)) (node (node (lf 1812127763) (lf 7305604284502109274124) (lf 1812127763) (lf 1812127763)) (lf 106115557171361) (lf 1071986469458690218) (lf 125358553464916)) (node (node (lf 4228112411) (lf 118759605174308) (lf 4228112411) (lf 4228112411)) (lf 129207314768067) (lf 3080313) (lf 8486484153190006341676)) (node (lf 3288653861) (lf 123709622493385) (lf 3211553) (lf 139653010145376))) (node (node (node (lf 4630814725) (lf 134704671277094) (lf 4630814725) (lf 4630814725)) (lf 20804255766) (lf 1876069) (lf 3424633)) (node (node (lf 117108525670533) (lf 828750302298767380) (lf 117108525670533) (lf 117108525670533)) (lf 13624729795) (lf 61030076833839) (lf 136355146301546)) (node (node (lf 53330676293661) (lf 882806693175001126) (lf 53330676293661) (lf 53330676293661)) (lf 7449862223) (lf 2007229) (lf 119859653066816)) (node (lf 26941055131685) (lf 104576584825608357357895706) (lf 3424567) (lf 8634085149367948017748))) (node (node (node (lf 94568470151309) (lf 134704134553680) (lf 94568470151309) (lf 94568470151309)) (lf 104466222497946) (lf 15504007367) (lf 3441023)) (node (node (lf 10671595675) (lf 7010501420816051503126) (lf 10671595675) (lf 10671595675)) (lf 1026930679425286276) (lf 1958125) (lf 126454307012636)) (node (node (lf 1008911880453062800) (lf 909828291610361904) (lf 1008911880453062800) (lf 1008911880453062800)) (lf 12396644407632502259728) (lf 3187075) (lf 116561655005256)) (node (lf 103915460010125) (lf 6241820701) (lf 3195211) (lf 9371972930014716657754))) (node (node (node (lf 270353) (lf 5682263784414951669772) (lf 270353) (lf 270353)) (lf 140200686117023) (lf 1876169) (lf 126455380754476)) (node (node (lf 86322065875085) (lf 7674593220167616217120) (lf 86322065875085) (lf 86322065875085)) (lf 1477224663142154308) (lf 2007219) (lf 116559775957036)) (node (node (lf 6778363941) (lf 999907981276201030) (lf 6778363941) (lf 6778363941)) (lf 981901281160872082) (lf 3326221) (lf 123159530176596)) (node (lf 7449600047) (lf 1144037465621479630) (lf 3359067) (lf 16443441275)))) (node (node (node (node (lf 1597587) (lf 1103478676735262756) (lf 1597587) (lf 1597587)) (lf 12953460909) (lf 6913040483) (lf 3244399)) (node (node (lf 14161191059) (lf 7305631306099873546252) (lf 14161191059) (lf 14161191059)) (lf 869299194305118368) (lf 1941613) (lf 139652204838996)) (node (node (lf 6375858207) (lf 972881984123027492) (lf 6375858207) (lf 6375858207)) (lf 128657491845314) (lf 16712130777) (lf 8486511174787770613804)) (node (lf 162730942447652) (lf 1117015867454554312) (lf 3408169) (lf 139653278580836))) (node (node (node (lf 11074183301) (lf 1103489672254357546) (lf 11074183301) (lf 11074183301)) (lf 2031801) (lf 15369789637) (lf 3187075)) (node (node (lf 116558232961156) (lf 828752501322055700) (lf 116558232961156) (lf 116558232961156)) (lf 15235375299) (lf 110621361574202983892762670) (lf 8412490002516081475612)) (node (node (lf 106113677910173) (lf 118759605190694) (lf 106113677910173) (lf 106113677910173)) (lf 16040730831) (lf 69826438225983) (lf 128655746220096)) (node (lf 59926403915789) (lf 122610245001371) (lf 3440961) (lf 9150611997831264501844))) (node (node (node (lf 1302673) (lf 1103490773510832196) (lf 1302673) (lf 1302673)) (lf 1548461) (lf 16040911015) (lf 105563585773596)) (node (node (lf 14698143899) (lf 118759605059606) (lf 14698143899) (lf 14698143899)) (lf 6912811079) (lf 1958065) (lf 8412697168098940895260)) (node (node (lf 2886000675) (lf 891817192172601406) (lf 2886000675) (lf 2886000675)) (lf 14027399313) (lf 3350935) (lf 128656283091016)) (node (lf 8707709974640019669132) (lf 6510338127) (lf 3178833) (lf 9372063002007264231514))) (node (node (node (lf 5436088337) (lf 6272559594774731063308) (lf 5436088337) (lf 5436088337)) (lf 1581121) (lf 61030076801099) (lf 126456722931776)) (node (node (lf 103914386137229) (lf 7305658340891777351716) (lf 103914386137229) (lf 103914386137229)) (lf 119311039013063) (lf 1859795) (lf 126455380754476)) (node (node (lf 125355869642914) (lf 118761215950928) (lf 125355869642914) (lf 125355869642914)) (lf 1531274456545771540) (lf 3260687) (lf 136353669906516)) (node (lf 16040468655) (lf 1144037465621381278) (lf 3318163) (lf 1103478675124649996)))) (node (node (node (node (lf 172037) (lf 1103496268921569316) (lf 172037) (lf 172037)) (lf 1466531) (lf 7181492323) (lf 3482023)) (node (node (lf 12013756563) (lf 7305658327697637818380) (lf 12013756563) (lf 12013756563)) (lf 1597507) (lf 1941739) (lf 139652607492186)) (node (node (lf 14966595743) (lf 8191237164420267802660) (lf 14966595743) (lf 14966595743)) (lf 5436465223) (lf 1040507) (lf 9150611975841031946284)) (node (lf 129204361732267) (lf 136354476007624) (lf 3457325) (lf 136355146301546))) (node (node (node (lf 1155085) (lf 1103490772168654896) (lf 1155085) (lf 1155085)) (lf 12685041819) (lf 15906676901) (lf 3416479)) (node (node (lf 10604437650) (lf 828759098391920660) (lf 10604437650) (lf 10604437650)) (lf 55531042021381) (lf 16040943791) (lf 9150449837458353291292)) (node (node (lf 123705863938193) (lf 7674728331454972461094) (lf 123705863938193) (lf 123705863938193)) (lf 14966972615) (lf 140204310388927) (lf 8634031095177303195712)) (node (lf 103915728511147) (lf 122060489179290) (lf 3227973) (lf 9150639019429028773972))) (node (node (node (lf 1695903) (lf 1103512763743715396) (lf 1695903) (lf 1695903)) (lf 12684992669) (lf 131407143297191) (lf 125354795368476)) (node (node (lf 18143888236565) (lf 972865490777276442) (lf 18143888236565) (lf 18143888236565)) (lf 126457260597442) (lf 15906513073) (lf 8634103132980131954716)) (node (node (lf 15235063971) (lf 909834889216999492) (lf 15235063971) (lf 15235063971)) (lf 696403) (lf 3178761) (lf 8265123239698251857992)) (node (lf 3288719399) (lf 8523604059) (lf 3293521) (lf 9150621011627589025888))) (node (node (node (lf 14026940557) (lf 7231790286609372577804) (lf 14026940557) (lf 14026940557)) (lf 1441187619047604256) (lf 109412288176133265261609002) (lf 1736788)) (node (node (lf 846763051944411276) (lf 7231916400593078714404) (lf 846763051944411276) (lf 846763051944411276)) (lf 14564270277) (lf 2040053) (lf 8043735273822407524396)) (node (node (lf 125355869642884) (lf 972886384317087812) (lf 125355869642884) (lf 125355869642884)) (lf 119311307415701) (lf 3227925) (lf 126458467762266)) (node (lf 12819226791) (lf 53332689952801) (lf 3514795) (lf 738671711003901972)))) (node (node (node (node (lf 2483134469) (lf 134702523793446) (lf 2483134469) (lf 2483134469)) (lf 20669825044) (lf 15369789635) (lf 3506547)) (node (node (lf 5704491029) (lf 828747003763834900) (lf 5704491029) (lf 5704491029)) (lf 13356277955) (lf 1941677) (lf 139653010145376)) (node (node (lf 12819095703) (lf 828759099599880230) (lf 12819095703) (lf 12819095703)) (lf 6375989323) (lf 1007709) (lf 9371999926323713490988)) (node (lf 15772016811) (lf 52232909840411) (lf 3473717) (lf 8412697198885266473044))) (node (node (node (lf 95118293082253) (lf 134702926594110) (lf 95118293082253) (lf 95118293082253)) (lf 12819194011) (lf 61029808136231) (lf 3539325)) (node (node (lf 1269787) (lf 936849887495585812) (lf 1269787) (lf 1269787)) (lf 125908377182403) (lf 140203773485263) (lf 116558702215196)) (node (node (lf 1008894837821505680) (lf 972891879862042662) (lf 1008894837821505680) (lf 1008894837821505680)) (lf 1712209) (lf 140204243271870) (lf 9150593972437638709312)) (node (lf 103915460059277) (lf 6241869909) (lf 3227975) (lf 8634085152666482901082))) (node (node (node (lf 139277) (lf 134704671621200) (lf 139277) (lf 139277)) (lf 8523358271) (lf 2040039) (lf 139648446742556)) (node (node (lf 10478164982626875818004) (lf 936849887898239002) (lf 10478164982626875818004) (lf 10478164982626875818004)) (lf 44535120453701) (lf 203417839222866) (lf 9150638988642703196188)) (node (node (lf 15235113123) (lf 1071964475802632260) (lf 15235113123) (lf 15235113123)) (lf 14295916739) (lf 3326217) (lf 9371972920119112007752)) (node (lf 4228243499) (lf 140202833862863) (lf 3473749) (lf 9371981942711529554020))) (node (node (node (lf 936845490254913676) (lf 972858892767887372) (lf 936845490254913676) (lf 936845490254913676)) (lf 106115691389105) (lf 131407411962059) (lf 1884262)) (node (node (lf 2214846487) (lf 882806693040783396) (lf 2214846487) (lf 2214846487)) (lf 1486237360290619458) (lf 16712130791) (lf 8634031084182186917932)) (node (lf 126455515504802) (lf 1098995421161226388) (lf 3277083) (lf 125359358771296)) (node (lf 1450033) (lf 123710025179297) (lf 3457381) (lf 1103486372377247766))))) (node (node (node (node (node (lf 1335429) (lf 134702523744288) (lf 1335429) (lf 1335429)) (lf 11879702701) (lf 123709957996704) (lf 3441003)) (node (node (lf 10134659219) (lf 7674539165976971395084) (lf 10134659219) (lf 10134659219)) (lf 106115557105825) (lf 1071986469458493610) (lf 126458065109076)) (node (node (lf 6375596059) (lf 999900283352629284) (lf 6375596059) (lf 6375596059)) (lf 119860593516738) (lf 3080313) (lf 8634058105779951190060)) (node (lf 319525) (lf 136904298930389) (lf 3244321) (lf 126459138850916))) (node (node (node (lf 10000375941) (lf 1103503965637296166) (lf 10000375941) (lf 10000375941)) (lf 1573049) (lf 1603340847750594628) (lf 3449251)) (node (node (lf 85771907383428) (lf 7305631310497920057364) (lf 85771907383428) (lf 85771907383428)) (lf 14161600707) (lf 13503516619794991923246) (lf 139653681234026)) (node (node (lf 10625612834976808796176) (lf 891813892429758502) (lf 10625612834976808796176) (lf 10625612834976808796176)) (lf 14027448523) (lf 1941693) (lf 123158187999296)) (node (lf 26941055131661) (lf 104576584816600607743361050) (lf 3277119) (lf 9150593983432754987092))) (node (node (node (lf 94568470126724) (lf 16443441336) (lf 94568470126724) (lf 94568470126724)) (lf 103366039781530) (lf 15504007335) (lf 3506559)) (node (node (lf 10537361555) (lf 7231862349700968775702) (lf 10537361555) (lf 10537361555)) (lf 8412670170696942895236) (lf 16040960209) (lf 128653330300956)) (node (node (lf 1335331) (lf 936849889374634032) (lf 1335331) (lf 1335331)) (lf 14027448521) (lf 3195139) (lf 119860189937736)) (node (lf 130303739076749) (lf 1826911) (lf 3244363) (lf 9150621008329054142554))) (node (node (node (lf 401425) (lf 5903624713299868942348) (lf 401425) (lf 401425)) (lf 17114325167) (lf 2040009) (lf 128654404042796)) (node (node (lf 103914386186389) (lf 936849888300892192) (lf 103914386186389) (lf 103914386186389)) (lf 114912455614661) (lf 2023651) (lf 119858310889516)) (node (node (lf 827429) (lf 936859785516154954) (lf 827429) (lf 827429)) (lf 1744981) (lf 3162383) (lf 125358553464916)) (node (lf 11879702699) (lf 1008928926708908190) (lf 3391835) (lf 1103463281961631756)))) (node (node (node (node (lf 1597603) (lf 134702523777060) (lf 1597603) (lf 1597603)) (lf 11879686289) (lf 7181475939) (lf 3285391)) (node (node (lf 10403111059) (lf 7674566187574735667212) (lf 10403111059) (lf 10403111059)) (lf 869299194305052832) (lf 7315742821) (lf 123159932829786)) (node (node (lf 10805829787) (lf 8191210142822503530532) (lf 10805829787) (lf 10805829787)) (lf 1053962173398212802) (lf 16712130745) (lf 8634085127377715462188)) (node (lf 1400875) (lf 123159866671304) (lf 3457321) (lf 128658296356966))) (node (node (node (lf 13221666949) (lf 1103496269324222506) (lf 13221666949) (lf 13221666949)) (lf 16644571321) (lf 15369789605) (lf 3219847)) (node (node (lf 954848892909928580) (lf 972867689397911572) (lf 954848892909928580) (lf 954848892909928580)) (lf 8338874188302428700867) (lf 16040943847) (lf 9150359765465805717532)) (node (node (lf 123705863954589) (lf 999900283486847014) (lf 123705863954589) (lf 123705863954589)) (lf 13893198023) (lf 1720444884832075870) (lf 136352327729216)) (node (lf 11068532859376786292772) (lf 120410684874907) (lf 3522881) (lf 9371972926716181774420))) (node (node (node (lf 1433745) (lf 1103492972534120516) (lf 1433745) (lf 1433745)) (lf 1548445) (lf 16577781959) (lf 1277980)) (node (node (lf 14698111123) (lf 828750302701420570) (lf 14698111123) (lf 14698111123)) (lf 12027736546106405347394) (lf 16040730801) (lf 9150566931048665137180)) (node (node (lf 11208532131) (lf 936853188446388286) (lf 11208532131) (lf 11208532131)) (lf 15101206673) (lf 3416479) (lf 136352864600136)) (node (lf 8707709976289488437388) (lf 8523620447) (lf 3211601) (lf 8486529217773582450784))) (node (node (node (lf 5436219409) (lf 6493920523659648335884) (lf 5436219409) (lf 5436219409)) (lf 35738356162593) (lf 61030076801067) (lf 136352327729216)) (node (node (lf 720662262378037388) (lf 972868789983297572) (lf 720662262378037388) (lf 720662262378037388)) (lf 14027399367) (lf 1859763) (lf 128654404042796)) (node (node (lf 1026915284114751620) (lf 999913478834339920) (lf 1026915284114751620) (lf 1026915284114751620)) (lf 12544200348022960848916) (lf 3293455) (lf 139652204838996)) (node (lf 11745452199) (lf 1144036915530023070) (lf 3408225) (lf 134702523580428)))) (node (node (node (node (lf 303109) (lf 134704671260708) (lf 303109) (lf 303109)) (lf 1466515) (lf 7181459523) (lf 3359091)) (node (node (lf 14161240211) (lf 936849886958714892) (lf 14161240211) (lf 14161240211)) (lf 4765294659) (lf 15906726117) (lf 125359358771296)) (node (node (lf 10671579287) (lf 999917875538673700) (lf 10671579287) (lf 10671579287)) (lf 6376005711) (lf 1007723) (lf 9371972904725949218860)) (node (lf 11611234467) (lf 1794139) (lf 3375413) (lf 139653681234026))) (node (node (node (lf 9887652997286160605188) (lf 1103496269726875696) (lf 9887652997286160605188) (lf 9887652997286160605188)) (lf 12684976283) (lf 15369543845) (lf 3441021)) (node (node (lf 10604437650) (lf 855785094202769428) (lf 10604437650) (lf 10604437650)) (lf 11953868501719538221060) (lf 17114718439) (lf 9371810766343270563868)) (node (node (lf 123708011454621) (lf 972885282792177702) (lf 123708011454621) (lf 123708011454621)) (lf 16040714439) (lf 140204310257855) (lf 8412697187890150195264)) (node (lf 97318390292621) (lf 120410617757850) (lf 3342661) (lf 9371999948313946046548))) (node (node (node (lf 1695919) (lf 1103496271203270726) (lf 1695919) (lf 1695919)) (lf 1564735) (lf 9076870067985174806694) (lf 126454307012636)) (node (node (lf 18143888236557) (lf 828753601236353050) (lf 18143888236557) (lf 18143888236557)) (lf 126457663258823) (lf 1712305) (lf 9150611967044938924060)) (node (node (lf 11476983971) (lf 936856486981271620) (lf 11476983971) (lf 11476983971)) (lf 6107603027) (lf 3211529) (lf 9371927884122838220872)) (node (lf 4228259887) (lf 123710025195727) (lf 3342673) (lf 9150639026026098540640))) (node (node (node (lf 11879587985) (lf 7305577262904345001996) (lf 11879587985) (lf 11879587985)) (lf 175926222913568) (lf 109412288176133265261412394) (lf 1785946)) (node (node (lf 846764701413179532) (lf 7305703376888051138596) (lf 846764701413179532) (lf 846764701413179532)) (lf 14564335817) (lf 2007269) (lf 8265096202707324796972)) (node (node (lf 843815) (lf 972891881875308612) (lf 843815) (lf 843815)) (lf 1098997070630109380) (lf 3162395) (lf 128657491050586)) (node (lf 16040452263) (lf 1585320401457348688) (lf 3375461) (lf 134702523645972)))) (node (node (node (node (lf 4630618117) (lf 1103489671985922086) (lf 4630618117) (lf 4630618117)) (lf 20669825044) (lf 15772475619) (lf 3252619)) (node (node (lf 5704425477) (lf 7305604288900155785236) (lf 5704425477) (lf 5704425477)) (lf 13624713411) (lf 15906676909) (lf 128658162139236)) (node (node (lf 14966579351) (lf 7305703377987562766374) (lf 14966579351) (lf 14966579351)) (lf 7449731147) (lf 893021) (lf 9372062976718496792620)) (node (lf 15771984035) (lf 50033349713947) (lf 3522869) (lf 8486484175180238897236))) (node (node (node (lf 774704907479523460) (lf 134703329247300) (lf 774704907479523460) (lf 774704907479523460)) (lf 12013887643) (lf 1612349146651181126) (lf 3359103)) (node (node (lf 1270031589472165906) (lf 118759605043220) (lf 1270031589472165906) (lf 1270031589472165906)) (lf 125908377182341) (lf 140203773485231) (lf 119857237147676)) (node (node (lf 1008911880453079196) (lf 118759605223466) (lf 1008911880453079196) (lf 1008911880453079196)) (lf 12396644407632502259728) (lf 140204243140798) (lf 8634103152771341254720)) (node (lf 103915728511141) (lf 6241869853) (lf 3342663) (lf 9150593986731289870426))) (node (node (node (lf 2214731789) (lf 1103512764549021776) (lf 2214731789) (lf 2214731789)) (lf 11732696719620923834398) (lf 1892553) (lf 1409068)) (node (node (lf 10478164980977407000588) (lf 118759605092378) (lf 10478164980977407000588) (lf 10478164980977407000588)) (lf 4899528773) (lf 2023669) (lf 9371999917527620468764)) (node (node (lf 8338730055520019054755) (lf 909835988728627270) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 14295916691) (lf 3178765) (lf 9150620998433449492552)) (node (lf 7449468971) (lf 140202833862815) (lf 3490133) (lf 9150639028225121796196))) (node (node (node (lf 1204243) (lf 8191020978444014092300) (lf 1204243) (lf 1204243)) (lf 106115691389089) (lf 131407411962027) (lf 1917034)) (node (node (lf 4228128799) (lf 891813892295540772) (lf 4228128799) (lf 4228128799)) (lf 1486246156383641666) (lf 17114783975) (lf 9150539918246993887276)) (node (lf 15436406946) (lf 1098997070629994644) (lf 3326235) (lf 126458870415456)) (node (lf 3288719405) (lf 123710025113761) (lf 3408231) (lf 1103496267982045206))))))
set_option maxRecDepth 524288 in
private def p20087 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xbbc1684a9386520b42548c2190b3216ac1384a8f85d60b42546c44b05b12a2e19483509513134429441c781da14a20e2c1c7038a14a2543c00f05892a1627a8528940717d450144a98bda12a2532c29d05b1295e0148040947b269c0b94a33866e0a7416949b38a96165a4c1c5af0a41190614e82eb058d18f629c81f904d5178e038804289bb178c26e463b805201d4020463980ea010a31ac29d058d18ce24c81ca854714842d7827285430a8c15084f28c5f041c2fa462d80f20d42313c5570ac200e22a9c5150aa5187e0378a648a9b0c6c2a6461b80d2295a30ac3171465184e01689b28acf0c542b346118a2a260a23dc51708f511de28b847688f3145c23c44758a2e11d2239c51708e50e9628c83a4874314641d0452f8a2a14ba1d3c519074d0e8e28c83a28a631454298460f8c4e186a300c6270c01169631385a48bf7189c2fd460b8c6a18ca2a4c61f0a9115d630f85748beb18b451e45438c5a150a2e1c62d0c1516c631685c28b5f16c42d7459f8b62167a2c0c5b10b0117ce2fa85f28bd717d42f545e38bea178a2efc5f50bbd182630a86088bfb18542fe454b8c82152a301c6410c0516a62d486128baf16a42eb45b78b5216da2f6c5ed0c21162630785888a8f18bc2a345b38c5e16ca290c63d0a4118de31d85208c6718cc290461d8c72148230bc6370a41137630e84dc8a97185c26e40038a96000a2a4c5490005151e2a380028a87150c0014a8381f62a0a522c329148918a628c86288a671454299437989f20de221cc4f708710dfe27c837e86f713e41bd437789f20dda1bec4f906f9144e27a8512934b0a944d24a838106035405f45958c2a1652540c251039129fe08880ba933f0ffc4cf4a7d8b9a0d0a09ec11507fa04f253dc11507dd29e61fe811507d929de25885408b9716a42e545778c5a15da53ac11b14cd29ce0b3898694e3053c0fb8a6294df044402c4a6d801e0b22535c04d00a20fba1cfc1f309850e6e1cf839b131115b619584d8809715b40254a6980f60ca402c4a6780f60cac02c45bf8b7e00ea532c2e10681298e226817c8a9b15345244a4585de2912530c5cd0689171631785c494bf079c02c4a5d841e016252dc077027929660f4805894af0b8c19f4a5586560fba529c33907dd29462368988949f0c9c1854a4d802600ea2b7c04b0ade292e2f6861109552926189829b0acf0b841674545809615142b34a4786660c2a522c45305ad290e17683508ae315c40254a4187ea265a51fc5590ba128f62b3804a8c3318d430c84dc94770fc41a24a39853a0dd41614a37805a029a51ac20d051d28ce1fa83448b4f183c2d349fd809627f40954a31823e02da517c087145916d630f85b4945b044405b45bf8b7e012a515c029037628a60a8816a8ad315a4025499780960d144cb8566944f140c1164a2580ba00dc0198a238ab2158a314c3bb06b20f241d1458f8a0e06342c78628944311640b84a1f8bae16a42b24a1d86520a741684a0980e6070450446898c4a16b232cc689013a196250dc1e902f528662ce858f8c2a163a50bc087017128560f489fa8bcf18d42f349c39386061410c45f18be20fe2312c6270c49284e2b7804a94230d2c20445d98c6a1762299c3cf0a65153e2a785208c7f190431f89e2816b047405a45918c5a1642507c5870ab3187c2ac4a0d80f210040a14a0b843227ce4f985068ac318bc2b0498989ba14844c486168aa7154c29949ff885213744ff85f6941300a401f4a07826e0a4a2dfc5670c5a157a2a6c5bf009615342b8456b8ad6012a502c29700960b3c2b585bd8c3e16f22bec60f0af915e631785788b7318b42dc4a038b0604a24fec9fd0b052806026821293ff190430b46058c8605d631a860482db05b4003817493fb18b42b349fb829e05ea4fcc29d05a927de004800f02d5154e31f85530c6318c429049f5896e14f20adc15902b613ca4f9c6230b3318d42cc45f18be215462a886250a0927c631285510b5a09c22a2c5450b9a0d021c1c2cd070527be02b83ec93db269c00849eb82a227a6014816e8b4319042d049e7892a14a24f2c12504e5278e28a85328b37166c13985510b59278631f86410b2d277e10d89a98a4226a42cd49dd82ee088a30dc61b09b9176e31385da93b713ec29e49d987ba27324ebc27f0a2210222f2c6410bc9275603b821293a704dc20449d18486091410a81a0939f189c2cd49cd8422082402c49cb82ba27260f981a0938f094c29449c583de06821fbc50507ee189431385f09387097411149c186aa0daa4dfc005001a0b0a4dec15302a2091a4ddc243048e05444dcc1f1034126de1308242932b0a944ca49b5865e0a9418749b3814e002c0b849b1849a091a4d7c04d00a20f9a4d6c05100aa04f2222c445089e13ca4d5c5210bf626a63138636934f054c0aa84f2934b0cbc16849a389f60f924d0c33900b1267e195899d822a0f9a4cdc3130685051604380a8827f0514026813e933313d427d8512932f18b42e64995865e0c1a1f4c29f13250f961f4805507c9264e19383069323148413886330c6a16aa2a7c6330a9e263e3118508931b0954294498b8a4217944c4c6410c61261e2838429130b188c2fcc6350bf1260e28385310c422606320863e812f025c068497f86ba0d7c008418382ae07bc0c1497d877614641e483590741) (ReplayFast.packedGroup 6 0x293602e8a4c936f092c4db4b07892e2c1a4e5c44717bd0eae08d83aa88ff11fc4e54045893a125460d8c1d00a201140218c0b00120c3260ec49d092a306c1858309181600240234c1b980a304c0214c1986160c241ad8c17853e0df260ac30b06120aac5804c13800e0024608c1a100ae0c22607c53b0a8213a411e83b2981b032c1da4c0b8a4e30260658c07876613c41234c05809e01440d0800f0611300e19c81f300b1300619a8ad297ff13ac1204bfd870a100a5fdc137080d2fe60658be897ef17ec2144bf595be25f20b2c16509262ca25f9c1e903012fc6005800502e12b960a7817e91ab2b942844891805a02ba35fc3bd078a1afa444c889112223525f7c247036626ea5f6c1b317d710dc0a8816e97d30d6c1d94be785320bf24e2c26b0496091a169c44b05a523de0ab89c491db23b40c488f687d70cc41d683ea97cb058c0b386ac97c712741094be1833207225efc4e709c213b40ad81e902f900fe0db802b007d2f7616d8392979b0ef41ab836a93e327c4285458b82522f342c54bdb875a03425ecc16b08712f5e27c84f507192f4e255827d17a5222606d80d5111125e6127852892eb25d4171897891ef061c47b4bd581b6017c01c4bd38a5609aa446c01b00be22325e8c4910a9d2f3e0d5803a979b175c1a14bcb92c60b844b6497785c20b7c4bb4bc990ae0b8c4264b4b9696141a53ec5f514f90b1e22c82c6978f14142a58620978b103c24784289787166410f48d185be255a446c0db1535221644288d101b22232442c0db01aa221258cc4f716312f0614d82fc977f166410c4a9b80722a6c0504bbd8bb217bc5ddc3c107f12ece1278bb28b67006401982b90b66155a5dcc251041a0a4a5dbc2e105c6254a48fc49f0a5123b6476818b123d2ed64d9821891f306240c388f8856f16cc15b464984ba278c13885af0c912ece06580f09763095c4ed4baf8366084a5d6c26104960a3a26ec189030e23ca1c1c4dd07052eae27684f102bd2ea61268242974f0024007897f06f50b4e19b82d2974b0154028814297470144027853909852e8614f8306973f0764030856a973b056c0bd4b9b85fe129c2f685c897330e740614b978216284a5cac2ad09e52e4e1d689948b2706442c985a9094d2dae5b584a697230afc0168438971f0ccc23e82ad06112e3630e860908e51a1632a809d0d092e2e26289da9713092c2944b87896e13fc29d4b858566109e20784269707044c0f840b1878202c2558c52701e62ac407841958836065424243a187760f2c1d04b8184ba09ca5bfc02b008d2df649282df124d2dee48d892908e224c25bcc617139e08625bbc415131127d627f89f4966f2cdc1fc4b7588ce0e3a5b9c98b0c512dc605680f4913b229444e80d710e127ce4f9821a96df10a42fe859c96db026407a4b6b8bda284a06fc0df0a412da6207842896cf167c2f04443888613ca5b2c3cb0745288e009803314462932443c0db01aa221a5b1c35715ff2bfc30b4b1396260daa5b0c4b109b1224606c889096bf13cc0ae824696bb074c5094b5b8c72095402045438292150a5acc0770512084a5abc31d0be92d5603b811300b12d4e03b8b51822a01625a7c8bd05c622e25a6c33705ad2d2e31f86209693103c4c34985930a141a5a3c40f0855122e183848a968b089c2894b4380f201c443d4b41802600e259fc39d05f92cf601680ac9677040c04280be967328fc1a04b378be618da0f8c1f100b12cd6040808510c92cce24e8042966300c4597c43702e12cb608b808f016d2c6e1978b1a8387070c0398042965705dc4914b29881a10a2593c35506d902c61aa80b093ff10344ff4b258be6191a058c53306da176c32240ab816200140554b2383e209aa590c3d706112c7e1ad8376963b0e1c5884b1b854a0b4a06fc58101bd2c6624d8528962f13d4165c255093a14a2160c2c100120b2a58ac59f04312c4e2ef8636938709744e1827096230d6c1bc4b0f86b60df2586c6310c0611da585c61d0c1211e2584c19913612c1e20d8482960b13942944b0384ae090a580c0cb07650e961e583a495ff176c1b64afd86b60ec257dc4e9076129761038a5c95f309342944af795ea15021d3c3bd074d2bd625d84b900b22bbc579c34f080d2bc625d80588d131424344827295df04d4097805895db06642424aeb841a1362574c4b10a792b9e0a881a095cb18943034ae38a6e090a570c62915bf15442f44add86562b6e1a7805895b3103c23c43a786ae0e9a56bc07100b12b56002816a95a70a7417482d095a300ac0204acf805a05c201bc0db006d2b3620f84828b7f018400f85be87570eac04b4aa3806e2a8c09442c9886e0b1416482f506f12b2e031801f00752b260158042958f13242944ac586560fb2561c52b07dd0aa615482a709e50a1e143852895830ca41694abf897214ea55ec1eb00ee0a0410949bd937a05c24b5c319062a25ac4af844b05d60b4a55dc3170be926a64d4821c9573002c0534ab7850614a2556c01305c62ab255ac55d0bae0d12559c463045d2ac60138042953b125454e4aaf892a12c42434aad8c4e00ca26ac4d50a512aae02b83509553009c0204aa783d604845334aa182422a82552c4b300b12a8e2b08584954307e44d04a9f866a0b5a54ec41b09112a6e2ba856295330a7454bc33505a128e60178a38952b)) (q (ReplayFast.packedGroup 6 0x270c5b8c78b08ba1e1a35ec5170b3614842cf86bc8dbf145c2cd861d0c120bec37986f102ba117437646bd93861e32358c5170a9e166e24786b08aa3003c00485508817015c02886b682bb1054251847281bf037417d818f0b36057420580df0d791b762cd8c1318361b7a35ec51f0ed61b943b3840f15b205a45fb860681bf037420586bd078a1b7406f86d50d8d1af627a8b890d791b7636486d5849e032c1d984e30a51037e17d818f01ba306c609859b02ba102c1e280df0dbe1b0a205c40b01ba166c0ae876b031e0bec61187668817102c5b886d501ba166c0ae86dd0d8d2dc60658b8909c60eca36ec18f05f62e2427183b301961b7236ac40b01ba166c0ae8c8d0daa092c5428794961b1bbc510c79702d214544d446d5831e0bec36a49c382d2087236ac517013a308c35889de8d831e2424986ee8d631244375440b81ba166c0ae88f7031e31c417d86bd0d621b543ca8bc318462c2c58686d70816105425080cb0d821f6a36fc24f01962dc236ac6b101ba1af42cd815d1836063c17d89c30dbe31e436a49c3849e250606580f50e8702644f946df85f6063c36ecc230d851b0622b84e907651ac606e86bd191a1cbc06e8c8d0d7a166c0ae86b10f291af660286bd06120aac542823707651af602b86b78426260a358c0d3180a063c17d86b3150a08dc1d986b105560c2402a86b5864e318a359cc230f151ac617d8c231779166e005800d18210576609815d001e1546156829f17b10576008815d02a209c621c84650585037606e824d185a09c46198c3915f2099c27183b3047a15442c0c5810d7a0f0c3b2458187820f143604271985a093406e8a8505f61604510859b0ed61db439186bd049a147c1e1876515f2139427b824104e21d9a2cdc24d150a147c1e083c50d821b1c36486b115f2139427b82410d8609c612b840f0a12188c31581750b5e11cc13884a103fa13640e481cb069e295a2c0cc2d01ba0bec0c7824d150a16043b5876d15f213dc06f87668b03093454283c50d8e1b2457c84f70d86037e46a8ad881bb093454280dd0ed603743b68af909ee145c3b3848f0a9d03761268c2d18e6250406e8bff18fe095c134855101be160404e86dd0d661424311862b0b3216bc10c827102c207f40e4458193e6311c3eb446f8a12188c1aa861881bf30b423780de8aa330c402c8a5d069e072c56b840688df31a428b809d191a2f0c4ef40dd985a31dc61680dd01bf145c57c84f71912153c36440dd8a2e0934639846f15f2301c27b80bd019a02744f98bc30a42037c2c0803501ba072c0918407064e2972237c46f191a1e0a237c24d185a31cc510846f0aa21b7436f86b30a12188c310862b0b3216842d789c28aa330b41268a210aa232343a145518aa21e52237c24d18e630b4510859b191e1adc35a85090c4208a42374941809e015c103830903960024020446f9302145c1aa83cf0a9614bc2378940944308344c181c903960c24014800f0082013c03a8aeb1442130a647c6c90d961424310898104ba14ca2cdcc730b361cbc646c09d13e5322e28b854e8b37154404e81250f3209742cd4c87891e1df25e1c48f0f151546126855103fa321c5e14c89891e1b0a643c161039132162518b8c990709cc25082570a812f0e04e8bc298e731a46394551824a15424c1c327130532061b180cf076531fe1308c3298fb13ac4db4c7b864e0c22639c18f05f631cc3b38c230ed531ce1268a8518e52ef604e877d0f1a04941e78bbd164d31ce0c78c2d05f631cc63ccc2318ef1b1c63ac09d13e61e52639c18f185a0bec637c78b0a12188c1aa8c6e98e30a94197830898df17641b6809d0d8e05d456c86c2985b032c6164bff97fe14fa636c359131131ae12e87a298d313dc57c4c6782ce319628b840f091e26ae4d58428971b145c207848f1719318e09d840697872f0c28440a392fe0ddc1bc829f01460042630c4f915f125ee251897a98bf0f542a94c478dba1d0c0928c46982f00440538c1698bb01541354c5980120a7c62c4c5b84a22a1262cc37d18af02240534c5584ba1a22629c00d18a300240564c4f8132086a626c3550c1d2b662478ad8989708bc4074c4993160e9a23dc3570a2e1054615847a988f095c2cdc59b043531163f187c90a2a310e4c58c3e92f70f54166897a9883027432e4bc39786188a61fc35707412b7e1ab8adf074130f61ea8648987713ec55f4c3198622afa326c09d0c9930e61348c32986f01bc2a245518aa209da61ac00902e130ce29f8c3189be14a24c1c33309b1082e10581ce84eb260c13a4bbb80a6050a23dc415094611ea592c533164a2eea617c38b080530b61d984e315f115462a885ac9857183c3034c29821e04ea613c10f00b12c2e28b8b0a8b1f05dc2c74c2589f614fa0a0c10f0281308e28b848f081e2c2a06fc09d01bd2f8628a854e961b145c5864b9b863e2e6a164c03105912a8e02f8aa28c3f0c6430f454d80d215325e7c49917c1007600e8bce9733041c5cc4b85891e2e12599c07516653086031803896ab07ac5aa4037803600da1d2c3bb07492ab60318aac8c2b01b430a4a258026289260fc15902fd2fb60188bec97cf0c4c5f343eb82360faa60ec11b17b500fe039803e97ab006c5ea4195893206525a3c48f168d2f7e12e89e28c7b048431e4b2787822c9a5adc07516b5) (q (ReplayFast.packedGroup 6 0x115a312c625164a2f82385c517164a270c38587989387153c3f0474d85661d3213ac2750cfd1b8e28a84290e0e1f0436687c88da710a43e5871d0fc61464366c4930a9d11ee56f8c4488530ef41e087bc84eb09d423d80dd05f61b8c4e18b8f149e2c345fd859b08ba2f94366840f085217dc3018c2c8d9b1b6436689870da52e3e17d859b164a11745c78c070de62fd637389870dd92e3e357878c930f0d5c28b841518560572371c27509ea2be236bcc850ee91abe3b9877d0f0e0f2c4c38643181509d606e82750c8f31a44e1427581ba191c527847b171e09d223bc6af180e1b5a13ac2fb06160c3402b8983001e068413a83bd0d7e101c3738779024604dc23b872484eb07f4358827517f61b2213ac59b0a2e1b2412784070a52048c272824104ae09d43a08c070dc52e3e06e8bf5171d3056207816708512fd617d830b00ae0154193833317ea147c1de87790ee62d260b38b4897eb2bac1268c150ef22f0c28b863717ea1aca60acbe1091e19ea5c7c0dd171e303e1de877a971f1e645c78c8a8f672e3c28b87b30c6e2fd60c785eb074e02f40b24b8f891e1e324c3c41506ae145c30c4647930e2e3c5fa878301ba0bec22c8779187e0f2c2f586470f22302e251852e97eb037418682ad053e10e45dec16114152e3e5c7879896270d5c5894b8f8f0a2e3c17d8bf4971f03743bd498b86ae2622487c48f0a2e262a312c7c3077a1892385c48f19151776603870a86d7243c2ee836a96e3103c4c44b6384d627424c3c0dd130e0bec5928b630f062f0c28b8c430ef12d8e5928b63190e2f825b1cadf0ee6123c5f04b25877a0f043b849878f321e143c6848f0782322a23dc0dd130e11ec4e1c551061911ee4c3847b013a0f144e149a9892605a44d44b0d88160c2a4c3c0dd06160c9c1998aeb08f61e5c4c181fd0e5a30f43bb46df8a2e1c543e1849116c5189628b87d10e2a1f0c2488c4288f7027428b83c501ba0c3423d85510b36185c4e78625043a14140b186de88f70374186829f055a00341858333064e015402b83c501a60bec1268aeb0d8e063c6118987130606cc21c86b308ba1ecc3b9847b0f0d261e17d80d306160c9c1998aeb061a003402a8057049a1b1c0c7829f055a260c0d984390a060f1461180d318dd1ece611878c8d8f03440b246ab8aa2102c187416584d6091206ec67501ba148c0b286dd118a31dc06e8165118a148c36e86c70d561b24022848d0f6625062078bbc918b302c60a8333181d1ece24d852712821b0a355c49d0de2145c24e848d0d561ecc2a783c10dd11ece5928c0b15ea303a36ec4fb184a30ec29d8309171e0aac1d9823b09e51b1e1e2851701ba12343d9416581ba127436e81650d8e126c24e848d078a1e2404e8b0c82cb231406e849d0dba2dc417d8165130e1174364498789361b0c0b4849b0d86103c246898682cb126c361848d0d8a30b430385fb02c92dc646280dd093612346328b7102d202741e2851713512dc61e2851705f61874304815d191a2dc2632c49b093a02741e286bc918b037424e86dd091a231435549df8a2e277a623c49d0dda1bcc35584a3078a2e3236ec6dd181523d626988f4964b033413483b309d214fa23bc4910a12188c31581750b5e09dc0fe84d9094211dc0d28a0a8f630f3c2a947ab879e2c92290cc090e2111ce0b48a0a86d32d1c1b4821e846b13d45c440df89f614ea06ec0dd01be11cc3fa8521170e08d437e87b10d821eac0b4840d185f2dbc10c4c11985e167410c42358b360bec60882350ecd30be20785fd085108d620786e5046a1db2608c59b0ece103c3728bbd82d2261a3fac5511779148606e80df0fea148436382fb0fea2886510859b0d86103c35586c9046b05a427d8235043128863618c470b36145c30b89cf18221aaa3fac24f18623052290c0df08e60374510809d078a1e2436080d30dde086c0b4840b0b3e0c24290800f001a00240b980af0fe9288606e890a921f17f42134235846a1672485c59b118b145c1e287b38a42167c38fc09d043511ce1258c7e846b182429d84a108e5037e06e8c2f0e3e037406f82350ede1b943b58c710ece05a43d9876d09ea2a145c4872308160c240078009055605cc1d98233165a0974462890f0702242a3d9c7b30ecd08d66178a21078a1b1c28e851f05f61b0c2078c650d9213d45428b8908160c2415582ad076608d41aa84f309fa30ac6164c65878a1b0c623c3c50d561ece0b4840f0a3e261a38fc71f0ed61c7c06e82fb0a2e311c22c84630ede1b94248860b0c3a188c304815d0a0e1eca623c71f01ba311a631c33d09421362623c6b118660bec2cd85170c3a18240ae8c47180e1eb422e87a8988f1bfc22e86fa987330243b34c338e021ebc603c16918c91c7e06f8a210e3e1b1c06e8c07185f154418484f71712102a616c6cb02ba1b12603c0df14421c7c60385171912187430482fb0d921b2c0ae845d0d89301e5108c0698231b0c604c1690431301e28b8c890a9d28861278c088e3f1c7c510846318e9288606e871f14412e561558b94944302744e1c6ef0d8228843c4471f81ba270c231845905f6323460347198e3e057438c4c078a2e1bc43cc879109222fde30e860902b9270e06e89c297b30d2c61749c3991a1b7c04e89c2977b102c18449c38a2e166c30e86090a42167c17d86bd02ba) (ReplayFast.packedGroup 6 0x136235ac6b109d6115c4e188f703ea0912358c2471372090a355cbfb182d1aa63c283bb0ef518fe213830d053e0aac31f80208d4f103c2478a728d2702f4323c2570489181e02a80d08c030c34007830b00ae0684006805500a21b1c29386b68bf713bc1204427884e1a0223bc6170857273c2fd821d0c8e10aa21fc40f0946057416686070c0210fa213c42708ed1a2601782c4884f00841ad84f91712126c24e86890dd6141c21386230562166435546898a12188c33d81690d5118fe3a1837c8c0b0d2c5fe4477804211dc24d87f50936318223bc02106b60ecc0668c8117f21a4c23b86890c4911de0108bf90c7e1a4c23b86930e5e00841ad8bf919020ecc06686890d4e1a4c17d8783091e145c30281250c162e342d58c828d4f1e2c349c02106b60ecc0668c8117f21a9c34946ab989e0df2354c35b0d511a9e1ad86890aa2103c35346a98bf216645a38647043d1a9e28f8a728d2718fc35846898d120c240078009182d1a2602886b48c8f0ac404c837c8c7f127463080208c4b1b241e187828c0b2f0c28b86370be604941fc83cf0d51168612e850918aa18841f9863e8aa31df41e186c28a871e141e186ca82eb0d6c018802d06f903764f180bd1605011624d8550804301143b58021008a0374231854306160ccc22e832703fa118c0ba8c3b0a2e0bec3b785a10ed210540ae82750c0e183c1cc87628b43145c6198bf70f52301c37d45318946057430285308a8703741858057004230ec02a826b066626d422e804505f6191c2a18bd90ede1684398879f18d61d4c25182cd12e516863b4897b0e89150e2a183a7874e1d8a2a1c1750a2e189430b85a1139e17ec10c81a50a85191e27a86ae8c4b05d428b87230c2e26444e7825d0432059c3d745a198462c2c20a87a882eb123c3b3402181ba05d42d0802088f7124423d45a189360c2c186832706662bac2a845438df208962478c14804305d4349804501ba26d4185830d00ae0c9c199800f001a0a5415681fd03421db4193833300aa015c12582fb0c4a270c2758241048e095c06880d3131e166410c821b0042141c31085a1044a088c04085430ae60282312c1fd0a0e188c2cc8c390df21c0435386fa88f70f2c13a41fd893a2baa0bac175008a1c8a0bac17501ba11ec24d830b061a0ccc156829f0a8210e412b8161130607f4548447b82ea011406e830b0666150412b847b0eda0c9c20381230d1111ee28b847b0c4a12343b183a70a9d18964c181fd13e111ee28b87a117861eb43d3840f077631b20bac0dd02ea126c3234175808a1c8c022876d0c4a037423d8045149e26d417d830b061a015c199800f055a1dbc3538769080e048c28486230c5605d42d78ad904ee09cc0c781fd04ae260c2938ade8d4f123c46a815c8cb307f44c14625808a1d9a213c48f130a109a23dc0dd008a1d9c3b18c67074f0eec3b2427582ba18146054045808a0374353804508f603741858abf09d6137c357830d001e015c0d082fb04ea149c12380bd0f2a141c31185e7074e1dda205c6af081511ee022869301ba189423d84f709362be4355462581ba1a9a1b5c2b306d511ee06e8659149e0114185830d00ae003c35f81a10666150412b8abf09d60bec36b8527080e091c09180bd08f60ef439286890ef111ee2cd85170c4a11ea36bc6d71216288236bc24f18611afe02280dd06162afc26f86af893a2be2355c49b0d551a9e61d830a8d2703741308a470a81196602280dd05f60c2c1868057157e30ec00784eb04ea1234293849d0342091c05e8b2519162c9428b8c490ef1189628b8c070c16188c28286f088f718dc30585eb0c460e9c28487c284eb0374022830b066615044c18abf04c2137c028805715f2084a022c0dd136a09d424e849b06160c3402a800f001a002414f817308f619645ec80b7008a1e243a6862502d2199a312c91512220e04463404581ba09d423d86590a2e0c34004800d06160c9c22e849d00ae003c0d0849b00aa0114293848d05f6189434986a717f61afc318860302ba301c3c346a78db20ef433b469385f6037413a848d0a4e1274022849b0616015c02a832708f6196422e8bf50c4b145c60786250ef61ecc3798bfb188226a232cc27501ba12741868009093600340228527091a0bec35786a70a2a1b5c34986bf0cb226a437746938a2a1a4c05683bd01ea02f462446d78f821f7c1de8be08d5f037413a848d08f60c2c19384070d5e048c36b83bd0d7e1de45fd8c550e491b5e06e8275091a149c24e804508f60c2c193840300ae0c3400781a10012003402a82fb0dae1b645fd8393180e117c62346d98a2e1b1c05680f5017a18dc2f583a70ced1b5e06e8275091a149c24e8045093611ec18583270d5e145c02b830d001e0684004800d00aa0bec31b85eb0dae2fec3428be10dbd1b5e36380ad01ea02f41d387728d5f303c28b854f0f3118963e283bd06ae18dc2ef85eb06da0e9c04c809d017a03d436c447b84ea037424682fb08f61e5c28a8b250f02310c3bb447b81ba09d423d845d0936123417d86250d5e2c9436b89870a2e2c94621877e8c4b123428b845d164a1dec1ab8b770f2511ee06e8275164a126c24e848d05f618943cb86e308f61e02312c2fb01ba09d4246849d09361c2c5928625161a1de44878c3f0f052c365928c8a95bf090427589c382f6)))) (q (q (ReplayFast.packedGroup 6 0x2e242468617139e1d4c46a85150c6217943058643049e18a434980bd031e00d433348d598121c1a3a9c515049e123c207875307360e823a9c48f0a2a185c4e78752918f150c34147a387820eec3d147f58a861d6612780cb0d8613c41ad86bf8eb21ac22eecb2d0172002c10b86b08aa71afc21f85dd084e150c394878d079e1ea412e85528bbb10fc2a186bf0bba0eec10e87a90f3d0e6e1dd86310bca0e6c31447cb881e31b22eec5430d7e1c942ee86e7079e1aa60b487e28bbb1aa42ee87ca8d2718a434985328e630f2c398403582d200d23f1cbdf13c208623eec24f01e21874029811313a111d620784748fab059c60846bf8a861afc36147d396be1ac23e0c02107691b0e065824f16020edc1d286c28f631ec43d746bf86b61afa3cec3c107761e723dec5190a2e1c1a3d9c16918211e1628c85170f8111060bb84408d570cc41f34543849e150c355843f0cf51aae33f843f09ea093c3de85290f521f4c065878507c20f8c3d9835b076e31c460c83090132003c15686ab0a721ad410d859d0bfa197c33e816916511f4e20783bb0dce1f3e0b48c2e8f7b1ef433f47c798121bba3dec43f0f52145c3cfc617139e1e7a3ddc4fb16891ece12780cb0d7e1d6458083b70d620f841f182170612314430e47a98b361b023cfc67b1812197a3acc00700161d623c9c0f101e61e2601380ac8f0b032c46283b48ef701541a84775812602e23b4c4a117611d7618480090eb302b407a46bf8196093c35f475387061b9a3a4c36d07322cda39ec2471646090a2a1c5210196150a35fc4f106c61ac400386be8e7301441f647318c16190c297452184c21482396c5150a2e1f8a38cc33106111806645872c8b5f032c12789f30c0202642d780f501e2001c09186b104e613c412b83b718260912385c04f15610e9e59283a68bc702fc001c57d000503d607885e301e90b0e003800f05851bee28c85170f791b8e25c83e6843b145c10e46df86ae2d9236ec3c1077a1efa35fc0ad0d7d1b663df83570f4d1b5e35982408337057c0cd80588da32334496822112a11b3e59680b700a627422a1c4fb04c211e44ed83390a860f9a361c33107d91afe127861d0486044c07846bd8d66090a35bc24f0d660044063c0c70d611ace10a821700211aae12789d1048a013c60d814301e5148612184eb0a41199663e84788c8f0984146463f877619da30ec0f101ea01c40a146098a32145c3e446018c5614222a1c11b0749148613089d1048a128e0f9853c88ff015c1f3447b848211fc279447984c214fa23bc29f061110fe1278b18882b04cc147440b817a090a1d2c053024227421d0c3bb0a2e18c42f2861d0c120f2c1d283a1017a136c23c8553031e191a10ec5150a321f2a0d8cc1b01e900d630b861d139e165410e81b1006a2db21ccc099024603c21c1c163043109d628c8b1282bb057433f416589260fca0aec02102ca05741c38403064e293c184835b053e0dda0aec15d00420594185830d05560a7c1bb83890666118c27c8399093a12344da845d18760bec13a837d01320e0c2058c85180e1bb2205c43f08f50e0e354840a84eb0e0c20a83cf04ea1e1a20ac7590f9e25ec3dd43838a2e1f143ee875d0fa60f241ac8415070510fe1dd8747087e1dd2213c3bb0ee505760b2802109f21b740108bf902ca0d6c1d98c5909f20c241cc845d091a00841ad83b302ca2fe462c830908c6119c27c8399093a0bec5fc815d081e0d6c5fc851708ee11ec2518427190a1b12251c3c30d7210fc362447b8efe10fc3a444778a861bcc0b48476884f103c1ad85170786185c5c6842b094605a4332440b8d7a1bca0aec5170aa21874304878d02ba1e1a1cccb890815059601084f9084e0594527840706160c3402b8055001e003400482ab053e1aac60b837d049e0384294849d0d62274413584eb157d0596213830b02ca2afc2758b870c7e16b401084f905f60e641278529091a127424d85170c2e18c44e785e508f614844be853198121c2223dc7c312fa1f421ccc30d061616b414f82ad001a0ccc193805505f603441cc849d136213640c781b308722f0c3594399853e0aac0228bc306fa02644ef4165884e18fc2d6830d053e0aac004800f06160ccc193802105f60e6423d81fd01460df42988bc302ca063c30086b398462c2c20a87da82cb093424e805500ae05c40e680e502c916b63bc83bb0f0514c6232839488f7109c1858333064e0e640fe824d061a003402a80570c7e0bec35f86c7031e1acc213830b06660c9c1cc81fd00aa0c340068057049a1b1c24e829f055a1ada1ccc4270c7e008423d830d0556003c00480a3008a2f0c185805705f60e643c58601081e145c30b861d0c121c640b4842a87330aac14f837d001e002405180450a2e0bec361840f073216b412b85310c03117c1ca45ad849e2744070822d051911ee213863f061a0034185805501a21afc0228bc3001e0ab419989b505f6180412586b508f6145c30e8609180e1c621f9c16916f10e661f983bb0e7a1c443ec825d02d210ac10c86450b2e278c1cc854a87e71c243df87390f9a05a412e842b0b5a19145c083f313c514c636783bb0fb214c43ea46cf8f8e14c43e6447b8f861f843e8871508f61f6a365c42109e51b0e3e183bb0fa11afe35f87bf077e1b4235fc3bb07861b3a35bc4390366) (ReplayFast.packedGroup 6 0x99c251824081bb00d41ec8c0d118a1b5204fc3d505f500d601a8205087e150c01a809f0fbe1c4c058c1631415027e06e80b109e2027c01a843f0832109a06ec43f013e02c427584f1020a00d420c846f031e05941e7850906b2145c31186210bce18644c0897d08da14ba058c0dd006a10fc0588415084d02c601a843f01620f043b3418f8a2e2f4438141658a2e2f4438b409f820a00d421f809f04ee09cc2cd821a81bb027c0828035087e093c058841501ba0592058c09f020a145c01a843f049e096c21f8035013e093c065824304ae063c24886f90e2e02c41cc87aa831f093c065824304ae027c3618353048e10fc01a85170c6e1ec42ef836d013203c40d88123031e303213bc09f020a00d421f8277082a0ad41dd87370b421f1215ac277082a027c0828517006a10fc127854f01bb124438b8703079e0d6406e850884ef027c0828035087e09dc1e087af0b421cca13bc43f006a041404f8517049e10ac12dc54f09221be438b870306aa14241e780dc8437109c645409f887e166c21f8035013e109c0b2cc8b0209027e04f810506b6032c2994105887e00d42a1878a806b150c01a83cd0cce1f5a04dc24f04c2148429e80c504b500d604d821b006a04140b282770776180213bc0350436026c0828165087e1b04348416589e2032c58083b70662136a082c21b0a861e5204dc3690436027c069841704ee08740b287070e3a1bf41ab83cb178e142420884130c4618842ec85e713022f341b686df13c60ad404d810482cb08740b2427784ee00d220bc3c108e61bf2082c1050bc5102e1ac8bc6879b1a9c205421b8436102c24783cd082d14ce58083b707c2136e3a18c1888df093c13085210c5611e220cc24f0196154a205c40b0a861bc2205c169091e304201ac0350f021a9c01a85430f050bee1ac863718be17ac12b840b074500d620c82fb006a10fc1dd85190d82153a20cc2fb006a123c1e6c3bb0a32153a06ec6230c42179c4c080dd07450bee01a83cd05f6105427c83a11692180217dc03505f6106401a82fb049e032c1218257079e2d2a20cc4730e0e1bd424783c117c10f3601a8419079a105423987070dc2123c2d08690879b10642958515006a10ac2398707079a1bd2215c24f01961cf41d287c088330bec01a8415082f11cc373418f878e2cda01ac4170a86063c05e8034831f0eec28c839704b231b412c84db08dd00d62a184170776146412c824f048e063c3e58259006a1c6a20bc3690a86096420a86090e121f240b4840f085616b430b44158196093c12184f906b62fe436185370fa50e862468b8885f70da404f854305f608741d086d3079b123c2cb43a18f461c0460387b685f70da404f82fb073711cc38e42fb813e1dbc1e0824f0196091c0c78517091e185c61185db05f60edc6068353078e1d221b4c09f0a8610fc127872d06d21f843e887150f5a1f7c1e08491073613c427782150c16190c1e687c306ae0e845288730879b1f7c12780cb16020edc1e38c0b0a5e1f6c2508c710d690e6e1b48543087e027c39687e10fa21eb43ef871509220f04127860b0c860f343e183a107361cc21e6c24f0196090c12b853286d3150c3c1854304b218fa13bc09f04e713c436142598926123c38d409f86d2027c102c43f0ef9027e04f8369087e093c102852101961e143d4825884b712e420a42598f3a153a102c09f06d210fc3b383c1040a1c4c28b8258840b027c21f83690ece08142d78785078209663d4854e840b0f0439f851717a1027e1b48543087e093c3e887150f5a1f7c1e085170922027c29080bd01962dcc3e1409f887e150c3e887150fbe0f0404f87c306ae081428b849116ee27d43ed42058e82124428b869e813f145c1e084910c1616ac31b85f30bbe185c3a0824f01960d54593860f0132027c04d8417083203c42a4812304e60fe413b825904b60f34102856a8d3f095c10189908d27287c19f45978782153a214c5b10abd0da61b48597049e148406586930d3e0d5437d8bc7081e1c3c21486cc8d3f1bec2a1843f0fae1b6436e87a916e11a4e12783690a42032c2cb86fb0f4a1bdc3cd8629881e0d642a5459786d218a42cb83c1049e148406580bd15c21a4c249848f0e0d1a4e645860188e61c1a2cbc62906d2093c29080cb017a150c21f87a907820d54237c6091312103c5b987c886d318042a1859706d2199c28b846e8ccf11cc387446f881e11ba1b4c5430fae1c440b48355081e123c28b83691311165e3d287a70dee165c4a04601887e1ea430086290782199c2d78691941605a43de854e8ccf150c31fc7950c520f0428b840f189a185a300c43f0f5218a431f83c10c0118fe2a1872e8c53150c314876c8c5714f406286e28c53142431586e502d22c522cbc493091e1bf20d7c18f035d0dbe5b3836e882b12ec4e6841500b1154e29086c28a87150c21f877d0a86154c3c0454b82d22ed21b4c40f0a2e0d542a585f70b2e0da22a9c5430dd2150c10d8552818f093c00580c68aa7103c28b81690432165c2a987708bfb152c2fb8b688aa70d642a5421b8196093c10d85210eb1086e065848f0fba026410d859d0bfa30522a1c43f0aa61a7c21f85530fea150c350821d0b36109c1e78691049e0e8430586430a5e0e6e236839a8aa7154c46387f50c7e18a2215c60f06a610aa314c51509ea)) (q (ReplayFast.packedGroup 6 0x37426e88ea842b058c0c64205812613ca0d8c02b0c7103760c580dc83370cac1a8418f83ee05f20b2c35109b104be1e783d50d1d03d61e4869481bb137448e40c7805e02b2062c5a50c8902f6045808d09e5028e28084f2813f1264634409b86c20c22001c09f09f2000c1d080c5018e026c01a824f026e0d6c0658bf901ba03d407883c7042a029405180bd04ae2d2c37987b30f2d03160018035013e13e41278529013604dc0628409069e2ac40658164818b00d41c386808007027c001812f09e203141bc8377014a1ea40c782c5053e03d4063418f813e04bc27880c506ee0de410a80a5042e0aec00840c5825e13c4001809f09f2093c29487a9018e00d412780cb17f209d406283fd0e162d8a097c003013e03743d480c78a16188c2fc85990f8e145c2078b6902d2102c3734003813e031c00184f109d608541bc80a5168a05cc1158167120903d606583b68007000c04f80c7031e059c01a80dd02ca04bc07a822b06f20dfc482835d00620c3416281730c0a05441f783390335063e00180c7013e063c1bc84e91689063e01a80dd01ea059601a8405081203141a483ee81bb00d4127835b01961ac400780dc81eb093c09780e10e7903765fc8b21076d02f601a80cb17f20ff405e40c7806a027c1c3825902ce30443ca40bd849e03cc12d89d0804b013c026826a8007027c27c8035049e14a405e8003004a13c4275821506f209cc29e81a1098e0594122402589f2093c29480031716031c12086cf11ee08ac368400389f200d412785290f76000c27884eb047209d40c783dd0c7a0c2c0cd400384d2099c01a84f900060de406e80e1004a101206ec26904ce00d412787d30a6e08142014003800600d406e824f09f21eec29484e906ba0dcc0c7830d0c7a03d411e819b845625c44b4893f08e21a9207ac24f0d62001c07a4003806a09a406380b701ba093c13384f90a520ddc1bf84e906ba0c340c78b45045623344b489590532000c070802595ba1022001c24f01a626ec35888df120a051c59d8085004a000a0c7c403098e14ea0b2c0e1081102f601a809f049e0e141c385dd0456059427884eb042a09d4139818f13ea14fc0be8a9f07ba0ff4185819b01ee27a405e419b89de13c40528375055e1aca0c7c16509d600d4127823b031e0f34078418f82ca09a410a803509d609cc0d084f104ea027c1c3822b014a05cc352818f07ba18f4185827682cb027c01a83870456093c2ee82b50362090447b8af702ca0ff407b89eb017b059c05e416581ba13e401a824f056a2bdc1ee830b070a27d454f83fb048223dc2ee852907e202941b8837502ca139c15786b702a2066c02d84d3043a059c46188eb11e623ec481810903aa0c4c53e421d920225140c2892883630ad406e824f013e00d41338205036208740788407047a0f7431e830b070e08ac0b686a504ef059c478890908e2240210ec267070a0f341fe8aef09d213fc29a815d067627e41be41b1849e00d41c282b504ce081427c852906e206c420383dd0a6e01643e980e509a601f2102c34915b506c613382b5049e00d41e680e1141a0ff457784ff0a6a1ac40ae833b001e0b5205ec8c311d6088447d409b806a04dc127809b09ca13ac10e8528813702f426f809a817b00d409b824f056a098414784d513b22fea04fc0bd0362027c1eb86c10c021a441de876a8363027c10280bd0ed60dac1cd81b1077a1dda0d8c7a917c102f6207848f14e6027e04f80bd03610876130828f099214f20d8c25909e206c439683d7073208743ca840f13161de210ec3f30dfd06c601a82750c1206c43ca840f043a1bc41ab82fa84b7013c021421d86aa096a0d8c6090dfe1ed431487a0817b00d41278a8508ce0b04246821709ca0da41d181370f2605b405e823b019606c4147821d09aa0d4c5fd83bd06ae0f1c13b43a386d2119c1eb841107461ddc3a68bcd0bc2167c3e343a3849e2a141b4841107ae12341d283a288230f5c3b184110f6e1cd437e83d50d5110461278a85091a1f521b4c035049e2a141b48035049e2a1410b84110f2608ec5c5441189d62d1427583cc87af085c2788035049e032c58083b707ae1d721e6c12f07fa063a1d2c357077a103c28b898884eb0f64580409f840a1ea413a824f013e0dac3bc872d079a1e6204fc72d049e1ee41b58399013e1e821b5c24f01961afa13ac7a9006a0dac09b83a5017a032c10e816d08220b040d88353026e104413a8357077a0f5413b44138692102213ac357077a09d21a9c76b06b20d4c37241b18ec606c40b388fd0a22244a208c38b14210dae3d4824f074a032c10e836b0eee1dac1e6879686d70e9406587a907460e94065821d049e0dac1e68359081e152c372436b86b20e94065876f181e119c1b587508747093c542876302da119c16081b10dce1c940b3820311e909d613a8631056617943a883a3078e2f621d2c24f0d7d031612780c507490f361de809e86a7103c0b485fc840b0d4c10243998ef20ef43b6435381ba0d4a1b4c13704c20a3c26489da86a70d4c1de867486a714743b187770dce103c1aa854a85f7103c2a542b5849e09a4062824284ef0e8c2f485db179a0acc338427384ce12ec29e425b936614c210dc3dd0a81081610287a90a321e7a102c0dd0dce301c3bb41b185661d1a0c7caf50a75059623d853c820b) (q (ReplayFast.packedGroup 6 0x21f236ec0ff03ae17d20eec1dd0ad51b4e196853907f60fb2346cb43062a192e189831910ee21e4440844b0bb1183626688808bf707440e981d503b221b443585fb1101112608581070891170e13e8870868317441a0454583e60ccc2408309001e1abc0d043d1831221ac0a7806f0b86173430685bd06460b841a283d1087605fa1e8c2e11492151443c83d107d621fa2c9c1df0b2517f619882aa8893192c43143eb862a0fac30685bd059e0a5c224887487d703e40ec806f062a129c255846b0a5617f416785bd0ba20d141f8871907d6003443281030cc302dc43145fd852a1c62224c5fd075a2194081844910c515160ec806f062a1512325cb2d10c9112607c80ba88871124221460b85d60b4a2b6c059085615b455f448d8c162272103cc410d190706330809d0c9506de18a8340829b0cdc2468455001e0b62010c4f5041a08bc0e081b7029a1bcc27a84f9004220ac51687fb040e1ac61c88846840f135c4228069040e211a318c6b110b9081e1fe8849062e081c2aa86d2840f212408585f5070207740ef8841107a212c19b8b5480431b740e0814d0de613e4103820d0f121b8c3188021081229d4202402189f21bcc0e084f5100e053436e83f1036e083c24e84d7080e28c43fd80fd17ba0194302855b0aba16242eb812901a6008236ec84709ea13e41c846d389ee13e4302847305b60b0441f402189c213e45688041107e002426b84cd108a121417180210b4e210a0e0c20d0da60704107820d0346289406984f509f208bc05586e301b603644038c29100911be42b821785be1b720e0c4f505b613e4106822f08dd053627b84f5093a070437b8217067a1bf416d82e3099a053423446fd838208343698217034601a451142178dfa1bdc0d981c109ee13d424e82db08d2135c266843b079a0534417885f05be077c10b88568dfb070437e84d70fe51bf60d186d780ba288a369c4f5045e1fba010c7190041164614c8590832306441a045918b4e11c40c8c5cf0b8a0bfa0a6c2db09c2068c0d986d7090a2144416885505c2077c42686d308a631c42af881f109e16440a681908df700bc05746f7841a1bd20e0c20d03821bd627a8c4a842f31c442d8299042d1bce27a820d045e081c00584f717e2203c0bd8187103918c627b84f90c62059c34246e7967200ca371c4f5045e1fda370c33705b11b7e50f83408dbb0b04428412f825e0e4c42946d985821fc2097c02b025d1b5e27b84f905811b4e52687f08c33222430c46cf870a0de230bc8850c2d1b3606b81288d97092c12246c384a62c62247c48f0fa91b0627f86ca8d7f06641268061039a01cc02046b78306272c242469f89ee1a7a35ac4f509f20e4a358c2e110b11aa61d6899c8d4b01a403388368d3f07040b64695806229b40b84665826e101231ac06908e504be27b84f90c6903d609780f50d39085650c8214821f045408786648d2313e44c642ab85560ea4187468f84c20a2a333c007150d191e0b38a0a883b0ce420e464586720cc456643a382360e8a321c00f000e093c36b463f89f214a2297c3cb0a5d18ae4c28b848c1f00bc1bb43cd883e0f32305c62b0c16183a046c089011a0eca31bc4af159918c629280f08c57036c307462986520b5a30ec40300f2101230bc61710ed186643e88a301ae22aa30bc8a701ae227a307c88b01aa220a305c0d9119d181600b80328c03269c56745fd86622e822fdc15714c517ce2b08b408bd70e5c06845e983ae27f22f3c2c5001a029a173c2e71439179614d831b059d178e009803288ef0c9c23b45df800a177a218c11f017505ce21881728bbf003416245b78b6e15920adc15703de05ea049c15b0302024c02980b68bbb060402980ba8bb7187408880f08bb30cbc15282d88a3b125c28e45c1893a2a022d7c3d9076516b60fb81808b4f0c4c1a04173806205ca2d2c331060d16864bf83768967260c25984828b3712840fe459784a228d22a9c49d1711056e0ad817e8a87114c5324419802a020c06a8065018210640194537810603ec060453387f6066a298c075064e010400483068a3b106c242450b89621212284c5d90b81137627584e901962c041278ae289b7093c12144c989020c22263c6af0069097e2d3825e898301940938a0f0065128e24881990bf5124624c8aec891b11540c743cd892a0f3223ac48f08e901861268bce803b018400e403780be00da23dc31312d511ce1718019006502a601789bf015111be1c9884688db13fc260853c820b14f40f98105048a0254068442b89722bc2213c3dd157d10760f68b5287f30f6420343c38496191a105c12507860fe201ec03d041510662bc8556882f094c09b80f6874324341d08918882b013c5dd40f381ee03cc0448b3c8823061c491440b893631a21f9c4b506e613621ebc4f712f10f362578484877b1db41e08782874b252c4ad852d12b90e8e0908242874314b448b439b87821c8a1ccc04506110d4e02b835286e7079c0f6848486d701343bd436980a628021abc4cd160d0d4e02882128677007c610430580162b5217dc30d083a0a7c21c42bb808a0c1a0e7c20d039d0ad61168bb8855f132c204419188e2064213bc2ab060d09d61ea83cf0f7d09ce4a48189125909a60fc84c284b70c1458342598e320eda11dc35906aa1e8210ec0150065085e2388b9a81bb) (ReplayFast.packedGroup 6 0x19820a5c14b01f229644358877139a13340c3886909a61f9c0da815710fe14a40df816d13ee147438c41b583ce2eba0a5c8770fce052c1a984d30425052e26981a3028e0c443f384cd110214a40da81bf10da21a40a581570b2621fc238824884272adc4384147828e097c3f3845503ce2f8c10981b50a51115603484cd11021154435843d10ee10ec3878b1b10f221b413689f910e909b618f82e30b21097e22a886b099a135c104888110f6078c21e887700d203e4325826d00b20cd443f85c310e614b4086825f0095115621d8bf2888f07642b543018e2e1152135c06903ea07dc4398881021215320d0c41b0871050614e860a80ff04045ab406f81f201bc0f68a6680df21bc03f886b00de03264fd80c3831621a203fc06f01f208844398add0a720c441f6406f83ee07e437e886a80930034135887700fe2194024831106420c6c43f830110f101262a4887f009201a403380c310f621bc02b86f280930784431887d00de21ac2a4887f00fe219402480fd0212219c43983fd019206244378b5305022e92064c3fd009e015c53c899d04c603240a0404980de21ac0d088730e3a01bc4358871034221cc2a4887f009203e42b885a902ee0624437863d04fa1b8c44041a183c2218c2bf806f8342111c0f4886f00ce078443181f510e6042403744ad86621aa2245c33106030eb418340c381f2016c0348059065621ea03fc26b10ee078443186e10916220413588770dfe122c440830110e614e4389886f095a03e403386d300b207844318103009201fc2b4857901860e5c5354301860221ac0f0822110c51c4e2458881060221ac0f0886304d621dc438838110fe088431e88728da7122c44081e110c609ac43b83390dc11526135815710ed12b62458881060221ac0f0886303f21bf2245c30110d60784431848b04421c74439448b84d621dc0f0886301f2122c02d806900b221ec19586e089170c0443586d303c2218c180886b10e20884439826b10ee0c8c0818049142617b421e80f917a50c061808447801605fa187c32b07f60f9a180c43b089a111c135887711020c8c0f088630206012403f800d001603e4180886f00ce05ec0ad85691426015c43685790bda030c1cb848b061e21e42388b99095a2b0c43f426b83c2218c38d886b044221cc135810b01fa21fc433833516aa1b4a135c1e110c61c6c4358871044221cc38985490876012407c871d031221bc534827d10f609ac034852b089615bc440471d83d61b4a38dc4530a911c4e2a4871310f60c6422588808e2700341888a948de7078443180f9154e01ec4398a590aff08844354549801a1c4a180c1e903410926198887883c303e405d4049809207440d0c00b02f505265d488f7049101260e8800b01f221ac0ea81db10de21b40a4804914ba0682024c86b03b621b40f08873047a05240f1888101f2012443f85390de60d8c1f7404990d6076c43681e31102120443c846b03c221cc11e8865009201fc1ce8b990afe172c180414990d6078c440833310f20cdc43b829b067221fc0ed886d03aa21bc0f08873009201fc00680050d6608f41188865073a2e642bd857f0b960c0c2358bef10d2052400b85488e2f003c389c70f05a91c4608086f68e1f0bc443e470b85de2a4a371c26b0a5612aa325c319064621ec5348876854301a43f3847310ea0a8401982db05c221dc22982d48a9b0c640f2856a82af03e41c080bb10c5047616e8a0481f3153443d80f9023a192a07cc0f91102055c43581890dc503e62a6887b00d2047443b815710d603e402a81e30ad615642398875053a2a3a306c60d10dd04762a6887b02ae21ac07c870b10c6047408f811110e621fc43381e100da0b8437b470b82ae21ac1c0887f02421bf611088728dc30e0443f46d3831221ba360c18910d516ee26588808a9b055c43581890841151e176862888ab114c0be442189ae21ba0abc0530302014c0bd814f10d221c40ab845d0451055e438818b10de0a2413e815710cd0aae17689a482af019443980f900a627ec0ad818110d221b4229844d031621dc440886f064607742ac860505c2051e26b887a8167053c434886308aa07d41c0887f0242051c21d87e70da6151c0ab8879016621ec03d818b10dd055e028815702b207d40908421001e0aac3608a6b075a2712155c3a909160aaa2a3c86910c60e0443f814700b20cac198887b10f202ce14d8017149215342dd80b30a8d1b4e226815710da053c434800f0dc221dc1c0887f10fa0ce4550853902421bf453c86d300f911560ab886d029e21a400781df11021c24550887f070221dc22a86e08e13077c44081d310de113437e470782b621b2381c07714dd1c06189829905fd1bfe18a84cb10f51b8e266886e80df10ec037887b03de21b40f4886f03ee22040e88b5d0bda12ac02b80530a5614b443f86e307d901be0f7886d03d221bc0fb888103a2015c029806f063215c42b485a90af2129c25584710a5614b443c887f07de0e5c1d68865166a030a102c09104091bf603d887b0dfa061c435804f0e0221dc37f817c8e0301dc43380fd00f621ec02d8051009a0b841c0860510fe15542ae85590bea175c0ee81df10e6220429c8a3b07d91bfe007805105b11bf6189831510f2176443b463d84fa18f237bc31714811bce090853909020edc1f746e387f6))))) (q (q (q (ReplayFast.packedGroup 6 0x4dc02442af88ae2b3213cc4f9070e26642fb8279050a0abc4ed45f793322a1454489d71715176e1ac86cc8b8712c424a8ae914ee13ac27386a9048502d604b80d103c602d223ac4f9171111c623e83d90b85070e27c8421049e192a099c5f70c0611d2046c08d08e103de07b802b038504b6099812d133a300c06586ca8b272cb42ed44ed89da13c42c946e187c21502348c2110d21086e1088209026210ac10d80588d232734215821a8a8b0f642a242cb89620664348853a8007093c16589e7000517c61e485f081370f642d7809b0769115e4d284568da72bec355447d89620f64355847d14ee13a4285823d0b5d1b360b386c1881a2ed2348caaf0d22142a322c495083e149c3228995060e003c4e143a9849a0ea2023c2bf17220df2014c04716fe00a40d046bd8962150429d84e909be0ecc11989e688fb0f6427684e7076211f4355420b93ca082c12b83c714ed1ae620d850a819f033c23846ab87b214ea354c1570905099e13384bf0a791a4621185a48d1f1d1404e86b88a8b11e426f84e904c215041258bff0a8a0ec2346c3d90809081610280b68d170b7c49a441d84a6281a128c251083919862698ab68c97279c01a46418596010a063c375018d13ce27988fe8a2713f428945fb84ba2caa279c43d12110ea624c8b05161108fe11f84f284d7092c13540018002036406b88a88003000406a888e86c30d841a1427787520cc413b436387ea17ea1b0ca1f007500461b18361002118f62048115080518de44886fb087118ce06483330921183601481708c1709340cc863289930ccc26445fb862601b403f8a608bc709842efc24b0481170e0ae8afc8b83074c2b545bb833214722d4c78b09261bc2284c3d9170d0b964e0850905c9164e12f84568b2312c429d457f86660c1a057c00d001202ba2b7c031086e19022a6c68b013a196a2a4c05f007502d62ef837c8123024405a427584ea1f32239c0fb08e5106607d841889671254259403d84a600f2001c425000512d618d8bc082e70bb425a415582aa05ca2a1c05d0bc514de10685c08a5b035429b450b892a142a0e7c49d039d149e24a86368a4301d4568410584ce0412138c49b04e111ee188847a87e712541f941cf84a2073a262c24b0a4112d6194819e895b1d5c1e78754894f092c35e4157875a055a23bc02d13d911ce02f86cc88e3029c055802f163d1156015829f0589114608c81f084f709ec294444b83e61204573410d821a14b42b7444992ee25d2223cbb712c107d60fa818088431274348441d89ee247a1f5c5ed094d0f461ec80de82130944084434187220d2c1c9419f880218b20afc19f02bd02b60178375137e02b218cc319186d0c860fa817c84d7098413584788343125c0d0430184961a3a167c169177d0aa612780f6854303f4094426d889a16b2135c28d0516107429e425f85520b42124c657013a1a1a110c31d167d084e1cf8269048107be24c8c5a83c7022406841e185520b520eec45d0729076e1998ba083ab09d43ec41cd893a2ac20dfc499033209340e641b5896a2a920c7c00d0012029a0bcc33116a10566293828a82af046c355414b831e1212084c20d051503e609083ec819312640cc848881670c5c08685f480df01ac223404984a60a3a00bc06d15750006037886b03c2218c0008049002e285443487090e0d005e00b8001009221bc03e81d90b7501be00081d503c6183200bc001009201dc2fd886e80030124000868d000202cc024807d002e21e403780c8802f0784431831f063a005a059c00100de21dc0248051009e03e403d864b10f622041898879054a2a32037c1e110c60c54191832110f6005e440806f10fd000600b800110d60784024804f02f6060422980b310ed00060f088630092016c028818910de01ec03b887b10ce03f42fa856b0aaa16f4239814b10ea00040bb85670211052e024805b00a211cc019887505c2042643e8ad310ed005e0f0886310e615fc0a5886f10e62854434801700922fcc0f0886300f621ec084805b1436056c0ac886d08a207742ac82a08297062c0c4814b10d2053c435414b8092013c0c4817b10d5051e1fe84ac823b0b6c4d240c990ee0bbc4d240c388962d32024c14700921b02033c4c5046614a2024c14700ce03240e881f703de07d4440886d10e6052c43d8319009221dc170818b10d2053c1e880c3087612ac253852d08e221fc43c8b3107d6047443a40498092052c43d80c903de21b40fb888100ae051c033854308a621d458d826d10f101260a3870f10ee055c43a81470192062c434814b10f60a5c572804901f210ec2b380b70b7a09ac431414b8296291443b4157831621a40a78b308297052c061c14715ca030a0a5c0c903ee22040f781f510e607440a3817902ae21e40da8875052e052a0dac3cd08ed055e440829b029710ec1918067009203e40c58869166221d416f82cf0b7a02dc2b5810910c50326064814790de052c0a3886b03d2114c180414790de051c02480f900b207ac0ab8872828f06d443681db084221ec034886f0296051c1888335065e0cdc43f8879110211242388b6a836b21c40c38869084221ec034886f029603e452f81b517da0cd419b828904fa21d443f888110ce21cc17181e301fe1bda0a5c4d710ee051c43d806905c20c540a58879149216f41a041578442) (ReplayFast.packedGroup 6 0xbec4fb8993061a0c1c02b805506661cb4514802d06de13645ac874f00021a2c0bb86da86df111c3a742fb8342119421b80bb08b22c6c231825104520bec22387610e4217ec3af42fb887e295c26b860b149d0686231817581461a02064c463087e116424d84f701920bec20d81a11742076c02a80970a0208fa064c42f02ea032400680d1009a295c0e58c1d02b9072e126849b0b76066426681ca81930324186417593ee0c14303830681770e6457484fb0d7227d40c18a7709d612c424d84650b36054405d84d903660c144fb816b0a5e30742d28175136e0f8c1ec838d045202dc36840bb87321ae42cd843708ca2ba427d89f5030629dc19884f7093208a41b783fb07be02ea24cca7709320f642a989f70b490dbe1b583e706de0e3405dc0bb0da1166e1cc841b08ca2ba427d86b913ea29dc19885d9093613dc21c80a317420f8c1ec859b139a135c1148395179619ca2cdcae909f627d40c180dd171208a21ccc4f702ba0cc435783988adb250c0c489228aa30c6c2b541b78bae06da210c42102d914be21f816c8a0b0c4c30d41b785ba06da281c019006618d403288e484bf097c22444db809e2aaa0f0c4490a1e07820f5c1eb13b513160fa85ad13b5000600082e10c2d130e192832312c912be54f8b4d0a75121e24084c2800300044698001110e22821f6c3ed051910ae0c78ba6883f053c0a543ed94b60a2a1ebc2c506f50f061e086e8879b125439643bb80a60154261436185a22a4c19a8bfa83ef05e40fb406180c221621a4c00f186907160e280f2864304c41b042b5977a0abe05186470cf5099624a83cd02b60aba112c64f0ce907963508670839f0de430785e706ed04b619c812c832713d42fb4159895e1912086c1e5021903360368710811b0234588406185be214a01ec0a300c203342818159093a083401e850b04ca098c215856d064213fc2344159819a08941f68034819b01840668537039e09840c98597021e2b5c25c848703f9033632380a3044a0184130824b0aa2140c2e187a9098a056406682b482b31e142a740cd89f2098412580cd0c7e107c1168158856b1414311859907061ab2112c50300c2092c13082250d22015411683d6844b08b4180406180c2028c323878c80c314bc31e8349093a0ad410685070c42260431185f909b6018433c83bb044a1dda297c3490c7a127415a820d0a0e18844c080a309b61a5c1dd877281930324319830686930d2431e85030a6e073c1168bb9021226b40388b82869318f429b81cf0a06064c1168bb9021204c456b82570692166c30843ed8c7a083403043a387460fb21ddc52f18c60eea15ac1370a060ad231ec0a30c8e18f235fc4d308e91ab637c871f0d5918f628386230b321afa285c2530df5136e06586d5138e0f1c2728b4b04ae136a273c7230ef90f5e146813113990706342816903810dbe1ca8b1e83b7106c24b848903b61472051c49b07ae028a04ec09d06de1c7a24cc24b04c2170a051c0a30907126c27b8b88887b24140c5894887971364204863d06c304e40da41bf80c60d82051c65f0342028c24c802b037d0d4e08d805881471164051415f89ae0dcc1e540a38a06197c11480a308ca125c1c984e68147197c0d082bf057a1acc281865f06a6068415f841b09ee057c4bf80a286a7197c0d08b7f092e106c232848304da140c114850b09620d4c23e863f046e0e5421e415f84da057a1a9cb07092e12fc26c83531741139e4828187031624b44a484cd0d6d12fe26583e9160d104620888fa897b132c2244487865a0cac2a0441f939a2b1c37042af896213fc22f841f055d10f609f892d11d222644b8896311be035c21e8656826704cc5e242cb8332121c16544b7897e12f402c43c187821b92024cbf30091059625b845f02c911b624a8b60877f098c23643478d920efc3bc432184c609941a381fc83ef0ccc29d417d82fa0c840fb448789ce142a211c485090e108c183472d836a1212392cbc30f29120e58d8a330905196e02b817c824b049432d469b95fa03d2337c05718b90ace33787ad05661e2a337c2b30ed9049634d81250cdd1bde37b866c84eb0d5457f41d583aa0f2413a472385661d9238ec1770cf91c6e26a840881530dd4054471982ee195a136c15b04da147238bc9ad0c591c4e49382e112551c3e47c8921031623ba384c8ff05c2240a383c93705c624f237fc2630ad9113e227825e8c0724dc16f893a895b180c25683c90eb51a2e34582e305c224ca345c68b127104ae032812a888f111c5db88d08d4f2a7c5a680de8cff240c0c3892a84b30d6c12c829f076d07de0fb853c84b30d6c12c8be88cbf197c33f46698b3208660b382188cbf1a9c20585050c4616641c1865e8c9b193433446dd97e616b426c46a78d4e19ea35fc3830cc5193e1e2864e8633076418c410580a60412035c06b0db9005e08080168933126435f44ed89d213b237ecaef01e11a8615986748cd71a8412e866a8df708b4145410d864a04320d8c9d30362105a23fc05308fd0b6602b82d8850f0a1c203414b8306052a37bc657024a1a62379c71902b91b8e007800902dd1b2e0268738868f0d1c1a680588d530a74169464b95e60162306c1c90c1a072a1b4c02106d1183e30783788797275420443bb87760f2c1fb45f1877617c2251c24d0945180e1ea84ac88af)) (q (ReplayFast.packedGroup 6 0x249403d8037003a140c2aa85b100d601bc495804d012a034460e80cc807700e4492807b006e007428185550b6201ac470806f1256013406b803b11ae24a404a80d1072e2f9a035c06b11ae034c01c892500de007447080af00f600dc495805b0a06006455685550ab6130444985770b1201cc094891d07e209bc4d78923072e02440608085119101ae0698039124a01bc00e88e1015e13bc27584f100f600dc495805b103a140c5568559112601cc035891d047e2e4c48d892906261702057c0ff01fa248c038c091119100e601c892c8077036c01d4039803a2384600892700e201cc015806f01ba054c597401d83222494028804f16a624740268ad7112601ec2a185570ac2004c03784eb09e2016c40e86d7003a00e40d1808911d6034c46b8031147a036435982bd015e22c20c8c051009e2d4c48e804d15ae224c03784eb09e201ec01b892b00b620740c888d7155a1b5c06c81a3035622c4475808b005a11dc51e8295084a16ca0c8c04d009e014456b8893006e24ac5a9891d011229342af892d0b620ff44d78157019b0e5c066408980de13bc27584f1103a069c04440cd97ce24a2044c23f123501be037892c807700ec458406f80de224c0c88927019a01c4470803712560c5403d805b0dbe01440278b5307fa004c02d803901a604fc1808a7880f311b453c40719126004c01b892b062a01ec02d810b0ac6171c2e8833f07e226bc1cb805b009a2f5401c84b5011101be066819100d6249403d82f50ce101ae493807b00b6006401985550aba15642eb8037125601c44708073123a0c5403d805b103a169c1a2892907e2055c46b80fb00d601bc2e08923126201e448d4191819a014440e82f1089e2a7a066c051103a03344968191124e0bc406182d709da11120c8c92f032224a4026804f00a200dc49583f511c22b5c4498077123a0c5c03d81bb034606ac0d388eb1236112c573893108d6076418c861f07a612a42ea41bb809a013c028803712560fd44708ad711260c5c03d805b0dbe29320c8c03712560fd44708077123a0134027805115ae224c18b829b032229342af85b107920bf20c8c037125601ec02d804f034606ac0d388eb12362b9c2358190819b24bc066830f1125050651788c8821701ec085413391c201ec01b892b0c2a1744085c5590a8503360858927125e01ec01b892b00e601c448e88e1028204cc49881d9019904ce494829b00e22384039891d006e24ac497807b094204cc0dd89248267006428285d10b9e0d8c0c585b50b8a074c15c81330e0106ee03888e100e6247401b892b00f606ec1b7891a837700ac03980dd03762faa0a0c03712560c5c03d805b068a01c44708037125617442de801700e6247401b892b00a220740eb81d903a6248c498891b09020c246028295172a06f42b385350876084a085c92f0216050449482a50646224c039831e86470c3c497431f923a07640e989310992246a187c03712560c5c03d805b156a01ec2a14141806e24ac18b807b061e17442e785590b8a050448e80730a86224a0a0c0371256075c0ec81d3124624c448d814117ce0e7411e88d6861f01ec01b892b00b60cfa00bc0170b99042e01b892b125e0c5c03d805b061e23240858996861f00dc495892f062e016c187862f165a235a0a0c14112490c3e03d80371256016c530407b80f624b2044c8b1007624a203dc07b00a202245698924811300dc171892a80f700dc3894079890208e42fe8443174500ee06980d711ae02245ed4037806e132c498403780ea224c009805b006e0c3c5be8033061e249c1918325125e01ec48e81d900f2238402d8555007617d407d88d6861f24b4192892f07f601ec48e81d900a201341768a9f05a20c3c4d286cb08760a541cb89290a560c7c17e838394961722192c07911c2040403a8893064a01ec48e81d9006e24945cf85590a862df406e870b0b7e068c4fb403b8aae15842aa807b123a01d4449801300f2238402d838300d6248c01d81a7047a246a1c1c323063e249c5c98928806f24b41738927064601ec48e81d900ea224c03c88e100b60bcc1c185690ac203740188437058a1b8c0d1803711620dd417d438380f2238407d80fd11ae091659688c8835f0ea40b183a9077a0e6c10183a70b02147c1c18a910b3a095c2ca824f019606bc12243bd856a160412983c1150a0ef21e0c4950752068c01a858087530e9c1f183bd0782160432f80cb07510e6e1cd872687c70f0458b8580873308b41f6436f83a60332199c065140507160e2816c861b08bc45f42fb886e0b02110c299044210a401c4223800e2ae210fc39707c908560b381630e29065e0cb8034818b088c06289e2841f05dc1c182030429068623184650342072e051874e83431194231874f085e10dc0b08465087e116424d85070c46166420580450de6087c20f809901922c3c3474199845e111a064c46308ca116424d81a102c210dc064819913ee264c183822d1636111c32c858f0e950666231822d0192068421f865f0332295c0e541b3899a06cc28e41998192042432f80bb087e013c0268051060e003412681990d8d03260d08437017611642328b1b08c60324028830706160114107822d05f6132c25142fb88c6042423284470ec21c8412e856c819306842178437017603242318465087e116458d849b14ae) (q (ReplayFast.packedGroup 6 0x175c2d34027803a004c00f8c01066a0b44153802b06fa009a015ca9f08ba0cd416882a7002630041be838c803f0cd41fd8a42802f004c458892d003e238400b889301b6006c15580171126007c47080131162036c00d802b1259005e00f88e100d62494026892b00da013c1978331124e24bc03782dd02020fd409480d3002d013e038804d1256007c4708013116201740278927132a2e4c1cb841911ad013e026892b00d62494038801f11c2004c45886350aaa15dc02783f102ae2a0c46b404f809a24ac03589250c6a156c2c4831500e2007c470806d002622c400e804f00b2074403d88d7075a122c1f7830b00120ab425b8491008501ee07d80d5066501c600f88e1009a24ac036806b124a24bc08083f500de04a406982e3002d01be03589250b0e156431a405d80d6249416d82dd134a249a026c01f11c224b4155802a803f24b402e892d1256007c0268315125a01ac49286350ab201a400e8381125e0ff40ab817911ae0744081856a803f007c493406b925a004c458806f112601ec493806b0036036c06c88e111ae01c44648381028e24ba038c08f145901ae496807b064e0bcc035406f925a0bd400e8ac90816115200dc92d002622c400d807100dd01ee17489a480e324ac556892500c60b6c389811d053a11ec5a085650bae0d0c1f881dd13f101ae015819f11c1017619382f7033d00ae0158927002622c4032805d0ab6162403580d301b6224c29883ad125e0e04122406b864e007403582f706a101ae1f883fb02520404497405d80ca004c458801500662df414f83e9075e0b24045402b802622c446b808301aa03ec00a806500ba161c2c285590af200cc060802b16f9017603280131162005446b80fb01aa0c9c00e812907e20d4416d80330ab2004c458857b150500ae1cb83e8804f24ac013829d05d6269449482d1066a24bc1698931062227e421d8069002622c400a83f10ade04344cd89230b9e158406e805d112600ac163405d802622c40df8bd503462af4470404f802622c408f81150236232447088d701aa0a82013c92d124a0fc449580191252007e17889a4803318d451f8504802724b4038804f002628e44924013803201ec449801300ba0fc4013892b08020fec470892f020201ac494831d0532021446b80910256007c2e58565011215c200fc929003e207417e82ff072e078c08c892304de24742678b7b046e1352048c05d002604042c285830ac22d5c044c54903fe021e26b891c810b035c110406b80e2013c4d24027809e01c4013831300d501ee00e801f155101c6493807112561c4c18a8027124a01a400f801907e200745688893156a150a038c01907f624bc4938381142e2322027c019003e0e14055402780320fc4038401f903a007c449801d004e190200fc01901a6007c492808511c2013c495808700f5013e04488d701ce007c492892d06ea0bcc0274089810a238400f892500320fc423985870ab2150c16d80ad1259021e204840718021c4a042c0d301c2235c0a0808500ba157c5a0404f96320b02016c93103b2247200fc05d003224b401688c9003e034c1f88aad1256100447080fd1546135c027891c805b24b400c80d307e2021c518892f155a24ac20088e1020204a42c38559005a150a042c577167501be2a1805d0c4d006604280d3003201bc16d80891126135c48e804f1449022604280890031022e26b80dc8113009c599881d038d01ee0368088802f1854080806d0ba2174c00b85590b12150c302812b112608044758a091239006600c892c80e318d42ae85d70c350066495807b010a022c4928019003a034c556889301da0394038839081170bd4037407b925601bc16d8019003a01ec492802f05d2249c045813d028a24bc1c088c8811724ac03480d301d6224c044c5430be6155a03dc0190156034c075807a810b0064055407b955a224a038c1cd150901be496838f00330064496406b934a24a200cc375124a01ac495836700e20b6c1788927052e0064037863480e30dd4492806b12560d9c0388927134a24a417180190c6a0a64037407186ea2494035892b05ba19c2037c2b70aad01ae00e806b00e201bc545835103360cb44978afd125a2df425680df072901c600e832706a201be17b892c80d70dd4496405185ce249a027c1a3035614bc4754037806e2492026ca7f119100ee04380c6806f0bd4496402d810e031c492801305b62df417189a512562a4c5968929031e235c0698220803b00ec4498073123a0074497802d11c200dc495807b06de246c01d889300e6247400e892f005a2384080803712560fd418b806f00b608e4491826f0bd100ee00e892f026600b600e892f00a201340278ad700ee224c48e802d116200ec2bd806b0112235c08380d9010602fa035c03b0ac60134027805115ae2934449403b809a013c0288ad70216224a016c04d009e014456b8893002601bc27584f100f600dc495881d011600b401d815308ee0a540b8816b084a10dc0d18925159616dc15c403b80ee0372016c077005a037201cc69306750076037807b006e24ac02d801d11c202bc01c89250a0600642aa85570ab615dc2b085890122235c01d833b098204a444983f100e626bc48e839704de0304491808500e100ee01d8893003a238404888d701aa22c4013806f011601ac05340918072) (ReplayFast.packedGroup 6 0x144c0bb801315ca2fcc21e404788ba0834023870e80d707b40f540698fc6097432481850189019e24e816c80c7103410c816716dd017e27a855280bb1a84342405185061c6a017c02f031e029c344842d0179013e09b812c809b0f1404e404795ca060c29b404583ea004a014c161055d007e58e8387019d0076284801d003e132c1fc401d87b21aac27483b101be007c1fc8029003a1a3417b839308fa3062014c3d9064e0cb4369401d87b21af4014801f07f20114355832d003a026a022c3f907b213a41d8818f18f5007600f83d90a7e0074022402989ba007c1fc86ab065a00741ec853f0052011608c864a8053007c1fc86ab065a11f404d401f87b200a4022813501c216bc1da84e9003a07dc00f4045805211c4055403980c600e2014c3d908fa00a427a8c3b07a23094033809a8053011402381130a8a11f432f83d9097207e457a8b55045611c40c080130a9a00a2022c47d07b20114355404788fa0f6429f804589d205741d84033856a1532014c189116900961bf81b10069006634782cd0491000623180010d0100465298a5509b1000632f8011177a000200bc4f70d7212c458380bb0462279a008c4630d0100060008463000e006423284590836126c21c814b057e0e4c3874001813e000423184650836126c00881a1091228a40e54011813e118c00c8011087e00a424d84d90002106c2598465002e013431b80250726100a012c46d154201f453c83210d1e0c3200bc01908da10fc014849b09b2005c550807d0642009200bc49b0c7e006420d84b3046208cc54e8be90575004604f80010836126c265851d160e28a40d0804504e208c431f40018022011c1fd80010032119422c841b09660b5c2318483009d000600c8011008e0fec21f849b09b20ff422c841b08720004205802900fa06d41ed81db03060372000c4630032116405187910836126c21c8011008e0fec21f83f307fa119425982d7072602a415e818115660944014807d002e000401988ec808f118c00c846508b2106c25982d7008e132c203832102ea013e21b8198808f13dc4f38019083612cc24d851d160e136402384f713ce147402781b91451013e12d841b09ee279c28e8271046e2fa2008c0510032106c25984f713ce017430e84030996147402f8c27009e096c1d98be900220544138404f89962c1c027851c80bf017420184cb033a147202ec05108c600642328459083612cc16b849b07fe0f2c1178bca80a3006422c8409099614740c1834f080a106c259849b00a20f6c02c819500ba10dc387405d883628a421c405189962c1c28e84f713ce013e20d849b008f12fc18384390372011200cc46500320d5c24d84f708b2135c26686b704f60a1c064833107b6273200cc357134a126c023846308b2133435b804f01461e441178019030e13ca027c4cd0a3a06cc514404786ae126c231841b06e6135c266849113aa057c2038277008e0e4a026c005001a0c14138404b842a203a013c167004d00fe29284e5048d00de0bb801280670b3435d402d89a62a12015c2eb13f1009e0b18662803f2bbc00ec3d90d5607e429f40178236122c0da8b06802724b400c82db0026005c49482ed05d224ac00e89248033007c4958013003223840b9892c803f007c492802385c619c200fc013053a0b4416989f90032238453f8013066a24bc173892b00d224c4188843b1192008c00f810d1246037411e8437006208c44de402380d224c400b891b16f6077c1f58b96803f24c40098335125e01a421d801911c2007c0868922803f0a045c3866e802700644708a7f0025006e19c853904d1004e46480171252249c18d801911c20e04497892d022a0ff40098713059a267c56283970a56132c01684b5070624c2009c0131162005400b8929124e0c6c00d892b00d21b9a00ec63500d200aa00dc01911c2007417b83ff0335006600f802312560fd4036801712520c740808a7d0046006c4498019124a009c00f892b07ea01b400b8929063a040401980370d5224c40ec81df123a246c01f80d30b1500de01187130ab2008c495806d0026087445840338046007c49583f500da005c49485d11335009e01b8019802e24a400f802312560fd400c4023803e040400b8929002622c40138925004600b4496804b05b60bb40198926809700b400f80171252004c458804b1126017c5ea807f0abd012e013804b124e2df401680131162009c4928023003e040400b8929006701942a885590065012e40e8a9300122ccc5ad8528805b135c265802c804f007c027804d0096235c0328027002e24a400f831d02020b9c49382cd00a20ccc50983cf0bda132c255893080a3045c00e81d100b20cb449881d9010d012e03280131162009c00b8929003e0c74080839d0a5a15f42bb804b0b06049c1008086809b009c02688d700a2045c00b8929003e0c7408080131162007400a8065006615542ad85b90b6201fc2c481d10252016419683291262249c14d85e5079212941814051803e013e464838100a1013600f80171252004c458839d0831009e00988b101a6036c2908892803f24b4497801f009a1c4c4978027003a14ca026c04d125d006e00988b101b6006a026c671004f0bd417b8925003e249c495806d0c6a06dc2ae401f802e24a400e8c01124a007c495806d004e0b6c31a802b8aba)))) (q (q (ReplayFast.packedGroup 6 0x85202bc8190702204a027c04f03160624404404f804220340c3881a8073008403387ed0fd206943f540218072015c4d284f709ea11a40108527009e00e433884f709ea13e437286f10dd618ac3774057807219c427b84f909ae015c1608bc880af135c01c867109ee13e41708216809f13dc0d1816d009e135c01c867109ee13e402b87f305c61b6202bc03909ee13d42348057102a017422981871045017601c867109ee13e42374057807219c427a84f905c20b8c02b839310b1015e01c84f509f204ba027c4d700ae068c02781e709ee13d427c884716b210240d787e5102e06b42a7821480af00e435a404f807213d427c804f03520e4c40b404f807213d427c8393106100e602e803900ae0a24027405780ee0da409d403980ba015c069807709ea0da41178143099a212c01c87ef0d3e1bd40c3801303d200844ea403989ea08bc42383f105b60bc417b82f507fa130c4228039107d015e27a84f90512015a02ec02500ba13d411684f7101e0084013405d8a4a13e434f80f2804b13e4055852509ea148c02e822d0049017627a84f90065015e09b86b080a313d415a81d4809713dc27a816d0095013e29284f509f2148c05580330049011e28888fc805f02ac47e805d115900a65ba8004803f007c5058029003f00bc000801e805f0ad4017403d80160f0a017c01f0816005c01a805f09f600ba00fc01f09f61e2a00fc4fb09fe1e4400f83550ed9007e366851b00c5002e130824b009e007409b8139001611e429e8105003d002e027813700fe026c00e803d008e098409c810f049613a427585e3136e002c2a6809b0c120d1c13a876c80170074068800b03c618fc1bc86cf027a02d42a0849f1391013e03f82610496013c23c8051021e0984125807f0731013e03f82610496015c027853d00a30144285405784c2043c1258398807b015c00b8261049600f4574405784fe0a1402b8ae88137017c513826a80bf098402f40518512014204bc0c309b102560f98983090d024620686690b4617fc4ee87690881010632f8040811f124c3e7407f89f601fc135408d8232046c61240898a22111a042c4cb01bd01fe288800480eb0e3c0028b4480e30e1c002406d800a1eea033c067035206ac41440679016069c406405f8496015e27d822d00a313a4146828b00ee014401e82090176015c2a083b90972309a01ec4ff00de004c27d810902da00f40bb879080af0f845a9405185160a3410d828d024613fc0378109006e13fc27d879100a202c438640518be202c4382404986560d4a023c0010e4900be11780ab027e04940174041845200dc3c84031890a15fc244402f8a9a2292012c7f70a51007e08a89a0800b1174231800500fe007c02f816c803f007c012846709b6060426b870e804b119c012816d0692022404d402580da143c00284f5008e19c40f08449183e2a7c16a80c3095e1c3c629827d09a625e40138094800b01b4002802f06ee0dfc1ae80a5004a09fc07084a6804b1174002825309ea279c0128005005e0ddc1bf80a50b4201245d5801f032d00be017843308e900be017803108c201c2018c02f0cce0242017c0250d7e1c3a012c025086a11d2012c421000b00bc0028031086e0d2423382c4800b119c036842b005e009400f84f50ce2118c309837b0a1e13c4020800501be0b4c25e4041935a18b412f400580da19c401784f508c6184c1bd84f1000a11740f04005805e184c012808d003e18ec1b5845d000a1864020402f804a023400f802f01ea245c231808e8083195432e86530cae14542ed402f804a13ec23c402580da13d4330801f004a0d6c23f83e5005e27ec0bd804104460dfa017c02506be1c3c02f802e80831c3c262845b08c20efc333817a805f05b451b843706fd0096036802506ee183c1bc80a7044600bc12c81ef060a010402881cf04da1c3a028c46102fe1c3a020c4f50506279a017c37906ee007c27a89a308ce00ba012c3ab0c1e315c1bc401f804a010402b801f00ce01441d581e306f1019e020802500ae007c23384050262000405a405780da13d402b8403080a0a14544405780da01d413f8289050a2a1402b845b092e0214033870e810b307c0a44057804a119c03680750512014402084f5039e0d6c2a9809702da0fbc387805708ba060203ac40900a201040128467000209e40e7835b14a9014603684f500a60454090859708ba0004028816d03021c3a020c25309ea2a244e9402589ea010412981370cca274c2098025082e03c403a811b00b21174000820900920714387402588ce19c40208c5306c20092020c45d08ce010404289f90c5219c438e8706808319f403680ab08ce027419e80410ce2089404f82cd05620b0c172817f02ee1944459889505f623b406d828911c5027e233867102ee01c4301404180ea1484020800702fe19c40bb8602813b01b423384f5013a0b0c0bf8671059a0bec476828900a10276233809b889219c204bc06d050a064a04ac8af0742081a048c45d02fd023e0b3867a80cf10d403340718306307c03840059622034404b8005001a118c1eb404983ea0122044c2d3158207f2043c4630581009612984f513ce1b0c58b808705821a24012408795121122042c2d505ae003c32d407f88ce0b0203dc187120d01b603685130cf901c60fa85de80df07d45f9828a80db) (ReplayFast.packedGroup 6 0x224002838908ba01e40c782d504461444010817f00fb0224002851108c6135c5dc816d01b901e60448071038501de22d808880eb27e4314894b0046253a01ec3d507921a7201cc089082201cc50d8bf303d2003c27e803d007101ce47d818b1285019e22e808880bf119c044405388c60222023c9a5008d014610f896e808f019c02f402f80a627ba013c027004600ba021c02700d6259446d839d12bd00ce011806b12a5009e0398966802f005c013403183ca19ea001c06d117500060018075006200440018075000200cc00281c102da1a1401982c103ca011a018c0590065000e12980310002094c04c813700ee000c149845713ae01f2001c209026e094c0788a7513a608440008011082e2b24021800300a2023203bc137080e094c018407580e20222039c96f073a2372036c2df0ce101ae170867080bb0b34338403f872e0fba01ec39706c900d61d98676804f0ed433b401f877219da00bc0cb0ced002e47f88c30702241a003c00708ce13ec0058009038601d2003c01b00160024003807f006a005c046840d003d002e013800b0036001c01e803f08c601fc1078072807f1e1c10786ea807b01b42318728804f009c005801b000e1094234803f007a0244395403f81221bb201ec00702ce002416782030b1a16ac2f7818d02ee123c3bf86c504161e3a013c01b0016001c004846508ce01e40b6807f00ee023402e8229081a20444d5401f811e01ca005c03d00162eb4269803e803b05b433880270e11001e4fa826108b2006c22e826500f227d412b800900d6145c00380848013007433b800906b2006c0398001011a007c035840f0a32152a03ec0030119007e00f801d0595007e2588495003a19dc0048001011a007c31f807306b205a403e842715d208c4211407d803a19dc28c800909fe1b0403f401f803e164400e800900fa19dc28c8001011a01e4039816904ce05644ff807e810b01dc04282a300d9023615a878a81130ad43404085856a049203fc2b50f2101f615a823a80f30ad42d44077856a1892039c2b50de101b615a872e80d70ad43ca406786b619da031c15b02fe07d43214061961e19da02fc3b10ced01661c5800480af2ecc33b402f92b625541ce88d8801301b41c5867100ae0184044806d00c60e2c54b8009001e2a7c017801b0a22116c229816f01b900be035806307be0f7402c807300c201b41fe8057071619c41c38089152e0034629805f01de01b41c380630716018402b867101122a5c6298a9f0036144422d8b4f02da00ba031c06d07160e1c043806d01be015c1c586710a22030c223402f838200ba030c06d07160e1c043405780ae01b202fc01d011a0aa4068405787f60212028c38b0ce2002454b8088800f001c263404f800e0812001c0070005012e00386008093001c0494041800e25e201fc007156d00e60038b9c8063001c5444025800e14a2010c4470ce1006e00386ae8023154c003c4df000e004400d84cb0a79006e03180068023014402b800706960d341958011004213dc27084df0a4a13d429184e3024203e437f81f107ce0f3415a83b718f6003c114860d0095001e00880510042148c27184d900360edc00385390242294a003c025004213d4292828f000e0182012c4e30022006c1db80510042148c26c8339133a29ec25d8aef0049006e010800709ea13e400d8031003a0e444128189107100c6010852309b2015c008845f012a00fa00dc0510042148c26c833900ae0044270845f0a4a13e400d83e514a6025402983bb0062009462986fc80370144010852309b2004427285250a72090a008c05100360eb4198811b00ae0084291815700220d2c236830a803700e402b801b0092014408d84df00820cac1a6834b0996114429e8ac4808328ac02f805700a2008429184d905f20ce4601807d00f2014402b80210a46136419c800708be13d41cf800b0081012627b84f90d2a00e6003804e8037014402b84e108be13942928523091200e400d82408073014408d8057000e008427a852309b20d3402481fb0072098c030c22910660624009403980ae008429184d906962b14028400780ae01841a5834d00a20cac01084df0a4a13d42918067056a05940be8183000e053c0e4863900721bc2033c06100c7015c1a580510656139429283a280c3015c291845f0db9017e02b82ef0042148c26c84f700c605341a4804e80af014402b805f00c22a64429406180a200842918bd707f6025a02fc4f909ee13d433882b50565015e3388051078e13dc27a84f90582018402b82e305be0acc42b83fb035e0fdc27340578ce213dc27c82c100c2014427a805f07f60e32028c4f709f20144338806700ae0b04030405780ee019c02b8a450312209203bc067004220e2028c05709ea13e41a084df00ee015c1a584cb0a76218442c805107022002028c4e3165a0ecc028407785de015a033c05709ea13e41a0405789ea015c116884680af0084352806705b6015c27a84f907220fc42038a7f0ff61fe43ff8803045e0c5c13f83450ffa17340eb80b280cf008429184d9018619c427a84f9072618c202fc84d05c2214202bc0210a46136427b80570692018c538805f10760624413405f8702017a031c3371519017e01088350312208202bc0210a46136427b852509ea013c2268183029a072402b805d856a)) (q (ReplayFast.packedGroup 5 0x11c004801505ae013403a40158056005400b8023049200840238019129a05dc02240238056005400b80ab004222dc0048047009a0b5c01140218056005400b80ab008e00240108079001200ac00a8017004202ac0238023913622ec013801107f60e044604021840e09740254017802e01040158015008e10cc1604017801200ac02380510022008402789a5007e0ff400b803904ae030c01183a50d0500e60158047001200e40268023129500e60158015008e0b4416b800d00ee0d24229803916aa037201fc24f0012101c02b80f1066a046c01f405189a20102027c02b002a011c629804f0066019c16a404f8056011c056402b80ce013c02f84d700560042027c27315ca10f2007c17f0302003c16c402b809e01ac0158962809f008c4ac4001800219aa026c0010cdd012e000864c808f0e2c044403d8a1a0222018c389011100b6000873a805300043364015870e0222008c08908ce25b40448463002a255c0088030802b0224043801180ce00a4010808900020e1c1b38011117a143400a802d174a04fc20a80d3007a237404180a10ae615dc0238b3b1195011e000813f082a2e9408887030b26013c4a3825502aa062c481403d81a60d9c59680e3184e232c44b805b01022a6a016c0890002019c0148961070e239c01680d300ba1bda016c08911ce004445e8015070e0d9c01e88dd010602842b985770a5a001c016403d80ce00a44b088e7007a00441b3804700ca22f400a8b2d01d2232c0128053010203f407b84550142251c4b385750aa2161c1008126808f239c45e889701b600f40778b2d11960204446403d80ba195a016c03d00a1004604480ad12ae0044231803080230224008850d06e200a422d8453009619fa014c089134a0e1c54f86a70d3625ba008c0ad0041001654c80468007089c000c089000a14440448011000a000c0008b74800700a41aa8067005a004400181af06da17842cf824b00de004c38f8718800702241aa802d002202ac033800500b201e445d800300ba013432b4029811200b400880ab00ce0014343802900b2017445d80798056151c45c8023117900a60448011005101b647e82b100da008c2a3890280db23fc03688fc80e3087c01e807a805b022402f8253002200141c7802d0839009e03588ba8023022400285110022022401384d10469009e0448027000a0e2422e89f908c60072013c08900fe018422e80050a2201e41c48071000e087c03e8021134a0b5c16a8055001a17ac013407d811201c4002838900f21c5c04480050a22117426b829103ea01f203fc08900f201c4002807f135a0e2422e818f05aa1444316802080ff) (q (ReplayFast.packedGroup 3 0x1240098a7f0012001c22a848d0e310026008803301de00d422a8042800f010c00f400585aa0b5c0068055016d00060338001000a002c0144005800a01a400740058012000400a8007002e001434c4017801600b200ac3cf001f0004003c0070d46002e0318036800b05dc12e801700250006033802b002a00c4029800104460dd4309817f00da061c009400180a6000400d816c800300ac00a80010026002402980070062037403884d309ae01840028025049a0072000c00900a6001c033800f03ea2fcc0c08ae500e600bc00081670015005602f80090029005e0fa8bf315ca01ca00ac38f0055002603380210056) (ReplayFast.packedGroup 1 0x6017c000800500ce014c05c85dd17e2022a002c00100ce0014000802b00222cb4218877500ce014c019803b007a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok20087 : (runProg 6 (evenMask 217) (s20087,get4 s20087 0) p20087).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R1_H2_R1_H1_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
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
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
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
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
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
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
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
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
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
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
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
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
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
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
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
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2296 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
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
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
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
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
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
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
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
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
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
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z4005 := (m.poolC true [11, 37] [2] 0 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4007 := (m.poolC true [11, 37] [4] 0 0 (by decide))
  have Z4008 := (m.poolC true [11, 37] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5939 := (m.poolC false [43] [57, 60] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6115 := (m.poolC false [9, 17] [60] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [57] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6363 := (m.poolC false [17, 27] [60] 0 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6474 := (m.poolC false [20, 39] [57] 1 0 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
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
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  intro h4 h12 h26 h28 h30 h38 h44 h64 h68 h76 h84 h90 h91 h93 h102 h107 h110 h116 h120 h128
  have u4 := posOk (f:=f) (i:=4) ((cell (p:=z) (x:=3) (s:=0) (by decide) (by decide)).mpr h4)
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u29 := (R u93 Z1447 93)
  have u52 := (R u116 Z2666 116)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u3 := (R (R (R (R Z4005 u12 12) u38 38) u76 76) u102 102)
  have u67 := (R (R (R (R Z4006 u12 12) u38 38) u76 76) u102 102)
  have u5 := (R (R (R (R Z4007 u12 12) u38 38) u76 76) u102 102)
  have u69 := (R (R (R (R Z4008 u12 12) u38 38) u76 76) u102 102)
  have u20 := (R (R (R (R (R Z4757 u12 12) u38 38) u76 76) u84 84) u102 102)
  have u27 := (R (R (R (R (R Z4802 u12 12) u38 38) u76 76) u91 91) u102 102)
  have u43 := (R (R (R (R (R Z4850 u12 12) u38 38) u76 76) u102 102) u107 107)
  have u25 := (R u57 (R u27 (R u26 Z1239 26) 27) 57)
  have u58 := (R u62 (R u57 (R u26 Z2972 26) 57) 62)
  have u59 := (R u57 (R u43 (R u27 Z3034 27) 43) 57)
  have u125 := (R u126 (R u121 (R u93 Z3157 93) 121) 126)
  have good : Claims4 f s20087 := ⟨⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z6218 u44 44),(R u1 Z7 1),(R u1 Z7 1)⟩,(R u20 Z1187 20),Z2498,Z3787⟩,⟨⟨(R u1 Z389 1),Z6900,(R u1 Z389 1),(R u1 Z389 1)⟩,Z1640,Z2761,(R (R (R (R Z4857 u12 12) u38 38) u76 76) u102 102)⟩,⟨⟨(R u7 Z714 7),(R Z7525 u28 28),(R u7 Z714 7),(R u7 Z714 7)⟩,(R (R Z1895 u5 5) u38 38),(R (R Z3069 u91 91) u107 107),Z5276⟩,⟨(R (R (R Z968 u67 67) u84 84) u91 91),(R u43 Z2207 43),Z3458,(R (R Z5734 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z6422,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u27 Z1358 27),(R u121 Z2548 121),Z3858⟩,⟨⟨(R Z462 u12 12),Z7063,(R Z462 u12 12),(R Z462 u12 12)⟩,(R u65 Z1694 65),Z2825,(R (R Z4893 u12 12) u76 76)⟩,⟨⟨(R u71 Z751 71),(R Z7584 u44 44),(R u71 Z751 71),(R u71 Z751 71)⟩,(R u7 Z1995 7),(R (R u62 (R (R Z3194 u30 30) u58 58) 62) u64 64),Z5596⟩,⟨(R Z1072 u69 69),Z2316,Z3572,Z5766⟩⟩,⟨⟨⟨(R (R Z295 u69 69) u102 102),(R Z6542 u28 28),(R (R Z295 u69 69) u102 102),(R (R Z295 u69 69) u102 102)⟩,(R (R u93 Z1495 93) u125 125),(R (R Z2635 u52 52) u59 59),Z3881⟩,⟨⟨(R Z621 u5 5),(R Z7134 u28 28),(R Z621 u5 5),(R Z621 u5 5)⟩,(R Z1759 u102 102),Z2869,(R (R Z5005 u38 38) u102 102)⟩,⟨⟨Z808,(R Z7649 u28 28),Z808,Z808⟩,(R (R Z2053 u38 38) u56 56),(R (R Z3261 u125 125) u128 128),Z5641⟩,⟨Z1114,(R u62 Z2360 62),Z3653,Z5824⟩⟩,⟨⟨⟨(R u7 Z337 7),(R Z6690 u44 44),(R u7 Z337 7),(R u7 Z337 7)⟩,(R u93 Z1583 93),(R u116 Z2700 116),(R (R Z4774 u12 12) u76 76)⟩,⟨⟨Z679,(R Z7413 u28 28),Z679,Z679⟩,(R u4 Z1825 4),(R u121 Z2951 121),Z5239⟩,⟨⟨Z864,(R Z7749 u28 28),Z864,Z864⟩,(R u121 Z2126 121),Z3373,Z5707⟩,⟨(R u7 Z1146 7),Z2441,Z3715,Z5862⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z6350,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u120 Z1217 120),(R (R Z2506 u110 110) u128 128),Z3806⟩,⟨⟨(R u65 Z418 65),(R Z6928 u44 44),(R u65 Z418 65),(R u65 Z418 65)⟩,Z1649,(R Z2770 u125 125),(R (R Z4864 u12 12) u76 76)⟩,⟨⟨(R u7 Z722 7),(R Z7530 u28 28),(R u7 Z722 7),(R u7 Z722 7)⟩,(R (R Z1920 u69 69) u102 102),(R (R (R (R (R Z3094 u28 28) u44 44) u58 58) u59 59) u64 64),Z5290⟩,⟨(R u20 (R u4 Z976 4) 20),Z2282,Z3472,(R (R Z5739 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z6450,(R u65 Z67 65),(R u65 Z67 65)⟩,(R (R (R Z1442 u84 84) u90 90) u91 91),(R (R Z2582 u52 52) u58 58),Z3862⟩,⟨⟨(R Z488 u76 76),Z7077,(R Z488 u76 76),(R Z488 u76 76)⟩,(R u65 Z1701 65),(R Z2849 u56 56),(R (R Z4903 u12 12) u76 76)⟩,⟨⟨(R Z780 u12 12),(R Z7591 u28 28),(R Z780 u12 12),(R Z780 u12 12)⟩,(R u71 Z2010 71),(R (R u126 (R (R Z3210 u110 110) u125 125) 126) u128 128),(R (R Z5602 u38 38) u102 102)⟩,⟨Z1082,Z2332,Z3613,Z5774⟩⟩,⟨⟨⟨(R u7 Z316 7),(R Z6558 u28 28),(R u7 Z316 7),(R u7 Z316 7)⟩,(R (R u93 Z1499 93) u125 125),(R u116 Z2644 116),Z3886⟩,⟨⟨Z632,(R Z7217 u28 28),Z632,Z632⟩,(R Z1763 u102 102),(R u120 Z2908 120),(R (R Z5010 u38 38) u102 102)⟩,⟨⟨(R u1 Z814 1),(R (R Z7693 u28 28) u44 44),(R u1 Z814 1),(R u1 Z814 1)⟩,(R u120 Z2064 120),Z3321,(R (R Z5656 u38 38) u102 102)⟩,⟨Z1124,(R u43 Z2402 43),Z3668,Z5833⟩⟩,⟨⟨⟨(R u7 (R u4 Z341 4) 7),Z6887,(R u7 (R u4 Z341 4) 7),(R u7 (R u4 Z341 4) 7)⟩,(R u93 Z1595 93),(R u116 (R Z2716 u84 84) 116),(R (R Z4828 u12 12) u76 76)⟩,⟨⟨Z686,(R (R Z7449 u28 28) u44 44),Z686,Z686⟩,Z1846,(R u121 Z2956 121),(R (R Z5261 u38 38) u102 102)⟩,⟨⟨(R u26 Z882 26),(R (R Z7755 u28 28) u44 44),(R u26 Z882 26),(R u26 Z882 26)⟩,Z2154,Z3384,(R (R Z5712 u38 38) u102 102)⟩,⟨(R u71 Z1161 71),(R Z2450 u107 107),Z3737,Z6046⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),(R Z6363 u28 28),(R (R (R u65 Z34 65) u67 67) u69 69),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,(R u120 Z1228 120),(R u57 Z2515 57),Z3824⟩,⟨⟨(R u65 Z427 65),(R Z6942 u44 44),(R u65 Z427 65),(R u65 Z427 65)⟩,(R Z1657 u128 128),(R u62 Z2781 62),(R (R Z4877 u12 12) u76 76)⟩,⟨⟨(R u71 Z736 71),Z7539,(R u71 Z736 71),(R u71 Z736 71)⟩,Z1977,(R u116 Z3117 116),Z5296⟩,⟨(R Z1046 u5 5),(R (R Z2291 u76 76) u107 107),Z3517,(R (R Z5745 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z6478 u44 44),(R u65 Z71 65),(R u65 Z71 65)⟩,(R u93 Z1475 93),Z2596,Z3873⟩,⟨⟨(R (R Z492 u76 76) u90 90),(R Z7097 u28 28),(R (R Z492 u76 76) u90 90),(R (R Z492 u76 76) u90 90)⟩,Z1712,(R u120 Z2853 120),(R (R Z4980 u38 38) u102 102)⟩,⟨⟨Z794,(R Z7596 u28 28),Z794,Z794⟩,(R u71 Z2018 71),(R (R Z3233 u59 59) u64 64),Z5609⟩,⟨(R Z1101 u30 30),(R (R Z2342 u110 110) u125 125),Z3620,Z5779⟩⟩,⟨⟨⟨(R u71 Z322 71),Z6610,(R u71 Z322 71),(R u71 Z322 71)⟩,(R u126 Z1541 126),(R u116 Z2648 116),(R (R Z4741 u12 12) u76 76)⟩,⟨⟨(R Z647 u69 69),Z7300,(R Z647 u69 69),(R Z647 u69 69)⟩,(R (R Z1813 u67 67) u107 107),(R u120 (R u116 Z2916 116) 120),Z5040⟩,⟨⟨(R u65 Z843 65),(R (R Z7737 u28 28) u44 44),(R u65 Z843 65),(R u65 Z843 65)⟩,(R Z2078 u102 102),Z3333,(R (R Z5662 u38 38) u102 102)⟩,⟨Z1129,(R u43 Z2408 43),Z3691,Z5841⟩⟩,⟨⟨⟨(R u71 Z362 71),(R Z6891 u28 28),(R u71 Z362 71),(R u71 Z362 71)⟩,(R (R (R Z1628 u28 28) u30 30) u64 64),Z2735,(R (R (R (R Z4838 u12 12) u38 38) u76 76) u102 102)⟩,⟨⟨(R Z701 u110 110),(R Z7502 u28 28),(R Z701 u110 110),(R Z701 u110 110)⟩,(R u116 Z1852 116),(R u121 Z2963 121),(R (R Z5266 u38 38) u102 102)⟩,⟨⟨(R (R Z914 u84 84) u90 90),(R (R Z7765 u28 28) u44 44),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,Z2166,Z3390,(R (R Z5725 u38 38) u102 102)⟩,⟨(R u71 Z1169 71),Z2454,Z3760,Z6070⟩⟩⟩,⟨⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z6390,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,(R (R (R (R u26 (R Z1310 u25 25) 26) u28 28) u30 30) u58 58),(R u57 Z2525 57),Z3835⟩,⟨⟨Z440,(R (R Z6997 u28 28) u44 44),Z440,Z440⟩,(R u1 Z1666 1),(R u126 Z2807 126),(R (R Z4884 u12 12) u76 76)⟩,⟨⟨(R u71 Z745 71),(R Z7563 u44 44),(R u71 Z745 71),(R u71 Z745 71)⟩,(R u7 Z1987 7),(R u62 (R u57 Z3130 57) 62),Z5305⟩,⟨(R u93 Z1058 93),Z2296,Z3564,(R (R Z5752 u38 38) u102 102)⟩⟩,⟨⟨⟨(R (R Z269 u5 5) u38 38),(R Z6518 u44 44),(R (R Z269 u5 5) u38 38),(R (R Z269 u5 5) u38 38)⟩,(R u93 Z1484 93),Z2611,Z3877⟩,⟨⟨(R (R (R (R Z543 u67 67) u76 76) u91 91) u107 107),(R Z7129 u28 28),(R (R (R (R Z543 u67 67) u76 76) u91 91) u107 107),(R (R (R (R Z543 u67 67) u76 76) u91 91) u107 107)⟩,(R Z1735 u38 38),(R u120 Z2859 120),(R (R Z4991 u38 38) u102 102)⟩,⟨⟨Z804,Z7613,Z804,Z804⟩,(R u71 Z2023 71),Z3257,Z5630⟩,⟨Z1107,(R Z2347 u125 125),Z3642,Z5788⟩⟩,⟨⟨⟨(R u71 (R (R Z333 u67 67) u69 69) 71),(R Z6638 u44 44),(R u71 (R (R Z333 u67 67) u69 69) 71),(R u71 (R (R Z333 u67 67) u69 69) 71)⟩,(R u27 Z1558 27),(R u120 (R u116 Z2693 116) 120),(R (R Z4747 u12 12) u76 76)⟩,⟨⟨Z657,(R Z7354 u28 28),Z657,Z657⟩,(R (R Z1817 u67 67) u107 107),(R (R u120 Z2928 120) u128 128),Z5046⟩,⟨⟨(R u65 Z851 65),(R (R Z7744 u28 28) u44 44),(R u65 Z851 65),(R u65 Z851 65)⟩,(R u57 (R u43 Z2095 43) 57),Z3353,Z5687⟩,⟨(R u7 Z1139 7),Z2430,Z3708,Z5852⟩⟩,⟨⟨⟨(R u71 Z369 71),Z6895,(R u71 Z369 71),(R u71 Z369 71)⟩,Z1633,Z2744,(R (R (R (R Z4852 u12 12) u38 38) u76 76) u102 102)⟩,⟨⟨Z705,(R Z7518 u44 44),Z705,Z705⟩,(R Z1866 u68 68),(R u126 (R u121 Z2997 121) 126),Z5271⟩,⟨⟨Z956,(R Z7823 u44 44),Z956,Z956⟩,(R Z2185 u110 110),Z3443,(R (R Z5730 u38 38) u102 102)⟩,⟨(R u71 Z1175 71),(R (R Z2477 u44 44) u64 64),Z3776,Z6190⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u3 3) u5 5),Z6222,(R (R (R u1 Z18 1) u3 3) u5 5),(R (R (R u1 Z18 1) u3 3) u5 5)⟩,(R u20 Z1193 20),(R (R Z2501 u110 110) u128 128),Z3801⟩,⟨⟨(R u1 Z392 1),(R Z6922 u28 28),(R u1 Z392 1),(R u1 Z392 1)⟩,Z1643,(R Z2766 u125 125),(R (R (R (R Z4858 u12 12) u38 38) u76 76) u102 102)⟩,⟨⟨(R u7 Z716 7),(R Z7526 u28 28),(R u7 Z716 7),(R u7 Z716 7)⟩,(R Z1897 u5 5),Z3071,Z5286⟩,⟨(R (R Z969 u67 67) u91 91),(R (R (R u43 Z2210 43) u44 44) u59 59),Z3469,(R (R Z5736 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z6430,(R u1 Z44 1),(R u1 Z44 1)⟩,(R (R (R u27 (R Z1363 u25 25) 27) u28 28) u59 59),(R u121 Z2550 121),Z3859⟩,⟨⟨Z473,(R Z7064 u44 44),Z473,Z473⟩,(R u65 Z1695 65),Z2836,(R (R Z4897 u12 12) u76 76)⟩,⟨⟨Z758,(R Z7588 u28 28),Z758,Z758⟩,(R u7 Z1996 7),(R u126 Z3204 126),(R (R Z5598 u38 38) u102 102)⟩,⟨Z1076,Z2318,Z3574,Z5767⟩⟩,⟨⟨⟨(R (R Z296 u69 69) u102 102),(R Z6546 u28 28),(R (R Z296 u69 69) u102 102),(R (R Z296 u69 69) u102 102)⟩,(R (R u93 Z1496 93) u125 125),(R u116 Z2640 116),Z3882⟩,⟨⟨(R (R Z625 u5 5) u29 29),(R Z7205 u28 28),(R (R Z625 u5 5) u29 29),(R (R Z625 u5 5) u29 29)⟩,(R Z1760 u102 102),Z2877,(R (R Z5006 u38 38) u102 102)⟩,⟨⟨(R Z809 u76 76),(R Z7688 u28 28),(R Z809 u76 76),(R Z809 u76 76)⟩,(R (R Z2054 u38 38) u56 56),Z3317,Z5648⟩,⟨Z1118,(R u62 Z2364 62),Z3661,Z5826⟩⟩,⟨⟨⟨(R u7 Z338 7),Z6884,(R u7 Z338 7),(R u7 Z338 7)⟩,Z1588,(R u120 (R u116 Z2703 116) 120),(R (R Z4778 u12 12) u76 76)⟩,⟨⟨Z680,Z7416,Z680,Z680⟩,(R u4 Z1831 4),(R u121 Z2952 121),Z5245⟩,⟨⟨(R u26 (R u20 Z875 20) 26),(R (R Z7750 u28 28) u44 44),(R u26 (R u20 Z875 20) 26),(R u26 (R u20 Z875 20) 26)⟩,(R u121 Z2128 121),Z3375,(R (R Z5709 u38 38) u102 102)⟩,⟨(R u7 Z1148 7),Z2443,Z3722,Z5871⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z6354,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1222,Z2507,Z3818⟩,⟨⟨(R u65 Z421 65),(R Z6936 u28 28),(R u65 Z421 65),(R u65 Z421 65)⟩,(R Z1654 u128 128),(R Z2771 u125 125),(R (R Z4866 u12 12) u76 76)⟩,⟨⟨(R u7 Z723 7),Z7532,(R u7 Z723 7),(R u7 Z723 7)⟩,(R (R Z1921 u69 69) u102 102),(R (R (R (R (R Z3097 u28 28) u44 44) u52 52) u58 58) u64 64),Z5291⟩,⟨(R u20 (R u4 Z982 4) 20),Z2285,Z3475,(R (R Z5741 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z6454 u28 28),(R u65 Z68 65),(R u65 Z68 65)⟩,(R (R (R Z1443 u76 76) u90 90) u91 91),(R Z2585 u58 58),Z3864⟩,⟨⟨(R (R Z489 u76 76) u90 90),(R Z7078 u44 44),(R (R Z489 u76 76) u90 90),(R (R Z489 u76 76) u90 90)⟩,(R u65 Z1703 65),(R Z2850 u56 56),(R (R Z4926 u38 38) u102 102)⟩,⟨⟨(R Z783 u12 12),(R Z7592 u28 28),(R Z783 u12 12),(R Z783 u12 12)⟩,(R u71 Z2012 71),Z3211,(R (R Z5603 u38 38) u102 102)⟩,⟨Z1088,Z2334,Z3615,Z5775⟩⟩,⟨⟨⟨(R u7 (R (R Z317 u3 3) u5 5) 7),(R Z6566 u28 28),(R u7 (R (R Z317 u3 3) u5 5) 7),(R u7 (R (R Z317 u3 3) u5 5) 7)⟩,(R u126 (R u93 Z1530 93) 126),(R u116 Z2645 116),(R (R Z4734 u12 12) u76 76)⟩,⟨⟨(R u93 Z635 93),(R Z7252 u28 28),(R u93 Z635 93),(R u93 Z635 93)⟩,(R Z1764 u102 102),(R u120 (R u116 Z2910 116) 120),(R (R Z5011 u38 38) u102 102)⟩,⟨⟨(R u1 Z817 1),(R Z7733 u28 28),(R u1 Z817 1),(R u1 Z817 1)⟩,(R u120 Z2073 120),Z3323,(R (R Z5658 u38 38) u102 102)⟩,⟨Z1126,Z2404,Z3670,Z5834⟩⟩,⟨⟨⟨(R u7 Z342 7),Z6888,(R u7 Z342 7),(R u7 Z342 7)⟩,(R Z1604 u91 91),Z2719,(R (R Z4832 u12 12) u76 76)⟩,⟨⟨Z689,(R Z7491 u28 28),Z689,Z689⟩,(R u116 Z1847 116),(R u121 Z2957 121),(R (R Z5262 u38 38) u102 102)⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R Z7758 u28 28),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,(R (R Z2157 u44 44) u58 58),Z3385,(R (R Z5713 u38 38) u102 102)⟩,⟨(R u71 Z1163 71),Z2451,Z3739,Z6054⟩⟩⟩,⟨⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z6374,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,(R Z1229 u84 84),(R u57 Z2516 57),Z3825⟩,⟨⟨(R u65 Z428 65),(R Z6961 u28 28),(R u65 Z428 65),(R u65 Z428 65)⟩,(R Z1658 u128 128),(R u62 Z2790 62),(R (R Z4879 u12 12) u76 76)⟩,⟨⟨(R u71 Z739 71),(R Z7542 u44 44),(R u71 Z739 71),(R u71 Z739 71)⟩,(R u7 Z1981 7),(R Z3120 u128 128),Z5299⟩,⟨(R u93 Z1051 93),(R (R Z2292 u76 76) u107 107),Z3525,(R (R Z5746 u38 38) u102 102)⟩⟩,⟨⟨⟨(R (R u4 (R Z163 u3 3) 4) u12 12),(R Z6494 u28 28),(R (R u4 (R Z163 u3 3) 4) u12 12),(R (R u4 (R Z163 u3 3) 4) u12 12)⟩,(R u93 Z1476 93),(R u116 Z2598 116),Z3874⟩,⟨⟨(R u43 Z506 43),Z7100,(R u43 Z506 43),(R u43 Z506 43)⟩,Z1726,(R u120 Z2854 120),Z4987⟩,⟨⟨Z798,Z7605,Z798,Z798⟩,(R u71 Z2019 71),(R (R Z3234 u59 59) u64 64),Z5611⟩,⟨Z1103,(R (R Z2344 u110 110) u125 125),Z3633,Z5781⟩⟩,⟨⟨⟨(R u71 Z330 71),(R Z6614 u44 44),(R u71 Z330 71),(R u71 Z330 71)⟩,(R u126 Z1542 126),(R u116 Z2649 116),(R (R Z4743 u12 12) u76 76)⟩,⟨⟨Z652,Z7302,Z652,Z652⟩,(R Z1814 u67 67),(R u120 (R u116 Z2917 116) 120),Z5042⟩,⟨⟨(R u65 Z845 65),(R Z7741 u28 28),(R u65 Z845 65),(R u65 Z845 65)⟩,Z2083,Z3341,Z5664⟩,⟨(R u7 Z1132 7),Z2411,Z3692,Z5842⟩⟩,⟨⟨⟨(R u71 Z363 71),Z6892,(R u71 Z363 71),(R u71 Z363 71)⟩,(R (R (R Z1629 u28 28) u30 30) u64 64),Z2740,(R (R Z4847 u12 12) u76 76)⟩,⟨⟨(R Z702 u110 110),(R Z7512 u28 28),(R Z702 u110 110),(R Z702 u110 110)⟩,Z1855,(R (R u121 Z2964 121) u125 125),(R (R Z5267 u38 38) u102 102)⟩,⟨⟨(R Z915 u90 90),Z7781,(R Z915 u90 90),(R Z915 u90 90)⟩,Z2171,Z3412,(R (R Z5726 u38 38) u102 102)⟩,⟨(R u71 Z1171 71),Z2458,Z3762,Z6082⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z6406,(R u1 Z40 1),(R u1 Z40 1)⟩,(R (R (R (R u26 (R Z1311 u25 25) 26) u28 28) u30 30) u58 58),(R u121 Z2538 121),Z3837⟩,⟨⟨(R u26 Z450 26),(R Z7043 u28 28),(R u26 Z450 26),(R u26 Z450 26)⟩,(R u1 Z1672 1),(R u126 (R u120 Z2809 120) 126),(R (R Z4887 u12 12) u76 76)⟩,⟨⟨(R u71 Z746 71),(R Z7568 u28 28),(R u71 Z746 71),(R u71 Z746 71)⟩,(R u7 Z1990 7),(R u62 Z3181 62),Z5308⟩,⟨(R u93 Z1060 93),Z2304,Z3566,Z5761⟩⟩,⟨⟨⟨(R (R Z270 u5 5) u38 38),Z6522,(R (R Z270 u5 5) u38 38),(R (R Z270 u5 5) u38 38)⟩,(R u93 Z1485 93),Z2613,Z3878⟩,⟨⟨(R (R (R (R Z544 u67 67) u76 76) u91 91) u107 107),(R Z7130 u28 28),(R (R (R (R Z544 u67 67) u76 76) u91 91) u107 107),(R (R (R (R Z544 u67 67) u76 76) u91 91) u107 107)⟩,Z1740,(R u120 Z2860 120),Z5000⟩,⟨⟨(R Z805 u76 76),(R Z7614 u44 44),(R Z805 u76 76),(R Z805 u76 76)⟩,Z2024,(R (R Z3258 u125 125) u128 128),Z5633⟩,⟨Z1108,(R u62 Z2351 62),Z3644,Z5817⟩⟩,⟨⟨⟨Z334,Z6654,Z334,Z334⟩,(R u27 Z1559 27),(R u116 Z2694 116),(R (R Z4749 u12 12) u76 76)⟩,⟨⟨Z663,(R Z7355 u28 28),Z663,Z663⟩,Z1818,(R u57 Z2945 57),Z5049⟩,⟨⟨(R u65 Z853 65),(R Z7745 u28 28),(R u65 Z853 65),(R u65 Z853 65)⟩,(R u121 Z2115 121),Z3355,Z5692⟩,⟨(R u7 Z1141 7),Z2431,Z3710,Z5855⟩⟩,⟨⟨⟨(R u71 Z370 71),Z6896,(R u71 Z370 71),(R u71 Z370 71)⟩,Z1634,Z2745,(R (R (R (R Z4853 u12 12) u38 38) u76 76) u102 102)⟩,⟨⟨(R u7 Z707 7),(R Z7522 u28 28),(R u7 Z707 7),(R u7 Z707 7)⟩,Z1871,(R u121 Z3045 121),Z5272⟩,⟨⟨(R (R (R Z964 u67 67) u84 84) u91 91),Z7831,(R (R (R Z964 u67 67) u84 84) u91 91),(R (R (R Z964 u67 67) u84 84) u91 91)⟩,Z2186,Z3445,(R (R Z5731 u38 38) u102 102)⟩,⟨Z1177,Z2485,Z3778,(R Z6194 u28 28)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),(R Z6254 u28 28),(R u65 Z21 65),(R u65 Z21 65)⟩,Z1196,(R (R Z2503 u110 110) u128 128),Z3803⟩,⟨⟨(R u1 Z398 1),Z6925,(R u1 Z398 1),(R u1 Z398 1)⟩,Z1644,(R Z2767 u125 125),(R (R Z4862 u12 12) u76 76)⟩,⟨⟨(R u7 Z719 7),(R (R Z7527 u28 28) u44 44),(R u7 Z719 7),(R u7 Z719 7)⟩,Z1914,(R (R (R (R (R Z3092 u44 44) u52 52) u58 58) u59 59) u64 64),Z5287⟩,⟨(R u20 Z971 20),Z2279,Z3470,(R (R Z5737 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z6434 u44 44),(R u1 Z45 1),(R u1 Z45 1)⟩,(R (R (R u27 (R Z1364 u25 25) 27) u28 28) u59 59),Z2560,Z3860⟩,⟨⟨Z484,(R Z7072 u28 28),Z484,Z484⟩,(R u65 Z1698 65),Z2838,(R (R Z4899 u12 12) u76 76)⟩,⟨⟨Z774,(R Z7589 u28 28),Z774,Z774⟩,(R u7 Z1997 7),(R u126 Z3206 126),(R (R Z5600 u38 38) u102 102)⟩,⟨Z1077,Z2319,Z3575,Z5770⟩⟩,⟨⟨⟨(R (R Z297 u69 69) u102 102),(R Z6550 u28 28),(R (R Z297 u69 69) u102 102),(R (R Z297 u69 69) u102 102)⟩,(R (R u93 Z1497 93) u125 125),(R u116 Z2642 116),Z3883⟩,⟨⟨(R u93 Z628 93),Z7206,(R u93 Z628 93),(R u93 Z628 93)⟩,(R Z1761 u102 102),(R u120 (R u116 Z2905 116) 120),(R (R Z5007 u38 38) u102 102)⟩,⟨⟨(R Z810 u76 76),(R Z7691 u28 28),(R Z810 u76 76),(R Z810 u76 76)⟩,(R Z2055 u56 56),Z3318,(R (R Z5653 u38 38) u102 102)⟩,⟨Z1119,(R u62 Z2367 62),Z3663,Z5827⟩⟩,⟨⟨⟨(R u7 (R u4 Z339 4) 7),Z6885,(R u7 (R u4 Z339 4) 7),(R u7 (R u4 Z339 4) 7)⟩,Z1589,(R u120 (R u116 Z2704 116) 120),(R (R Z4779 u12 12) u76 76)⟩,⟨⟨Z683,Z7418,Z683,Z683⟩,(R (R Z1839 u44 44) u52 52),(R u121 Z2953 121),(R (R Z5258 u38 38) u102 102)⟩,⟨⟨(R u20 Z877 20),(R Z7751 u28 28),(R u20 Z877 20),(R u20 Z877 20)⟩,(R Z2131 u107 107),Z3380,(R (R Z5710 u38 38) u102 102)⟩,⟨(R u7 Z1149 7),(R Z2448 u107 107),Z3733,(R Z5939 u44 44)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z6358,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u120 Z1223 120),(R u57 Z2509 57),Z3821⟩,⟨⟨(R u65 Z422 65),Z6939,(R u65 Z422 65),(R u65 Z422 65)⟩,(R Z1655 u128 128),Z2772,(R (R Z4867 u12 12) u76 76)⟩,⟨⟨(R u7 Z725 7),(R Z7535 u44 44),(R u7 Z725 7),(R u7 Z725 7)⟩,(R (R Z1922 u69 69) u102 102),(R u116 Z3105 116),Z5293⟩,⟨(R (R (R u20 Z992 20) u28 28) u52 52),(R Z2289 u107 107),Z3509,(R (R Z5742 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z6462,(R u65 Z69 65),(R u65 Z69 65)⟩,(R (R (R (R Z1444 u76 76) u84 84) u90 90) u91 91),(R u116 Z2589 116),Z3866⟩,⟨⟨(R (R Z490 u76 76) u90 90),(R Z7085 u28 28),(R (R Z490 u76 76) u90 90),(R (R Z490 u76 76) u90 90)⟩,(R u65 Z1704 65),Z2851,Z4931⟩,⟨⟨Z787,(R (R Z7593 u28 28) u44 44),Z787,Z787⟩,(R u71 Z2013 71),Z3231,(R (R Z5604 u38 38) u102 102)⟩,⟨Z1095,Z2336,Z3616,Z5777⟩⟩,⟨⟨⟨(R u71 Z320 71),Z6602,(R u71 Z320 71),(R u71 Z320 71)⟩,(R u126 (R u93 Z1535 93) 126),(R u116 Z2646 116),(R (R Z4738 u12 12) u76 76)⟩,⟨⟨(R u93 Z641 93),(R (R Z7253 u28 28) u44 44),(R u93 Z641 93),(R u93 Z641 93)⟩,(R u43 Z1773 43),(R u120 (R u116 Z2911 116) 120),Z5030⟩,⟨⟨(R u1 Z823 1),(R Z7734 u28 28),(R u1 Z823 1),(R u1 Z823 1)⟩,(R u120 Z2075 120),Z3328,(R (R Z5659 u38 38) u102 102)⟩,⟨Z1127,(R u43 Z2406 43),Z3689,Z5837⟩⟩,⟨⟨⟨(R u7 Z343 7),Z6889,(R u7 Z343 7),(R u7 Z343 7)⟩,Z1606,Z2731,(R (R Z4833 u12 12) u76 76)⟩,⟨⟨Z695,Z7494,Z695,Z695⟩,Z1849,(R u121 Z2961 121),(R (R Z5263 u38 38) u102 102)⟩,⟨⟨(R (R Z912 u84 84) u90 90),(R (R Z7759 u28 28) u44 44),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,(R (R Z2159 u44 44) u58 58),Z3386,(R (R Z5715 u38 38) u102 102)⟩,⟨(R u71 Z1165 71),(R Z2452 u107 107),Z3756,Z6058⟩⟩⟩,⟨⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z6382,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,(R u121 (R u93 Z1279 93) 121),(R u57 Z2518 57),Z3830⟩,⟨⟨(R u65 Z430 65),Z6964,(R u65 Z430 65),(R u65 Z430 65)⟩,Z1659,(R u126 (R u120 Z2800 120) 126),(R (R Z4882 u12 12) u76 76)⟩,⟨⟨(R u71 Z740 71),Z7543,(R u71 Z740 71),(R u71 Z740 71)⟩,(R u7 Z1984 7),(R u62 (R u57 Z3125 57) 62),Z5301⟩,⟨Z1053,(R (R Z2293 u76 76) u107 107),Z3531,(R (R Z5748 u38 38) u102 102)⟩⟩,⟨⟨⟨Z247,Z6506,Z247,Z247⟩,(R u93 Z1479 93),(R u116 Z2599 116),Z3875⟩,⟨⟨(R (R (R Z540 u67 67) u76 76) u91 91),(R Z7118 u28 28),(R (R (R Z540 u67 67) u76 76) u91 91),(R (R (R Z540 u67 67) u76 76) u91 91)⟩,Z1732,(R u120 Z2855 120),Z4989⟩,⟨⟨Z799,Z7607,Z799,Z799⟩,(R u71 Z2021 71),Z3255,Z5613⟩,⟨Z1104,(R (R Z2345 u110 110) u125 125),Z3635,Z5784⟩⟩,⟨⟨⟨(R u71 Z331 71),Z6626,(R u71 Z331 71),(R u71 Z331 71)⟩,(R u126 Z1546 126),Z2658,(R (R Z4745 u12 12) u76 76)⟩,⟨⟨Z653,(R Z7303 u44 44),Z653,Z653⟩,(R (R Z1815 u67 67) u107 107),(R u120 Z2920 120),Z5043⟩,⟨⟨(R u65 Z847 65),(R Z7742 u28 28),(R u65 Z847 65),(R u65 Z847 65)⟩,(R u57 (R u43 Z2086 43) 57),Z3351,Z5680⟩,⟨(R u7 Z1135 7),(R u43 Z2413 43),Z3694,Z5845⟩⟩,⟨⟨⟨(R u71 Z364 71),Z6893,(R u71 Z364 71),(R u71 Z364 71)⟩,(R (R Z1630 u30 30) u64 64),Z2741,(R (R (R (R Z4849 u12 12) u38 38) u76 76) u102 102)⟩,⟨⟨(R Z703 u110 110),Z7514,(R Z703 u110 110),(R Z703 u110 110)⟩,(R u116 Z1858 116),(R u126 (R u121 Z2992 121) 126),Z5269⟩,⟨⟨(R (R Z916 u84 84) u90 90),(R Z7799 u44 44),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,Z2177,Z3415,(R (R Z5727 u38 38) u102 102)⟩,⟨(R u71 Z1172 71),Z2463,Z3763,Z6115⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),(R Z6410 u28 28),(R u1 Z41 1),(R u1 Z41 1)⟩,(R (R (R u26 (R Z1312 u25 25) 26) u28 28) u58 58),(R u121 Z2541 121),Z3840⟩,⟨⟨(R u26 Z459 26),(R Z7058 u28 28),(R u26 Z459 26),(R u26 Z459 26)⟩,(R u65 Z1689 65),(R u126 (R u120 Z2813 120) 126),(R (R Z4888 u12 12) u76 76)⟩,⟨⟨(R u71 Z748 71),(R Z7578 u28 28),(R u71 Z748 71),(R u71 Z748 71)⟩,(R u7 Z1992 7),(R u62 Z3182 62),Z5309⟩,⟨(R u93 Z1064 93),Z2310,Z3568,Z5762⟩⟩,⟨⟨⟨Z287,(R Z6534 u28 28),Z287,Z287⟩,(R u93 Z1487 93),Z2632,Z3879⟩,⟨⟨Z599,(R Z7132 u28 28),Z599,Z599⟩,Z1746,Z2865,(R (R Z5002 u38 38) u102 102)⟩,⟨⟨(R Z806 u76 76),(R Z7623 u44 44),(R Z806 u76 76),(R Z806 u76 76)⟩,Z2030,(R (R Z3259 u125 125) u128 128),Z5636⟩,⟨Z1110,(R u62 Z2354 62),Z3645,Z5819⟩⟩,⟨⟨⟨(R u7 (R u4 Z335 4) 7),(R Z6674 u44 44),(R u7 (R u4 Z335 4) 7),(R u7 (R u4 Z335 4) 7)⟩,(R u27 Z1560 27),(R u120 (R u116 Z2697 116) 120),(R (R Z4750 u12 12) u76 76)⟩,⟨⟨(R Z675 u30 30),(R Z7357 u28 28),(R Z675 u30 30),(R Z675 u30 30)⟩,Z1819,(R (R (R u57 (R Z2948 u25 25) 57) u58 58) u59 59),Z5052⟩,⟨⟨(R u65 Z856 65),(R Z7747 u28 28),(R u65 Z856 65),(R u65 Z856 65)⟩,(R u121 Z2117 121),Z3359,Z5697⟩,⟨(R u7 Z1143 7),Z2435,Z3712,Z5856⟩⟩,⟨⟨⟨(R Z386 u68 68),(R Z6897 u44 44),(R Z386 u68 68),(R Z386 u68 68)⟩,Z1637,Z2757,(R (R (R (R Z4854 u12 12) u38 38) u76 76) u102 102)⟩,⟨⟨(R u7 Z710 7),(R Z7523 u28 28),(R u7 Z710 7),(R u7 Z710 7)⟩,(R (R Z1893 u5 5) u38 38),(R u121 Z3046 121),Z5273⟩,⟨(R (R Z966 u67 67) u84 84),(R Z2187 u110 110),Z3446,(R (R Z5732 u38 38) u102 102)⟩,⟨Z1182,Z2487,Z3780,Z6198⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),(R Z6310 u28 28),(R u65 Z22 65),(R u65 Z22 65)⟩,(R u120 Z1212 120),(R (R Z2504 u110 110) u128 128),Z3805⟩,⟨⟨(R u65 Z415 65),Z6927,(R u65 Z415 65),(R u65 Z415 65)⟩,Z1646,(R Z2769 u125 125),(R (R Z4863 u12 12) u76 76)⟩,⟨⟨(R u7 Z720 7),(R Z7528 u28 28),(R u7 Z720 7),(R u7 Z720 7)⟩,(R (R Z1919 u69 69) u102 102),(R (R (R (R (R Z3093 u28 28) u52 52) u58 58) u59 59) u64 64),Z5288⟩,⟨(R u20 (R u4 Z973 4) 20),Z2280,Z3471,(R (R Z5738 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z6438,(R u65 Z66 65),(R u65 Z66 65)⟩,(R (R (R (R Z1441 u76 76) u84 84) u90 90) u91 91),(R (R Z2581 u52 52) u58 58),Z3861⟩,⟨⟨(R (R Z487 u76 76) u90 90),Z7075,(R (R Z487 u76 76) u90 90),(R (R Z487 u76 76) u90 90)⟩,(R u65 Z1700 65),(R Z2848 u56 56),(R (R Z4900 u12 12) u76 76)⟩,⟨⟨(R Z779 u12 12),(R Z7590 u28 28),(R Z779 u12 12),(R Z779 u12 12)⟩,(R u71 Z2007 71),(R u126 Z3208 126),(R (R Z5601 u38 38) u102 102)⟩,⟨Z1079,Z2320,Z3610,Z5772⟩⟩,⟨⟨⟨(R (R Z298 u69 69) u102 102),(R (R Z6554 u28 28) u44 44),(R (R Z298 u69 69) u102 102),(R (R Z298 u69 69) u102 102)⟩,(R (R u93 Z1498 93) u125 125),(R u116 Z2643 116),Z3885⟩,⟨⟨(R u93 Z631 93),Z7207,(R u93 Z631 93),(R u93 Z631 93)⟩,Z1762,(R u120 Z2907 120),(R (R Z5008 u38 38) u102 102)⟩,⟨⟨Z811,(R Z7692 u28 28),Z811,Z811⟩,(R u120 Z2062 120),Z3319,(R (R Z5655 u38 38) u102 102)⟩,⟨Z1121,Z2401,Z3665,Z5830⟩⟩,⟨⟨⟨(R u7 (R u4 Z340 4) 7),Z6886,(R u7 (R u4 Z340 4) 7),(R u7 (R u4 Z340 4) 7)⟩,(R u93 Z1594 93),(R u120 (R u116 Z2709 116) 120),(R (R Z4780 u12 12) u76 76)⟩,⟨⟨Z684,(R Z7448 u28 28),Z684,Z684⟩,Z1845,(R u121 Z2955 121),(R (R Z5260 u38 38) u102 102)⟩,⟨⟨(R u26 (R u20 Z879 20) 26),(R Z7754 u28 28),(R u26 (R u20 Z879 20) 26),(R u26 (R u20 Z879 20) 26)⟩,Z2136,Z3382,(R (R Z5711 u38 38) u102 102)⟩,⟨(R u71 Z1158 71),(R Z2449 u107 107),Z3735,Z6030⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R Z6362 u28 28),(R u65 Z33 65),(R u65 Z33 65)⟩,(R u120 Z1224 120),(R u57 Z2512 57),Z3823⟩,⟨⟨(R u65 Z424 65),Z6941,(R u65 Z424 65),(R u65 Z424 65)⟩,(R Z1656 u128 128),(R u62 Z2777 62),(R (R Z4876 u12 12) u76 76)⟩,⟨⟨(R u71 Z733 71),Z7536,(R u71 Z733 71),(R u71 Z733 71)⟩,(R Z1923 u69 69),(R u116 Z3106 116),Z5294⟩,⟨Z1023,(R (R Z2290 u76 76) u107 107),Z3512,(R (R Z5743 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z6474,(R u65 Z70 65),(R u65 Z70 65)⟩,(R (R (R Z1446 u76 76) u84 84) u90 90),(R u116 Z2590 116),Z3868⟩,⟨⟨(R Z491 u90 90),(R Z7091 u44 44),(R Z491 u90 90),(R Z491 u90 90)⟩,Z1706,(R u120 Z2852 120),Z4935⟩,⟨⟨Z788,(R Z7594 u28 28),Z788,Z788⟩,(R u71 Z2016 71),(R (R Z3232 u59 59) u64 64),(R (R Z5606 u38 38) u102 102)⟩,⟨(R Z1098 u30 30),Z2339,Z3619,Z5778⟩⟩,⟨⟨⟨(R u71 Z321 71),Z6606,(R u71 Z321 71),(R u71 Z321 71)⟩,(R u126 (R u93 Z1536 93) 126),(R u116 Z2647 116),(R (R (R (R Z4740 u12 12) u38 38) u76 76) u102 102)⟩,⟨⟨(R u93 Z644 93),(R Z7297 u28 28),(R u93 Z644 93),(R u93 Z644 93)⟩,(R Z1788 u3 3),(R u120 Z2914 120),Z5034⟩,⟨⟨(R u65 Z840 65),(R Z7736 u28 28),(R u65 Z840 65),(R u65 Z840 65)⟩,(R u120 Z2076 120),Z3331,(R (R Z5661 u38 38) u102 102)⟩,⟨Z1128,(R u43 Z2407 43),Z3690,Z5838⟩⟩,⟨⟨⟨(R u7 Z344 7),Z6890,(R u7 Z344 7),(R u7 Z344 7)⟩,Z1614,Z2732,(R (R Z4836 u12 12) u76 76)⟩,⟨⟨(R Z700 u110 110),(R Z7497 u44 44),(R Z700 u110 110),(R Z700 u110 110)⟩,(R u116 Z1850 116),(R u121 Z2962 121),(R (R Z5264 u38 38) u102 102)⟩,⟨⟨(R Z913 u84 84),(R Z7760 u28 28),(R Z913 u84 84),(R Z913 u84 84)⟩,(R Z2161 u58 58),Z3388,(R (R Z5716 u38 38) u102 102)⟩,⟨(R u71 Z1167 71),(R Z2453 u107 107),Z3759,(R Z6062 u28 28)⟩⟩⟩,⟨⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R Z6386 u44 44),(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,(R u121 (R u93 Z1280 93) 121),(R u57 Z2524 57),Z3833⟩,⟨⟨(R u65 Z431 65),(R Z6996 u28 28),(R u65 Z431 65),(R u65 Z431 65)⟩,(R u1 Z1663 1),(R u126 Z2803 126),(R (R Z4883 u12 12) u76 76)⟩,⟨⟨(R u71 Z742 71),(R Z7561 u44 44),(R u71 Z742 71),(R u71 Z742 71)⟩,(R u7 Z1986 7),(R u62 (R u57 Z3129 57) 62),Z5302⟩,⟨(R u93 Z1054 93),Z2295,Z3563,(R (R Z5749 u38 38) u102 102)⟩⟩,⟨⟨⟨(R Z268 u5 5),Z6514,(R Z268 u5 5),(R Z268 u5 5)⟩,(R u93 Z1481 93),(R u116 Z2602 116),Z3876⟩,⟨⟨(R (R (R Z541 u67 67) u76 76) u107 107),(R Z7128 u28 28),(R (R (R Z541 u67 67) u76 76) u107 107),(R (R (R Z541 u67 67) u76 76) u107 107)⟩,(R Z1734 u38 38),(R u120 Z2856 120),Z4990⟩,⟨⟨Z800,(R Z7608 u44 44),Z800,Z800⟩,(R u71 Z2022 71),Z3256,Z5626⟩,⟨Z1105,(R (R Z2346 u110 110) u125 125),Z3641,Z5785⟩⟩,⟨⟨⟨(R u71 Z332 71),Z6634,(R u71 Z332 71),(R u71 Z332 71)⟩,Z1553,Z2665,(R (R Z4746 u12 12) u76 76)⟩,⟨⟨Z654,(R Z7322 u28 28),Z654,Z654⟩,(R (R Z1816 u67 67) u107 107),(R u120 (R u116 Z2923 116) 120),Z5045⟩,⟨⟨(R u65 Z849 65),(R Z7743 u28 28),(R u65 Z849 65),(R u65 Z849 65)⟩,(R u57 Z2089 57),Z3352,Z5686⟩,⟨(R u7 Z1137 7),Z2429,Z3696,Z5848⟩⟩,⟨⟨⟨(R u71 Z368 71),Z6894,(R u71 Z368 71),(R u71 Z368 71)⟩,(R (R (R Z1632 u28 28) u30 30) u64 64),Z2743,(R (R (R (R Z4851 u12 12) u38 38) u76 76) u102 102)⟩,⟨⟨(R Z704 u110 110),Z7515,(R Z704 u110 110),(R Z704 u110 110)⟩,(R u116 Z1861 116),(R u126 (R u121 Z2996 121) 126),Z5270⟩,⟨⟨(R u27 (R u20 Z926 20) 27),(R Z7808 u44 44),(R u27 (R u20 Z926 20) 27),(R u27 (R u20 Z926 20) 27)⟩,(R Z2183 u110 110),Z3441,(R (R Z5728 u38 38) u102 102)⟩,⟨(R u71 Z1174 71),(R (R Z2475 u44 44) u64 64),Z3775,(R Z6130 u28 28)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z6418,(R u1 Z42 1),(R u1 Z42 1)⟩,(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),(R u121 Z2544 121),Z3854⟩,⟨⟨(R u26 Z460 26),Z7061,(R u26 Z460 26),(R u26 Z460 26)⟩,(R u65 Z1692 65),(R u126 Z2816 126),(R (R Z4890 u12 12) u76 76)⟩,⟨⟨(R u71 Z749 71),Z7581,(R u71 Z749 71),(R u71 Z749 71)⟩,(R u7 Z1993 7),(R u62 Z3191 62),Z5312⟩,⟨(R u93 Z1067 93),Z2313,Z3570,Z5763⟩⟩,⟨⟨⟨(R Z294 u69 69),(R Z6538 u28 28),(R Z294 u69 69),(R Z294 u69 69)⟩,(R u93 Z1490 93),(R (R Z2634 u52 52) u59 59),Z3880⟩,⟨⟨(R (R Z620 u5 5) u29 29),(R (R Z7133 u28 28) u44 44),(R (R Z620 u5 5) u29 29),(R (R Z620 u5 5) u29 29)⟩,Z1758,Z2866,(R (R Z5004 u38 38) u102 102)⟩,⟨⟨(R Z807 u76 76),(R (R Z7648 u28 28) u44 44),(R Z807 u76 76),(R Z807 u76 76)⟩,(R Z2052 u38 38),(R (R Z3260 u125 125) u128 128),Z5639⟩,⟨Z1113,(R u62 Z2358 62),Z3651,Z5821⟩⟩,⟨⟨⟨(R u7 Z336 7),Z6686,(R u7 Z336 7),(R u7 Z336 7)⟩,(R Z1577 u29 29),(R u120 (R u116 Z2698 116) 120),(R (R (R (R Z4773 u12 12) u38 38) u76 76) u102 102)⟩,⟨⟨(R Z677 u30 30),(R (R Z7358 u28 28) u44 44),(R Z677 u30 30),(R Z677 u30 30)⟩,(R u4 Z1822 4),(R u121 Z2949 121),Z5053⟩,⟨⟨Z859,(R Z7748 u28 28),Z859,Z859⟩,(R u121 Z2119 121),Z3372,Z5700⟩,⟨(R u7 Z1145 7),Z2437,Z3713,Z5858⟩⟩,⟨⟨⟨Z387,Z6898,Z387,Z387⟩,Z1638,Z2758,(R (R (R (R Z4855 u12 12) u38 38) u76 76) u102 102)⟩,⟨⟨(R u7 Z713 7),(R Z7524 u28 28),(R u7 Z713 7),(R u7 Z713 7)⟩,(R (R Z1894 u5 5) u38 38),(R u121 Z3055 121),Z5275⟩,⟨(R (R (R Z967 u67 67) u84 84) u91 91),(R Z2188 u110 110),Z3449,(R (R Z5733 u38 38) u102 102)⟩,⟨(R u20 Z1183 20),Z2489,Z3786,Z6214⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p20087 ok20087)
