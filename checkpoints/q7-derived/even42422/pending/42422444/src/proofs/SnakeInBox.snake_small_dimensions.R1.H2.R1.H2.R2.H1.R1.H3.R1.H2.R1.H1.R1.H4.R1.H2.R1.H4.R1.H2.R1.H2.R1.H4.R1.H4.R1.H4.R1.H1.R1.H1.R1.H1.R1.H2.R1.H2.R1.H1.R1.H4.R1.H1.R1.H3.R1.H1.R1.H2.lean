import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H3_R1_H1_R1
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
private def s23617 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 1736810) (lf 90117) (lf 90117)) (node (lf 15235080355) (lf 666607516339306504) (lf 15235080355) (lf 15235080355)) (node (lf 5302214727) (lf 909823892758544420) (lf 5302214727) (lf 5302214727)) (lf 3326235)) (node (node (lf 42334217805837) (lf 1035937872572366920) (lf 42334217805837) (lf 42334217805837)) (node (lf 7449600047) (lf 6051198665889813790732) (lf 7449600047) (lf 7449600047)) (node (lf 9224362949183415074970) (lf 104465953390654) (lf 9224362949183415074970) (lf 9224362949183415074970)) (lf 3490145)) (node (node (lf 14161191059) (lf 137998776188950) (lf 14161191059) (lf 14161191059)) (node (lf 1564735) (lf 1044912086343794700) (lf 1564735) (lf 1564735)) (lf 9076870068535266394278) (lf 1867787)) (node (node (lf 18143888236565) (lf 1130525563669954602) (lf 18143888236565) (lf 18143888236565)) (node (lf 57730333745223) (lf 7010483408616565243930) (lf 57730333745223) (lf 57730333745223)) (lf 136905775456441) (lf 109961632350236))) (node (node (node (lf 1204359) (lf 2031722) (lf 1204359) (lf 1204359)) (node (lf 127005875298467) (lf 747672309632122888) (lf 127005875298467) (lf 127005875298467)) (node (lf 6510223437) (lf 909828290939273254) (lf 6510223437) (lf 6510223437)) (lf 3309867)) (node (node (lf 7527046286980775231620) (lf 1130480481410842632) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 11879694480) (lf 6125012663782550487052) (lf 11879694480) (lf 11879694480)) (node (lf 15101321423) (lf 7674728344649111994430) (lf 15101321423) (lf 15101321423)) (lf 3506545)) (node (node (lf 1237015) (lf 1130517866014703642) (lf 1237015) (lf 1237015)) (node (lf 175926223028256) (lf 8559982885914686996500) (lf 175926223028256) (lf 175926223028256)) (lf 136355080093896) (lf 1035927979182309430)) (node (node (lf 8117288054694580748428) (lf 138001461477438) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 114362699776136) (lf 8781397861293667696666) (lf 114362699776136) (lf 114362699776136)) (lf 1941693) (lf 8043681221830785957916))) (node (node (node (lf 2483134469) (lf 136351656181814) (lf 2483134469) (lf 2483134469)) (node (lf 90068884478223274941366282) (lf 101164197281800) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 14295916739) (lf 855777393594843178) (lf 14295916739) (lf 14295916739)) (lf 3375425)) (node (node (lf 1302663) (lf 1130531058946473992) (lf 1302663) (lf 1302663)) (node (lf 135802102669479) (lf 7674566187574735667212) (lf 135802102669479) (lf 135802102669479)) (node (lf 1013431976714698912) (lf 7674755369545411149892) (lf 1013431976714698912) (lf 1013431976714698912)) (lf 918820090991050763)) (node (node (lf 10805747849) (lf 1130525562998865952) (lf 10805747849) (lf 10805747849)) (node (lf 1459205866317692932) (lf 855785094202769428) (lf 1459205866317692932) (lf 1459205866317692932)) (lf 7449960551) (lf 112155286831115)) (node (node (lf 10805829787) (lf 1130534361105285182) (lf 10805829787) (lf 10805829787)) (node (lf 8043708269824413548682) (lf 8191210137324945391642) (lf 8043708269824413548682) (lf 8043708269824413548682)) (lf 3350935) (lf 119858981978166))) (node (node (node (lf 1237127) (lf 8486421110491804434490) (lf 1237127) (lf 1237127)) (node (lf 95119232770189) (lf 1044909887320539144) (lf 95119232770189) (lf 95119232770189)) (node (lf 135254830104726) (lf 107763951403076) (lf 135254830104726) (lf 135254830104726)) (lf 3195211)) (node (node (lf 11879456909) (lf 1130525561656688652) (lf 11879456909) (lf 11879456909)) (node (lf 172627486793754) (lf 96766419058700) (lf 172627486793754) (lf 172627486793754)) (node (lf 130307497435301) (lf 999913472794493008) (lf 130307497435301) (lf 130307497435301)) (lf 981879286095626284)) (node (node (lf 50031738740763) (lf 1130511269750145062) (lf 50031738740763) (lf 50031738740763)) (node (lf 8412634141899923931268) (lf 792727002972241942) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 2023603) (lf 1008926169741606923)) (node (node (lf 123705863954589) (lf 1130525566220091472) (lf 123705863954589) (lf 123705863954589)) (node (lf 121510062301381) (lf 1044931881311469600) (lf 121510062301381) (lf 121510062301381)) (lf 3260687) (lf 868416)))) (node (node (node (node (lf 286731) (lf 126458467762266) (lf 286731) (lf 286731)) (node (lf 1351717) (lf 5903651732698609958920) (lf 1351717) (lf 1351717)) (node (lf 7449731143) (lf 8781695104366632828964) (lf 7449731143) (lf 7449731143)) (lf 3490077)) (node (node (lf 81000834017453136398098442) (lf 126458065141862) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 16040468655) (lf 828743704692031500) (lf 16040468655) (lf 16040468655)) (node (lf 14832853197) (lf 936856486981271620) (lf 14832853197) (lf 14832853197)) (lf 3457383)) (node (node (lf 12013756563) (lf 1130534358420930582) (lf 12013756563) (lf 12013756563)) (node (lf 4362592315) (lf 8781559983183671934988) (lf 4362592315) (lf 4362592315)) (lf 1108016365720846502) (lf 2031751)) (node (node (lf 1279039888305635348) (lf 138001461411902) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 57729796874309) (lf 720660608680460314) (lf 57729796874309) (lf 57729796874309)) (lf 140754200477880) (lf 126454307012636))) (node (node (node (lf 1335435) (lf 8264979114614571089974) (lf 1335435) (lf 1335435)) (node (lf 1035927981061849222) (lf 101166882029576) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 123709085573325) (lf 91265371258918) (lf 123709085573325) (lf 123709085573325)) (lf 3506477)) (node (node (lf 385035) (lf 1130494775062216712) (lf 385035) (lf 385035)) (node (lf 12282388627) (lf 7231817308207136849932) (lf 12282388627) (lf 12282388627)) (node (lf 53332690018385) (lf 999903577189695550) (lf 53332690018385) (lf 53332690018385)) (lf 3219847)) (node (node (lf 1252030385236402182) (lf 1130534358689366042) (lf 1252030385236402182) (lf 1252030385236402182)) (node (lf 4765294659) (lf 7674566191972782178324) (lf 4765294659) (lf 4765294659)) (lf 199018987479082) (lf 102263910039610)) (node (node (lf 8117414157133615890572) (lf 16845832280) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 50032947060803) (lf 765696604954247194) (lf 50032947060803) (lf 50032947060803)) (lf 25636487262) (lf 8265123215508996046876))) (node (node (node (lf 13221568645) (lf 1035927976967716918) (lf 13221568645) (lf 13221568645)) (node (lf 102815948431523) (lf 7674701293364533772296) (lf 102815948431523) (lf 102815948431523)) (node (lf 14698569923) (lf 12349472838) (lf 14698569923) (lf 14698569923)) (lf 3506497)) (node (node (lf 1695903) (lf 1130488178260787212) (lf 1695903) (lf 1695903)) (node (lf 135802505322663) (lf 792724803277864972) (lf 135802505322663) (lf 135802505322663)) (node (lf 1153045214430625952) (lf 999906875724726340) (lf 1153045214430625952) (lf 1153045214430625952)) (lf 1008892084880637963)) (node (node (lf 828750302433935496) (lf 138000521789476) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 125908377182403) (lf 936830091722801172) (lf 125908377182403) (lf 125908377182403)) (lf 131407076245678) (lf 126452897726528)) (node (node (lf 10671579287) (lf 1130525565414785092) (lf 10671579287) (lf 10671579287)) (node (lf 981897982089117834) (lf 1044919782925189146) (lf 981897982089117834) (lf 981897982089117834)) (lf 3211529) (lf 16644489270))) (node (node (node (lf 9740205138888510980100) (lf 981886980462428218) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 6936768500368374268044) (lf 936823495189987336) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 1794139) (lf 127555160834118) (lf 1794139) (lf 1794139)) (lf 3375437)) (node (node (lf 14026940553) (lf 138000521658388) (lf 14026940553) (lf 14026940553)) (node (lf 105015911276699) (lf 855785093665898508) (lf 105015911276699) (lf 105015911276699)) (lf 1062975421309026468) (lf 94567060553772)) (node (node (lf 85232590957989897410068490) (lf 137999850078246) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 12027628456416746422278) (lf 96767090147350) (lf 12027628456416746422278) (lf 12027628456416746422278)) (lf 1859795) (lf 119856096428122)) (node (node (lf 15100813457) (lf 138004682096728) (lf 15100813457) (lf 15100813457)) (node (lf 130306155323533) (lf 8191210140623480274976) (lf 130306155323533) (lf 130306155323533)) (lf 3227925) (lf 119860189937736)))) (node (node (node (node (lf 548899) (lf 126458870415456) (lf 548899) (lf 548899)) (node (lf 125355869642914) (lf 792721504474497032) (lf 125355869642914) (lf 125355869642914)) (node (lf 16040730831) (lf 7453250308979743342630) (lf 16040730831) (lf 16040730831)) (lf 3244321)) (node (node (lf 95118293049477) (lf 136354877751398) (lf 95118293049477) (lf 95118293049477)) (node (lf 12819226791) (lf 7453151215494289850380) (lf 12819226791) (lf 12819226791)) (node (lf 15101304989) (lf 127555697705030) (lf 15101304989) (lf 15101304989)) (lf 3506539)) (node (node (lf 1243008891726479364) (lf 1130496975293464602) (lf 1243008891726479364) (lf 1243008891726479364)) (node (lf 105015911309487) (lf 8781695091172493295628) (lf 105015911309487) (lf 105015911309487)) (lf 860233) (lf 837769595577647158)) (node (node (lf 103914654638235) (lf 13960085584) (lf 103914654638235) (lf 103914654638235)) (node (lf 57729259970569) (lf 792724804217389082) (lf 57729259970569) (lf 57729259970569)) (lf 2105595) (lf 819740898383806492))) (node (node (node (lf 1597603) (lf 1116994974383554614) (lf 1597603) (lf 1597603)) (node (lf 7046750245) (lf 936845488643768328) (lf 7046750245) (lf 7046750245)) (node (lf 1008921229322191048) (lf 8781695105466144456742) (lf 1008921229322191048) (lf 1008921229322191048)) (lf 3391803)) (node (node (lf 1187979) (lf 1130507969201946632) (lf 1187979) (lf 1187979)) (node (lf 1499191) (lf 693631314334793740) (lf 1499191) (lf 1499191)) (node (lf 1585320401457250336) (lf 8191291221909447508030) (lf 1585320401457250336) (lf 1585320401457250336)) (lf 3408255)) (node (node (lf 1302679) (lf 138000521756704) (lf 1302679) (lf 1302679)) (node (lf 14161584323) (lf 792724803814735892) (lf 14161584323) (lf 14161584323)) (lf 15906676909) (lf 981886982677020730)) (node (node (lf 4228128799) (lf 12751257662) (lf 4228128799) (lf 4228128799)) (node (lf 99739700883462732043010058) (lf 936845489851727898) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 17249009888) (lf 14228488236))) (node (node (node (lf 11074183301) (lf 1008908577555349562) (lf 11074183301) (lf 11074183301)) (node (lf 837764100167843978) (lf 7453367386077380771848) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 120960574963908) (lf 127555698294888) (lf 120960574963908) (lf 120960574963908)) (lf 3195205)) (node (node (lf 1140957193) (lf 1130494775330652172) (lf 1140957193) (lf 1140957193)) (node (lf 9076653869361651925142) (lf 7453232280287582666764) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 15504007363) (lf 114355115524166) (lf 15504007363) (lf 15504007363)) (lf 85771235967004)) (node (node (lf 101165808402568) (lf 1130514568150859812) (lf 101165808402568) (lf 101165808402568)) (node (lf 117111478853765) (lf 936830092259754004) (lf 117111478853765) (lf 117111478853765)) (lf 7449944145) (lf 16644137024)) (node (node (lf 14966579351) (lf 16845045830) (lf 14966579351) (lf 14966579351)) (node (lf 42336231399437) (lf 792723705108398112) (lf 42336231399437) (lf 42336231399437)) (lf 3178765) (lf 15302344762))) (node (node (node (lf 221195) (lf 136353132675136) (lf 221195) (lf 221195)) (node (lf 8707709974640019669132) (lf 999873890375893000) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 190221619118106) (lf 1044949474571255888) (lf 190221619118106) (lf 190221619118106)) (lf 3244369)) (node (node (lf 7674638256168252833928) (lf 1130488178931875862) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 9224227824150620029082) (lf 1071957875780075532) (lf 9224227824150620029082) (lf 9224227824150620029082)) (lf 61029942616103) (lf 12214255627)) (node (node (lf 120409073885339) (lf 138000521838634) (lf 120409073885339) (lf 120409073885339)) (node (lf 1646665) (lf 1071953478404653078) (lf 1646665) (lf 1646665)) (lf 16712130791) (lf 15301689355)) (node (node (lf 2885984291) (lf 5682227753418909384712) (lf 2885984291) (lf 2885984291)) (node (lf 8707854109071898132620) (lf 1044923081460072480) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 3227927) (lf 16644636744)))) (node (node (node (node (lf 1204357) (lf 1867882) (lf 1204357) (lf 1204357)) (node (lf 125355869642884) (lf 792723703497785352) (lf 125355869642884) (lf 125355869642884)) (node (lf 1071978771065200842) (lf 96768163889190) (lf 1071978771065200842) (lf 1071978771065200842)) (lf 3309863)) (node (node (lf 6346382602072256233604) (lf 16845979722) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 97318457409680) (lf 8559955859918876213260) (lf 97318457409680) (lf 97318457409680)) (node (lf 1826911) (lf 1044949475108126800) (lf 1826911) (lf 1826911)) (lf 3408241)) (node (node (lf 10537312389) (lf 1130511268944838682) (lf 10537312389) (lf 10537312389)) (node (lf 105015844126878) (lf 7231817312605183361044) (lf 105015844126878) (lf 105015844126878)) (lf 136904835899593) (lf 918834384642424843)) (node (node (lf 103914654638229) (lf 15570698344) (lf 103914654638229) (lf 103914654638229)) (node (lf 128107132035269) (lf 747682205236772890) (lf 128107132035269) (lf 128107132035269)) (lf 2105581) (lf 8043618171436002656284))) (node (node (node (lf 1409359877) (lf 1008906378532094006) (lf 1409359877) (lf 1409359877)) (node (lf 58827831877675) (lf 855785093397463048) (lf 58827831877675) (lf 58827831877675)) (node (lf 1008921229322158224) (lf 96768432472106) (lf 1008921229322158224) (lf 1008921229322158224)) (lf 3244351)) (node (node (lf 1695889) (lf 1130514566271811592) (lf 1695889) (lf 1695889)) (node (lf 101717107957927) (lf 7010483400919983849484) (lf 101717107957927) (lf 101717107957927)) (node (lf 141302345490593) (lf 8781650082664010203198) (lf 141302345490593) (lf 141302345490593)) (lf 10469212171)) (node (node (lf 12416376981) (lf 1130511269347491872) (lf 12416376981) (lf 12416376981)) (node (lf 1017928978064244931) (lf 96766955929620) (lf 1017928978064244931) (lf 1017928978064244931)) (lf 7449960551) (lf 102261695397899)) (node (node (lf 6375596059) (lf 1130517868430622782) (lf 6375596059) (lf 6375596059)) (node (lf 120410416455883) (lf 936849887898239002) (lf 120410416455883) (lf 120410416455883)) (lf 3252619) (lf 837764092986343468))) (node (node (node (lf 188423) (lf 136351924617274) (lf 188423) (lf 188423)) (node (lf 1351104630041640972) (lf 8560172030501967134728) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 14967005335) (lf 999903582692819006) (lf 14967005335) (lf 14967005335)) (lf 3227975)) (node (node (lf 5435957257) (lf 137998105100300) (lf 5435957257) (lf 5435957257)) (node (lf 16711622839) (lf 7453250294686092181516) (lf 16711622839) (lf 16711622839)) (node (lf 125909316706469) (lf 122052099637318) (lf 125909316706469) (lf 125909316706469)) (lf 837764092583575563)) (node (node (lf 50029859676187) (lf 138000521805862) (lf 50029859676187) (lf 50029859676187)) (node (lf 125907840311429) (lf 7010456384819777716246) (lf 125907840311429) (lf 125907840311429)) (lf 24696914000) (lf 136353133191244)) (node (node (lf 53330676293661) (lf 1130517869235929162) (lf 53330676293661) (lf 53330676293661)) (node (lf 1495237412451287052) (lf 7453232291282698944544) (lf 1495237412451287052) (lf 1495237412451287052)) (lf 3326221) (lf 1736768))) (node (node (node (lf 1269899) (lf 1117004871196311624) (lf 1269899) (lf 1269899)) (node (lf 4228243499) (lf 8781695088973470040072) (lf 4228243499) (lf 4228243499)) (node (lf 120410684874907) (lf 1071984266475061352) (lf 120410684874907) (lf 120410684874907)) (lf 3539291)) (node (node (lf 1812127763) (lf 1130496975025029142) (lf 1812127763) (lf 1812127763)) (node (lf 12685107373) (lf 7674728317161321299980) (lf 12685107373) (lf 12685107373)) (lf 131407277777063) (lf 1736839)) (node (node (lf 8043618172539944263818) (lf 138000118366250) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 40136939708425) (lf 7674728322658879438870) (lf 40136939708425) (lf 40136939708425)) (lf 16577781943) (lf 16644137066)) (node (node (lf 12013838499) (lf 8559919828922833928200) (lf 12013838499) (lf 12013838499)) (node (lf 5436465227) (lf 792727003911766052) (lf 5436465227) (lf 5436465227)) (lf 3162395) (lf 14631469146))))) (node (node (node (node (node (lf 155653) (lf 2031828) (lf 155653) (lf 155653)) (node (lf 12013887651) (lf 7674512142180183867400) (lf 12013887651) (lf 12013887651)) (node (lf 6375989323) (lf 96768029818916) (lf 6375989323) (lf 6375989323)) (lf 3375389)) (node (node (lf 80999653353768227677749252) (lf 136352864485448) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 11879702699) (lf 6124985642184786214924) (lf 11879702699) (lf 11879702699)) (node (lf 9224371956382669815962) (lf 1044939579503476798) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 3514795)) (node (node (lf 10403111059) (lf 1130514567211335702) (lf 10403111059) (lf 10403111059)) (node (lf 35738356244535) (lf 7674755338759085572108) (lf 35738356244535) (lf 35738356244535)) (lf 1071984270166999206) (lf 1867915)) (node (node (lf 18143888236557) (lf 1130534359763107882) (lf 18143888236557) (lf 18143888236557)) (node (lf 48933166964745) (lf 7231844337501482516506) (lf 48933166964745) (lf 48933166964745)) (lf 141303956185273) (lf 14228357148))) (node (node (node (lf 1335431) (lf 7379535399074901999670) (lf 1335431) (lf 1335431)) (node (lf 127005875364007) (lf 7453232278088559411208) (lf 127005875364007) (lf 127005875364007)) (node (lf 6510223433) (lf 1071957877524906022) (lf 6510223433) (lf 6510223433)) (lf 3375405)) (node (node (lf 253969) (lf 1130488177992351752) (lf 253969) (lf 253969)) (node (lf 11879678096) (lf 6272586616372495335436) (lf 11879678096) (lf 11879678096)) (node (lf 15101321375) (lf 882809986475393086) (lf 15101321375) (lf 15101321375)) (lf 3252619)) (node (node (lf 10256632915856606773254) (lf 137999044771866) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 175926223028256) (lf 7010483405318030360596) (lf 175926223028256) (lf 175926223028256)) (lf 136355080077512) (lf 100062672109579)) (node (node (lf 8117414157133615939732) (lf 16845832262) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 127556839309448) (lf 828755800259641370) (lf 127556839309448) (lf 127556839309448)) (lf 1810621) (lf 1117002669220233244))) (node (node (node (lf 4630683653) (lf 8486421108292781178934) (lf 4630683653) (lf 4630683653)) (node (lf 90068884532267570048622602) (lf 1071957875511640072) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 1794259) (lf 8781505956480817807402) (lf 1794259) (lf 1794259)) (lf 3408193)) (node (node (lf 1433735) (lf 1130534357481406472) (lf 1433735) (lf 1433735)) (node (lf 105015642841255) (lf 720652912099065868) (lf 105015642841255) (lf 105015642841255)) (node (lf 1153045214564941984) (lf 8560199085085080240196) (lf 1153045214564941984) (lf 1153045214564941984)) (lf 116558701756427)) (node (node (lf 12416458901) (lf 1130534359092019232) (lf 12416458901) (lf 12416458901)) (node (lf 117111478853827) (lf 936849887495585812) (lf 117111478853827) (lf 117111478853827)) (lf 7449927759) (lf 119852807749643)) (node (node (lf 10805829783) (lf 138001863196740) (lf 10805829783) (lf 10805829783)) (node (lf 927853687049044106) (lf 8781505947684724785178) (lf 927853687049044106) (lf 927853687049044106)) (lf 3482023) (lf 123157516910646))) (node (node (node (lf 1368199) (lf 918836585679126586) (lf 1368199) (lf 1368199)) (node (lf 103915728511141) (lf 1071931485487415304) (lf 103915728511141) (lf 103915728511141)) (node (lf 16510501014) (lf 114361021104198) (lf 16510501014) (lf 16510501014)) (lf 3244363)) (node (node (lf 14026940557) (lf 1130534357749841932) (lf 14026940557) (lf 14026940557)) (node (lf 1414164371814563866) (lf 936845488912203788) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 1062977070778040516) (lf 1071971067906162768) (lf 1062977070778040516) (lf 1062977070778040516)) (lf 1008900880973791243)) (node (node (lf 85231410240267290920763402) (lf 137999849930790) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 8412670170696942895236) (lf 101166882144278) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 2056419) (lf 1008926172627337306)) (node (node (lf 15100813471) (lf 1130531063778312272) (lf 15100813471) (lf 15100813471)) (node (lf 130306155323589) (lf 1044936279357980704) (lf 130306155323589) (lf 130306155323589)) (lf 3293455) (lf 2031680)))) (node (node (node (node (lf 548875) (lf 14630600794) (lf 548875) (lf 548875)) (node (lf 125905692565667) (lf 7231817306008113594376) (lf 125905692565667) (lf 125905692565667)) (node (lf 7449862223) (lf 792727004045983782) (lf 7449862223) (lf 7449862223)) (lf 3522845)) (node (node (lf 95118293082253) (lf 1035947768177016922) (lf 95118293082253) (lf 95118293082253)) (node (lf 11745452199) (lf 7010429357724455305228) (lf 11745452199) (lf 11745452199)) (node (lf 14832853149) (lf 107764488273988) (lf 14832853149) (lf 14832853149)) (lf 3359083)) (node (node (lf 14161240211) (lf 1130491477735243802) (lf 14161240211) (lf 14161240211)) (node (lf 4362592311) (lf 936825694213242892) (lf 4362592311) (lf 4362592311)) (lf 1908841) (lf 2031627)) (node (node (lf 1279039888305635340) (lf 138001864065092) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 44535120437257) (lf 6125057707475405668378) (lf 44535120437257) (lf 44535120437257)) (lf 136905708339384) (lf 10469851164))) (node (node (node (lf 1597579) (lf 1026922981836144694) (lf 1597579) (lf 1597579)) (node (lf 1035927981531652230) (lf 855780695350951944) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 123709085556937) (lf 936839987864404006) (lf 123709085556937) (lf 123709085556937)) (lf 3359031)) (node (node (lf 385031) (lf 1130496974085505032) (lf 385031) (lf 385031)) (node (lf 12550824099) (lf 693631313126834188) (lf 12550824099) (lf 12550824099)) (node (lf 53332690018337) (lf 1044939574134489150) (lf 53332690018337) (lf 53332690018337)) (lf 3416479)) (node (node (lf 10256632915856606773254) (lf 1130493677161185312) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 5033730115) (lf 720657310145576980) (lf 5033730115) (lf 5033730115)) (lf 1630363545428901930) (lf 918836583665713163)) (node (node (lf 1302559) (lf 138003608961118) (lf 1302559) (lf 1302559)) (node (lf 58829979623499) (lf 8191120065332397817882) (lf 58829979623499) (lf 58829979623499)) (lf 25636487230) (lf 8486511165991677591580))) (node (node (node (lf 10000375941) (lf 900822184887844922) (lf 10000375941) (lf 10000375941)) (node (lf 6862972516324592599178) (lf 855758701897170952) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 14698569875) (lf 111063023878218) (lf 14698569875) (lf 14698569875)) (lf 3522881)) (node (node (lf 1695919) (lf 1130491476795719692) (lf 1695919) (lf 1695919)) (node (lf 135801968320663) (lf 828753600296828940) (lf 135801968320663) (lf 135801968320663)) (node (lf 15504023779) (lf 1044942872669519940) (lf 15504023779) (lf 15504023779)) (lf 1008892087766876188)) (node (node (lf 87970997764232) (lf 1130507971080994852) (lf 87970997764232) (lf 87970997764232)) (node (lf 117111747322053) (lf 81369766608916) (lf 117111747322053) (lf 117111747322053)) (lf 16040706222) (lf 126453166161984)) (node (node (lf 12819095707) (lf 1130534361507938372) (lf 12819095707) (lf 12819095707)) (node (lf 1679437) (lf 7674755346455666966554) (lf 1679437) (lf 1679437)) (lf 3227913) (lf 109963645616186))) (node (node (node (lf 900799099506311300) (lf 1008908578226700346) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 8707709976289488486564) (lf 8191291192222633558024) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 52232909840411) (lf 130853695766598) (lf 52232909840411) (lf 52232909840411)) (lf 3457357)) (node (node (lf 11879587985) (lf 1130507970007253012) (lf 11879587985) (lf 11879587985)) (node (lf 105015911211163) (lf 882806691430170636) (lf 105015911211163) (lf 105015911211163)) (lf 1062977070777794724) (lf 94565113888779)) (node (node (lf 102815008792731) (lf 1130525563401519142) (lf 102815008792731) (lf 102815008792731)) (node (lf 98531217785703672605851654) (lf 936845489583292438) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 1859763) (lf 136354072715354)) (node (node (lf 1008894837821505680) (lf 1130534363252768862) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 121509793800333) (lf 8560145022098342395936) (lf 121509793800333) (lf 121509793800333)) (lf 3326229) (lf 123158724870216)))) (node (node (node (node (lf 77978150488493595035746308) (lf 15033253984) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1026915284114751620) (lf 720650711867850760) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 14966972619) (lf 8191120071929467584550) (lf 14966972619) (lf 14966972619)) (lf 3277089)) (node (node (lf 112710479093893) (lf 16845471756) (lf 112710479093893) (lf 112710479093893)) (node (lf 16040452263) (lf 7674512144379207122956) (lf 16040452263) (lf 16040452263)) (node (lf 14832804045) (lf 130854232637510) (lf 14832804045) (lf 14832804045)) (lf 3539307)) (node (node (lf 151734014066692) (lf 138000521707546) (lf 151734014066692) (lf 151734014066692)) (node (lf 860289795624386718) (lf 792716007721582612) (lf 860289795624386718) (lf 860289795624386718)) (lf 136904835916005) (lf 100059853537291)) (node (node (lf 121506840682651) (lf 138002669371472) (lf 121506840682651) (lf 121506840682651)) (node (lf 48933703852041) (lf 828753601236353050) (lf 48933703852041) (lf 48933703852041)) (lf 2056429) (lf 8264961085922410414108))) (node (node (node (lf 7158066364012550996100) (lf 900819985864589366) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 7046750217) (lf 96766150770696) (lf 7046750217) (lf 7046750217)) (node (lf 8265082710607389065360) (lf 855780697632653354) (lf 8265082710607389065360) (lf 8265082710607389065360)) (lf 3473723)) (node (node (lf 1187975) (lf 1130511267736879112) (lf 1187975) (lf 1187975)) (node (lf 34638307581975) (lf 8191048000041778364428) (lf 34638307581975) (lf 34638307581975)) (node (lf 123710025212113) (lf 8560226103384309628990) (lf 123710025212113) (lf 123710025212113)) (lf 3441023)) (node (node (lf 1499287) (lf 138001058627616) (lf 1499287) (lf 1499287)) (node (lf 15235326147) (lf 747678906701889556) (lf 15235326147) (lf 15235326147)) (lf 15906480301) (lf 1008908580441292858)) (node (node (lf 6375612447) (lf 138001460543550) (lf 6375612447) (lf 6375612447)) (node (lf 99740291179273090748661770) (lf 96767358730266) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 3187075) (lf 16644407340))) (node (node (node (lf 13221666949) (lf 125356808339514) (lf 13221666949) (lf 13221666949)) (node (lf 837765199679471754) (lf 7674728314962298044424) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 120960574963860) (lf 130854233178222) (lf 120960574963860) (lf 120960574963860)) (lf 3342661)) (node (node (lf 2214731789) (lf 1130496974353940492) (lf 2214731789) (lf 2214731789)) (node (lf 9076626847213796245654) (lf 792727002301153292) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 15504007331) (lf 999913472794427462) (lf 15504007331) (lf 15504007331)) (lf 136349911965724)) (node (node (lf 101165808386184) (lf 1130525563267301412) (lf 101165808386184) (lf 101165808386184)) (node (lf 125907571875973) (lf 8560226080294565445652) (lf 125907571875973) (lf 125907571875973)) (lf 202317522337872) (lf 981896874993221643)) (node (node (lf 14966841503) (lf 138003608223814) (lf 14966841503) (lf 14966841503)) (node (lf 44535388872717) (lf 6272640670563140157472) (lf 44535388872717) (lf 44535388872717)) (lf 3195149) (lf 12483117114))) (node (node (node (lf 352267) (lf 1008926169741606976) (lf 352267) (lf 352267)) (node (lf 8707709976289488437388) (lf 1044909887320686600) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 122610245066955) (lf 122057602613336) (lf 122610245066955) (lf 122610245066955)) (lf 3359067)) (node (node (lf 1204243) (lf 1130491477466808342) (lf 1204243) (lf 1204243)) (node (lf 9224227824150619963546) (lf 7453340366678639755276) (lf 9224227824150619963546) (lf 9224227824150619963546)) (lf 57731273252903) (lf 12483387450)) (node (node (lf 120409073868947) (lf 138001058709546) (lf 120409073868947) (lf 120409073868947)) (node (lf 44535120453701) (lf 1044936278686892054) (lf 44535120453701) (lf 44535120453701)) (lf 2040055) (lf 16644866187)) (node (node (lf 2886000675) (lf 5903588682303826657288) (lf 2886000675) (lf 2886000675)) (node (lf 8707854107422429315212) (lf 8560226086891635212320) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 3277079) (lf 14228750412)))) (node (node (node (node (lf 1335429) (lf 2031844) (lf 1335429) (lf 1335429)) (node (lf 6912663591) (lf 8781388844198808289288) (lf 6912663591) (lf 6912663591)) (node (lf 1712209) (lf 96768164036646) (lf 1712209) (lf 1712209)) (lf 3195179)) (node (node (lf 7526974222789667537028) (lf 16846028880) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 11879694508) (lf 8781316788803793485836) (lf 11879694508) (lf 11879694508)) (node (lf 6510338139) (lf 1071971072872398928) (lf 6510338139) (lf 6510338139)) (lf 3441009)) (node (node (lf 14295474325) (lf 137999044624410) (lf 14295474325) (lf 14295474325)) (node (lf 105015575691422) (lf 693635711173345300) (lf 105015575691422) (lf 105015575691422)) (lf 1117020816129425608) (lf 981884783653765174)) (node (node (lf 103914386137229) (lf 138004279984232) (lf 103914386137229) (lf 103914386137229)) (node (lf 114912455598217) (lf 7453232287984164061210) (lf 114912455598217) (lf 114912455598217)) (lf 2105565) (lf 837755299711893532))) (node (node (node (lf 2483101701) (lf 125356539904054) (lf 2483101701) (lf 2483101701)) (node (lf 58827831894059) (lf 882806691161735176) (lf 58827831894059) (lf 58827831894059)) (node (lf 1008921229187940496) (lf 855785095679164458) (lf 1008921229187940496) (lf 1008921229187940496)) (lf 3277119)) (node (node (lf 1302667) (lf 1130517864806744072) (lf 1302667) (lf 1302667)) (node (lf 105015777091751) (lf 7231844329804901122060) (lf 105015777091751) (lf 105015777091751)) (node (lf 123709890896033) (lf 936856480001867844) (lf 123709890896033) (lf 123709890896033)) (lf 10470121500)) (node (node (lf 10805764233) (lf 137999447277600) (lf 10805764233) (lf 10805764233)) (node (lf 1613893) (lf 936845489449074708) (lf 1613893) (lf 1613893)) (lf 909419) (lf 102263910383674)) (node (node (lf 4228112407) (lf 12751405118) (lf 4228112407) (lf 4228112407)) (node (lf 120410282221763) (lf 7453340374375221149722) (lf 120410282221763) (lf 120410282221763)) (lf 3260675) (lf 8486484153190006341676))) (node (node (node (lf 319495) (lf 8043681238323460374586) (lf 319495) (lf 319495)) (node (lf 164929764409356) (lf 936823494653034504) (lf 164929764409356) (lf 164929764409356)) (node (lf 16577716375) (lf 1044939578966605886) (lf 16577716375) (lf 16577716375)) (lf 3260743)) (node (node (lf 5436088337) (lf 1130514566540247052) (lf 5436088337) (lf 5436088337)) (node (lf 16644513974) (lf 8191120057635816423436) (lf 16644513974) (lf 16644513974)) (node (lf 130307766132933) (lf 127550328864838) (lf 130307766132933) (lf 130307766132933)) (lf 94567060209708)) (node (node (lf 32437539397651) (lf 12349390886) (lf 32437539397651) (lf 32437539397651)) (node (lf 125908377182341) (lf 8191048005539336503318) (lf 125908377182341) (lf 125908377182341)) (lf 2056439) (lf 14227947531)) (node (node (lf 10625612834976808796176) (lf 138002265997386) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 114912724082885) (lf 96767761236000) (lf 114912724082885) (lf 114912724082885)) (lf 3162383) (lf 14630469696))) (node (node (node (lf 1400971) (lf 1035944475950366792) (lf 1400971) (lf 1400971)) (node (lf 7449468971) (lf 5534689831825006821388) (lf 7449468971) (lf 7449468971)) (node (lf 9224371956933029675210) (lf 104465953243198) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 3318163)) (node (node (lf 10134659219) (lf 138000521674774) (lf 10134659219) (lf 10134659219)) (node (lf 12685107357) (lf 909804095509413900) (lf 12685107357) (lf 12685107357)) (lf 131407143526567) (lf 1736715)) (node (node (lf 8043618171440365453450) (lf 1130514568553513002) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 48933703852103) (lf 936831191234428950) (lf 48933703852103) (lf 48933703852103)) (lf 2023607) (lf 8043555121041219354652)) (node (node (lf 15235063971) (lf 5682263782215928414216) (lf 15235063971) (lf 15235063971)) (node (lf 5436465223) (lf 101166882258980) (lf 5436465223) (lf 5436465223)) (lf 3195163) (lf 15034122336))))) (node (node (node (node (node (lf 548869) (lf 123159932829786) (lf 548869) (lf 548869)) (node (lf 15235113123) (lf 666607517547266056) (lf 15235113123) (lf 15235113123)) (node (lf 7449731147) (lf 1071953479344177188) (lf 7449731147) (lf 7449731147)) (lf 3391773)) (node (node (lf 81000833945388945089052676) (lf 1117015866581188684) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 11879702695) (lf 6272559594774731063308) (lf 11879702695) (lf 11879702695)) (node (lf 15101305051) (lf 107764488126532) (lf 15101305051) (lf 15101305051)) (lf 3359079)) (node (node (lf 12013723795) (lf 1130517865746268182) (lf 12013723795) (lf 12013723795)) (node (lf 35738356244527) (lf 909804096448970764) (lf 35738356244527) (lf 35738356244527)) (lf 1108013067185963174) (lf 15435874315)) (node (node (lf 15944730714125) (lf 1507504) (lf 15944730714125) (lf 15944730714125)) (node (lf 57729259986953) (lf 720660607472500762) (lf 57729259986953) (lf 57729259986953)) (lf 140754200477928) (lf 119857237147676))) (node (node (node (lf 1597575) (lf 954865387798216758) (lf 1597575) (lf 1597575)) (node (lf 819750800901554310) (lf 8781397851398063046664) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 101553310987325458780586000) (lf 8191210143922015158310) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (lf 3391789)) (node (node (lf 385041) (lf 1130493675550572552) (lf 385041) (lf 385041)) (node (lf 12550856883) (lf 828747003226963980) (lf 12550856883) (lf 12550856883)) (node (lf 1008928926708908190) (lf 936853181466984510) (lf 1008928926708908190) (lf 1008928926708908190)) (lf 3449251)) (node (node (lf 1252017190627065862) (lf 1130525562596212762) (lf 1252017190627065862) (lf 1252017190627065862)) (node (lf 21475368992) (lf 7231844334202947633172) (lf 21475368992) (lf 21475368992)) (lf 61030076604459) (lf 136351656796214)) (node (node (lf 8117414157133615939724) (lf 138002266783818) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 127557309112456) (lf 7010528444612839030810) (lf 127557309112456) (lf 127557309112456)) (lf 1153058959399813308) (lf 8265060165114212745244))) (node (node (node (lf 9463472261) (lf 918834386655871030) (lf 9463472261) (lf 9463472261)) (node (lf 90068884532267569981440010) (lf 7231979435594699227144) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 1728707) (lf 1044928579018211370) (lf 1728707) (lf 1728707)) (lf 3440961)) (node (node (lf 1695879) (lf 1130484879725854732) (lf 1695879) (lf 1695879)) (node (lf 100617327796375) (lf 792723703766220812) (lf 100617327796375) (lf 100617327796375)) (node (lf 9445746397716005126304) (lf 936856480538820676) (lf 9445746397716005126304) (lf 9445746397716005126304)) (lf 981870486713761803)) (node (node (lf 12416360585) (lf 1130494776941264932) (lf 12416360585) (lf 12416360585)) (node (lf 125907571876035) (lf 855765298966937620) (lf 125907571876035) (lf 125907571876035)) (lf 16040902862) (lf 119856096297024)) (node (node (lf 12819112095) (lf 1130517868833275972) (lf 12819112095) (lf 12819112095)) (node (lf 981897982156300426) (lf 7674728324857902694426) (lf 981897982156300426) (lf 981897982156300426)) (lf 3383707) (lf 15302311990))) (node (node (node (lf 1122313) (lf 8265123232001670463546) (lf 1122313) (lf 1122313)) (node (lf 97318390243469) (lf 7674755336560062316552) (lf 97318390243469) (lf 97318390243469)) (node (lf 16510599318) (lf 11811881030) (lf 16510599318) (lf 16510599318)) (lf 3260747)) (node (node (lf 10805715081) (lf 1130488178797658132) (lf 10805715081) (lf 10805715081)) (node (lf 105016045559979) (lf 96766419206156) (lf 105016045559979) (lf 105016045559979)) (node (lf 1062977070778040484) (lf 8560289163674697580624) (lf 1062977070778040484) (lf 1062977070778040484)) (lf 1008900883859898412)) (node (node (lf 85232590831888008332066826) (lf 1130514568285077542) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 8412670172895966150788) (lf 855780696290476054) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 2056403) (lf 125358956036107)) (node (node (lf 10805813393) (lf 130855843250256) (lf 10805813393) (lf 10805813393)) (node (lf 114912724033677) (lf 7674701306558673305632) (lf 114912724033677) (lf 114912724033677)) (lf 3326223) (lf 112163608428616)))) (node (node (node (node (lf 286739) (lf 16644784218) (lf 286739) (lf 286739)) (node (lf 125905692565637) (lf 7674539163777948139528) (lf 125905692565637) (lf 125905692565637)) (node (lf 14027448523) (lf 828755801064947750) (lf 14027448523) (lf 14027448523)) (lf 3178785)) (node (node (lf 112710479126669) (lf 126459138883686) (lf 112710479126669) (lf 112710479126669)) (node (lf 12819226795) (lf 7231790286609372577804) (lf 12819226795) (lf 12819226795)) (node (lf 15101305045) (lf 114361557975110) (lf 15101305045) (lf 15101305045)) (lf 3391851)) (node (node (lf 7748434236364146507923) (lf 1130493676758532122) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 4228341815) (lf 8560226075896518934540) (lf 4228341815) (lf 4228341815)) (lf 7047274569) (lf 2031755)) (node (node (lf 1279038238836817932) (lf 16845766726) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 57730333745221) (lf 792723704705744922) (lf 57730333745221) (lf 57730333745221)) (lf 2056411) (lf 16644276252))) (node (node (node (lf 1335443) (lf 8486340043499488362550) (lf 1335443) (lf 1335443)) (node (lf 8486322024707295297670) (lf 882802293115224072) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 114912724066449) (lf 8560226090190170095654) (lf 114912724066449) (lf 114912724066449)) (lf 3424567)) (node (node (lf 647215) (lf 138000521560072) (lf 647215) (lf 647215)) (node (lf 12550824083) (lf 7453178237092054122508) (lf 12550824083) (lf 12550824083)) (node (lf 53332689952801) (lf 909831584239665214) (lf 53332689952801) (lf 53332689952801)) (lf 3359103)) (node (node (lf 12282159251) (lf 1130494776672829472) (lf 12282159251) (lf 12282159251)) (node (lf 5033746499) (lf 7674584206371291693076) (lf 5033746499) (lf 5033746499)) (lf 199018785882154) (lf 981886982408585274)) (node (node (lf 2214846491) (lf 138004682702958) (lf 2214846491) (lf 2214846491)) (node (lf 58829979639883) (lf 8560054946807259938842) (lf 58829979639883) (lf 58829979639883)) (lf 25636356158) (lf 1008892085552283676))) (node (node (node (lf 11074117765) (lf 116560715317306) (lf 11074117765) (lf 11074117765)) (node (lf 783720904639398026) (lf 8781505937789120135176) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 117112149942421) (lf 114361558761552) (lf 117112149942421) (lf 117112149942421)) (lf 3547567)) (node (node (lf 7600842271574581133446) (lf 1130493675819008012) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 7010591510958326464662) (lf 7010510422517748121612) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 15369789635) (lf 8560289157077627813956) (lf 15369789635) (lf 15369789635)) (lf 125354794778635)) (node (node (lf 101165808402580) (lf 1130511269615927332) (lf 101165808402580) (lf 101165808402580)) (node (lf 125907840344261) (lf 999880487445512212) (lf 125907840344261) (lf 125907840344261)) (lf 131407076245678) (lf 7114063883)) (node (node (lf 14966579355) (lf 138002265882694) (lf 14966579355) (lf 14966579355)) (node (lf 44535388921925) (lf 8560226083593100328986) (lf 44535388921925) (lf 44535388921925)) (lf 3260681) (lf 14228602938))) (node (node (node (lf 1138699) (lf 1035930175990972474) (lf 1138699) (lf 1138699)) (node (lf 8707655931444491223180) (lf 8560226073697495678984) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 190221820584010) (lf 1044946176036372554) (lf 190221820584010) (lf 190221820584010)) (lf 3490125)) (node (node (lf 14027071633) (lf 1130531059751780372) (lf 14027071633) (lf 14027071633)) (node (lf 102816351084699) (lf 909828289194442764) (lf 102816351084699) (lf 102816351084699)) (lf 1892455) (lf 136350985707564)) (node (node (lf 102814874558611) (lf 1130531060959739942) (lf 102814874558611) (lf 102814874558611)) (node (lf 12027736546106405347334) (lf 96767090294806) (lf 12027736546106405347334) (lf 12027736546106405347334)) (lf 1728691) (lf 123152416636939)) (node (node (lf 1335331) (lf 1130534363923857512) (lf 1335331) (lf 1335331)) (node (lf 130305886822541) (lf 8781505950983259668512) (lf 130305886822541) (lf 130305886822541)) (lf 3162391) (lf 15302459464)))) (node (node (node (node (lf 1106053) (lf 16644833376) (lf 1106053) (lf 1106053)) (node (lf 125355399856260) (lf 7674566185375712411656) (lf 125355399856260) (lf 125355399856260)) (node (lf 16040714443) (lf 101166882275366) (lf 16040714443) (lf 16040714443)) (lf 3227943)) (node (node (lf 112711552835717) (lf 16845668388) (lf 112711552835717) (lf 112711552835717)) (node (lf 16040583343) (lf 666609716570521612) (lf 16040583343) (lf 16040583343)) (node (lf 14832803997) (lf 936859785516154954) (lf 14832803997) (lf 14832803997)) (lf 3285391)) (node (node (lf 10537312403) (lf 138001058578458) (lf 10537312403) (lf 10537312403)) (node (lf 105015844192430) (lf 675621312663830548) (lf 105015844192430) (lf 105015844192430)) (lf 128108608659657) (lf 100064886784054)) (node (node (lf 86322065875085) (lf 16845766744) (lf 86322065875085) (lf 86322065875085)) (node (lf 57729796874249) (lf 7010510430214329516058) (lf 57729796874249) (lf 57729796874249)) (lf 2056413) (lf 837755296893321244))) (node (node (node (lf 1089541) (lf 116560446881846) (lf 1089541) (lf 1089541)) (node (lf 7046733833) (lf 1044931879700856840) (lf 7046733833) (lf 7046733833)) (node (lf 941365585509941392) (lf 96768432324650) (lf 941365585509941392) (lf 941365585509941392)) (lf 3506491)) (node (node (lf 1302673) (lf 9127378952) (lf 1302673) (lf 1302673)) (node (lf 170428463505446) (lf 8781343810401557757964) (lf 170428463505446) (lf 170428463505446)) (node (lf 141302345490641) (lf 999903577189843006) (lf 141302345490641) (lf 141302345490641)) (lf 3473791)) (node (node (lf 10805764245) (lf 104464342564896) (lf 10805764245) (lf 10805764245)) (node (lf 14161633475) (lf 7453232284685629177876) (lf 14161633475) (lf 14161633475)) (lf 130307430383788) (lf 1035930178205564986)) (node (node (lf 2080595991) (lf 1130514569895690302) (lf 2080595991) (lf 2080595991)) (node (lf 99740291233317385855918090) (lf 855785094605422618) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (lf 3195139) (lf 6863008545114027376684))) (node (node (node (lf 13221798021) (lf 1035930175722225722) (lf 13221798021) (lf 13221798021)) (node (lf 1417261) (lf 882780299661443080) (lf 1417261) (lf 1417261)) (node (lf 117112082825364) (lf 909831590145245246) (lf 117112082825364) (lf 117112082825364)) (lf 3162439)) (node (node (lf 5435957261) (lf 138000521592844) (lf 5435957261) (lf 5435957261)) (node (lf 9076653869361651826838) (lf 828755799320117260) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1035953273856082082) (lf 1044949469739221062) (lf 1035953273856082082) (lf 1035953273856082082)) (lf 11543085067)) (node (node (lf 1269787) (lf 1130534359360454692) (lf 1269787) (lf 1269787)) (node (lf 125908377247941) (lf 999880487445659668) (lf 125908377247941) (lf 125908377247941)) (lf 24696963176) (lf 1008918473160097803)) (node (node (lf 8191210140627843104918) (lf 138004279394374) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 1495239061920104516) (lf 792724804620042272) (lf 1495239061920104516) (lf 1495239061920104516)) (lf 3244301) (lf 16644522042))) (node (node (node (lf 614411) (lf 123152416636992) (lf 614411) (lf 614411)) (node (lf 1433647) (lf 8560289124092278980616) (lf 1433647) (lf 1433647)) (node (lf 122610245066907) (lf 127555160834136) (lf 122610245066907) (lf 122610245066907)) (lf 3473755)) (node (node (lf 1543675923) (lf 1130493676490096662) (lf 1543675923) (lf 1543675923)) (node (lf 9224218816401005428890) (lf 7674701295563557027852) (lf 9224218816401005428890) (lf 9224218816401005428890)) (lf 61029808136231) (lf 524299)) (node (node (lf 6862900449933387776138) (lf 1130507971483648042) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 48933166964805) (lf 8191210135125922136086) (lf 48933166964805) (lf 48933166964805)) (lf 16712130743) (lf 126453166194790)) (node (node (lf 11208532131) (lf 792710509358055432) (lf 11208532131) (lf 11208532131)) (node (lf 8707854109071898083468) (lf 792724804888477732) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 3293463) (lf 123158993305676)))) (node (node (node (node (lf 1597573) (lf 15435907174) (lf 1597573) (lf 1597573)) (node (lf 88859811120685952352403462) (lf 6272640657369000624136) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 44535523156041) (lf 855785095410728998) (lf 44535523156041) (lf 44535523156041)) (lf 3244331)) (node (node (lf 7527046280383705464964) (lf 16846143582) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 97318457409680) (lf 675616914617319436) (lf 97318457409680) (lf 97318457409680)) (node (lf 12913153249393756454942) (lf 1071984267011932264) (lf 12913153249393756454942) (lf 12913153249393756454942)) (lf 3457393)) (node (node (lf 14295408773) (lf 111061009776666) (lf 14295408773) (lf 14295408773)) (node (lf 860289795624386718) (lf 7674539170375017906196) (lf 860289795624386718) (lf 860289795624386718)) (lf 136355080093924) (lf 1008906378532012043)) (node (node (lf 121506572181645) (lf 15973351534) (lf 121506572181645) (lf 121506572181645)) (node (lf 128106595131529) (lf 7674593216869081333786) (lf 128106595131529) (lf 128106595131529)) (lf 2105533) (lf 1008892084880932892))) (node (node (node (lf 4630585349) (lf 1035927976698970166) (lf 4630585349) (lf 4630585349)) (node (lf 58827831861283) (lf 101164197134344) (lf 58827831861283) (lf 58827831861283)) (node (lf 1745107) (lf 909828291207708714) (lf 1745107) (lf 1745107)) (lf 3309887)) (node (node (lf 1433739) (lf 137997836812296) (lf 1433739) (lf 1433739)) (node (lf 105015777091735) (lf 720652910891106316) (lf 105015777091735) (lf 105015777091735)) (node (lf 141302345375905) (lf 107758045675588) (lf 141302345375905) (lf 141302345375905)) (lf 837755296490422283)) (node (node (lf 12416458903) (lf 1130514567882424352) (lf 12416458903) (lf 12416458903)) (node (lf 42336097181763) (lf 96766956077076) (lf 42336097181763) (lf 42336097181763)) (lf 909415) (lf 136351925231674)) (node (node (lf 6375596055) (lf 138001460691006) (lf 6375596055) (lf 6375596055)) (node (lf 120410416439491) (lf 7674701303260138422298) (lf 120410416439491) (lf 120410416439491)) (lf 3293443) (lf 109963377180726))) (node (node (node (lf 581639) (lf 8486403096093294919738) (lf 581639) (lf 581639)) (node (lf 97318390292645) (lf 74772696842248) (lf 97318390292645) (lf 97318390292645)) (node (lf 16510599378) (lf 107763951255620) (lf 16510599378) (lf 16510599378)) (lf 3293511)) (node (node (lf 9731940489) (lf 114358605185036) (lf 9731940489) (lf 9731940489)) (node (lf 1531963) (lf 8781415867995595816972) (lf 1531963) (lf 1531963)) (node (lf 130307766132901) (lf 1044957166320730182) (lf 130307766132901) (lf 130307766132901)) (lf 94562295316491)) (node (node (lf 50029725442067) (lf 138001058676774) (lf 50029725442067) (lf 50029725442067)) (node (lf 8412670172896167502018) (lf 792721505414021142) (lf 8412670172896167502018) (lf 8412670172896167502018)) (lf 2023651) (lf 16644735111)) (node (node (lf 10625756950164884652048) (lf 1130525565817438282) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 114912724082829) (lf 936845490254381088) (lf 114912724082829) (lf 114912724082829)) (lf 3211535) (lf 15033172032))) (node (node (node (lf 1663115) (lf 1117012567777820744) (lf 1663115) (lf 1663115)) (node (lf 4228243495) (lf 5682263784414951669772) (lf 4228243495) (lf 4228243495)) (node (lf 9224371956933029675162) (lf 909831590682116158) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 3342687)) (node (node (lf 10403094675) (lf 138001058545686) (lf 10403094675) (lf 10403094675)) (node (lf 12684992669) (lf 936825693676290060) (lf 12684992669) (lf 12684992669)) (lf 135805726941351) (lf 14630469643)) (node (node (lf 8043618172539877081226) (lf 1130517867088445482) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 57729796874311) (lf 936831191771381782) (lf 57729796874311) (lf 57729796874311)) (lf 141303956300009) (lf 100066027552796)) (node (node (lf 11476983971) (lf 5903624711100845686792) (lf 11476983971) (lf 11476983971)) (node (lf 6376005711) (lf 855780697230000164) (lf 6376005711) (lf 6376005711)) (lf 3244315) (lf 1867988))))) (node (node (node (node (node (lf 155659) (lf 15302606938) (lf 155659) (lf 155659)) (node (lf 8338730055520019054755) (lf 8191020976244990836744) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 6375989319) (lf 855785095276511268) (lf 6375989319) (lf 6375989319)) (lf 3473693)) (node (node (lf 81000834017446539126980612) (lf 136353132920908) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 12819243183) (lf 792714907673067532) (lf 12819243183) (lf 12819243183)) (node (lf 14832853205) (lf 909834889216999492) (lf 14832853205) (lf 14832853205)) (lf 3424615)) (node (node (lf 14161207443) (lf 1130525562327777302) (lf 14161207443) (lf 14161207443)) (node (lf 35738356244511) (lf 8191264172823892541452) (lf 35738356244511) (lf 35738356244511)) (lf 1108016365787996326) (lf 868363)) (node (node (lf 18143888187405) (lf 16845832368) (lf 18143888187405) (lf 18143888187405)) (node (lf 48933703852101) (lf 7674566195271317061658) (lf 48933703852101) (lf 48933703852101)) (lf 1153058410315186360) (lf 15302098972))) (node (node (node (lf 1204363) (lf 8043618185729653817398) (lf 1204363) (lf 1204363)) (node (lf 1035923583015338118) (lf 792727002032717832) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 114912858317001) (lf 936839987327451174) (lf 114912858317001) (lf 114912858317001)) (lf 3457325)) (node (node (lf 647185) (lf 91268592222216) (lf 647185) (lf 647185)) (node (lf 12282388643) (lf 7010456379322219577356) (lf 12282388643) (lf 12282388643)) (node (lf 1843297) (lf 104459510792254) (lf 1843297) (lf 1843297)) (lf 3187075)) (node (node (lf 1252030384766599174) (lf 1130531060154433562) (lf 1252030384766599174) (lf 1252030384766599174)) (node (lf 1597507) (lf 720657308937617428) (lf 1597507) (lf 1597507)) (lf 199018987479114) (lf 102258876825611)) (node (node (lf 8117414155484147122316) (lf 138002669437008) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 1663051) (lf 7674611231267590848538) (lf 1663051) (lf 1663051)) (lf 7449862207) (lf 8486421093999130017820))) (node (node (node (lf 11074084997) (lf 8486484158687564480566) (lf 11074084997) (lf 11074084997)) (node (lf 102816082665643) (lf 855758700689211400) (lf 102816082665643) (lf 102816082665643)) (node (lf 1728659) (lf 104465954111550) (lf 1728659) (lf 1728659)) (lf 3473729)) (node (node (lf 1433759) (lf 1130485979237498892) (lf 1433759) (lf 1433759)) (node (lf 105015642742935) (lf 6272640659568023879692) (lf 105015642742935) (lf 105015642742935)) (node (lf 1153045214564843680) (lf 8191291225207982391364) (lf 1153045214564843680) (lf 1153045214564843680)) (lf 981870490002604060)) (node (node (lf 12416458889) (lf 1130496975964553252) (lf 12416458889) (lf 12416458889)) (node (lf 125907840311491) (lf 7674728321559367811092) (lf 125907840311491) (lf 125907840311491)) (lf 16040902830) (lf 123151745286155)) (node (node (lf 14966595743) (lf 138001863344196) (lf 14966595743) (lf 14966595743)) (node (lf 981896882577490058) (lf 8560172040397571784730) (lf 981896882577490058) (lf 981896882577490058)) (lf 3178761) (lf 12214681654))) (node (node (node (lf 4899086345) (lf 8486484160886587736122) (lf 4899086345) (lf 4899086345)) (node (lf 130304007577765) (lf 8560199052099731406856) (lf 130304007577765) (lf 130304007577765)) (node (lf 135254830104726) (lf 122057602613318) (lf 135254830104726) (lf 135254830104726)) (lf 3342667)) (node (node (lf 11879456905) (lf 1130491477332590612) (lf 11879456905) (lf 11879456905)) (node (lf 105015911276715) (lf 1044931879969292300) (lf 105015911276715) (lf 105015911276715)) (node (lf 1044961022799544484) (lf 8781695128555888640080) (lf 1044961022799544484) (lf 1044961022799544484)) (lf 1035922481624170540)) (node (node (lf 85232590957989897477251082) (lf 1130517866820010022) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 8412670172896167501956) (lf 882802294054748182) (lf 8412670172896167501956) (lf 8412670172896167501956)) (lf 2056371) (lf 119853881704459)) (node (node (lf 15100813469) (lf 1130534362313244752) (lf 15100813469) (lf 15100813469)) (node (lf 121510062301325) (lf 855771896036704288) (lf 121510062301325) (lf 121510062301325)) (lf 3195157) (lf 14228717640)))) (node (node (node (node (lf 548883) (lf 15302656096) (lf 548883) (lf 548883)) (node (lf 94569074278532) (lf 8559982879317617229832) (lf 94569074278532) (lf 94569074278532)) (node (lf 14966989007) (lf 7010528451209908797478) (lf 14966989007) (lf 14966989007)) (lf 3211553)) (node (node (lf 112711552868493) (lf 136354878750822) (lf 112711552868493) (lf 112711552868493)) (node (lf 16040452267) (lf 666609715362562060) (lf 16040452267) (lf 16040452267)) (node (lf 15101305037) (lf 12348751942) (lf 15101305037) (lf 15101305037)) (lf 3457387)) (node (node (lf 1220629) (lf 1130494776270176282) (lf 1220629) (lf 1220629)) (node (lf 96111964126363120197550110) (lf 1044912086343942156) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (lf 860263) (lf 837769590141796363)) (node (node (lf 88521223397517) (lf 138002266718282) (lf 88521223397517) (lf 88521223397517)) (node (lf 48933166948361) (lf 6272640667264605274138) (lf 48933166948361) (lf 48933166948361)) (lf 2056379) (lf 6863008536317934354460))) (node (node (node (lf 1597587) (lf 837769593363054646) (lf 1597587) (lf 1597587)) (node (lf 2617548809) (lf 96766150623240) (lf 2617548809) (lf 2617548809)) (node (lf 123709085556881) (lf 8781587019075087368230) (lf 123709085556881) (lf 123709085556881)) (lf 3359035)) (node (node (lf 81605370723245044590002182) (lf 138001058430984) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 837769598262853778) (lf 7674539165976971395084) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 53332287299617) (lf 936853182003937342) (lf 53332287299617) (lf 53332287299617)) (lf 3383707)) (node (node (lf 1237139) (lf 1130496975696117792) (lf 1237139) (lf 1237139)) (node (lf 13624713411) (lf 6272640663966070390804) (lf 13624713411) (lf 13624713411)) (lf 15906676941) (lf 981886979388424203)) (node (node (lf 2214846487) (lf 1130511271360757822) (lf 2214846487) (lf 2214846487)) (node (lf 58829979607107) (lf 101166882177050) (lf 58829979607107) (lf 58829979607107)) (lf 17249018081) (lf 1035913683316555804))) (node (node (node (lf 13221601413) (lf 981886979388473402) (lf 13221601413) (lf 13221601413)) (node (lf 837765199746654346) (lf 882780298453483528) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 121510330671253) (lf 12349472856) (lf 121510330671253) (lf 121510330671253)) (lf 3178821)) (node (node (lf 1187857) (lf 91268860657676) (lf 1187857) (lf 1187857)) (node (lf 9076653869361651925158) (lf 747674508655378444) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 15369789603) (lf 1044946171204288582) (lf 15369789603) (lf 15369789603)) (lf 85769020735499)) (node (node (lf 101165137297544) (lf 137999715713060) (lf 101165137297544) (lf 101165137297544)) (node (lf 125908377215173) (lf 1044916484390305812) (lf 125908377215173) (lf 125908377215173)) (lf 131407076245678) (lf 16644104256)) (node (node (lf 12819095703) (lf 138002668585030) (lf 12819095703) (lf 12819095703)) (node (lf 44535388921869) (lf 1044919782925336602) (lf 44535388921869) (lf 44535388921869)) (lf 3326217) (lf 123157785346106))) (node (node (node (lf 106507) (lf 136352864206912) (lf 106507) (lf 106507)) (node (lf 8707709976289488486540) (lf 8781587002582412951560) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 1558297154224209946) (lf 114361021169744) (lf 1558297154224209946) (lf 1558297154224209946)) (lf 3178833)) (node (node (lf 14027202705) (lf 1130534358286712852) (lf 14027202705) (lf 14027202705)) (node (lf 9224227824150620029098) (lf 936849886958714892) (lf 9224227824150620029098) (lf 9224227824150620029098)) (lf 61029942616135) (lf 12214919222)) (node (node (lf 120407060603027) (lf 1130534359494672422) (lf 120407060603027) (lf 120407060603027)) (node (lf 12027736546106338197510) (lf 1044931880640380950) (lf 12027736546106338197510) (lf 12027736546106338197510)) (lf 1126035161941164210) (lf 123154631311456)) (node (node (lf 2617548835) (lf 5460866824533992112136) (lf 2617548835) (lf 2617548835)) (node (lf 8707854109071898132676) (lf 936836688792567840) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 3211543) (lf 126457259802696)))) (node (node (node (node (lf 1138821) (lf 15436906598) (lf 1138821) (lf 1138821)) (node (lf 1026915284114751620) (lf 8560009900915381501960) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 16040845519) (lf 855780697364217894) (lf 16040845519) (lf 16040845519)) (lf 3260711)) (node (node (lf 112711552966797) (lf 16845881406) (lf 112711552966797) (lf 112711552966797)) (node (lf 8781505959783715651750) (lf 8191020978444014092300) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 14832738461) (lf 114361558040656) (lf 14832738461) (lf 14832738461)) (lf 3375473)) (node (node (lf 14295408787) (lf 1130507970409906202) (lf 14295408787) (lf 14295408787)) (node (lf 105015844192414) (lf 7010456383720266088468) (lf 105015844192414) (lf 105015844192414)) (lf 136904835915977) (lf 900819990092513334)) (node (node (lf 103914386186389) (lf 138003608895582) (lf 103914386186389) (lf 103914386186389)) (node (lf 57730333745161) (lf 7231871359099246788634) (lf 57730333745161) (lf 57730333745161)) (lf 2056381) (lf 7379535384781250838556))) (node (node (node (lf 872488965) (lf 981884780365217846) (lf 872488965) (lf 872488965)) (node (lf 1400875) (lf 1071953477465128968) (lf 1400875) (lf 1400875)) (node (lf 1008921229322190992) (lf 909823893161197610) (lf 1008921229322190992) (lf 1008921229322190992)) (lf 3522875)) (node (node (lf 1433745) (lf 137997836664840) (lf 1433745) (lf 1433745)) (node (lf 170428463505430) (lf 828750301761896460) (lf 170428463505430) (lf 170428463505430)) (node (lf 123710025113761) (lf 1071961172301512766) (lf 123710025113761) (lf 123710025113761)) (lf 3539327)) (node (node (lf 10134659209) (lf 1130507970812559392) (lf 10134659209) (lf 10134659209)) (node (lf 15235375299) (lf 7674593213570546450452) (lf 15235375299) (lf 15235375299)) (lf 1957999) (lf 102261695397895)) (node (node (lf 4228112411) (lf 114361960628286) (lf 4228112411) (lf 4228112411)) (node (lf 99740291233317385788735498) (lf 909828290133966874) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (lf 3227907) (lf 819749694476828716))) (node (node (node (lf 73735) (lf 102261695447098) (lf 73735) (lf 73735)) (node (lf 24741897609229) (lf 8191237149027105013768) (lf 24741897609229) (lf 24741897609229)) (node (lf 990909030104334484) (lf 104465416519742) (lf 990909030104334484) (lf 990909030104334484)) (lf 3211591)) (node (node (lf 2214731785) (lf 1130507969470382092) (lf 2214731785) (lf 2214731785)) (node (lf 9076653868811560468630) (lf 7010528436916257636364) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 128108474425541) (lf 1071971067906097222) (lf 128108474425541) (lf 128108474425541)) (lf 837764097751072812)) (node (node (lf 32437673631771) (lf 1130496976098770982) (lf 32437673631771) (lf 32437673631771)) (node (lf 117111747289221) (lf 1044916484390453268) (lf 117111747289221) (lf 117111747289221)) (lf 24696963152) (lf 112157300195339)) (node (node (lf 1318945) (lf 138004682096710) (lf 1318945) (lf 1318945)) (node (lf 1495239061920104460) (lf 747685503771656224) (lf 1495239061920104460) (lf 1495239061920104460)) (lf 3260685) (lf 13422362688))) (node (node (node (lf 1155211) (lf 8486421118188385828936) (lf 1155211) (lf 1155211)) (node (lf 3154468903) (lf 8781650052977196253192) (lf 3154468903) (lf 3154468903)) (node (lf 122610245001371) (lf 1071978768916922462) (lf 122610245001371) (lf 122610245001371)) (lf 3490139)) (node (node (lf 1812111379) (lf 1130494776001740822) (lf 1812111379) (lf 1812111379)) (node (lf 9224227823600260169882) (lf 855760900920426508) (lf 9224227823600260169882) (lf 9224227823600260169882)) (lf 1612349146718330918) (lf 1138752)) (node (node (lf 8043492070650799079562) (lf 1130511270018580522) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 57729259987013) (lf 882787995034877974) (lf 57729259987013) (lf 57729259987013)) (lf 2023655) (lf 136354878021734)) (node (node (lf 11476967587) (lf 7453115184498247565320) (lf 11476967587) (lf 11476967587)) (node (lf 1695823) (lf 8781397866791225835556) (lf 1695823) (lf 1695823)) (lf 3326231) (lf 16644669516)))) (node (node (node (node (lf 1138823) (lf 16644882534) (lf 1138823) (lf 1138823)) (node (lf 100617059360931) (lf 828753600028393480) (lf 100617059360931) (lf 100617059360931)) (node (lf 5436448841) (lf 101166210400294) (lf 5436448841) (lf 5436448841)) (lf 3260715)) (node (node (lf 7527046286980976582794) (lf 16846274670) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 97318457409680) (lf 7674521151578461880332) (lf 97318457409680) (lf 97318457409680)) (node (lf 15101321435) (lf 882809985267433534) (lf 15101321435) (lf 15101321435)) (lf 3482023)) (node (node (lf 954848892909928580) (lf 1130514567479771162) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 21475369022) (lf 693635712381304852) (lf 21475369022) (lf 21475369022)) (lf 128108541542600) (lf 1035927978913873974)) (node (node (lf 6936696433977169445004) (lf 138004682637422) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 128107132035209) (lf 8191102050933888303130) (lf 128107132035209) (lf 128107132035209)) (lf 1941725) (lf 954873082634895388))) (node (node (node (lf 1409392645) (lf 100062672191542) (lf 1409392645) (lf 1409392645)) (node (lf 90067113590792198824411146) (lf 936849886690279432) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 14698586323) (lf 7453340383171314171946) (lf 14698586323) (lf 14698586323)) (lf 3350935)) (node (node (lf 1695883) (lf 1130525561388253192) (lf 1695883) (lf 1695883)) (node (lf 101717107859607) (lf 7453205258689818394636) (lf 101717107859607) (lf 101717107859607)) (node (lf 1153045214564942032) (lf 1044942872669372484) (lf 1153045214564942032) (lf 1153045214564942032)) (lf 85766202163211)) (node (node (lf 12416376969) (lf 1130517866417356832) (lf 12416376969) (lf 12416376969)) (node (lf 11953832472922519257092) (lf 1044931880506163220) (lf 11953832472922519257092) (lf 11953832472922519257092)) (lf 909359) (lf 109960223064128)) (node (node (lf 6375858207) (lf 1130525565012131902) (lf 6375858207) (lf 6375858207)) (node (lf 981897982156300482) (lf 855768597501820954) (lf 981897982156300482) (lf 981897982156300482)) (lf 3318163) (lf 14228570166))) (node (node (node (lf 1122439) (lf 1117002671233499194) (lf 1122439) (lf 1122439)) (node (lf 97318390292621) (lf 999873890375745544) (lf 97318390292621) (lf 97318390292621)) (node (lf 14899888278) (lf 936856486444400708) (lf 14899888278) (lf 14899888278)) (lf 3342663)) (node (node (lf 10805715085) (lf 1130517865075179532) (lf 10805715085) (lf 10805715085)) (node (lf 34638576050203) (lf 855780695619387404) (lf 34638576050203) (lf 34638576050203)) (node (lf 128108474179749) (lf 8560226109981379395658) (lf 128108474179749) (lf 128108474179749)) (lf 981879282806915083)) (node (node (lf 50031738724379) (lf 1130507971215212582) (lf 50031738724379) (lf 50031738724379)) (node (lf 7822338331541218279556) (lf 792723704437309462) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 2023635) (lf 16644735115)) (node (node (lf 10805829789) (lf 1130534361910591562) (lf 10805829789) (lf 10805829789)) (node (lf 112713566560397) (lf 96767761383456) (lf 112713566560397) (lf 112713566560397)) (lf 3244303) (lf 1867840))) (node (node (node (lf 1155085) (lf 1117015866312753224) (lf 1155085) (lf 1155085)) (node (lf 7449468967) (lf 5903624713299868942348) (lf 7449468967) (lf 7449468967)) (node (lf 9224371956933029609626) (lf 936853188446388286) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 3408225)) (node (node (lf 12013707411) (lf 1130507970141470742) (lf 12013707411) (lf 12013707411)) (node (lf 103916332482716) (lf 76971720097804) (lf 103916332482716) (lf 103916332482716)) (lf 1108016365787996386) (lf 15033524320)) (node (node (lf 1286173) (lf 138000118513706) (lf 1286173) (lf 1286173)) (node (lf 44535120453641) (lf 8560289131788860375062) (lf 44535120453641) (lf 44535120453641)) (lf 141303956299961) (lf 102265050841116)) (node (node (lf 12013854883) (lf 792714907404632072) (lf 12013854883) (lf 12013854883)) (node (lf 7449747535) (lf 96768029671460) (lf 7449747535) (lf 7449747535)) (lf 3277083) (lf 15436775526))))))
set_option maxRecDepth 524288 in
private def p23617 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2454706878b11ce370c48680e105620aec15e8287121e23c414c805b03de378c12a825f0be624446cc869504ee187e30f82409b8701dc07082651b8538760fe828b04a5188668484bc8b7b1884009867b0b79386e132829c9c330a141124e1783b638566b386109c27156c2b2845c9aaf02bc6ab80689c1b383441f8e089c230a246fb4e0f850a352a706c3171c0a048469b4e0b83a61182317c55b0aca126423045c58b8a18ba702c9171a1223fa41fc58f107e3812704c58f107e215a703c90f122e159c2ad858f11e20b5c159882f107f0c34184883e9c0b0c2c4174e0389da1512700c9b5080a27026fec0790b1e37f26ffc1cb063937f6128824f005a031c6a04dfb83823622684c1c91a1100e603c858d0b1e00dc01c88d711d603f40ca817a9bf30c341704df78822152a6fac9110a4a247a6f9c4170a951dee20880cc825701644c0877b037a04aa6f3cde7063937c620389629bdf163c0e782bd063936ee06e8dba9bdb0a542a54deb81fa35926f4c1f5041d354e05a80bb1aa5239e4738de9118a06044644de9830e060c47248e791ce242c0c288ca9bcf03242a54dc99b9223c40d688f29bcb06ac49781ad035e244468488f89bc7048c07c80f511c9150e02d85e10c2e02bc2a1821c9bc316341e28dcb0796377e01b80849bbb07cc27a821c9bb71a8c30a4dd981f236722e5c6a30b95368e2c7806d00e201cc48789570396368a6ebc0590249375620489629b3b01646ce4dcf81e603e46e74dd38d5e18ba6e8c4f109ea27526e7cd65121d3736064831c9b97163403e83c511b20f744e74dc9835e06d44854dc792ca13d44e645d38d52174a6e2c90f09ea246a6e1c04d01313706354861a9b7f06b40c180af010a36f62ed86a70ba136ee03b8045013136e62c7853b10d936de2cb8595027636d609b81a28c33103430c4db3880a10244e645c18cbe02bc2e085e48b7316e46d8c5df015d36be057836b0bbe36b635186589b57016c02e89629b5307b41294da789ea369230cc0770b1a18626d2c32d06dd368e6a0828d1b2700b41294d8d8b1e36326acc4091319342603c8d588ef703cc07c8d65122117fe0238d08843317fc4c38d8104320a4403185970b2a163c2c682bb1ad60c7411280bb0192074c0e5803103ea06941e48931122623544a48971132e263c0c1846b04ae1dea2ffc29100c617fc0fa8d929b3f367c0574da18d4617c26cfc5f10d46177a6cec0af0bbe16e42f8812a9b3706d40dc89069b3301c403989109b2f01341074d958d4e17b22ffc5ff0522018c6c9c2250576261a6abcd570b8d36161488063057608922ffc5970b260a4403b8d9104d634e42c6801b0062361405a80c90356074c04e809907920f2c0bf8971005a35940398d931226265c4c780f9081611ac29283b50bfe05926c2c2911b09364e148858f1b260c7415d82c711f9364e0e788fa929b25344528379129d36462c781fd04a5363e2c782bb0629363615883149b1706d40914d89831e35b26c3c515042916ce2d985ed024936162c783189b071aa42fd4d818b2e164c2c7826f04e601ec1468d7e9a8f02d46a34d7f83ee094a67fc3cb0b1a0f7c1ee89d71396279c02e83fb06520dcc6bd89eb082612942538cfe9afb1a9c32a4d7b87f601740dc8d79815e177c6bbc5b90cb20da26bac6a90bb935ce0e28d718b1e199614383188bff17fc34a86649adf18340ee4d6d8b1e16340bcc07902f135566aa818300ee238a6b5c58f038a0c626b4c0af0bbe359e2dc85f1024935960e58d409ac717cc34a86169ac317b435385c68bcf1aa42f342198b1e01ec10c461987ba0f122dfc5bf0c31357e355868c9ab3163c2c68d5884330a3412742118422006c10c4d5d8b1e0af418a4d5b80f23566081817c9aaf1a9c2ed4d5582fe06040c188ef11c6354e02580989a77101c4eb4d399a7634e42c7831d03a6073c25ec565097935462c78d4f816a02dc18e4d4d80c60a446a5c1f504493526031829103ea089a34ec6b50aaa170e2e1869c9a8f02dc18c4d458b26158c023804909d1350e1438d009a7b00c4107439b80920e6a69ccd391a7935062c7858d1a7f01e40be4d3d8b1e15942ad846103a60c6469dc287133d34e615e89ac9a6f15942ad8462862f163c18ac317018e0c5269ac34b09261142699c1ff040215ba698c15f031134be68a80328b8b171432083208c571904357862a9a5b10f4695c4950236114a339c6af0ce534a62c782f105e60aac126443b840a0a3c1264431886202e421d4d2789c6167c2284d2583f207dc6904d2385e2348403d81f7051a093217ac58f05f20bd2690c58f05e9347e05a80b9094934762b9858a9a37196c68cc6950be5345e05f80c5006534560fc81fb0add344e2b985849a23105c0664d0f8aba15a42304d0d8ae2162a685c48f07e9342602f839f00d5341e20784389a0b017c073806a9a07017c1ce806a9a0303ac1504cff86d2109432a86a70cdd33f6144854c897b156c230446588ca157c22f44bb897a12ec2d24cfb896a12cc2d24cf9881e10e405a84a499eb01f41978cf48737017c074839b00d533de0e384b7081e129267ac3db081a0f02679c49705fa1692678c4970b4933be0fe824a99db123c2d246ad8d5e1ab2675c10b02ed33a62b4855f0a0a13fc1498224995332e465484f51849221620f84231109) (q (ReplayFast.packedGroup 6 0x6ac06480c700ae01c40f089311c3638f40f982df061e18e431d86a30d2a18542a1821d12ee250a0f0c2b3038e21d40f185b302be126c3c881e11071078e2c6858f03c6209a41bc52512e907560ea878b83b602d406388371ad61e2a41bc0b5018e0a844c441d5875a076c09085670ab60c0416b81d5106e21d605a80c70542265a427c1f305be095411f4837838e02d4063878b854224c230bc925038e242a0eac2b306020484310849903aa390c18481e38b1e126c0f188288c270c2c72143ad818e03241d68e4c8b6716342c78837061a213a1d6c1db125a071c4b580c71ad6169c4af41db83b6363430983ad03b616cc0e9896b1be2373c6d18621121e035c0d580c9018e015c70e88750be6060c34a88d10bc238ac057895704f63932309c1db12b216ce6c6861683b7076c2d9861683b716cc31083ad0356031c02b890f12be38740ed85f111a21a8c31c8e4f12ae09e416f830e8b6704842b3855b05ae0eb42d9895f1c12175c29d896e8baf0324063854a83b718844878071075a035c0d580c70176015c2c7818303b617b430982df0d2a255c2eb824f04aa00dc04145ed81f201c44a345b38c42035c0d580570566245c07c85b302fe385a2d9c2b3024216ca1d6c1210b1e0eb41588315129a0acc3c585b38bda16cc01b803b11ae252c6e18d7e8b67188448b80f901ae06ac02b80690b66171a2f6c37111d626e42f689af071e26f2475c393137917b6310891701f201c406b81ab019202d402b81250bda1a9c2e8860d11d60774253843307960f946ef88d691d702d405d8181030623ac46b804b07ca026a3c5c6210b1e0ac418a82b3122e03e406b81ab00ae05fc3c58e1503b91e2e2cb859503ae18840d2858f05620c54159891701f206ac02b81250bda1a9c2e3878b137a0dc425380c9016a12bc4dc838f08660f944d7478b8b2e16540eb8621034a05fc2c782b1062a0acc48b812103aa126406b805700d200ec3c58d7e929b163c1d682b1062a0c2c4af494782c6359c2fe43ad81ae18840d580b5018e015c1d68617121e01c470e85ed0be61a9c34a85d10bc2251c05789c5128a00ec4ac82991c5e09544a688d0938b1884487807101ae02d406389591b860a644688255006e25324a3cdd512b1185e31080b5018e185c15089128c2f06ac06b805700e238742f986950bc2185c71d822f128d25de276854e929b060c0414949930638844aa494783560324063863d03e609dc057821d1ab213b441fc54f133d0eb60eb86210b2e16540d283ad129a01c42cb859503ae18840d280570356253470e822f0be21a8c2fe80f902fe031c41f816502c611ac3c5863d132e08dc0e98e268f17031c715878b12a6251c0e989491295253631080c7045e25da41fc1ab00ae20fc34a85f3025120fe0eb80d70b9a253441f49779bc6244a4a6c5e10b2e16540eb8621034a035c0d580c9018e02ec02b858d0b1e00f44a683c50c320f7c04b89c3138a093c1fd897704ee02ba4a6c03b018e253241fc5970b2a18840d281a3018e015c0328069045e20fc4a6c9510f16263a41fc04b019202ec2c683c507920f7c4a680971a790eb62cb859503ae18840d2817f01ae04840d580c90176015c2c6890f00e203e470e85ed0be617c435386950d46171c2f085fd02c605941d68965078a18641ef896312ce25841bf803d00d10eb603881ab0ace156c235896b03a60b5c4af883f060a0eb40574e5184f22622727ce2b12b139362a5896e9c970a044c14621839a18826a5c0c70182352a724c37906d5391e27682269c8b032406384f90a9d102e2058d3a9c8716342c78309104d390602b81289c7f169c4c14e3d925e38844954e1b816a031c06b80d11256386c4654e3b816a031c1504e39861a1c9a6bfc989056623ea6bac0cf01a2232413282a2929303e40da807305be0acc0b18e1d1b4217f242bc83f10ad19ee00980af1aea16d231ec58f129225c403d8d7e8bc707cc2f1830f05be169c71489288bc718e431e86a30cf618542f1821d015e13b42058cfd1a7538de71b89289c4307dc7104e3785be260a71ac3c9131d38ce0fb826e9c6318fc32f4e2f84ea38b607082a09c5701dc2c7825f049d37561fb8dd512de38a6144854a9b7b36f40574e2792e20b7c4c44e2580f6381a711c0e1053138862c7807b04ba09426c2c1f51b09387e0288de88b97015c068808300d2172c2ea4e1d81f2048a707c0631c1d38360e586648fa7350407e81a8829305240eb87d29c170a0c12947d38b1e1f4c3f083250612190c318c6ab0c620b820a4c61f1c1a01940a482d91041381e2c78e1c9bd7043c0a541499a12159c2ad81491bd60b42491c6b111cb1aac318487580ae035c0d781db02463684308486b816a0a8230fc61f1225176631f85d88c3f187c2ad858f0aca0a1c18c81cf1c15187e30f88e51c1a159c2ad891710d6364416781391c0d21ae49185950b22163c07780eb1242242c26484af10d60c2443a4de3921a1e2e0708e1a8c3f245430f813d0f16381c48980eb1b230a14150478b9ae6244a30fc9151c1a242c30f81b11b920af448b461f9226165c2ca810f03462454706878b11ce370c48680e100ee0ac470f89171c420afc14288f11b220a6402c8de31222366412a85f304f207c434a861e9c4324544878e07045e04fc4514e1f9226165c2ca810f0346) (ReplayFast.packedGroup 6 0x1964495c36b0c7313b42a341c38b1e381c31c409f8386027c1448275019602f423581b900e216341f783c50c320f6c1e483270c421514276898d1193015c20385b90bd9188606888d48bdb015c32c836b06f2262a1f7c289131d070e04f828904ea032c05e846b0b1a263c1e48327132623244c6409f8a96027c235855b0aca10544958466813f37dc4a081c304f2271423581b90bda01c402b894d13b203e406c83fd015e176c2ee85df0d4e1aa4351866f0bf6186c32c81631ace27641fe80d9017e031405c89cd06fe0fbc04f823e838711ac2c681c30c4201f420a8025079127166fb80610bda188413c894108d606e4038805713b203641fe80af0bbe1a8c32c89c51acf153c27689cd1ab30ff46a9c05706fe0db24e2c07108d6276406c81b900ae0ff405785df0d4619642ee86a90c3617ec2ed86a70cde018405f80b9139a0dfc1f7823f013e058c470c00f06d10fbe02b81ed002207cc1b58e4712c9027e0bf85950b2609544708099013e013c1f748e193b20ff446d808109361092310c46b038624e447089788387163c4bd807b1c0e070a2f6c5ed0c420a544e289be8c43059c2c789c5063226fa2f6c5ed0c420a246a5c295131134f601280cc8c4325042f6846b02ce163c4da8295063117b6235858d0b1e0b7c3108023003e009406180c504a617b269dcdef135527162c782df130201ec703828f0c73094c31c896a928310542a5492b936a0a546f789a48c4311ac2c782df0c4225e403d8e07051e094c0fb892b1273163c03d828f04a600c42c68415079124ae0d589648c430b7c235815f02c201c40b380570b1a101c4958621083603b420888f312f6078403e83c501a200dc06683cb010a09d46de462188d6059c2ca858d0b26175c03e8415078a0f240188327065e0fd431080df11920334147897c9257101c235807100ae1634470841b082223cc4bd892f03c201f41e280d7006e0f2c6df82750a9523ce20888eb851e152a470c46b02ce16542c685930b1e175c03e8415078a0f240188327065e0fd403f8621119207841478252919301c406c837f1af518862c78275019a094c07089708baf163c4bd807b1c0e0a3c0e1c25312ca07dc0d5c22f12a1059e06380c90c4206ac06880d902ce232449086190a9623aa0b3c1c302cd16f6470861913c10996471861913cd078e4df89b911ae11ac0f141e19302234c4be846b0c3225ea0b3c1ab01ae059c0f08d8f126507860d580d701a2232c06c893f0c3224f40b38e25125e175c4a185250b1a163c49b81e105be0cac434893907520f9443141e18356035c06888cb01b224fc30c893d02ce389449785d71286149449880a50c42366449b81e105be25040e888f301f216f449581f504ca365a2dec057007607c42de8244937b0b7c0b4499b93ae24ec31d83ff0306372a4bbcd8f12e5254e4ba8e3f130117962f280ae913b11ac44e494d920e11ac481494793ae24362d389d291f71a8c2db48f790ea25d413d89c0907f0f2441f832f135d23d602b8124835738ec0d548eb82ce389431088e98292225e6fa8928876f14941db487584f2392a41fc5df0d461964193803100ae0de4723836a8bdb0f244bd41ab82ce18840d580c9018e015c48985ed1312073c0e9821911f6265c2a78e4501f213b44cd898d070a101c0928d1b06d917b606480c70bda35642a5899e8f2f060c3cb45ed8bda26321d7c27905be003c0088169075e09122f6c62102ce38946cc897104f206ac02b80af0bbe1a8c32c80c9017616342f6899b070a20fc1b58327065a38d241fc0c9018e13b4277883e8bdb177c35185f10c42244c0b38e2512e20b7c0d580570b2e164c722899f038624c42d3899703a223ec07c81230bda0ac40bf8181030623a446a8d4b04d6354a0e1c55b0aca070c0e38466905f17041b6478b86d20de44e5463b9b66275c20089de861f176c05741e38c3226d20b3c0c9018e152c0b341db85be21920b3c1db039e059c0eac1d504fe0a044af41d592de09f44e0416783c6076c0e181cf03aa031c05d858f061e25bc4a189c113d6059c4c1825303ee08bc4aa41678c4224a403881ab00ae34ec05785dd0d52186c2fd80c9016a02ec2c682df03e608fc12a8d5502c6059c007800308d6277c1e283c913ae0f2c1978dbf1396238c1bc86191af6279a187c1e303b6073c0ea8621061e25ac4df89250c76260416f878b0812274a3c5c63b130207cc310892500e206ac06480bb00ae163405785dd0bbe1aa4351861b0cb2091429289dd0792274c193832f09ea39244e4463b818e02ec2c782530c7307dc11789528c2f08bc31e45e39c4208bc48645438b4e25d225ec07112c2234401e818301090eb627a8e48861f076c0e785a7112d07862c6858f03c224da0f1c1db0386073c0ea8621018e16342c780d701a2036448589371282250c49888cb127e38ac30c892f03c324f416f852508d621a20edc4bd03ab075431085670ab6163c0e981d105ae23fc47888f7045e23ec47a8e2111f20b7c2eb890903b6086c2a0882e83b707540e888f711f6175c31088f103a623fc11788f51c4223e416f81db0ac6156c2c7850910d9076e0e881d50bae14ec48441d583b60eb40ea878b0242159c2ad830105ae0acc13e86210356032402b822f03c2185c489890d1c4235d438985e31221078611782b304fa))) (q (ReplayFast.packedGroup 6 0x27c1d7887512c136ce04f8db30b7a277a6d9c3ad04f201c40db8057015e177c35186590bba1aa430d85fb013e0ebc43a8961051235d66e7836892c3015c466836906de0e0c276854f13d12336207841713cd21d602b88cc875b06dc04f80710b1a163c1d6807d08260f240188875128224e4129828312a32634204899e928325e4204898312820a244b848758b1a104c03e83c9065e0c9c018830100ae163c43a8e071272094c0ea8283015e177c3518659133e263402b836906de0de427a896090eb1634209807d07920c9c02b897912a2196435185df015e09d44a08874875b027c6ba863b1b660a040db807100ae02bc2ef86a30cb20eb4712897b12f23826712832d12a3015c1b4838312fd23361bf8368875b36cc14081b71bde020c4c68281036e078e4c7807100ae02bc2ef86a30cb20cb40f18369070625a20f1c32d00ae02bc2ef86a30cb20eb2041c07b00e2015c057858f05063884464824f04a609540f6808303c627321d4c0eb0991078e2ee86a90b6a176c35385d100e2015c4a788d900760ea2041c07100ae02bc2ee86a90b6a176c35385d103c600ec117896511a20cb404141e38bba1aa42da85db0d4e1744038805712a2233419680370107078c0414def850201c40db8057015e177c351865912f6255c4bc8da780ae369a6d9c09f1aea277c31d898300f6381c18081d5036e01c402b80af0bbe1a8c32c89d7065a36cc6e7c38313d136ce02b83689b2f260c03d8e0712de08bc4a44d7b8526152a6bac4170b7a23ac4b849c988020fec4bd88f313b1227613e89588b7b105c71441c381f204ae1598d9c813f027c095889d0386004431089be802316f403881b705be00422dec0d101b216f2008c997139227ac4e9840904f6015c05785df0d4619646ba80630bba1aa430d8167050a34f44f080111a7613b411381ed0a820912008c27b002214ec1224d7593d6274c204805712d613d41b641c3825622744c081c3132d27262c689d306f20dfc4e48cf513c1070e03e8283038535c64b589eb0ac6156c2c789d31ab314244aac4f510d923261418e2a913b04ac44e89dc8c43265c25ec1671ae10eb627a836e875335fc04183a903c70574009412b813e059c6ba812b075a12f431080d701a203640f182910bda0862310c12b013e35d41d684bd0c421e2e10c89888c43027c2058071037204ac6ba83ad097a16e413d8057015e177c35186590bb61a9c3378167050a34f44aa89b91b1e269a25ec1b900e235ec1428d96875b35d404f84bd0f160eb406880d903c60a1c31043ad813e35d425e878b0b7201f42c680cb07920cbc1938275081606e40388057015e177c3518659075a0a1c4c688c9135f13d44ac43ad813e16e402b89b312be0eb44d7478b80fa163406583c9065e0c9c13a840b037201c402b878b015e034406c85a704c91e2e2d385df0d46196420580570f16275a25ecd7502ce36cc25e80d701a203640f186210bdb34f46b9893e897b04ac04f8db30b7209ec2c68d7500fa102c0dc807102ce015c05785db0bbe1a9c35185d10c2a37bc4c68d591b9e186467a840d078a0f241e58025064e03342f680ed09ea12f44964d59881601c40dc85b904f6015c05785df0d4619644ac84f51ab137be04f840b00e206e40958db30b7209ec02b80af0bbe1a8c30a86590bb61a9c3378d7502ce34f46f7895582ce163c4aa8df1863226ca6f7cdcf139d378e0b3858f1bbf0c644af4dd585620c7269ec07d0b1a34f26e7c27b02ce015c2c78967137207cc27a831d056208726d9c09f1aea04ac0dc80711af7169c6bd4da3865e03841fa4d7b9af6034406c82649af709e42058057015e176c2ef86a70d4619bc32c899f0b1a275c03e840b02ce25544f38d3d881a03bc69e83c892ab015c1bf807d0b1a126c1b48425064e0f2c1e3412b82ce156c2c7856512aa04ac71289750522078618e82c708cd04ae4aa812b03c20a34141898883c304ac04f89550b7235d40b3858f03c235ec6c6c31903a935ee2c6807d0b1e094c01883c7079607dc12782550ab6158c284840b037201c402b80af0bb61a9c2e88d7f1af6025c4e0c53b0a7a36e40af87ae8b7334e44e0412b92aa35d404f840b037201c402b898312ae25d413f8d8d03c216e40954d8d92aa25d41438970825717c40b3858f063a0ac409588f91bde25ca4aac9551b1a0a0c6d146218c4218644c94da3813e365e2d3899e9b1b027c71f49559aea027c0f089551c4a38fa0f0c07d02ce163c06780d101b207841298023019a10344c98e2b11bd255604f830103aa35d420581b900e2015c05785db0d4e17442d389549aff00dc0434d7b91a208bc466495580fa01c40b3858d0b1e260c127825304aa00c40fb83c712aa0f2c67f803b010e238a6bac46b1aea35ec4da8287131d35ee235809f125535d604f846b13be059c2c785a71acf0c644da492b8b4e277a04fc09f1256359c4a0492b813e359c6fb809f1256359e1448996925724ac2a5494d87f2015c196894c9a77015c4a6c37f06d524ae04f89dd13c202fc4e98d67137e070c4c0892b1a76366a495c58f02ce0c741bf809f13ba0cb41fc805712560ac44ee83f901b201c402b86590cb61a8c34a85df0be602bc13b896b058e38744a64d67813e274c1bf832d017e0fe406c807100ae06dc0e1898104f2271605785df0d46) (q (ReplayFast.packedGroup 6 0xa46ba80ef09910ea6712855b0b1e15944ba83a7863a0b1c231429780fe0a140b3858d013e020c2528d0b1c4a0574038858f07f6152c2dc8297136a25ec6b9831d04f624f415882c7035a3764481429782ba015c041809f0b1a059c25284a700fe0a141bf854b0b720fec20d80710b2a16442c7832d06d2195432c86a70d4619bc2ef8425075614fc05781610e760ea46ba41e381c235d203fc08302ba027c038816700ae38a42dc840903c625dc30e86590d46177c05781ad00fe056449e8937050e17b20acc58d19ee35cc4dc407f82ba020c71485b9081201c40b381e312ee015c04f861d0cb21a8c2ef80af02b205840d686550d4e17440aa85970b2a16342c783a719fe270403f8037010a0eac14b879b19ee069230ec40900ae1874193832d1ab2371c449836c9ab316344d7c07d079125de2c782751b191876204805706d20dbc1c184f512d1078e0ae80831c5216e4204858d013e059c25284a700e2015c1bf861d077e078c27a897712be09ec6b980af035a24b20f1c0570106027c2c68167094a129c0ae8e290b720dfc30e83bf0812156c2b1850900e2078c6dc49778b1a163c6e384f500fa0f244ab80311c150efe204858d0bb6177c35386a30cde1964212836906da0f2c19383bf1b8d18761bf815d010638a42dc84090ab6158c284807100ae0cb41b486590d46177c30e81e382c202bc13a827f1bc5020e0b380cb0b1e05746f881670196163c0ae809f081e020c18c89b88107057404f841701061e2c0f1461d8a7a36e2122c5df0d461964121c37f00ae232a041c15d013e104c0f18083136a363c4d2408392ee078c0ae809f082e16e4041827b06fe0fdc05c80cb018a01c402b832d0a4a090c11381ed048a35dc30e424389da253432b829d0d52095430d824292ef027c20980cb02ba059c2c78d6707ee01c40ae809f082e16e4041827b00ae058405785df0d4619641bf88cb865a0da20f1c15d013e020c20980cb02ce163c0f18d67013e105c2ad85630a1205742dc80cb02ce163c292886d09ea377a0f1c15d013e105c2dc808304f6104c1fb80cb00e2059c02b858f02c202bc2ef86a30cb218546f181f309ea253410e8dd51369020e04f841702ba020c0f18e25043225d20f1c09f082e020c0ae85b908260fdc2b1855b0a12078c0b08875935e36e20f1c1e30d6309fc4ac408382ba020c712897712e9020e0ae809f082e16e4209840f07ee01c402b85630ab6142443a86b110c6020c464897512ae35cc13f8da71bca1702041c15d11ae020c6b981ad1195218e2ca859300fe0f3c1f8858f10c61504430487582ba0fdc065807102ce163c0b0815f10ea099404188c9063225d2041c15d013e105c2dc841307ee234c04188d090eb057404f84170b72104c1fb897b12ca020e13f808284cb00dc19683cf010a1754351865910e9057604f858d02ba035c06c8265139e33dc49d43b3881e273a132c09f02ba035c06880d91ab201dc4e389c105be033c0b380650b1a158c2ad858f076635d47148cff04ca142430c83c512ce0f7c27a83ef074221726bac063050a03321d9c09f08260eca6acc58d11be33dc4654cff8b1a158c2ad858f1c5214244e58cf7127a250c496852512a9272e4ec89e70a4a0a5a4e3c58d126233dc4c949c18b1a262c67b892f1192232a4c5c8df119225f2471c9831192238a1d9c15d01b20344053809f00ae103c46689d91326237c19688c912fa0eb4354865700cf019c1b443ad8bf6186c33083b2852f158c2ad858f1ab2259a0aec09f02ce163414b8413094a05741d68d75013e104c4c58e291319262e2c6841302aa165c2ca85630ab6275c28483ff1b96273c03f8cf7034a27021d6c15d013e0a5c1d682df04f210241fd89c70f2f01f42c6841307920cbc0b384a5078a0b7c71489930c3233dc21585970b2a05540d2858f1316235449883790f2d271e03e858d013e104c1e4832f02ce12941e2807102aa165c2ca858f139633fc13289e706f233dc2158943034a1e5a0aec58d013e059c14b8413094a01f41e4832f064e0eb413c81b700e2015c05785df0d4619644e3815d12c635d64c68d0b80fa16341e4832f004a0f142c982851a7a03340708d0a82bb0a5c03e858d013e104c1e4832f02ce12941e283cb064e0eb413c8071036e015c05785db0d4e19bc2ef86a30cb2271c4e1803d0bba1aa42da85d1094e07cc009815d1bc227441c98424938f015c1b483ef87060de44e34297852e0fbc1fb898d113338a431d43ef88020fec31d89d907de37da14bc3ad04f206dc0388057015e177435485fb0c36198414b88990766273244cc2971131276e142854a9133027c4eb898d051222620e1c1b700e2070a44cc8950a96275a44ac41713ad0a5e1d6827900e206dc02b80af0bba1aa4330861b0bf60a5c1d9889891270e0c4ed43b385be09e40db80710b1e0ebc29283b3048a1cec12183cb001a07c412a816302fe02044498895009a0282358cdc71b710a5e04f82970d62277c20b8d7a8d630eb413c8071036e015c05785df0d4619642ee86a90c3617ec1d78e07052635d214bcdb3052e263a346c68d0d561ac42d44297875a09e403881b700ae02bc2ef86a30cb21774354861b0bf608dc180809f075e21d44668961052e380c1b74e07875a09e403881b700ae02bc2ef86a30cb21774354861b0bf6) (ReplayFast.packedGroup 6 0x27c0b382850b1e0c7416382b11b1e0c043068e25112a176a41fc4ad0ec5076e306809f107e076c6bd88e113650fbe1f789b491c3389403f81670b1a163c4e984a513ae342c4bc82df10d2234629289cc83b720fc47081db136520fe306809f1c4a01fc038816700ae16341bf883f11a223dc05785dd0d52198447e89750b7226fc1db84a51a1626d247ec5df0d4619642ee86a90cc217ec04f8e2500fe01c40b380570b1a00442528d0b06d21e8400789bc802301fc03889eb130200441db89dc907f183404f82851c4a018c03f807100ae163447088f7015e1774354866103b625d42dc83b7136a01f441f41db8c1a027c1428e2500c601fc0aa81670b1a163c0ed80eb019a1cc42d38e3683b712642d381da91c31834468c9db013d2256038805712e609ec05785df0d4617c470e88fc876f0cb41db485b882e119a41bc53b10d120be712898108261e862ef86a30cb23894704897a8cdf169c6cb4665836e06e44df460d8172364404fc1670b1e199404f45db8a9616e20d5c58d0769027e0d5807f013e38a41df89b287df163403d88370ed10efe2dc88d112bd027e04f81ab1372257c03f858d0ac6156c20889b30a120ed42dc41ab813e06ac1fb83bf1c520fbc253c58d07ee059c252807f02aa165c2ca863b139e01f41e2861919ea33dc21581a51386266c4e8838f0f410fbe2c683f702ce129403f81550b1e102431d89e700fa0f1469e8cf508560a0c1f78e3710b50efe1df840b13d610244a343bf87ee38a20d5c1b7013e01c402b81ab0cde38a40ea80af0bbe1a8c32c83bf0c3a258c0d5809f0cde06dc038805702ce38a40ea80af0bbe1a8c32c83bf0c3a176c353860d0b1a129425389cf19ee24ec0ee822f02fe060c4a78dc311b10efe02b89d71b9e0efa337c07f0b1a158c2ad840f082e23341d9889512cd06ae0d58e29105e06ac714866e909f03bc2ec466f80fe16342b1855b0a12251c44f83b589ea213a0d5c1ab03aa251c2b1855b0a1220bc0db807100ae02bc2ef86a30c2a032c05f807f0b1a163c44f84f510ce0b7c18685a7130236a410e41ab819606dc04f807100ae105420889d912ce273c196827d015e177c35186590c720dba04fc3b50356257c04f807f0cde38a42dc89b311a316342b1855b112b13d4284884f8a76222a337c07f00e2105c20989b30b7226d427a832d129a213c32b865f8d5219820d5c1ab076b0fdc1fd83ff1c52275a0d5c09f035638a40ea83b48bb301ec14180cc876b16340b38e2900e206dc02b80af0bbe1a8c32c82430bba1aa4330861b0bf6176c353866f094a129c4b189d713a20e4c21283cb076a27342ebc07d07890ed603f80710bae0f3c1db88d9119225e2121c05706fe0efa0d5c1b7013e01c402b84170826075405785df0d4619640d58963048625920d5c071036e015c05785dd0d52198430d85db0d4e174420980cb017e01fc2c781ab06fe22544e685d9076a0ec429280050cbd06ae03881b700ae02bc2ee86a90cc2186c2fd8417082601fc0d589cd0bb2175c1d841ab80e206dc02b80af0bbe1a8c32c85dd0d5217ec03f81ab05be0ebe4708168835701c40db8057015e177c35186591b2e37bc27a8e21129a06aa04fc09f075e26ca1fec3fd13a50ebe1d7809f1c52251a1d7c09f075e26ca427c3b7076225d41e788c911ad0ebe04f805700fe0ebc4a3482f92d6169c4b743af836e0fdc06580bf00e2163c20a89cd12c609f405785db0bba1a9c35485d10bf6186c33085d9076200141d7865f92f2232412788d904aa021a2ecc27d017202fc03883cb079a0f3c4e188d91192013c4bc884f0139175e0db8071075e25e41178e21129d027e038805707f60dfc04f8e2903aa17644df81b90bad176604f8e2903aa0dfc1fd807100ae06dc2ebc0af0bbe1a8c32c83be8a7f255c46488d083b7106c2c88595098a01fc2c6858f13d6250c6cb84ad03b50efe1b4836d064e0cb46ac8dc713bd027e1bf83fb00e2015c04f89bf12be06e41df85b903aa13d441743bf81960fec03f807100ae10544da832d077e18e44a643bf8cae196435486a30cc2177c1d880af079e09dc1d3c8d7119225d204fc3fb00e2015c0db809f03aa02bc2ef86a30cb2176c35385c706fe0fec0aec0570a7d027e20a81b7019602fc1bf83fb00e2015c2c78083015e09e413e85d712ae0cb4464824f06d2234412a865f079e17646bf408380ae17742ef86a90d4617ec32c8369036e01fc038800f065a05a416f85d680ff059c2c7809f02ba01fc06b80d9077e19944e3407f80fe020c2ad856508c635744d142459bda16e2041c07f02ba26ca03fc08302ba01fc1d3824490eb02bc2ed85df0d4e1a8c2e386590a7f01a40028368848b091403f808302ba027c03880570a7e16e4204861d0d62196435185df015e06b44e3478b89ea36e21dfc58d077d14fe041807f02ba0a5a1dfc9b919ee24da122c07f0106057412283a79af61e2a122c37f07f601fc2c6809f02ce020c25284a702ba01c402b82970b721ac41d38161015e09141df43a78ab6158c2848874852f352c2a5407f8b1a027c0b38083094a057403880570ab6163c2b2807f1a160a1414b815913b616e431d83a904f61e6c057853f074e26d23cdc1550b1e06b46e489370bdb0b1c18e453f865a0a14031816700ae16542c885df0d4619641b784ed044e)))) (q (q (ReplayFast.packedGroup 6 0x2534033865b04f21a5447c85f3024901fe0958e250022105c04f83f71c220ebc144891104f201fa095c011082e027c20a83f7017e38441d7828902ce16342c783b512ca06ac48f827d00e604aa1dac011082e027c1fb80bf0512059c2c6858f076a05f40168253076e09e41f7c27d12ad0ede196807506fe38441d780571af10ed60088417013e0fdc70883af0512243c13e807e876701e46b6817d004203f414bc29701990ebe008816701ae034406c893f11be362449043a98022059c02b858d0b1e246c684817d120200b4079812305623862095cd0902fa240c079812a852f038407581a884870dfc1f78068843335f42e341598022059c2c6858f122e25d403c815883b700440b3858d0b1e246c0ac8978835700440b3858d0b1e247c4bd81599b2605f204fc1bb037e241c684892480ff18e4033c05700ea17044a6401180fe004406b80d900ce027c498899304320a546b5409f897a019e00880d901ae027c0ed807100fe004405381ab013e0a5c2dc80d902ce090c14289b301a2056469e89b5076e198c3518659065a015c033429783560b7c0b3807f0022034406c809f02b2033c121858f0b1a1cc46ba840f1c25090e0d5816700fe004406880d9013e056412188d70b7218644da8525048b257c2dc858d0ac6156c28489b309ea222a121c58f0b1a01fc0d582df013e158c2ad850910ce027c2c6807f0b1e21a42a0896f0022035c4a185670ab6086c4d68827027a0b5a0d5c01101b2027c06b81ab03b7271c14b41ab8022034406c809f01ae27041d381ab1c4a254a0d5c01101a214fc06b80d91382027c471807f013e158c2ad85090356251a0acc58d0ac6156c2c789931372279c4c582df0b4e21a44f085250a822764433841303b6142204fc09f082238a400880d701b2271c709409f8022036406880cf00fe059c2c6858f132626e446f898b05120b7c03b872d019a020e20b8e128023004404f895102b2027c008895100222624121898d013e020c0088401080e263c3cb89968487027c0088951013e090c4bc89411391090e1fb88ea83c3184c2d9409f8106004403f8993013e078410cc98d043225644cf85970b1a158c2ad85930b1e13d4284888b10ce08bc12182370a4a08e44c787bb0c3209ba121c971051a18f20f0c09f02b30c040418011132614dc2088244813f00444c68011131206dc038805702b2267c14080af0bbe1a8c32c808303c2389404f41e1933e264c14b840f0c390566008898d002226240db8083132623cc04fc97103c20e0c4ca40838022020c1fd898c8107020c008898c8107004403f858d0ac6156c04f8083043234e428483b512b1020e008809f00fe020c71281588107004404f808300e2015c0ea8243015e06dc4c442438bbe1a8c32c8242852f26244cf85a7132d027e0418ded0022020c6bd809f036e0a5a04fc37f013e078603880570022394405785df0d4619642ee86a90bf608dc03f8e27075d027e008898912e224e404f4083802201fc1d48e25010608640acc58d0b1e389c41b899e81070ea406581670b1e105c04186650bda366a041c4170752032c0b3855b0b1e15940f08415002201c402b81591ca202bc2ef86a30cb20dfc02b8083119626d20acc3a91c4a05621d4c01100fe16342b1855b075214241fe81b7037216e44ac8997076613d4209888b0a4a263a1fec0110752102c065807102ce015c2c780af07fa177c3518615094e0c7469c82b11bba2562253c01107520ff411b807f0ab6158c284858d0b1e2564713899f09ea219a205c1d50d6234e21fec01107650ea60088417075206e44cb43a982ce032c2c7831907510fbe2e386a70caa0da21d9c0cb0c2e25621d4c4150022262404fc37f002201c402b889d013d05660088970813f020c057401182ce027c142801107ee05641d4854b0816129c4e943a982b20fdc1428401080e076c69e889883b716344f089d91a1612920acc3f70b1a0fec1fc83fd094a342c4e64011813e0a140b381db002206dc3cd8d7302b21992008c09f050a059c2c783190022076c04f82851c4a018c03f816704ca152c1f788e107660ea21f7c9b90b7203bc69e83ef01990ece2c6858f0bb50ea62a1898284cb0ecc132890d136509964eb8411139d004604f828500e2059c2c7801106020c7415882651c5234e432f80f9075209ec6ce42658022027c0b382850b1e0c7416381db1c4a01fc038805704ca34e43178621081e104c4be89d904f6183232fc011013e059c142858f063a0b1c0ed8e2500fe01c402b890511f234f413d89030c1b02bc1db865f0bb909962ad856510b500460ed809f050a389403f807102ce015c2c682650a9623dc05785dd0bbe1aa435186610cb2183433788fd0022129468587a111260cb41db89608cdf027c14281db04ca152c031807f02ce16342c7866f0bb70b7c39885a7019a03bc4f3426583b6027c712807100ae09942ed88f7015e20bc4dc840f137d20be2ee86a90cc2076c2ed809f1c4a01fc038882f0022103c20988cd076e27622edc41708222782132c1db013e0a14712807f00e2059c02b826511ee02bc2ee86a90cc2176c306c975137216e469e83b71369176e2d3889e84cb104444d41db813e0a14031807f00e2059c2c6858f0c1a076c0db879b1ae603ac066807700fa1cc44d988d7136a055c13241db83b6) (q (ReplayFast.packedGroup 6 0x10604f8237024a0e9c710894b0082257c02d80831c0216e44da80710b1e01ec141825303da26cc19684f502c223fc07c80130b6a1aa432b8da482c3257c04185b9136613d42ad85630a120044458809f046e0e9c4da858f00f60a0c12980231192165c2ca85931c2609941f889b9026e04ec1e781a711ce1e9a092c1b700e2020c0ea858f013e01ec1418253004623242b3855b0c76058416b81ab04ca04944b2890313b2236c06a81c2824b164c2ca88c907e201ec71082830b1e093c12a8253004601c40db81250ab6158c284863b1b5607b411b817d075e0ecc29f8967128a0f3c06a804112ba36fc0a3892c87670acc48288c7061a218a1d7c8c9046e0ea41d9853f075e259a1d4c58d0752211a1d9c4f5139e23641d7c3cf0a8221121d4c8490756210a0bec0711212279c471894913ae03e40be41ab80e206dc2ad856502c2119a092c63b1b56004445c812504ca06aa0b0c55b0106158c284863b1b56163c04f807b0506094c011824f04aa232471082370b2e16542c98e1304ca0fc40b080e7027e033409b813b0942069c47389ad075214fc4b48967125a12bc3d283cf13490ea64d18933134e26a427a84af0f5509960778245881e03320d5c0111186169c45f4083813e020c141854a82fb0cb402083cf01aa021c00988fb0ba9058600888b9024b004445488bb114a228413e8041079e03546de8086813f158c2ad858f024a027c11f81b7136a257c4ba85b90a4a14244d9824509ea0584436409f82fa245c2de809e82fb16f43324125824a34da0b3c78f06161e520a4c2df0e220c2c3944125824a059c11f814902fa04ec2ad85630a1205f42cb85950b1e06ac4da895f136616e41df84f50a4a21b40af8db50f5d06ae2ad85630a120b7c0d58965139a1e2c4ef41ab85be156c2b1850901ce01842ca858d0b22163c13284a5099206ac1d4852510da37444b184ef12d90ea62ad85630a1216342c7896f13ae27a44f6838109e6219c436885d075610ac430426585be099429285a71ae109962ad85630a12039c2ca859113ae27ac23583a9035613141d789e6847f225c30f414982ce04940a4813b02f90526092816702fa052409f89a48293156c0b385631b320184092817d04ca142420781490b1e08fc4af89b30b7213d4292824510da057c6db87ae847f0b7c11f89cb139d08fe16f855b0ac614246d583f70b1e08fc29283ad10da1aa42ee80af01b624b427a893a847f0fdc05c896f128607cc06d80af0bba1aa42fd861b047e09546aa816301ee04dc47743af8b1a163c16f85a710ca12b44a142658172158c2ad85090832106c0d58265136a24ac4ee426584ca26fc4f582df0a4a35c2132c55b0ac6142423582650752091429285b8875316342c782df0b4e219c4b784f313d906ae1cf851f1a8a01aa0bec0110ac6156c2c788a9116222e446182df0a4a14244aa88b682cf020c7144125802222ac09d897b02ce260c202895700b6004445580e7029236642cb85950b1a24bc0be8125015e034c06d88d312fa01dc02281ab0a862604252842b1b6a026a0d5c04501ce01840354125930610144ab805b0bbe1a8c32c8979065a04941b7417d925e25ec4c1840512ae016c0a4817d015e036c4be840f0a8626020bec983080a255c02d85df0d4619642a1898112f2103c196812512fa0dac1bd897e82cf0044455813b1c2225f414480111156039c488897b00c216542c68591125e020c2de80cd098a2604235883e8293052413c827712bd05261f789748257269423589aa80730a241504011802201f40b3858d0b1e04ac0be802f0792032c1d74011802205241d48039075e0a3414a81aa875f163c0b38319007104ae09583a9897a00e20d5c98f12e214944cf4039807205666848d36807300e4095c0111225019e1968d78807300440a4816700ae16342c780670256245c70285b900f205f401c802f02b201cc13d8525136a0f244d983f7081a104c1d789b9137e0dfc0de8d5682b304ac0ac828312e904ae03381670b2a16342c982430256389414283b303560ea420d807d078a0f246d18d748257090c00881670b1a163c1da812b00fa0f2448d802f02f904ae1da806703aa090c008814902ce04ac1d9828313ae2344684897b11f206ec2c6858f00f2059c0be80f31a1200440a4805700ea1014292895711f20acc09185f30d2a178405780d701a224bc6c488d2876b019c121801102ce015c2c683b500fa0f141e483cb005e0c9c1978d41123224a46e2803d06f210241b786550d4e193c19f43b580ce156c2b2812b1a12118a1d9c5970b2a16342c783b287530044474429780e63672121c0b903b7032c15041ab802205240b38921125234f46fa412b80220524494890f0bc637d2092c98309ea255a03fc0af0bbe1a8c32c8d5280cf00440b385970b2a16342c782891c220ebc0338917137201e46b6817d004203f414b8011122e00e402b83f7082a26d44d9832d0485019e144854b1c2200442ad8565082e0494033807f124104960088417013e0fdc06280bf1c220ebc144816700ae16342c781db123601cc13c8d0902fa02bc48080f30bbe1a8c2f8812307520acc4b140678022105c20a855b0aca019c48f807f9a12119a033c12b1c4a004420b809f07ee031405f8e11075e0a240b380570b1a163c03f8d0902fa00b4079822709da) (ReplayFast.packedGroup 6 0x224e2b08462911701ec14680cc90e70a44112486d85d20c52434c2870635219e0848d3e90cb01646b4486380aa00ca430c40909de0daa42ec1af1b3e04a242dc529060208dc17748578cea16ec151c53b0a4d0a6e15180b70535212611c853b1885211e24b809703512116143831c9087105c67e483f891a114241bc5af1a2520be28c8d12904f11442b484e28f7710fc69a47a78b7614aa3d2c28d06351e8621f84508647190c191479b81c610da1b3c57308b90d761ae801d06cd1e66071809c87bf013c1ef832f06bd1e5e2c2855d09c91e562b98443093e11723c7c30b063d1e2e243843f08a51cde18482e28e5b01bc039825a8e5305c40d3471186aa115a358c57b05a11a96352852a8d5f10f422a46ab887a114a354c35509d11a9e2bd813305a114ae29d852a8d47122c35146a58b6a19a2351c17108f91a7e1a78d268d2b133c019468f893611ba345c28d06311a2626784cd00651a1e0b88685888611f2341c2f90b491a060fb824c8cfb01d4037867788420f5a0c5c07100de07640c5466f851a0bac6ff466d8b6e181a335c07701be0332333c04f013519960288214836f06dc0da8664836f06dc5ac81bd178106de0dd81b7037e2d6a332c1b9036e2dd2122c1c701da0912309c0590c26346c09145d19b2a1742331c03d06f20dac10cc21900d1198632f8c65071e317232fc3790706318232ccb0909ea2bea32ac0450135152614484110a91194e0e4810302e9194629983f28c9b11d420544c7817202dc2a544c1898e166c260464b81ce18fe0248d028c7b110c242849f0831135626a856e8c770a1c09d4639887a114231bcd25042918ae315831e8c4b039c312462d9b2a35ba313c31906360bec1528d208c4b0a1c1504621850e074c132461f83a6187a307c43d1a69109625784248ba7077404285d30c1d09a620b82688c3f0a5468845e78bce044230ec0310429186e25781dc8c2f345410a43e79bae358c10e40139bae3464009419d81c606741f3809a866713b4290426d9a4a083a134c2950a99078613685a104d1058e07c81ad0baa17446d081e10246058c15882dd06250cc62ea8da11bad0b5e19983310add0b562bd82d6859b0b342b082d48c2b01746ee4613880636922e5c06f0b9518362c78d22838706bc0e1460b835e23d2304c3fb1a751816028820e80d3015c034416380e2058a043c06f010d0906039824082cb01c40b2416980e205a21b5c05d06d50da602e836886df01741b7436d80ba0db210ec05b0439049e02c812682530164094412380b2048a1d8c075076102160378084811301bc04445ff8d4a1a1a2fdc6a50c5917e635586248be71aac30244bd8d4612f22f4c6a30bd10c3e353830e8be3193432545e38c9a18da2f0c64d0c15177e34186808bbb1a0c33b45db8d0619b22dec6830c1116ee34f868e8b731a7c34445b78d3e19aa2dac6af0d1516ce35786848b2f18fc33e45438c7e194a29fc6a90ca1004e2dd8012897b16dc00944a781f201646c543ad835a0eb2241c5730b1110ee03d843a878301f41e040a180ee028204ec077013908960318224878701f41e143c780fa0f1a116c063045908a60318228844f018c113422b80c608aa129c07b04a5092e03d824a849b01ec126424f80f6093a240c07b19dd094603d825085e3163c178447d8b1a11f223fc58d08fd11ee2c684808833163423d409b80ee026a04cc077013101ae02f806a85ef163c17b42f38b1e0bca177c58f05dd102e03c8cea82ef01e40bb417580f205d20bdc07902f510162c6848287fb011c68243ef81d217fa008c01111850f2600888bc878b004445d43bf802222da1dbc01111650ed600888b08767004446043af8a5e16921d6c07101ee06040b141a18d3e189a0cfc1a10b46067a1d3c183030a2f640a18b3485bf12942218480847f18fc33341e18d4e17e20e1c0f5024505667168270827703bc150412b80f207341324125802222ba041c283054101060ac80831226020c48f80411c4a08fc48d832d08020a4c48b891104f200444518d991c220eb4490892706fa049448581471229049602e81b101b62712041c0831342020c0e1812481070e9c09280410ace156c16f814702760b4404182930ace156c16881e11be604aa16fc2df013d020e4d6808313490eb614284f90a8d0e9e020812500223894455814712e5049616f898905be04944c7416183ea0852092c04105be027c0928e2512e2156c2b28463027e04cc04189ac824b010414982df1c4a018c6bd80bf0192105c0b0812485bf0b7c0208011075222c216fc2df002222e41d4804085bf01041d382df0753039c6c842df9c4a004446188ab080a149416f83ad0d52195c45b8405065a163c39b853d06dd0e9e7098041050a37ca0eac0e70541070e0088147116106ae147854e82fb017c023806a8107163c16f8082808301042ad856508c60044456813f130d058600885950b1a16442c788ad1262265c06e846b019a10442628993095a21cc1848864815f178405741258b2e16540d2897105be16342c7893111aa265c0c1846b0f31027e00888ac8107149442b40419c76027c03d858f0506094c01180110082228c07380cd010624a4487891f122e23242ca85670ac6156c2c98509123613d409282d711e20acc1d483f10b4e103c492412580820044451813f1229))) (q (ReplayFast.packedGroup 6 0xdc406280b30866254e49f89250eb9253e158831a866306bc1988084927b06bc489c0f51bad2416489890d127a31941cb8c6900c63064117890517fd25360de8122927b2534489894f127a254625b8898929f253c1c9838f1975253e65e838b19a125364a5829e810b061c06980849227017c489494b80be01846f54111807e061408845e98bd217f228dc025002a123428d45d3830e174a2cbc57708cd127624e85970bed24b60308d0e8daf14f4332c30b0b5519862b6856108cd0a7e14f84991131197e1c0838d149d18161bf8c968b9b0e4c64644b5896a32f41cb8cbe896b0e3c1c88cda89670de41c2838319950a7e1b880c30b9a24b414f84b50cc20dfc1bc83830966197c3028d0109911816061813a8967181466484b31989197e14f86610cbe0a7c3308383070a31d42e6829f0cc20e0c0318023183619941178c028cc31734496829f096a0dc4330894b071e0e4c65d86d71919252e1b88c8f19a20e2c36b8cbc8cc30a7c031894b185219841198cda92970a7c1cb8661121a31a2497c57b1151198614f80c3125e04ec330492f8b9a0a7c011866500c62434374cc19045e2ffa25ac0c30dd224bc25a813b18cd24be4868c6307263192374c0c306fe0e0c37484b5124f243463746e9924e338214fc05f053e1ba4489c90d145d1ba6374883f80be243451946e980be0dec4868a308daf18140a184c88c0b009400a844f0a37123c1af429f86e20314059829f08690f96530837514b10a7e49685cd11320f9414f805f018604ec519429f8c0a12d4259851b0186017c14f813b145d0a7e1b880c30166017c1ba838114b21b5c2d28533053d1b5e02f80c30166168429186d705fa0a7e14f8a2c8daf008400a892f023d181628d8021002a008c489860519f60bf408f8507887a20fa1f2c3e5018602cc150805f0a0d146e0308d368a0f28d4517838114650f962e6837107c60f6c4968899004200544a58cfb07ca0bec283811e87cb17341b883e3125a22641ed894b19f6030c09d80230cca0f9436b850786aa141c497851a8daf0314061805f00420054011811f05fa092c2a586d70db727d450c8257144d1b5e06180c10632017c36b86e90db60c2429d8a4c9297030c060858f063201024a4c4930c7117362e6805f140225245a48393169525262e68b4d129624f22e6c949070a0e0c5ab894906e225342e6837906fe2d1c4a789051659253e031822f166d25364a4838306fe2d545a8894b80be018425b814a9293017c503894b06e217344a4494b80c2017c0a584b7129328141bd8a02928f196c6d68d191b62001c6eb4945899613924a1c5690aba118a291c5230a42132c274494188ee1292332c4df0cc924b649287088a0f15dc49645038a0e1574281493f89261aaa49ec3710b99241626f8904927724ec5c28185157924ee0c3818115551c4621e84930e212176159827d10b924de299809707e917262e489fd13de060c4fd45c98b9227cc0c28a088b93061c0c089f0867f00f4034833f0a7e1722499c5310b49198e1948662926308bc519492b818a0304030892a925f15cc496c061114924ae23184430949249e09d8c72924b226406280c100c212942b989218886118a48cc53d0b51245e18585ad122b0c7c2f8c5f10d6d244e00a80230a5e14cc10b484785fa211a486c0c301660a82485c23317a9242659f89ff04662cc2483c22f17f5241600a80230429173606280b3087105762e6865b06fe0572481c253049a0a9417c82f08bdb0a442f64901865e0f020b2c0f7030a059223ac4751a7d23fe699822491fb0bec678416988d605a247dc445066e15ba47bc277043923d60dd812291e7037403548f18b7619d2262c491098911b642b846c91df16842cf81a50346012c04e48d989962362236c49b08d9149e29c852691d30bf4299809704dd239e1a283530065238e1858320809f013c05048e18a1e1dda46fc4cb0a09236628a84e291af107c2a948d580fa01e4245847e91a300a411248cd892e0fc245ec07700f609bc0f08531118122ce03b8079092a046c0d347638aee118a3afc48d0d551d1612b8ade8e2b02f405d807d063a0102379c43d0ae6118a368c07d00f2121c21f847a8d8f005c014820e8d771c543af86f3017602f418986c711661aea365c2a103c11b1e38680bf017a02ec05884830b3616bc45e84a503d6152c3b187450d8e1b2c368849b0a7632e23a2c15f0e891d8e03e807b00f22e945dd8bbf17822e045e184ab0a4a1dba3a2c7450ec61da429d81d917d922ce09e813911651c5638a86f2919716ec3194715861a0c2438a471b861a1c6a464c26f118f02f405882a09187132c2b748c1802e22de0148214916701dc03c88b711662c8c0c28ab8916f22dc5c048bf88720fc245ec07d00f222ee221847a8ebf02ec45e86f3017a1d7c2ce82fd062622ea45ec07700f204f409c819e917701ec24187250ea21bb41818c3b04721de23afcd2d00ee01e445d8135027a1d7c0d348bb9a5a01dc03c819f034a04e43afc59b09061d7a45cc18703022aba45bcb17030e2a9a459c18103062a2a458c185158522be24d8730915b0a2c0fe822691570a1445048a98266229621e84629147080c102856e914307d4113489f89ea0db244ec3c3135e1224342489b97360f445cb489980c2119244bc3cf079a2a3244ac21906d1) (q (ReplayFast.packedGroup 6 0xb642c444f7930e0c7a216c539084f086c27b43d5884e10b2136c3ab07a909362718055041d02762c381711a5a2af437c88010d0e027424c8a330a76142c289851913121ffc4eb8696813b2af417d817114c2122c3438a0104da093404e49878b86191a492cd2d0ff116a62aa86990b521a5a3d2cd2d0ff5161e2c38987069a2aac2978abd05f614643d289d091df104c2eb47e7888a15ba2d5c40d0bad16a66af86ad0b55161e69687fb1a5a20043f387f9084614ec24d85a90aad02760b882fb157a122c343892514660a942ba89eb1562006c2cc88ef013a050c2c34b2d91ce138a496c53b0cc91e9649684e284db0bc42b6856108f6104c1e1801d065e027413684e90b3223bc0a1858885e334843d282f0849b2af416c82fb02e234b455e8519054a15d412685990b112c8e29e8c528b6716cc34b4a33892e14bc17d89d1069a0d6445f8a32962f0b642c34adf8aea0b642c549698a8a314a2d4c6970d5a16a2477c2fb1402163c0d288ef00ee02dc05c8d290c4e25a416f4ac388260f0a126cd2105e20a3412644e78996139a55ecd2d1005261e69687f38fe61fe440083ab130d02760d181a701be027216ac13305a925ce29d8552849b25cc1268ab9803600c41af4ab194c218342724a3385f6298429784e309ca0d1c6928a3293131fec4c487e69253125c297809312512aae24b852f003a024c1ac89b8925b05b40b5817100f2133c2668d17125a28ca530c56b099e27aa500c0bb140122fe03b807d016202fc45f4a59855a0bba3f2c42108461f92496c4a5125928d617882f300f60ab2519c2fb055a00cc0b689ea946328c465884af17d128c625584a917c9289e5f38caf095a32d2156c2ab055a00ca2acc4230ab126e64dc83f294330fcc071843894130cbc1e1485b8b1e0aac267856e8b57150442d85aa940f144c2c54a05922a16aa4e8c4e313a213aa4ebc6ad13ad280606381d31a51236629788d893ff345410749fd86aa11424fdc32f078d27ce21e836692930d544a447a1890e1e824f8c57909a615ba4f4c5690abe27a24f6c35707e927ae69082f1051a09324f4c2210a11279e124827086230a9418882ee92cf07644714457890e10fc02a805108ad149e2a089670a4d27862c782a50aea15ba4b9c9730499277e2b0850493bb0a9417b49db866a11724b9c4cf12e52766112850491fb163c47e49d78a8216a234ac4eb09ca0d6434a49d3922a19924e8c56b0c19230e2bd88c292d70134050471789160bec4b54015802a1c5a4e7c04d01352736071809a9397055434249c9889605cc23e49c78be6190a4e2c4cb138715dc2b749c189260f6c2068451088210fc4d746838b1e1a0a4dfc13508c926f62068438937326bc20683f4936b032418d49b3805e26ba39fc0150e7d26b61418252935700b40178253019626ba4cbc0c70192265a4d4c28d134f072c18c49a5869a246a216c42d0199268e2d785a49343077c066499f8aee11724cdc5770a1123c620a828f132d14b629688f108e1081610281f709c9265e1298031135d261e3fc8987100126562b4855d08b923661a688d8932707244c7c10302ed263618587c6931703b421c44ff8a26132c27f49898846154a4c3c46d0ff513fe2b884fe911314f4444498380660ab44bfc4470add25f624d8ca892f31ab44884977803a08524bac0230186094a4b9c1f709d125c602a83f492df14ac29d89678b761ad42d5493986b2083427446b386161aca49bc53d0b5524a61ac83f4923f15cc2b7418983b20622485c1fd0516094a359c21b0d6510ce069843282bb03640ae474592162f82309c74517f912d60de8612887715ac21d411181d607aa07bc0f7022112ce25984b482d306e40b4489f8812227a317c1210c5d185613d86148b9700dc2e5421380aa084a195c3f9065520fe0e6883e810b00fc042491b892e24da2f6c1cf0bd9244618585ac8d0f122c34341c380b2070a487c07100ea247c48d80731222389448789391252158c2ad896682f316342c7817b005e05e406489af0396010223ac1cd08e923ce2d78482808b0114479464d839a19320cec04b0339120614584808e2b163c38a496992d2027400d801d049a25b606583c292d705c423e856d1a4125a605b80b9049a00c41e1496789ea1424382496583ea08924b1c07500e614aa4b0c4c3026a117a350c5db0d411c1e38389610daa01d4037807304b6188c2da852a92c314c4380495f850a08aa4aec02d0032085243ac8750002002c44a443b85e20bdc17c843a92b307d411449578ada0b4a4aac0471bd123de20a81aa916307cc47b4025804a22c45c44953891a114a440c53d0a7622024a8c579099613fa4a5cd2104ba183223ac10b08e9195606e86548427097426f81f70425250621f847c8763134c019432b86560f341d84927821611e469f4905857a19ba41fc41312811d762bb84fe8a8f073c18d45458a8a032c2a346b38a7a16ac35985fb0569174e14282268a37063c04d4433807e174a198c03f01ea0cc214fcd1b06dd0056482801507060dfc2198926804b061c0c08ab0802b241414f810f00be20fc1bd83750866294c28d8371018a03040308025002a11944a9835f0f16129228dc905107e0dd41bd805f0866294c14f83710a361d742d784c900be030c6808a308ebb043c3af875c88670a7c087894b12a2) (ReplayFast.packedGroup 6 0x31ba015c07d00f20f2c1e7889b173a00ac26c8c290a91055e0ab815b0cf510ee02b807d00ee01b403d807918422b2c5c98c1f181a034401b815702b61004196823b047a19ea16fc43b05be23842a7c50b15bd13fe29788bf069a2d5a23fc07b00f20a9417a443b85be1c0c285836586ca254216fc8c705bd0bce49d8b1a85bf0b7c05e80bb06350b7e381850b05be13fc39287510a9e0bcc39e830314550bce05e807b00f20bcc21d85a108fd153e05e80290eee08b434344ff8e060b7c28584ff0dc2153c3a546e1817a00a4265857113b11a1e45a84f3114d13fe38182df09fe1b842a7c0bd017e153c014822d0d0e2882370c0bd017e153c39087750a760c2c52644ff817e02f42a584fe8d0f13cc50e447f92ca251216fc8e30dee142c3438d130e2a02fc05e80bb00fa01dc03d802900f216642cd859d0b5e09bc16f854b08fe13fc11683090e661b94373897d0dc11cce184807b109231643b7849b0ed11a1e28587970e2a02fc05e80bb00fa01e439d87350b3616bc16f87330a9611fc45786868e6b142c3cb850f0b0a15c439a479780f601e4179876b0b42167400b8029041e1e5a471c7510e4a142c471873d0606277a471c01f017602fc05880bd11a21c5403d807905ee1dac16d856d0ac227fc47149df803e02ec05f80b1017a234428589df0eee0b6c55d49df8162007c05d80bf017a23442a585028877140c03d807905ee10ec4ef4a1d817a02fc2a680bd005208b403e8a2300f6287451284ef0ee9287650e8525144907760c181dc9a1f02fc05d88370949298e03d80790d760bcc2ce85848ed701ec03c82f905e50d9605f80bd0a9500ae01580170eb20d941d586d10ed5101622184049443298c2788a208d2b14bc34a49ed8a5e138a4bac27104e625d42ec4441811e0be4299827104e6092407789ed00650d2e69a834b088226e252cc2f91a1e092452c4d0f806605cc51a4d0b84e23416070809a9a0735d42804cff81ea049a67ec3fb06d9187602a861d06c533de06b80688c9f193c1a04cf18376244a47fc29111fd0cd619a8473135d31ae12482f496572cac35549fd892627f24bfc97f00652dfe0da81b916fd31461fd83ff18d5008e01880290046006c17d8a5893af15ec4eb4c1d890a12440bb4c158b3e168c1374bad96ea0cbc0204b838ebe1234595c05308a12c9e20b8dec964b14bc2754abb98f613cc60e485580e601c45d6483d90aa0c3441e42b584360ad2471cc5117f608c460a45f18be2238a25fc4bf01da130a554caa9030a060455d4aa99552061c5c14b1b96362a3a58fca95163e060c5954b199632060c5924b1b964e060c58d479f86ea1e7a4ffc04713fd223e287888e91a323440664cef8456089c1608d3299d711a40bb4ccb856604a2664c0b5019210d2504c40d141132fe0398071154532e60238215041e14c42714cb581d20e7c21c8045086210341f94a318b5e132230dc0db0c35289e5188a269587132c28984e4926f07f41458224922b245449b442586f6109210bc055042d0cde2b4847d08f60cdc56145b98b721ad2658c44708c51e6e02a8b8887bb0f743cd4ab180ca2ac46284ca989ea13c46484c778a660a6a639cd33045131be200832d06d1174604285d103852506243894097db15cc3a742d380c601842b5855d05a5287e50f84f514792e062438418856b0c0c15a4903851e228c4814651812e194249cc53312711aa629786a88d0b121434249478a622fb244ac58f1701217602d885c8c1701644a3403d871600f4034415d82ba0dfc68c860b001e000c44a435f80a60d7a5abc07700fa0fca539c4b314aa2d5c539497f966a25fa633c56d0d6104362af85610219318e1568033022a05b42238be498a713341a484e298870c243e54c3b8ad6157416844fd89fa15ba61cc4990985074e0e98318985315e428241c58d1607140e581a498330f1c0204bed899e082c2724205840a094a5f4c16f022a069a5f3cc1d045e28e25f2c12f02191f9e2bd87e68323127c342819109851a1624f868497c301e403d8d2097b316740d446138c2630ca5c4c07d17112f0e61c8ae504ae300a3dac30b06121ed25e0c30905c12eee24c8b368fa716943e981a484970a0c125424d8ad607e41264b97839634fa5c4c32f00652e161468252848314941204b81806200b42c68d3f1aca03245bacd5900812d6e19a83c096b30a44113432186120c825abc37714b92986245844b02de2984561847a94c3122c530847d078605bc68b48418af22cd42b7483190622102411c30910452d560e9846492ff15ec4bf4b35854e2cd2166c06301860b325a6c2db02a52cde2218a60966b0aa401948598526089a420c859061a2102598c3090b5a248c1714abd91ce28a62bd8447055215ba4d0c1a9034e077c69f4907812e233243acc15120e28a2426c05d10e920d6426830d106920c618583091061040624889a281ff03fc080856e83cb07944d04ab1982a08cc5144651892e1942530c48b083128ce222833894030b6416749eb8ade041423142cd80c2030418c82cc93af04cc23149d388920f0a2c3c57b0b5e161a4e8c0b7016a0c6a4c4c5790a01261e24885af03ce1322214c42f085203323ffc49508a513462bb856f076313441d845298a7614a237cc30b0a76274a34bc5171a25027604e8d2d0ff91a1e29d8c768b0f))))) (q (q (q (ReplayFast.packedGroup 6 0x2ac547841515220cb420b8a9708222a4c03480ad01e600bc00c8021004e231427684f915320df41b586571b0606fc16e82ad02d202a40858a7c837f02ac27684151522105c54b8a8f00d209d4079802d0e62094c542827915160c742f682b1096a29ea055c06904ea0084013802d0e6203340558253150a09e454582270e2a1bb2055c02704ea0084034802f003200b446282ad088e089c054c4fb09f901a613a8a8304fe2a6c2a58a8304ee2a1413a802d04a609fc54d841515222a3c1968417152e00840348a9304ee2a14543827d151602b405580a901e600bc00c802705ba0ab417582e514fa11ac0b485fd0c0236b411f832b151a252c54081ef097a00ec4f7864b0c4e1a1a034c27f15361cc420886e0800b09e454240038376000c38180d90e6a01a2001c1bb000a000c01d8123150217dc4558e3109da182454741b3951606ec53d81b10ba902be33d8a7f01de1cc402f801700fe2a6c1d48a830cf629fc3058a970366152203fc2890ef5003e00781bf03662a2c6a18a7e801f0dfc06c840900ba09ec03980af0bca346471883e700fe13d4541895f05620a7c53d800f129901fe039827b0812017406c807e87cf017406c85e51c620f9a3b7c4ed06d9090613d82408ea31d443b4cd9115051d4627684f510862a6a305c0e9081e19ec53f805f0e622a1c00b80cd1aea18841448a8315162a6c0d885498b82152453d43698c160da238dc73104ea1c6a3a5c5bf11611cd61c98a9481b3036406d87348e8b08cc541473d9146094a39dc3db08691cd653f867b13dd17c62f88a8a8e670ea45434731816a031c1508a86839f073c5aa47258bee38c41b6472180162a141b784ed1159097612e829c8ce30ac411243e789da354a14fc285115608ac3388a80843b0a7c094400d8376016415980091b6236746ed800d04390026003800907cd1c5605c80b5016e02c438a89ef0e371b9c543471589f208d454c46f781de1bdc54947039ac2390237bc3fb151d1bb65448d85150115261cd8a8d151e1524543865b0c7634646658a8a802f005c03e80b1003e2a4454c806b073e2a4c0ad8a8e8dcf017c07380cc8dcb01cc13c8db08dc309dc543884f150919c61178a89057e2a0a212c2d710c5056e3138a8701b60fe43258897152a10940ad86708d0f0dac2798a988cf7051c544462786f62a5230ac233046a2a0c4b28a80866b104c19a45f185762a222e7c3db141108666d6836c80b727bc1c18a94806b17540d681b3036229f454b8a8b08b2116c462803511fe2a0a01ac905150a2a3c09f89ef152a0e0c03c8061006a2a6c263861e806b00d444f8005043100d620484f500e609fc030805b118a0dac117865d1b5a38c454085bf0b9e185415885f11b6204f4331806914fe2a3401a81ad036606c453e8a97151601e4081845b08b2345443682d7006517c606b85d5827a29fa2e0c13f1511152627a832908120dba23fc47f14aa0dfc662447f86e60de4534443b887620ec186885288770c2c184882a880b20f418583091059100e3da87b7061a1ee21d3c839061a214214cc2f905310d961948860860f03d46ce403780e600da182c1af02510bd6025811e85bf2194305800f801e0da214cc2f503960bba11ecae713ea08cc564423b8e8a284211cc2310466286a10bc309061620a2107c30b104506de0738157809201aa0a4c3630062085a05fc01b00620d8a043c43d138500960128b1e80cf17c4488403784f23672015c53319e5007e16f80bd016200ac033801f054222f200fc01f016202f414c823500ae01f403b806d002e01ec0148079041e00dc5fd8c01171a2ffc5628bf9044e0afc15d8401065a0e1406884ed16be2ff41b581b504f21702033c01f0aea142c2ce8b16806f02f40588017005200da00fc01f017602fc05880bd11a2005c014831b00ce1dac01bc299041e00da033c0670a16343c2b9807d00f2021c23d859b0b09021e2218d0e80cf01f403c8405003e02ec05f80b1017a23441198087063601f403d807900ce2e3c6088c0f08d61c6c3984067803e02ec05f80b1017a234411980870d7601e418d81b700ae01f403b806d02922e6c5cc8aa1172a100c1c280d104f2019a0a4c0bd01760c6c119801f017e02c446881490542305a043c0bd01760c6c03d8079182630940a48b9e806f08cc11a8bf48057142c16f802b003e02ec05f80b1017a00da015c75100561de416f823300ae02f4058807d00ee01b403d802900f2055c4ee873d010e0a643768239181630dc61a8ad31866089c1c28401065a0344183830509da36ba043c0bd01620a8417e808682af00ac05e80bb00f601e4313408780ee01ec13785310ee500ae16f8235046602f4058801700f600a403c802b0e7a021c4ee847f0532083c5fa82bb17f5021e16f80bf017a02ec00f80b10a1600de46882db05422ac2015c77905be08d411980bd0052142c0158227044a0d943b9402b85ba1b4c16f8057017a02ec03b806d00f210ec04383a708020cb42a4823b047a00ac39283130ea20c0c5668b9501a200dc0ab454980ee01ec03c8b8f158e060c0c28bd302862cba1d3c07d00ee01e456883a71735021e03b8079159e2e640c1818517ae050c599402b85be01dc2858385119e0cb42008525047a08e411d805700da01e4068803702ae2e845c88b8b0056021c2ea815b9b5a) (q (ReplayFast.packedGroup 6 0x3e29989068013166c5ec400380062a3c1fd8409080e2a4c54d8009152d000e0018a7b001e033c00b89ef150e03bc0758a9314fe05745474005816e0892001c133000a000c5414005951e00146be800f150e03ac0778a93019e005c4f7837f07f6227c637836d15362a4427688f7150a09dc426803502a5000e0028d7d001e2a1c0778a93002e27bc00184ed151e1bdc6a94005952a003c00b89ef150e008454180030aee171c0778a93019e02cc0588005118a0e4c01d803d15022a3470781f5058a1092010c5c7001e2a1c0778a93019e005c4f78233045e2a645408a89152a0e4c01e8a8d04262a1413b8a8f07f6213408381b2801f2a1c3b480211532029c0ed8a8f002e27bc02d8a91015e2a341bc8a8f00422a640ed80a700b62a440578a8d0652009c54d8409001e005c4f7805706d636b431d80ab05422a2c53f828301ae0192057c3990e7502ae5478021014e009c54d84091532076c007801713de2314117863b05362a045448a8b04ce098c25d8439073204f45468a7b06520acc0dd821c80b72a3c053802715361024007832d00b60dac32b8dc105420a6c1418255150a07cc120405b802e016a053ca8f15260fec00b89ef06fe03640ed800f00ae029c54282a115120a1c54581b304321b92053c73100d324342ec4039926e383c138400f801e2a0c01c8a9b09ea2a3a007c285001e04ec549400f89da22b4542854515362a3c00b89ef001e1d4454b4021804213b403440218042005c4f780630e89008600f801713de001439888c5046608d45418a81151235d470781f505820afc1fb82b9004210945468663151d028e699822680d3005c4f78233046a2a0c4558a80802f01a4543801700722a6a034c0e7150d005e00b8a9900d213bc547406980d22a4c5478409002e2a641cd8a8d06ee0ca41b5865d0b7e028c54180a7150e170453d82b30c4a2a2a053c0e9002e2a644588231150a2a1c540828304b9028e05388ad150e22ac05140a78a6e005c39985028147005c54c806915260e6c5408a8f08122a341bb832906d6195c6e080e9003e1cc45428a8703e235d4142840d15220a7412a824080d3005c034407f87f606bc1bd807f00160b7a00bc017150d01fe1bd807e802f19ec53f8017014602ac54d40a3814e2a4c33d8a7f0e62028c547815b152102ae3258a8d0cf629fc00b8a8f014e2a4c54a838707fe036433d8a7f0b8229ec0d7815b06520da42328a9108261c6a053c0af150d028e20a82890dcd01fe0d7836880d3154454c400392be03bc5498a8905620afc15d8a7b00062a2a01dc03b19ee29fc0758a8680cb2a140d886e4804f3844543402194f601940138a8f070a029c051806900420db403184f3150501a632d8d1902520ac430a402783de27ba010c731019e0364549801f150e01fc54d80cd151e1034010832d152100861c28860801b03bc03f400980122434543400980121cc4543828904c9002603e8a9108022a3a002c731004e00840178a8f021a29f400283f70812101c20083fb15362a5c5488a9308ee0f0441f842905122a1a002c009152e0034055810d14fa2a3c0978a7b000a03cc01080270e622a1c0958a9300d229fc0d7815d13de1b9c2098a9100ea2192034c00d1a022a1a006c06915062a3c0978a7b000a05a40848a9b09ea003411f8a8a82d3032c0348a8300122a5c547812f14f603cc05180d915262a1c0df82890506048c54d8a850bea13d43a5410980d22a0c0978a7b000a03cc14a828f15162a140dd82b3052d01a60348285150d01a60848a8f025e29ec079802d0e6627bc1bf806909da0db432d8d19044a0ac447a85f08213002454b80ab025e29ec01080270e622a4c122840f14fe03340d780e913de002454b810d14fa2a3c0978a7b000a03cc432884d00ea0de45488a8d08ee33d2055c021004e1cc406780d9019a103c5494009805a002454180ab052219c40048a8301560a440978a7b037a043453e800501e604246ce8073150a0bac4854109805a05a2055c009150600b40558109150e0a140b4c27b09da089a084ca8b02d22a3c079812f14f602ac4a685f71c6236840048a83037a043453e810900b200140168d9d0dca002c542836f051613b4358822c82d32a3c079812f14f602ac4a685f71c6236840048a83037a016400281691b3a1b943904169821a29f408588c5150e0a1467784ed04f502ae0048a83056204bc24c810d14fa042c0168597045100260978a7b00120acc0b98a8a80132a1c54780ab153613d40b4812f14f606f400280f304f600246ce4173950e2a3c0558a9b09ea05a4398894e82d304bc53d80f305060a1c5428a8b056605a44a640ab950e04bc53d81bd000a03cc14480ab10ca043453e802f005a01cc03a8a85152210541298173135d04360978155021a32c213dca8f025e29ec0798021004e1cc406780d9019a2a4c207840d152e12d4548423f850e2a1a0dfc12f14f600840138731037d07be54382850e8906fe31080ef151635d41598a8282d3358c4584107857a00d2055c021004e1cc406780d9019a10445494069805a089a002c06904ea00b41128069000a2a6c14085f0800b01a413a80f3005a02ac2088417082a2a4c5478a97152205a411682b10c4e001453d894d1a3631ba002c02d00d209d40b4822d118a040c08382cb058e2a2c481800482d3) (ReplayFast.packedGroup 6 0x1fe03f80fd01e6050421f81af08720ac41b881f5008e048c6d086110112336c5e484af0c3606b40bf8b0101ba026c1a68214811303cc0d782b1024617dc71880db01fa07d41fd876f115a2154114407f80be07d43cd843f08720ac40a0839b06e2011c1ff80bd114213b403f8cd519be1004052407f811201b403c8145087e10e4158814101b601fc6484089817a228427680bb00ee01ec03c843f08720ac40a0839b06e202b40528cd5011209544aa40a586da196c68c8304811302946228b01199e2f2413c83cf030632ac0b1808880ff06bc1fd807f1b3a03e45e74407880e31a221fc137028a2dca21cc1f500be256409b842599d21d8a203cc7100fe31d20a0c141028a2f8a1ffc8e704290fde4a883e7808e058215ac13b01960ad21ccc3eb0ccd0136026821486ef146468e436f80c600cc11382250896230a054c41510b2240422580a886d310541e14323816a032421c4005800a01aa181c5730a390ade18a82ad05e10ad60778438853b07342098d41005e35620b4c0970a6626e2095c9fd0ad21aa207bc5a30b3a0da414b87d90b3a168c17c82fd06460da414b816901ee0ddc2ce812b0f9a0a743218325063e076418187c2853b239414e88050f86057c15b429d83b20c9432286490bf6177c15a882f06de108c14e84b0856b1f1415a881686df1fa40af836e86ef0be417e877f06461e241b4859d02561df4181862b05690dbe3c081d90f961f5c1cc87bc86d305a407b82fd05f2168c1b7878d0fc620540ec83690cfe12c421184210fe21fdc307880286d31f543c687e3102a07642f98369021e1aac401436f82d203dc406849b10290c8e1bb82f90faa0dbc07b880d02be1f8c0b4881503b20f9c318832287cf1f5418487e286ef15dc17c859d06ee161428987d086ef16741bb87df07bb144c689437785fa05a41b7859d06ee057c2bb85850a260af41cc812b0f890e6618185c5056d0dde07b859d1a26144c403436f8b3a0bf43c68d130a261e1a1b2c39b19690cb6072817c86430b6c0a6429d8ff6126c3fc416982d20cb4190836506de16742d1816901ee0bf4406878d02be37e431a85e30b7a1adc1b4829d12210dbe17c81690fa90c8619081690f910cb6087875f100505a647985a30b3a05a424c832c82d323cc2b985a302d20d9448b87bf064324bc2ce832086d704cc2bd8cb086d32034698878c86cb16742d187d90fc60a5e21e8296865b119409e84c28657251c59643218256200a172c133059715ec16542e196b6118a165c46318ce0a4412e41678596059a16fc13d08c90b2e184830d0f210b1e49782da857310f422f429d83ae30e207bc2f901ee0bf43428653093e119207bc2f905fa0a7415c857b058e2054418831508d21e343f187c903b208c407b89348573168c22182b908fa0a7417e82c70fc62054497878d0f92126411842c7853a200a15cc2f905fa194c49042b786060b8214ec2fd05f20a742b984430d0a127c15c429d8b3a168c17c82fd053a1f342ce85a3053a1e0c3ec87fb0612076419086430c82239435685ad056e2f02162c56b05522cb215ec80f0f0e07643ef42bb825e250a15cc65308c10ade24c89ca853f199c0f0429d88860a5e2b986ab02ba120a147c5610ace15b439e428b861a16b20eec117023a00ca0d6c1ad03b907c624681f080ff036c03f4019805a00620c8c4910321078e03b81e2850310341ee427f80de32fa0e4c43d170507060e48d5a8373156c2b185050a89006600c8a60832316740c84135854e27c2088c49d122503de21e8d2d026a09fc1408b4508aa254c13d8af701ee2efc0e0811118ad03de0dc80f68503050c640427f893226fc49f4135893204d42324165842208540fb8c14826b34b421e8131027a04d422a893f0f16254c4c781650f522ed45a0818515d209ee06f866682cb04f4098898f176a12a409e813518fe06e4076866715d22d0407bc1650bd203da13bc43d1a5a2e040bb426781be146a132c0511a5d077606981dc845308a411382b104ea3672131c37706c909762af895680af015c23f838306f60dd4529405780ae09741c7838714b5097665d8393149d015e02b8cbc84830a4411541f383e6208211fc09d045b14cc47e41f38ae620040f9858b11521f844c6822d103a144c40c422d922a1f820f9c7e105b21f1c4c6822d03e6204c24c849b1016110c18f86450c8217ec35686d7103a15dc15b812108c108e604580f084630764033422f823a0d4422a422d922e1f1a10ec221040d07ce41081f30b0e1f1a0f9c1f30932245c3f042198a7a1a7448c41f383e616bc41042138aee10f422e41f383e607c440041f3891a20020f8c75f087a258202bc05719a107be28b8d0c83b71fbc3eb86b30f7906fe29d853d112106f6244852f07760d1c1f941bb89a6094a082c105055d06ce21f875f093e18f42e7845f026a13020b9c50f085905a621e86ab02bb04e4231415b8bfe109a095c2d9090504a629d868c821b00b40188ab90d2a0d8a084c1a50096068a083c0b1017607aa06cc4a108c902be07e81768157012c4e6409b8096026a053cbd1142208bc5ea4099813230c4604822f14f1026611c8a25046a2fda032c59b07e9016e27b855480af11fc1c58a5c807b14cc21a403b8756215c23740358a6213a2013c55d0abe1a7a010c5330139005e1f980e30131))) (q (ReplayFast.packedGroup 6 0x33648d8219001d022e04580cc85cf1eec1a540ad91aa02b2086c0290219060e1698182855b1b44156412389a6048a093c48b024d009e28c8026803300bc00c42d3899a0b4a052c0710149042e173810a845302c4114434b89260d2a086c01b02190d7e2b989da847b1dac11e42d78ade0b5c226835e86db0d3c28343698b3216741354345826e1192196c15301f60542195c5cf07450b2e165826a865314ec0f9430f83ba1aaa182c2610a010b4e1a389ec850b22b414242b7856e237a05dc59f0175098e2988262850b089c142826a85a302dc0658436859b1f3c18487dc81ff03fc0a742cb939e09ba162c01f0a1613ac272835b047509362b5824d09c90b060a7832d02990ade01b83a2855b1e2c15687a0856315bc2ca8452809b09ac026826e855b0d0c0ee42a9884221da0f8c49903e10a8624784c885270bf4147c097092e0692033c49b00cd083e1078833041e0c344254279914609420acc15904f20f3c1e68aea84f3321c1e98aec82b32bbc64a83d11911050617e8140815305641354015802a02a2044c0150111036e00a80da84cb005413241dd802a077213ac015056d098e00a832a821b00540864261802a0ec2122c01509a1003600a800c847b005452c423b802a1a22114c0150881088e00a8c6283cb00540f24219802a2e220ebc0150851070e00a8b34836b00541ea41af802a0ab20d6c0151469060e00a8694830300544734173802a222a0b0c0150489051e00a8620819b00540664033802a00ca0a0c533012e09c2096cccd198611ac5e3412785f61ca2056c0150e2e1a8c12480ac810703ac041412384422622090c0ef1ae9044611d81870479031629c8554818711a41e040c18a6212ea030c53903e5005600a806105b21c22059c2fd012e14cc139406385fa14c4080406180c2119424c86ef122e044200ac70900c6018400a825d05a6278416640158182005468e8517018603142a680b305420304591871e8183044406180c1063602cc150830b188d0446088889917da24aa088c73f113212643a788370b5e1a5c28582190e91042e146828e81f314641a785850b32166c41340f382e616cc2aa40db8b1e216c4c140a981fe1134132405f899e07d4272405d80ba06140c18b2880bb000c0c08ac0808f03dc139403783ea011c01b800500d602c402f805d008e00dc0fa8133000902960378075155901fe239841316b5010e17c82ee806f07d40218227017a256401b8121008e017c02ec57b08c6250c2b2856d0fce25fa021c1f5008e361c0544037806e07d402e8043014a07d4023805f12b2089c0968215017a1a2465c404380ba00dc0fa80db12b22d64021814501e5010e02e80db03ea174c5b78b13006e036c0fa85d310b20dc45b3804316d201fc19486570a7e0d02079cc3b1971036e02e80a88113077422a405d81122564099808903ea03cc113827510b22d6445685d3073e00dc1b880f916d601745b48b6516262d845b38c5101b606c4021807306520c3c32740f9811207d42e98b63028e2d72079c1f50112089c4ac8137028a0b2a044c0470111035613780bb8b321322056c44b089200ca054c03703ea02960238215099632e2044c1f51b0d01fe5b88b6904c62d9a01bc39d006e007c0fa805f00fe25641138b5915be032c4478bad014901fe02381f500be0e7401b801f00fe022405483e711ce13ec51485650ec502a60fa89510429017602c805d16d1022603f81f5073a017c212407f873a00dc00f81f5008e017c044822512b20a4c03f81608113085409688e6806f02241d4803716de0a4c09989648113011c0fa805f01120fdc1138b59017a032c5d68215014b136455e408983ea2564023821500ff13643ae403780fe0e6c1b881f5011200dc70782251a9a256414980a517e2051c64840a589da02940568b3f19e22fac0a38c82814b2d4c6598ce719e21024392403780fe0e6c1b8804703ea017c158803716a633544f18cff042a17dc1a284e1069a38c46378cdf00fa2e2416280a912a225b4113403785620dc40fa804700be00dc2e98227017a032c10a8345069a239c1e180f318d2049c2fb8e3118de31b201bc37109da00dc05280ad8bee38c467e40a587ee13ec158807f008e07d402f84a7042a33fc47680bb164100de1fb84fb044613b4158808900fe0dc402381f500be27545f88cdb169e03940a38215068a13841a680ad01762f2405281b5094e17dc7188ccf07f200da052c07d082a0f04162836e806f03d466d805f199e029466e8417164e071c335803701aa2c0205dc34500f2239c0858840815b0d341a289d50af2048403d8369058a239c4208ccf05a2042c1fc861f17922dfc66e80a588d612a4088408980fe0e6c1b881af015a02ec1588089115a13b405281c30bee3684718861101f2336c30d817f030e2c041308dba81f313b467e40a5969e0fec052408981f207541b8839b015a02ec07c88a107ee13b415880db035e075c090807f008e017c1f38345069a05346c28b3f01ea070c2fb8e31006e022420a858d078100de67e8c451956333c1fc803681f30e6c13a8285080d02ee0fa8e0f044a09d420340ad873602b47078c70815b0e6c1b88cd500fe2d4c49e85f71c6231bc66f89e303ae0484023805f011307d45c482a9042a053426c834d058215bc22589fa80ff0e6c03f81451931) (q (ReplayFast.packedGroup 6 0x30bc2798cd6817b32a41e940b18ae602c40978cb08163344c2c885990ae6347441b80f900be02f401b8d85074602c40c08465057e298a05ec4eb158613941a980bc81f320dc2b980f91a2616640a0894308c6138c221834d0fe5050668e813f1a2616442cc85731a3a20dc0588465027a04e441b85731a2616642c8814101630e8c1a9834d074a103c21b80b104e2060411d84591a2a13920a0c3a507460d341a98d130b3a16644ca836708ca13940a0856d08861e6400489930c1a0e9441b83a3069a0b4468983530f3200242298d1d05b204c418e84d482830ec4131413b816e0a24681412585d62e1201ec3e9007a1e6208ac5430bd5040e23489ae81a326fc2604063830e18b449e40358aea2802006c2fd012e040c423828f01fa0034116802b050a12d45cb8895018e03241fb825309a10036081884705fa0a3c07e8079012e05fc1e58255022a00d40a088e9041a082c291823b019a38ec121832705a60d1c0de813b0242003469f83ef0a120c4403182b506e2146416d881f076e287c068833f0b962baa031c591006a23a40a0824305fa040c14780791c76083442380fd0416033409081150476148c006850905a60f340318520806b04542c88103108e0bf414780fd00f2025c01a8523068e06f432888fb05da265c43340358206211c17e828f01fa01e4059816f155608ec01a834700660924092416f81660a0c17e8103051e04542c8817104021cf208ac5910206211c17e828f01fa01e42af85610aba24e408a8183006a15f41a682450a41049671d8d3e822b0454081884705fa0a3c07e8079012e148c1a381bd0ca204944cb8d3e824b040c42382fd051e03f403c852305a615f404b81bd022a05ac0eb85b0822b157449c85610206211c17e828f01fa01e404b814111d2082c2918e3b019a06f409d84e71a7d040e04b849705fa14c40ef81031252246c4668515068e04540d3836f0416148c0b6816f052a26ac0658d0111d10456298810312360d1c24b8515022a0ed2081c1e7040a04941d7812503ce08144a381030985081624b84fe8207049404b849705fa14c408a81a7020605b40b7834b02d20d3416081e7092e13fc04b82fd0a62050c0d3836f0a460e6c0b7816d02d20d344c582b50196081447443af86de0e6e04b849705fa137c2918be902d104960f38097092e0bf401782d3068e13340de8651006a10341f78125075e0e6c2d843b79486172c57841258b1e26840a18124873714644c5839b06dd0ed6291836e852b12740de83ce836b163c4cb8d40801f06d4007420f880e13e41c983831949007600e853f041e163c27e801d005e00c410c83bf076e0dd41e4420f803a14fc2c78031052a21cc10742958b1e152414a820f841e0ed22a4c5630ab6004428488808a7f163c022806b017203a46a783f685ff15c450341d7848e092455581d7019906660cc82fe8a6f21bc184885e8a4b310c3eb4523841a082c01942f7835e0bda082c1f90209135626a823398b628ac1198c1680cb1664032427188c611942218d1e80d316742cc829b1c7601a4138451b813a093a28ac07700fa0fc2281c43d06920d6c06d44fd862a010227dc45908b63452174c2e910cd0a1e422828710d513e6523837b149113de47d83c089cf0a1c02144d58222059a269c52f19d910962ba842489a304ec4744017802e10c2209c4130949020e138808304e5017602e8b8700ba22e458e44c3928e00cc1068182897b14c4267820b09d112ee68a8460873b0d541ce425784ae30d225ac4970a5e1f4a1d7c497075d12ce2a281bf18f112c66338462894f23ec1e34461914610aa137c07b00ee09ba0a7c461029d1286124802286c701241b14093892e024c4b8449d936634fa247c03112ed086e10d881688ff03dc17f404b80960d2a23ec6550cce0e8222fc0e908690876269821c804f009c07c42b78a2a0ada114c49304510f4629e88d6850b0bf41e8421f843e0a12025c04b08bd022621e8088854f047c0a9421d854e08720a6c133029911de28a84e688e7107c3f287ea88c3055c072814c843f22b410f80a888bf10ac04d80b704a511765f38c06840304ec23c800e817b080411d80bd044d115603d8077016202f4365445385a204ea14cc6e9145d099e32a8267029505de14c8176874f345426a4169892e05a2001caa91632000a0e9c9a703a611f210bc217074d11364418879075621f2225c68106370bbc18d844585de072c69043e387c614d21f9c3f5137a0fca220c0cb136910fe222891e887314ec44443398abe157419c442b9a1609aa214c83506120c2c41243ff910a0ffa212c5af0b1110266568c410a4a32da203ccaf14960dfc65343f78b2a16342c98041175a0fda200c46b14cd0f9653984b30cbe0f92088c11112110ffe43c842110fd0fe64fd80411b0235444e743e787ce323c3028a4081af306c4988c0281a3034406b8ab68293137c0a443f787ea175a14ac2951bcd0f9625983e487cf0f9c51f837b14790f9e1c185cc87ab032c6e643d39926308c2798c9c87a316342458932879f05bc01943cd885626921d8c07b00ee232213dc65504f62d321cfc07b00ee09c20d9c1b30a0d046e08d82f917c20e7c0ee43a985f20e7e15582491a420a64057439d8a5e148c59240878996021a1cdc4df12350dbe059808302810d2e13889ad04e5) (ReplayFast.packedGroup 6 0x1cdc31985bb0a561d5a0b2c09702ca10840b9c3090e5505960388073174e097c5d84161850222ea056c48b00da02b400c8337093202f422489e102c21d04044874c82c301d403981610eae1c64185896e82c319f4044866912f21c8a03fc48b02be024404b807500e61d1c0b08165015a0cdc3b6807f0a7614ac4f085bb0e3a1ad433241658e8e01c403a807302c9058603880751239057e038807500e6057c0b881610e8e05963b687cf0a56232c39b416182e2025c08d403b80e21d543b6803b0ec1057e3d28097015e05660ac80890ecd056603880750d1e19d42db867c82a307042b9866108ce13dc0648926828f0d7c1e3411b815e0366038807500de01cc33b86691ba6022439c87370e9902be038807500e61d043ab852b08da1a4c3a985e302e21cdc395404181b20bf402080ae8183265c4d58d3e808301d403780730b1e1634487804111a6030446d4041921e22542c6858f012e046c09282530082032c2eb411b921e342403a807311f225ec317829d130103662d7807500de01cc06c890f1bfa234c4bd8dfb0c320a7426240d98e0e040406c86fa82172cc436c40f78e4e245c38740d983220bec24885af0d56141c0cc819b032e132467a80a481ab18cc0d0825a818326ac0da40af8e0e0402055c179121d026e3d38632811301d403780730d4a19da025c75f01b2034406c892f10362524283804b036627ec06a834903921d7c69680f7087a123405580c119920ae404480af0272267c04d881f035a079c10040d9891a206c07b892f1292141c02581b313f6035449983490a6207243af8d2d0932128c67d84b9015e03dc085809b035a20c406c89bb136e0dec4d8410b80ee195413a81ad1062083c06cc85f10f221f43d1888302be00ea06ac58f09f9026e07b844113a2073c21a817310d20352044c13701d2036421a407b9c6609ca025c09b0c1e03dc21e8d2d045e01ec31c86af0f42167c085811b04de056404484bd075205440a3804a82a305440b241598b3e03dc142848f04e605460ce826b08f9046e08d860f00f6141c229411b887a08bc3078d2d1a0a01ec35787a1021618e42cd892f0742051409b84830ec6118c2b083390236207c418815903ad042e2d588ef068a0e8203dc34f028e10f4696860f00f6042c1a7822f013603dc451842b0b32167c14b881a828f15cc40d407b82160d0c03d8455061d01ee085807b068610f41178d2d0c1e03dc2cf844f08560a240a3859f0696094c05b8398828f04bc07b843d045e34b4307842b125e06b412382670de609cc68083208217026c1a7843d045e185c2b9834f103502f601981af18d501ee696860f125e073c05e807b07aa078203dc343039e02f40858d2d0c1e24bc0a8807b028d05460e783431a5a183c49781dd0492051e4e88869053d042e21e822f1a5a183c49780f70d56167c1cf842b0cde042c146831d04922f9401940bd839e0d0c1a7843d045e34b404d892f017a15dc3b182131a2a04bc15680331a2e1aec25281510ebd02f60e7892f028e02f43af878b050d02f61a7843d045e34b449780bd062a05461d48214817b045c05e8343069e026c21e86d1060609920a3c0bd069e27cc28e40bd839e0d3c21e822f1a5a183c49780f7017a1aac3c5859f028e11944c982150c6e07dc6a788450595051e3c5875f039e10f41178d2d125e03dc25283d5042a25740bb40bd828e34746a48151026e119413480bc82a30d3c46081470c1e0e94195822d08ca05440b084b705a108b61a7843d045e08544608117039e0d0c04d892f01ee13ec1164147887a0a3c09c8893028d0a3e0e78343069e10f41178d2d125e03dc3af878b050e11944c988b704e90a1e22084a4828f0d0c1a7809b087a0e9c2b9822f028a04e41d288b708ca051c44784b2845b09dc13a41e19a9e2114333817303c1026e307892f01ee10f42c785930ab6158c2b3858d0b2a0ac431c89fb00820f546a88d2d045a026c0e78974845b16344fd80410b1e0a1c116428981ee1aac357859f06a20e7c019404b8096006c23041079166041a142c4cd146509ae06e83a082ff128404e417783f207dc0bb8d24813302644af817e84c724dc4af826a84bb110c2054255888e27aa122c423055108de6688ce309ea30aa100c537040103ce28780f2810716640418008836b16340da414d85b205320e5c1cb05d108b62c683f8829301540a4413b856e11da00ec58d003a3062058c6ab0b36344a02dc80f102a02c4116881103e620542898571099614ec02d87f50dfe1fac23984310a2231c46738e3b048604ec2a5405b80b608b440885110fd62364407405b8fba016c3e182358df207ca02dc1f30a7603143ee855500b61a6418082cd1abe0be415282ef046e14a2116c50f102a1fec40780270fd608b435a85c307a225243fa422d923212644f940c5865207cc40a829b045a204428780c50d3617fc21387c305b225a2116c80f102a08b428880b10fd508b640788150a260a6c4cc40b18a3202c2106c48d052d056e2a9815b0d3508162a0842d0b721992100c883089a149a0f3c831190231ec1c18a3883af221c4388541140906f616480a282130be41398369012a0924019403d834a0424071803c830311e420540f38a7203ca0bfcc79146e08d4602416f93ae04cc12e40bd903e02f44ad4141985a339c27a8cd481f3)))) (q (q (ReplayFast.packedGroup 6 0x2043d940078ab6158c0dc8501037e0042000c6f500021b5438580070016082437887070e022b0c3598704801701bc03982590342191c003878f0de1001e00380010e1601bc039825b0c5216f40c585870189001e00786b88003002c02d870b0b5e001c038807500e600bc34885dd006a000429680070ec9000600380190e1616bc01786910bb61a4c2f185e1001e02ac038807300761d0c39b80010e5e1d4c17c84d2807700bc34885dd00e201d4238402f8e1616bc003807500e600bc295803580e201d43b3846f03e21d6a017c07500e600bc2958770805f19e42f1870b0b5e01c4039853112c61d3439b87390d0612343ad40198016003c364870b0b5e003c10686c28017003c00c86cf001e001c00586c48033001c03880750032062c30186730d1e1bf200cc0070e861d34005c07508d9001e003800f00ea01cc00580190d9e026c017401980e201d403986f50316181c30185bb1ba614ac39b87388017001c00c800a805f003c03880730d7a1cdc35f40198dea01d4039852b0b761ad434985e30e1601c439b892d0f9e161c387400b8e161e543b640078e16003c05582f9003200bc01a80070eda121438389a2800f0be4385800f015601d4039852b0d261a442dd85e10bb61ad4496803b00021b242d7848512661b32000c00b000e0004038807500de0f641eb818d083e0d0408a811280771c2c3aa85870e3100d601d8089006a1b0201dc6cf0eae062c336867c806b01d4039818b0f4e181a017c0190e9a1d0438580890f2a1d1a00cc6f50886006424c870b0912003c05582f90a66268c007807500e600bc094852a80331c2c244800f01560be429989a31392106400c802f8d9e1db40ec818b0b7a1924192401987761c2c244800f01560be429989a300ea01cc295896f0a76357c1808699047a00642998095005e0fd41ac87fc805f106c2ab4019812a14cc24482e708ae0d5c11483f2801f1c2c020800f013a00bc2ba8019001e01d4039803506020b6461e8481059e080c1258c4a806b01c403a803505b22eda01ac07500e600d470689a9186d00d603a82d918f900be00c800f00ea01bc0398315005e00d4387830b187e2bcc62a82831c4500d60078019005e01c403780730e6e18cc0d0803504b600ea01ac49900e201cc39b86350bba18cc0d080750e5a1b8c3478b370dbd00be03880750e4e1d1c389830d1bf218d42f185dd0d6e1a3c2d68bbb0e8500660388019093200d401787270e2637e4491828a805f003c00c8499006a00ec01780f6807701c4039810a806b003c37a86d5001e00ec2408019107e01c40298643063e0c0416c8035175e080c125405380de01cc2fc825a80771bd400c883f00e201cc01d8053062a1c3c1858ba480a701c403982d9174500ee24c807100e62cc2017c309005d0066007807100e6006436e86d90e6e18cc2dd807500e614ac375401980ea01bc039801904b6188c2da82a30e71006600c802f80e201cc1718633034201bc12d4019805e0064029806d007606540c7814c80db014c093803a80a70c2c71c403b8e260c24387402f8032003c6fe80c108f215cc13c4019801e006428d8251019600c444e4019801e01c4037807304fe2eac1408ba7175212a43a387cf0dc6035439b400f8032003c03f802f014a070401d8464805f003c00c802f0196032420a831900a6020a017c03b001e006403f806d04fe024404988e91c7600ba049c07300de09fc4698150805f34fc01780fd1a02211c1e04091818e1272041c07f04fe01bc03988d3001e00640418e0d062a072c4748575094d020e03f803b023501b6007801911e201b43458053818200ec03f807100de014a036c00f0032265a029cab3156a169c553403b803201fc2b9803b019207340e381d1014a0a4c170403b8032003c03f84130ae601d403788db014a34fc4338475005a15bc252806f00ea01cc56c80cb082e06ec0488704801f006403f803b001e01b4209805280db05ac0ef829280a701fc01d82fd092e014c14981a700e201bc0a18aa480a700ec03f805305d623a4093886880a712840b6807f003200ec17e823f004201b448d80cd0126014c041406d801e0f6c1af8168801f0084036807500de01cc4668ad9014a0924123816b024a37dc0078af3161233e404b403b80fe01bc03a8147014a05ac00c80ad0932129401d840f015e108458140ad828e01d4037807f00e62b6412480a505da163c17e806d015a0364111811903520b7c57640d9932a10fa056c14700ea01bc03f8b0700e62b6412480a5024a2bcc00c8193015a036455f4147803223bc0a3412780de01cc16c8ad4823701bc0398add15b6169c56b40d980e201d403780730b4e2c242088b03095a1d84296876c815b01fc0378075014a01cc56c82eb15e605ac00c806f00ea01cc56c88eb094a2c2404bc5a7160d024632c822715a1006603f82fd00da01c40378073091602440b88127014a06945518249048e025c00c81e502320ef468b409789160bf40b881a507720792048cd2d012200343fe40919a5a122c03f82fd00e201bc03986f50ff6024455181c5154e03640b940919a5a046c3fd407f80fe025c3d2807502b21d4c236875680ff057c245807f02c2122c048809700e201d403980ad0dea05940bb8bcb174e2ef4146868b03a603244e9417780e201d403984210e56) (q (ReplayFast.packedGroup 6 0x564028404b809601345238147194d013609381651495012e6518a4502be327a020c25d05e1009e005804111fa10c200fccd319c2057c535401d9482322c0b28c8e802b01340fa83688023044417985c902920594001400b9006001e00a881b004e0054003875f0e2210c41ff801d0d561abc2cf80fd06b60d2400584e5009607cc08982bb19be08ec1d587588017007c00386af06920d6c35580fd0b2a34b400e8015004e1d7c38883ff086224bc005820b009e04c40978ceb00220864028cbcd19ca11ac66f404f85b6053a005c01f000e1abc696801d002a009c3af871107fe10c4027800b1619007e00f80070d5616542cf801d004e0054049881f049a021a00fc01f000e1abc1a48027002a10f42918093025e1d8c40f404b800e1aac2cf801d09ca0aec162403394062d4c0a68b48803b001c3558015000e1254388892f0d5e1e3413d8015000e1d7c013871108620ffc00e84950d5e135c019804b00a2207c2bb85030ca6053a028c015004e0cca025c015058d00ce003892f002a1d7c013871107fe10c416d8aef177206145a1401d892a168c03c80770da6041c02e401189f6345c08a4007802201440338027002a10f44a481170c720cec1a480070416148c10c8079003e1d640f98089012205ea003c43d002a009c033801100a234b44a4863909c2137c497896b049a001c0be853f016e02e44e2854d103e06fc049800b1621001e00880670c72137c270843d002a009c6968949049a387c4b58007138a207c049800b13f22c3c0af8b008023009c00a839d002a34b40088027003a141c0258349009e00cc15c840f01fe117c06181f30fee02043d94033802a009c0bc8015003a141c696804b009e036200ec0150022009c00e81bf0a8a01d200ec43d0ec5004669680670022133c019401180ce007431c83490262047409b812b0b1e03ec0138015087a026403c81af01b6271422d82770786004420a81bf01a20ffc66b8a6f02be338a04cc01503e6019c00e86390692047409b812b01f6009c21e80330052216c05e845b009e02bc08980990fee02063c683ab01022c144fb815f15f5026600a87b2806718e41a480150e1a0c3a00ec92f004e005421e80c906aa00cc09b801d138a14840df85450131007618b801c806703241ad892f0d7603ec1a48033002a04dc09c81ff10620c5422e40c98c72019e033844f0926123401381370862015a033c015004e250c227859f09c610f43b1852080c300b41558d2503ee11146754027804e0db40304027804e15dc030834f0275018600a881a804f005440f860f125e03dc3e4850f00c2056a00ac027087a1d7c35580fd0ffe005449787df101e1f1415e8066816329942358a6a814332bc11b840480e32f0c36d815f01a9009e21e8573004e05744794027887a043c49780151a561f7c40787870f8a01c411881550932126c05740158ae6009c1ee8513099616642c8859d0162005427283b10d8d009e21e8d2b129215cc01386390d562cac1a4811708c604e42418d1d0b3216442ce84df031a009c4978639087a1aac2b984630272120c68e859118e6137c09b829b10e9009e21e8d2b1292009c2b9892f0b3e166c2ca85a3091a03f42418d13086203240c5835b0692137c22788a5025e04c409f8ceb031a02840c780f303e5063e01285c902360172079c29b0efa10c40798991048a1eaa0c6c39f097600ca0c5c59b0ae6120c21e815d0d5d03de07b805a811701dc04541898a7a1eba0bdc26d0d4225ca0bcc0910fed05de53a8401141d05b60b68bef17e6053450a416d82ee05840b68a1682ef284c0a88bf082e70efc0b683c4818b15ec062400f867a003a0b8c373001d05b61be800e82d71074007416986f6003a0b2c379001d05861bf800e82bf0e0c00741598716003a0a8c395001d05361c2800e828f0e3c00741438702003a0a0c389001d04a61c8800e824f0dd40074125871a003a08dc393001d04661cb800e822b11a4252411388d20f1a085c4691a7d0416234817a811311ec044410188f2022207fc49f011103f6243808881f3121404440d38886022201ec5a10079018e069806280231034008405981f20902000c059000100f62cf803c81f30a440de40f788421fda06cc00b11b903565ff825715c103360228046819304f445240738a7a01ca062c58f054a15ba009c0b90b1e004a060c3e5001d02be4a08088815b1e5404440ab941611ac528405780ae0e8400740a58912022204dc56f1a2a06bc157810501fd02264928088812f0a6c4c240938a1a003a048c41f001d02263ed8089101a16bc2c387c1100e0f7435988088113022411a87da81131f043c2880d00b61f6c0ec83250c8e201c3fc85c3004e003c2a7855881070e1c007407f87ce003a039c53b111901c64b389c7031101062488040801f01c449787ed001e21ec3f880710a262b7a007c4ed03b6003c0394075886201bc4f2407389da151444080728033163c00c809c80e70a6c4ce40418b1e0102007c7d70a7a245429282f9054a003a038c1f30f7a1be43eb406f8fca016a029c053028101b619682a680a703e427884ef184d003e00781f280830bec4d1401598a6077426784e3002a1392009cd4707ed0006000801280770004183403580022172017c95904c5006617d8100802327041e1400f8a1e16a2005c7f70f1a) (ReplayFast.packedGroup 6 0x29201ec0b90062040c00d80030022003402b801f03ee00a442d80af020201ec17b401f897a006c014802d047602e405a85990b36167407b80d909d20144692885b013a0602006c01b005200b4008802b0006013c0188ab909be136c006842f003e03ec084809d00d9007e016801b00062ae4006842f047e047c00884df005208ec0158031035e02e400b804f016e054c0a580f301fe216c1158459040e016c0d580a701ae0a640af84ab087229da006c011157200ac001804f005a006c078800d05ea0fac088806d01e6216c0a5845900b6034c24d801e8057004400180ef01c2015c00380bf09be136c14d82f913cd008608d8169147900460608011000e2ae2008c093005a004400d80030a5e251c014823b016e002c0c18031035e1674030844b01a60312008c0550181000e01880b90006351c5ba80170182013c05a80b7005a00a400d800701a20224138810d017e03f427d81f503f207ec0fb8d150a46152c2ce80d30216028408f802101c6049414d82330022059a010c29b02da007c0928053095a085c1194003800603540108023826609c2010c0770007008405c8031002e000c02b84db0046006c01680b5016e0c4c5ba850b009e001c55c800d08fe01b40ba811f01f6169405283eb022a063c0b38789144e1eb43ce82050f250036006808d053603c2001c021002e02e405b801b005200b411d822b006202d41898b75009e03bc071800701a2000c2cd859d01f601b40d2810b01a6026c43a400381a2008401184310a5e00c405c80b5016e0c4c5ba804f005a043c015847f02ea000c1f085a4805700b405a80b9006203440118271021e04e4003843101c603bc05b831316ea013c0cf802b0216034c28d8d150852184c3d84023800e03dc0278023016a02dc189842f157210a4025402385422ae402b40218a3e005e00b81ff005200b400d8261017202dc2a5899a802f008c01e8533002e02f41088023007a14cc05b8021049e005c63b804d017a00a4016801b04c2013c10e8207008603c41f68056808702dc07183e300e2100c0254021804600f402685a10b2600a4016801b04c2032402780b5006206bc0d6856f008610bc0104043816a02ec010c02104b900f60268023002e02f40188029003600f40218534807b005c05e803100360d8401185990b3e013c05c8057086212fc03e8475007a00b400d8459015a052a03ec017017a00c400d8361009a012c011859f0b2604d4228842880f703fc4e8404d93a20324011859901fe02ba011c029005a006c13080c90062008c0e1804d01de01f404f856f00f627a203ec0230442006c018802903860b5203dc0b91bd9013603e80168047005c05e805500ae013400b80bd13a2012c011843a80e324dc4b28070804727442b68029005a006c13080b9016a02dc01884c7133624dc18d82f7004616742d181810c9a12fc028405f80be035c0938147145d017e5168c5d02be3182026c031003600a40168261019202e44e88b750ade06bc68a88a31a66005c05e8007017e015c02580ef01c6011c14c80d70806057c36d4017805200b400d80c9017202dc07e8591002e34cc2a58304802f02e405b80170a96048a00bc0c9005200b400d8261002e07f42824017819200a4016801b04c2141405c80b5019203f407b80d3022a001c2ce859900f6022c2cd80b70062006c02f8965017e02a408180170099000e4e8827100ae012c07181670272000a045c0b504b901ee02780c9005200b400d8261014203f407b859d0b3202d4069810b011603bc071807b0139022e05a802d0216032407e80f70b3a166406480b9016a02dc01680290036152c04e83050246022c01c8238814315b407e859d0b3616440d181a501c60234094404f814203b407280df0126001c2cd859900ae02fc0868ab900be013c1f840a183d2028407680e500ae001c05f84df01a209c409980e501d602dc115813d10e9007e00f80cb14be05a453840cb8236058466c40a181da039403ec057017a015600380be809f015c197805500fa137c26c804f000e0344040825507be03f410c85230b3a34540fc81f70536034c19a84650206032c07f82df0a8e0c6c09c8009020a063c0b3823280a7014c2a3831b014210140958119149104ae66a815f14d904a616b8056803314bc28f400b8032002a092cadf0015047617f800a822f1094005411386ee002a088ca310015043e241800a820f343400540ff85b2002a07ec585001503ee2c1800a81ef16bc00540f38b02002a06dc57f001503662be800a81ab15d400540d18ae6002a064c571001502f6289800a8163145c00540af8b12002a056c007023d02ae10d87c48127344c005403380662d4c5a88b4902be280c049864b1675026626f861c800b002c31f80b7009200141158513017d024e5a38b51024e2d22019c0930a162cec0db803281272d1c0928b508123261c0054089906e002a040cd1d001501ce0058d1d0016020428c81ef0a8a01cc64d4087843e00ba040cc8d192e050c0af8a3f024e3264644864b1899010e0d78249008501e63ec82350f7d01de2c3800a80eb02b4005406791e6002a001c00305e605942e44051943210c2027c17307650136026804f00a2019c09480b11419019e660846b178901460a881410155013e02781510282295a027ca6b0252331a026c177025a))) (q (q (ReplayFast.packedGroup 5 0x124039800104e204bc10c83f100dd00160408007000a026443a4005821e019c00982b500e60014121800e8027001c08987fc802302c4083400f81ce0ff40228068801b03441388d0708c900260048a3d028e3212004c12702be28ea002c02114820584647400380d6015a000c00101fe045c06a80228003000c07380e9009e003c5ee8001000603a4003800d004a003c0198187007e02dc05a804f01ba004c00480e7000a007c07a893d0bce17ba002cab907960062000c00301d2003c06e804f1582003416e8007004a00cc01680b50062006c01481af161602dc0098009153e24f42f78d83075a2abc0088afd024e2be41b184df000a08ec10380010cde2bd2007c0b7016a013c00180dd01d2004c0068007004a00240168031003600a40d7802b002e003c257805a801300c400d8029035e034409f80af0b3a002402088a30635009601680b5009e000c0748031003600a40d7802b023e27440bf4017804a000c074802713a2005a013c025001e00b405a804f000603a40068031003600a40d7802b0022001c06e80e7016e0d8c55c84df04760f2c00282070492027408f8b3d18ae2b945b68187010a19bc0b18bb2801f000c073804f001e2f7a012c04f0006039c012800f0006039c0278bde804b000c07380dd005a02d402780e9001a00c400d8029035e00ac180817f000e047c008802718ca05c40678c61000a0092013c08302d212bc013402b8222168c60e82f0804f0c04016801b02fe047c0d88027167206c40318ae0804f2ddc54e8b1515720f2c219402596da306c0d8827d0566009457f8b4b0ba205ac01d402587f600d2007c16917b5000600180dd01ce03a4571800301d200cc01f81b10006039c07481ed00320f2c55c801f01ea00040078c5e803f2df45bd812716f100661988b6a801b02d405b83130022001c00180e90062003405e83630852005e00b8ca7195e05c46514017804a32940938ca0801b000c00d8019027e0044079802d000e051400b80b5016e0c4c06e80e9009e02e401880290a9a147c11d82710542044405d80911572307407c84e9001a030c0fb8167003e0094652879f194100960418169193d007e65b84090311006608780178006004407d800701ce02d405b83130852311a008c081000604fc04980f701b609c2006c02505e605a402e4003800e004400b851f0056004400b80b7005a00a400d823b001a015c00184e9003210c403b822b00bd000e0018011001a015c00f84dd004e00f40218031003600a400181f7005a02d417b8ceb00e9010e03b89d0807b02e4006805700221374001801f004e10c4021805101a200f2021c5a300c2) (ReplayFast.packedGroup 3 0x260048067001601cc099800c80170a6c6278169189100261728001021e16742cc8081001602c400481d5006e0332005c8a1010d002608785990b3a0ec400180010012090c090807e80130024003810f0b3200042ce80810132021c08e835d0006019c02380b3011e02540f5806c800b22b414880590586352418c80d3010e34840058cea8007000c09880d1039e12c2001c0b5018e00040408067000e08ac112811d0162006c05f8323000500060b7800102260044055895a80030004002800980120072002c00100ce043c2cc80810b360d94039804500ca01ba000c10f0b361664033808101a20014022836502ae)) (q (ReplayFast.packedGroup 1 0x1e407f810f0b3216740008003000a24dc04b802f023a005412181e3007100160018001021e16742c8859901a20dac17280090022028c2b680050d4d) (ReplayFast.packedGroup 0 0xe))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok23617 : (runProg 6 (evenMask 217) (s23617,get4 s23617 0) p23617).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H3_R1_H1_R1.H2 := by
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
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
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
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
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
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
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
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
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
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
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
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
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
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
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
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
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
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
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
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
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
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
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
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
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
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2685 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2934 := (m.upC 56 0 [57, 60] (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2937 := (m.upC 56 0 [57, 24] (by decide))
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
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3102 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3104 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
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
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4198 := (m.poolC true [21, 28] [2] 1 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4202 := (m.poolC true [21, 31] [2] 1 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4238 := (m.poolC true [21, 52] [2] 1 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4327 := (m.poolC true [26, 37] [4] 0 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4355 := (m.poolC true [26, 52] [4] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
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
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5878 := (m.poolC false [5] [57, 60] 0 1 (by decide))
  have Z5898 := (m.poolC false [17] [57, 60] 0 1 (by decide))
  have Z5918 := (m.poolC false [30] [57, 60] 0 1 (by decide))
  have Z5930 := (m.poolC false [36] [57, 60] 0 1 (by decide))
  have Z5934 := (m.poolC false [39] [57, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [46] [57, 60] 0 1 (by decide))
  have Z5950 := (m.poolC false [54] [57, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5977 := (m.poolC false [3, 18] [57] 0 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6001 := (m.poolC false [3, 34] [57] 0 0 (by decide))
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
  have Z6049 := (m.poolC false [5, 18] [57] 0 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6081 := (m.poolC false [5, 39] [57] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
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
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6269 := (m.poolC false [12, 36] [57] 0 0 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6313 := (m.poolC false [15, 30] [57] 0 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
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
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6493 := (m.poolC false [23, 27] [57] 0 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6513 := (m.poolC false [23, 39] [57] 0 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6525 := (m.poolC false [23, 51] [57] 0 0 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6529 := (m.poolC false [23, 54] [57] 0 0 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6573 := (m.poolC false [30, 34] [57] 0 0 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6581 := (m.poolC false [30, 39] [57] 0 0 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6585 := (m.poolC false [30, 43] [57] 0 0 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6685 := (m.poolC false [39, 54] [57] 0 0 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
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
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 18, 23] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 18, 39] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 54] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 46] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  intro h20 h24 h28 h30 h46 h54 h56 h58 h63 h64 h76 h84 h90 h96 h99 h107 h108 h117 h120 h127
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := posOk (f:=f) (i:=58) ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mpr h58)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u43 := (R u107 Z2189 107)
  have u57 := Z2931
  have u121 := Z2932
  have u59 := (R u58 (R u57 Z2933 57) 58)
  have u61 := (R u58 (R u57 Z2934 57) 58)
  have u49 := (R u58 (R u57 Z2935 57) 58)
  have u41 := (R u58 (R u57 Z2936 57) 58)
  have u25 := (R u58 (R u57 Z2937 57) 58)
  have u122 := (R u58 Z2965 58)
  have u62 := Z3177
  have u126 := Z3178
  have u60 := (R u62 (R u58 (R u57 Z2966 57) 58) 62)
  have u50 := (R u62 (R u58 (R u57 Z2970 57) 58) 62)
  have u42 := (R u62 (R u58 (R u57 Z2971 57) 58) 62)
  have u26 := (R u62 (R u58 (R u57 Z2972 57) 58) 62)
  have good : Claims4 f s23617 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R (R (R Z5378 u26 26) u42 42) u90 90) u117 117),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u65 Z853 65),(R Z6741 u99 99),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u7 Z1990 7),(R Z7516 u24 24),(R u7 Z1990 7),(R u7 Z1990 7)⟩,Z3449⟩,⟨⟨Z267,(R Z5698 u117 117),Z267,Z267⟩,⟨(R u7 Z1149 7),Z6887,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2346,(R (R Z7737 u28 28) u108 108),Z2346,Z2346⟩,Z3762⟩,⟨⟨(R u65 Z422 65),(R Z6208 u99 99),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1553,(R Z7020 u99 99),Z1553,Z1553⟩,Z2661,(R (R (R Z4291 u26 26) u50 50) u90 90)⟩,⟨⟨Z653,Z6484,Z653,Z653⟩,⟨Z1826,Z7298,Z1826,Z1826⟩,Z3106,(R (R Z4940 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u65 Z25 65),(R (R (R (R Z5413 u26 26) u60 60) u90 90) u117 117),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z958,(R Z6811 u99 99),Z958,Z958⟩,⟨(R u56 Z2044 56),(R Z7591 u28 28),(R u56 Z2044 56),(R u56 Z2044 56)⟩,Z3524⟩,⟨⟨Z298,Z5956,Z298,Z298⟩,⟨(R (R (R Z1233 u84 84) u96 96) u120 120),Z6919,(R (R (R Z1233 u84 84) u96 96) u120 120),(R (R (R Z1233 u84 84) u96 96) u120 120)⟩,⟨(R u107 Z2432 107),Z7771,(R u107 Z2432 107),(R u107 Z2432 107)⟩,Z3831⟩,⟨⟨Z493,Z6276,Z493,Z493⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z7066,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,(R (R Z2717 u84 84) u120 120),Z4352⟩,⟨⟨Z700,(R Z6536 u28 28),Z700,Z700⟩,⟨(R (R Z1866 u99 99) u108 108),Z7331,(R (R Z1866 u99 99) u108 108),(R (R Z1866 u99 99) u108 108)⟩,(R u126 Z3208 126),Z4994⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z5441 u60 60) u96 96),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1046,(R (R Z6844 u28 28) u108 108),Z1046,Z1046⟩,⟨(R u121 Z2117 121),(R Z7656 u108 108),(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z3614⟩,⟨⟨(R u71 Z327 71),Z6024,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1376,Z6941,Z1376,Z1376⟩,⟨(R Z2502 u108 108),Z7803,(R Z2502 u108 108),(R Z2502 u108 108)⟩,Z4079⟩,⟨⟨(R u76 Z583 76),Z6340,(R u76 Z583 76),(R u76 Z583 76)⟩,⟨(R (R Z1736 u42 42) u50 50),(R Z7128 u28 28),(R (R Z1736 u42 42) u50 50),(R (R Z1736 u42 42) u50 50)⟩,(R u63 Z2836 63),(R Z4427 u96 96)⟩,⟨⟨(R u71 Z733 71),Z6600,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1919,Z7367,Z1919,Z1919⟩,Z3328,(R (R Z5319 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z5537,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1108,(R Z6867 u99 99),Z1108,Z1108⟩,⟨(R (R u107 Z2238 107) u108 108),(R (R Z7708 u24 24) u108 108),(R (R u107 Z2238 107) u108 108),(R (R u107 Z2238 107) u108 108)⟩,Z3663⟩,⟨⟨(R u71 Z363 71),Z6092,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R (R (R Z1470 u25 25) u30 30) u61 61),(R (R Z6985 u24 24) u99 99),(R (R (R Z1470 u25 25) u30 30) u61 61),(R (R (R Z1470 u25 25) u30 30) u61 61)⟩,⟨Z2605,(R Z7843 u108 108),Z2605,Z2605⟩,Z4224⟩,⟨⟨Z615,Z6420,Z615,Z615⟩,⟨Z1761,(R Z7227 u24 24),Z1761,Z1761⟩,(R u121 Z2957 121),Z4623⟩,⟨⟨Z788,Z6680,Z788,Z788⟩,⟨Z1961,(R Z7442 u24 24),Z1961,Z1961⟩,Z3386,(R (R (R (R Z5348 u26 26) u90 90) u96 96) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R (R Z5392 u26 26) u90 90),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z864,Z6764,Z864,Z864⟩,⟨(R u7 Z1996 7),Z7566,(R u7 Z1996 7),(R u7 Z1996 7)⟩,Z3456⟩,⟨⟨Z271,(R (R Z5779 u42 42) u117 117),Z271,Z271⟩,⟨(R u71 Z1165 71),(R Z6891 u28 28),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u126 Z2382 126),(R Z7743 u28 28),(R u126 Z2382 126),(R u126 Z2382 126)⟩,Z3789⟩,⟨⟨(R u65 Z430 65),Z6232,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u63 Z1557 63),Z7026,(R u63 Z1557 63),(R u63 Z1557 63)⟩,(R Z2665 u99 99),(R (R (R Z4306 u26 26) u60 60) u90 90)⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R Z6500 u24 24),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨Z1830,(R Z7303 u108 108),Z1830,Z1830⟩,(R (R Z3120 u108 108) u122 122),(R (R Z4947 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u65 Z29 65),Z5424,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z967 u84 84),(R (R Z6829 u24 24) u28 28),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z2058,(R (R Z7614 u99 99) u108 108),Z2058,Z2058⟩,Z3533⟩,⟨⟨(R u7 Z309 7),Z5980,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u121 Z1277 121),Z6924,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2459,(R Z7779 u99 99),Z2459,Z2459⟩,Z3868⟩,⟨⟨(R (R Z518 u12 12) u43 43),Z6292,(R (R Z518 u12 12) u43 43),(R (R Z518 u12 12) u43 43)⟩,⟨(R u1 Z1663 1),Z7077,(R u1 Z1663 1),(R u1 Z1663 1)⟩,(R (R (R Z2741 u49 49) u54 54) u61 61),(R Z4372 u96 96)⟩,⟨⟨Z704,(R (R Z6556 u28 28) u108 108),Z704,Z704⟩,⟨Z1876,(R Z7339 u108 108),Z1876,Z1876⟩,(R (R u63 (R (R Z3232 u59 59) u61 61) 63) u64 64),Z5029⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z5499 u117 117),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1054,Z6851,Z1054,Z1054⟩,⟨(R u121 Z2126 121),(R (R (R Z7690 u24 24) u28 28) u99 99),(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3618⟩,⟨⟨(R u71 Z331 71),Z6040,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1385,(R Z6960 u24 24),Z1385,Z1385⟩,⟨(R Z2506 u108 108),(R Z7812 u108 108),(R Z2506 u108 108),(R Z2506 u108 108)⟩,Z4095⟩,⟨⟨(R u76 Z593 76),(R Z6360 u24 24),(R u76 Z593 76),(R u76 Z593 76)⟩,⟨Z1746,(R Z7153 u99 99),Z1746,Z1746⟩,(R (R Z2874 u117 117) u120 120),(R Z4450 u96 96)⟩,⟨⟨(R u71 Z742 71),Z6620,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R Z1923 u117 117),(R Z7381 u99 99),(R Z1923 u117 117),(R Z1923 u117 117)⟩,Z3352,(R (R (R Z5325 u26 26) u60 60) u90 90)⟩⟩,⟨⟨⟨(R Z163 u12 12),(R Z5562 u117 117),(R Z163 u12 12),(R Z163 u12 12)⟩,⟨Z1123,(R Z6874 u108 108),Z1123,Z1123⟩,⟨Z2295,(R (R Z7716 u24 24) u99 99),Z2295,Z2295⟩,Z3671⟩,⟨⟨(R u71 Z367 71),(R Z6128 u24 24),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1485,(R Z6992 u28 28),Z1485,Z1485⟩,(R Z2611 u122 122),(R Z4238 u117 117)⟩,⟨⟨Z625,(R Z6436 u108 108),Z625,Z625⟩,⟨(R Z1787 u43 43),(R (R Z7241 u24 24) u99 99),(R Z1787 u43 43),(R Z1787 u43 43)⟩,(R u121 Z2961 121),(R Z4636 u117 117)⟩,⟨⟨(R u76 Z802 76),(R Z6700 u108 108),(R u76 Z802 76),(R u76 Z802 76)⟩,⟨Z1966,Z7458,Z1966,Z1966⟩,Z3415,(R (R Z5355 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z5398 u26 26) u90 90),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R (R Z912 u84 84) u90 90),(R Z6782 u24 24),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R u71 Z2013 71),Z7572,(R u71 Z2013 71),(R u71 Z2013 71)⟩,Z3471⟩,⟨⟨Z290,(R (R Z5864 u60 60) u117 117),Z290,Z290⟩,⟨(R u71 Z1172 71),Z6895,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u126 Z2390 126),(R (R Z7752 u28 28) u99 99),(R u126 Z2390 126),(R u126 Z2390 126)⟩,Z3808⟩,⟨⟨(R (R Z462 u12 12) u42 42),Z6248,(R (R Z462 u12 12) u42 42),(R (R Z462 u12 12) u42 42)⟩,⟨Z1590,Z7036,Z1590,Z1590⟩,(R u56 (R u20 Z2685 20) 56),Z4316⟩,⟨⟨Z681,(R u58 (R Z6513 u24 24) 58),Z681,Z681⟩,⟨Z1834,(R Z7321 u24 24),Z1834,Z1834⟩,(R u126 Z3195 126),(R Z4953 u96 96)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z5429 u60 60),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u20 Z974 20),(R Z6834 u24 24),(R u20 Z974 20),(R u20 Z974 20)⟩,⟨(R Z2077 u120 120),Z7632,(R Z2077 u120 120),(R Z2077 u120 120)⟩,Z3591⟩,⟨⟨(R u71 Z318 71),Z5996,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1341,(R Z6928 u108 108),Z1341,Z1341⟩,⟨(R (R Z2478 u46 46) u64 64),Z7788,(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,Z3882⟩,⟨⟨(R u107 (R u76 Z526 76) 107),(R Z6308 u24 24),(R u107 (R u76 Z526 76) 107),(R u107 (R u76 Z526 76) 107)⟩,⟨(R u65 Z1694 65),(R Z7096 u24 24),(R u65 Z1694 65),(R u65 Z1694 65)⟩,(R u126 Z2816 126),Z4392⟩,⟨⟨(R u7 Z713 7),(R (R u58 Z6573 58) u99 99),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1893,(R Z7348 u24 24),Z1893,Z1893⟩,(R (R (R Z3315 u96 96) u120 120) u127 127),(R (R (R Z5198 u26 26) u42 42) u90 90)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z5514 u96 96),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z1074 u117 117),Z6857,(R Z1074 u117 117),(R Z1074 u117 117)⟩,⟨(R (R Z2183 u108 108) u122 122),(R (R Z7695 u24 24) u28 28),(R (R Z2183 u108 108) u122 122),(R (R Z2183 u108 108) u122 122)⟩,Z3633⟩,⟨⟨(R u7 Z335 7),Z6052,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1390,Z6965,Z1390,Z1390⟩,⟨(R u121 Z2547 121),(R (R Z7823 u99 99) u108 108),(R u121 Z2547 121),(R u121 Z2547 121)⟩,(R Z4108 u117 117)⟩,⟨⟨(R (R u76 Z597 76) u108 108),Z6380,(R (R u76 Z597 76) u108 108),(R (R u76 Z597 76) u108 108)⟩,⟨Z1753,(R Z7163 u108 108),Z1753,Z1753⟩,(R u56 Z2884 56),(R (R Z4464 u60 60) u96 96)⟩,⟨⟨(R u71 Z749 71),(R (R Z6640 u99 99) u108 108),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1931,(R Z7400 u24 24),Z1931,Z1931⟩,Z3372,(R (R (R Z5334 u26 26) u50 50) u90 90)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z5606 u60 60) u96 96),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1127,(R Z6878 u108 108),Z1127,Z1127⟩,⟨(R (R (R Z2320 u41 41) u46 46) u61 61),(R Z7725 u24 24),(R (R (R Z2320 u41 41) u46 46) u61 61),(R (R (R Z2320 u41 41) u46 46) u61 61)⟩,Z3691⟩,⟨⟨Z386,Z6172,Z386,Z386⟩,⟨Z1496,(R Z7000 u28 28),Z1496,Z1496⟩,Z2620,(R (R Z4255 u26 26) u90 90)⟩,⟨⟨Z635,(R Z6452 u24 24),Z635,Z635⟩,⟨Z1818,(R Z7247 u24 24),Z1818,Z1818⟩,(R u121 Z3046 121),(R (R Z4679 u50 50) u117 117)⟩,⟨⟨(R u1 Z817 1),Z6715,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1974,(R Z7472 u99 99),Z1974,Z1974⟩,Z3425,(R (R (R Z5361 u26 26) u60 60) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R (R (R Z5404 u26 26) u50 50) u90 90) u117 117),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R Z916 u84 84) u90 90),(R Z6795 u24 24),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R Z2024 u99 99),(R (R Z7581 u24 24) u99 99),(R Z2024 u99 99),(R Z2024 u99 99)⟩,Z3505⟩,⟨⟨Z294,(R u58 Z5930 58),Z294,Z294⟩,⟨(R (R Z1229 u84 84) u96 96),Z6899,(R (R Z1229 u84 84) u96 96),(R (R Z1229 u84 84) u96 96)⟩,⟨Z2401,(R Z7761 u28 28),Z2401,Z2401⟩,Z3827⟩,⟨⟨(R u76 Z477 76),Z6264,(R u76 Z477 76),(R u76 Z477 76)⟩,⟨(R (R Z1603 u96 96) u127 127),Z7060,(R (R Z1603 u96 96) u127 127),(R (R Z1603 u96 96) u127 127)⟩,Z2706,Z4327⟩,⟨⟨Z690,(R u58 (R Z6525 u24 24) 58),Z690,Z690⟩,⟨Z1856,(R Z7325 u99 99),Z1856,Z1856⟩,(R u126 Z3201 126),Z4971⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z5436 u96 96),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1032,(R Z6839 u28 28),Z1032,Z1032⟩,⟨(R Z2081 u120 120),(R (R Z7639 u24 24) u108 108),(R Z2081 u120 120),(R Z2081 u120 120)⟩,Z3609⟩,⟨⟨(R u71 Z322 71),Z6008,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1369,Z6937,Z1369,Z1369⟩,⟨Z2490,Z7795,Z2490,Z2490⟩,(R (R Z4059 u26 26) u90 90)⟩,⟨⟨(R u76 Z575 76),Z6320,(R u76 Z575 76),(R u76 Z575 76)⟩,⟨(R Z1706 u99 99),(R (R Z7121 u24 24) u99 99),(R Z1706 u99 99),(R Z1706 u99 99)⟩,(R u56 Z2826 56),(R Z4407 u117 117)⟩,⟨⟨(R u7 Z720 7),Z6584,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1899,(R Z7357 u28 28),Z1899,Z1899⟩,Z3322,(R Z5222 u96 96)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z5519 u60 60) u96 96),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R (R Z1097 u24 24) u30 30),Z6861,(R (R Z1097 u24 24) u30 30),(R (R Z1097 u24 24) u30 30)⟩,⟨(R u107 Z2228 107),(R Z7702 u24 24),(R u107 Z2228 107),(R u107 Z2228 107)⟩,Z3645⟩,⟨⟨(R u7 Z341 7),(R Z6076 u99 99),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u76 Z1430 76),Z6976,(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨Z2596,(R (R Z7827 u99 99) u108 108),Z2596,Z2596⟩,Z4199⟩,⟨⟨Z603,(R Z6408 u24 24),Z603,Z603⟩,⟨Z1757,Z7179,Z1757,Z1757⟩,(R (R u56 (R (R Z2904 u24 24) u54 54) 56) u64 64),(R Z4548 u60 60)⟩,⟨⟨Z774,Z6656,Z774,Z774⟩,⟨(R (R Z1949 u46 46) u54 54),Z7417,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,Z3380,(R (R (R (R Z5342 u26 26) u42 42) u90 90) u96 96)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R Z5661 u60 60),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u7 Z1143 7),Z6883,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2339,(R Z7732 u24 24),Z2339,Z2339⟩,Z3741⟩,⟨⟨(R u1 Z398 1),Z6188,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u126 Z1535 126),Z7011,(R u126 Z1535 126),(R u126 Z1535 126)⟩,Z2646,(R (R (R Z4274 u26 26) u42 42) u90 90)⟩,⟨⟨Z649,(R Z6468 u99 99),Z649,Z649⟩,⟨Z1822,Z7267,Z1822,Z1822⟩,(R u121 Z3059 121),(R (R Z4716 u60 60) u117 117)⟩,⟨⟨(R u65 Z845 65),Z6729,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u7 Z1981 7),(R Z7501 u24 24),(R u7 Z1981 7),(R u7 Z1981 7)⟩,Z3441,(R (R (R Z5374 u26 26) u42 42) u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R (R (R Z5380 u26 26) u42 42) u60 60) u90 90),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u65 Z854 65),Z6743,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u7 Z1992 7),(R (R Z7518 u24 24) u108 108),(R u7 Z1992 7),(R u7 Z1992 7)⟩,Z3451⟩,⟨⟨Z268,(R (R Z5703 u60 60) u117 117),Z268,Z268⟩,⟨(R u71 Z1158 71),Z6888,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2347,(R Z7739 u28 28),Z2347,Z2347⟩,Z3763⟩,⟨⟨(R u65 Z424 65),Z6212,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1554,Z7022,Z1554,Z1554⟩,(R Z2662 u99 99),(R (R (R Z4292 u26 26) u50 50) u90 90)⟩,⟨⟨Z654,Z6492,Z654,Z654⟩,⟨Z1827,Z7299,Z1827,Z1827⟩,Z3115,(R (R (R Z4942 u26 26) u42 42) u90 90)⟩⟩,⟨⟨⟨(R u65 Z26 65),Z5419,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z961,Z6812,Z961,Z961⟩,⟨(R u56 Z2047 56),(R Z7596 u28 28),(R u56 Z2047 56),(R u56 Z2047 56)⟩,Z3527⟩,⟨⟨(R u7 Z304 7),Z5968,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R (R (R Z1234 u84 84) u96 96) u120 120),Z6920,(R (R (R Z1234 u84 84) u96 96) u120 120),(R (R (R Z1234 u84 84) u96 96) u120 120)⟩,⟨(R u107 Z2434 107),(R Z7772 u108 108),(R u107 Z2434 107),(R u107 Z2434 107)⟩,Z3854⟩,⟨⟨(R Z514 u12 12),(R Z6280 u108 108),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨(R (R (R Z1630 u24 24) u30 30) u64 64),Z7073,(R (R (R Z1630 u24 24) u30 30) u64 64),(R (R (R Z1630 u24 24) u30 30) u64 64)⟩,(R (R Z2718 u84 84) u120 120),(R Z4355 u117 117)⟩,⟨⟨Z701,(R (R Z6544 u28 28) u99 99),Z701,Z701⟩,⟨(R (R Z1868 u99 99) u108 108),(R Z7333 u28 28),(R (R Z1868 u99 99) u108 108),(R (R Z1868 u99 99) u108 108)⟩,(R u126 Z3209 126),(R Z5000 u60 60)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z5459,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1047,(R Z6847 u28 28),Z1047,Z1047⟩,⟨(R u121 (R u107 Z2121 107) 121),Z7659,(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,Z3615⟩,⟨⟨(R u71 Z328 71),Z6028,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1378,(R Z6942 u108 108),Z1378,Z1378⟩,⟨(R Z2503 u108 108),Z7806,(R Z2503 u108 108),(R Z2503 u108 108)⟩,(R Z4083 u42 42)⟩,⟨⟨(R u76 Z584 76),Z6348,(R u76 Z584 76),(R u76 Z584 76)⟩,⟨Z1740,(R Z7132 u28 28),Z1740,Z1740⟩,(R u63 Z2842 63),(R Z4439 u96 96)⟩,⟨⟨(R u71 Z736 71),(R Z6604 u99 99),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R Z1920 u117 117),Z7369,(R Z1920 u117 117),(R Z1920 u117 117)⟩,Z3335,(R (R Z5320 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z5538 u117 117),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1113,(R Z6868 u99 99),Z1113,Z1113⟩,⟨(R (R u107 (R Z2239 u99 99) 107) u108 108),(R (R Z7713 u24 24) u99 99),(R (R u107 (R Z2239 u99 99) 107) u108 108),(R (R u107 (R Z2239 u99 99) 107) u108 108)⟩,Z3665⟩,⟨⟨(R u71 Z364 71),Z6100,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R (R Z1471 u30 30) u61 61),(R Z6987 u24 24),(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨(R Z2607 u122 122),(R Z7845 u108 108),(R Z2607 u122 122),(R Z2607 u122 122)⟩,Z4227⟩,⟨⟨Z620,(R Z6424 u99 99),Z620,Z620⟩,⟨Z1762,(R (R Z7238 u24 24) u28 28),Z1762,Z1762⟩,(R u121 Z2958 121),Z4624⟩,⟨⟨(R u76 Z791 76),Z6684,(R u76 Z791 76),(R u76 Z791 76)⟩,⟨Z1962,(R Z7451 u28 28),Z1962,Z1962⟩,Z3388,(R (R (R (R Z5350 u26 26) u60 60) u90 90) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R (R Z5393 u26 26) u90 90) u117 117),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z897,Z6771,Z897,Z897⟩,⟨(R u7 Z1997 7),(R Z7567 u24 24),(R u7 Z1997 7),(R u7 Z1997 7)⟩,Z3458⟩,⟨⟨Z287,(R Z5828 u117 117),Z287,Z287⟩,⟨(R u71 Z1167 71),Z6892,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u126 Z2384 126),(R (R Z7744 u28 28) u108 108),(R u126 Z2384 126),(R u126 Z2384 126)⟩,Z3801⟩,⟨⟨(R u65 Z431 65),Z6236,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u63 Z1560 63),(R Z7027 u108 108),(R u63 Z1560 63),(R u63 Z1560 63)⟩,Z2666,(R (R (R Z4307 u26 26) u60 60) u90 90)⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R Z6504 u24 24),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨Z1831,Z7307,Z1831,Z1831⟩,(R (R Z3121 u108 108) u122 122),(R (R (R Z4948 u26 26) u90 90) u117 117)⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z5425 u50 50),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z968 u84 84),(R Z6830 u24 24),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z2067,(R Z7623 u108 108),Z2067,Z2067⟩,Z3572⟩,⟨⟨(R u7 Z312 7),Z5984,(R u7 Z312 7),(R u7 Z312 7)⟩,⟨(R u121 Z1279 121),(R Z6925 u99 99),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2461,(R Z7780 u99 99),Z2461,Z2461⟩,Z3875⟩,⟨⟨(R Z519 u43 43),Z6296,(R Z519 u43 43),(R Z519 u43 43)⟩,⟨(R u1 Z1666 1),(R Z7078 u108 108),(R u1 Z1666 1),(R u1 Z1666 1)⟩,(R (R Z2743 u54 54) u61 61),Z4379⟩,⟨⟨Z705,(R Z6560 u28 28),Z705,Z705⟩,⟨Z1879,Z7340,Z1879,Z1879⟩,(R (R u63 (R (R Z3233 u59 59) u61 61) 63) u64 64),Z5037⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z5509 u96 96),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1070,(R Z6852 u108 108),Z1070,Z1070⟩,⟨(R u121 Z2128 121),(R (R Z7691 u24 24) u28 28),(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3619⟩,⟨⟨(R u71 Z332 71),Z6044,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1387,(R Z6961 u28 28),Z1387,Z1387⟩,⟨(R u121 Z2535 121),(R Z7813 u108 108),(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z4096⟩,⟨⟨(R (R u76 Z594 76) u108 108),Z6368,(R (R u76 Z594 76) u108 108),(R (R u76 Z594 76) u108 108)⟩,⟨Z1749,(R (R Z7154 u99 99) u108 108),Z1749,Z1749⟩,(R (R (R Z2875 u117 117) u120 120) u127 127),(R Z4452 u96 96)⟩,⟨⟨(R u71 Z745 71),Z6628,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1924,Z7383,Z1924,Z1924⟩,Z3353,(R (R Z5328 u26 26) u90 90)⟩⟩,⟨⟨⟨(R Z190 u84 84),(R Z5568 u117 117),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z1124,Z6875,Z1124,Z1124⟩,⟨Z2310,(R (R Z7717 u24 24) u99 99),Z2310,Z2310⟩,Z3675⟩,⟨⟨(R u71 Z368 71),Z6136,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1487,(R Z6993 u28 28),Z1487,Z1487⟩,(R Z2612 u122 122),(R Z4239 u117 117)⟩,⟨⟨Z628,Z6440,Z628,Z628⟩,⟨Z1788,(R Z7243 u24 24),Z1788,Z1788⟩,(R u121 Z2962 121),(R Z4644 u60 60)⟩,⟨⟨(R Z808 u96 96),Z6708,(R Z808 u96 96),(R Z808 u96 96)⟩,⟨Z1968,Z7459,Z1968,Z1968⟩,Z3420,(R (R Z5356 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R (R Z5399 u26 26) u90 90) u117 117),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z913 u84 84),(R Z6786 u99 99),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R u71 Z2018 71),Z7575,(R u71 Z2018 71),(R u71 Z2018 71)⟩,Z3472⟩,⟨⟨Z291,(R u58 Z5878 58),Z291,Z291⟩,⟨(R u71 Z1174 71),Z6896,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u126 Z2391 126),(R (R Z7753 u28 28) u99 99),(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3809⟩,⟨⟨(R (R (R Z464 u12 12) u26 26) u42 42),(R Z6252 u24 24),(R (R (R Z464 u12 12) u26 26) u42 42),(R (R (R Z464 u12 12) u26 26) u42 42)⟩,⟨(R Z1600 u96 96),(R Z7042 u24 24),(R Z1600 u96 96),(R Z1600 u96 96)⟩,Z2694,(R Z4319 u96 96)⟩,⟨⟨Z682,(R Z6516 u24 24),Z682,Z682⟩,⟨Z1836,(R Z7322 u28 28),Z1836,Z1836⟩,(R u126 Z3197 126),Z4959⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z5431 u96 96),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u20 Z980 20),(R (R Z6835 u24 24) u108 108),(R u20 Z980 20),(R u20 Z980 20)⟩,⟨Z2078,(R Z7634 u24 24),Z2078,Z2078⟩,Z3594⟩,⟨⟨(R u71 Z319 71),Z6000,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1358,Z6929,Z1358,Z1358⟩,⟨Z2482,Z7789,Z2482,Z2482⟩,Z3883⟩,⟨⟨(R u107 (R u76 Z529 76) 107),(R Z6312 u28 28),(R u107 (R u76 Z529 76) 107),(R u107 (R u76 Z529 76) 107)⟩,⟨(R u65 Z1695 65),(R Z7100 u99 99),(R u65 Z1695 65),(R u65 Z1695 65)⟩,(R u126 Z2818 126),Z4396⟩,⟨⟨(R u7 Z714 7),(R Z6576 u99 99),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1894,(R (R Z7349 u24 24) u108 108),Z1894,Z1894⟩,Z3318,(R (R (R Z5206 u26 26) u60 60) u90 90)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z5515 u50 50) u96 96),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z1075 u117 117),Z6858,(R Z1075 u117 117),(R Z1075 u117 117)⟩,⟨(R (R Z2185 u108 108) u122 122),(R (R Z7696 u24 24) u28 28),(R (R Z2185 u108 108) u122 122),(R (R Z2185 u108 108) u122 122)⟩,Z3641⟩,⟨⟨(R u7 Z336 7),Z6056,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1391,(R Z6971 u24 24),Z1391,Z1391⟩,⟨(R u121 Z2548 121),(R Z7824 u99 99),(R u121 Z2548 121),(R u121 Z2548 121)⟩,(R Z4116 u60 60)⟩,⟨⟨(R (R u76 Z598 76) u108 108),Z6392,(R (R u76 Z598 76) u108 108),(R (R u76 Z598 76) u108 108)⟩,⟨Z1754,Z7165,Z1754,Z1754⟩,(R (R u56 (R Z2899 u54 54) 56) u64 64),Z4523⟩,⟨⟨(R u71 Z751 71),(R Z6644 u99 99),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1937,Z7411,Z1937,Z1937⟩,Z3373,(R (R (R Z5336 u26 26) u90 90) u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z5625 u96 96),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1128,(R Z6879 u108 108),Z1128,Z1128⟩,⟨Z2332,(R (R Z7727 u24 24) u108 108),Z2332,Z2332⟩,Z3733⟩,⟨⟨Z387,Z6176,Z387,Z387⟩,⟨Z1497,Z7003,Z1497,Z1497⟩,Z2623,(R (R Z4260 u26 26) u90 90)⟩,⟨⟨Z644,(R Z6456 u28 28),Z644,Z644⟩,⟨Z1819,(R Z7255 u28 28),Z1819,Z1819⟩,(R u121 (R u107 Z3047 107) 121),(R (R Z4688 u50 50) u60 60)⟩,⟨⟨(R u1 Z823 1),Z6716,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1975,Z7481,Z1975,Z1975⟩,Z3427,(R (R (R Z5363 u26 26) u42 42) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R (R (R Z5406 u26 26) u50 50) u60 60) u90 90),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u20 Z926 20),Z6805,(R u20 Z926 20),(R u20 Z926 20)⟩,⟨Z2030,(R (R Z7584 u24 24) u108 108),Z2030,Z2030⟩,Z3519⟩,⟨⟨Z295,(R u58 Z5934 58),Z295,Z295⟩,⟨(R (R (R Z1230 u84 84) u96 96) u120 120),Z6900,(R (R (R Z1230 u84 84) u96 96) u120 120),(R (R (R Z1230 u84 84) u96 96) u120 120)⟩,⟨(R u63 Z2404 63),(R Z7762 u28 28),(R u63 Z2404 63),(R u63 Z2404 63)⟩,Z3828⟩,⟨⟨(R u76 Z479 76),(R Z6268 u99 99),(R u76 Z479 76),(R u76 Z479 76)⟩,⟨(R (R Z1604 u96 96) u127 127),(R Z7061 u99 99),(R (R Z1604 u96 96) u127 127),(R (R Z1604 u96 96) u127 127)⟩,(R Z2713 u120 120),Z4340⟩,⟨⟨Z695,(R Z6528 u24 24),Z695,Z695⟩,⟨Z1857,Z7326,Z1857,Z1857⟩,(R u126 Z3202 126),(R Z4975 u117 117)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z5437 u50 50) u96 96),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1038,(R Z6840 u28 28),Z1038,Z1038⟩,⟨(R Z2082 u120 120),(R Z7643 u28 28),(R Z2082 u120 120),(R Z2082 u120 120)⟩,Z3610⟩,⟨⟨(R u71 Z324 71),Z6012,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1372,Z6938,Z1372,Z1372⟩,⟨Z2495,(R Z7798 u99 99),Z2495,Z2495⟩,(R (R Z4060 u26 26) u90 90)⟩,⟨⟨(R u76 Z577 76),(R Z6324 u99 99),(R u76 Z577 76),(R u76 Z577 76)⟩,⟨Z1712,(R Z7123 u24 24),Z1712,Z1712⟩,(R u63 (R u56 Z2827 56) 63),(R Z4408 u117 117)⟩,⟨⟨(R u7 Z722 7),(R (R u58 Z6585 58) u108 108),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1902,Z7364,Z1902,Z1902⟩,Z3323,Z5287⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z5524,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R (R (R Z1100 u24 24) u30 30) u54 54),(R Z6864 u99 99),(R (R (R Z1100 u24 24) u30 30) u54 54),(R (R (R Z1100 u24 24) u30 30) u54 54)⟩,⟨(R u107 Z2234 107),(R Z7703 u24 24),(R u107 Z2234 107),(R u107 Z2234 107)⟩,Z3647⟩,⟨⟨(R u7 Z343 7),Z6080,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R (R (R Z1442 u84 84) u90 90) u96 96),Z6979,(R (R (R Z1442 u84 84) u90 90) u96 96),(R (R (R Z1442 u84 84) u90 90) u96 96)⟩,⟨Z2598,(R (R Z7828 u99 99) u108 108),Z2598,Z2598⟩,(R Z4202 u96 96)⟩,⟨⟨Z605,(R u58 (R Z6409 u28 28) 58),Z605,Z605⟩,⟨Z1758,Z7185,Z1758,Z1758⟩,(R u121 Z2954 121),(R (R Z4575 u42 42) u117 117)⟩,⟨⟨(R Z779 u12 12),(R Z6660 u108 108),(R Z779 u12 12),(R Z779 u12 12)⟩,⟨Z1951,(R (R Z7437 u24 24) u99 99),Z1951,Z1951⟩,Z3382,(R (R (R Z5344 u26 26) u90 90) u96 96)⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R Z5667 u42 42),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u7 Z1145 7),Z6884,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2342,(R (R Z7734 u28 28) u99 99),Z2342,Z2342⟩,Z3756⟩,⟨⟨(R u65 Z415 65),(R Z6192 u24 24),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u126 Z1536 126),(R Z7016 u99 99),(R u126 Z1536 126),(R u126 Z1536 126)⟩,Z2652,(R (R (R Z4275 u26 26) u42 42) u90 90)⟩,⟨⟨Z650,Z6472,Z650,Z650⟩,⟨Z1823,(R Z7273 u99 99),Z1823,Z1823⟩,(R u121 (R u107 Z3060 107) 121),Z4929⟩,⟨⟨(R u65 Z847 65),Z6732,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u7 Z1984 7),(R (R Z7512 u24 24) u28 28),(R u7 Z1984 7),(R u7 Z1984 7)⟩,Z3443,(R (R (R Z5375 u26 26) u42 42) u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z5390 u26 26) u90 90),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u65 Z856 65),(R Z6744 u108 108),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u7 Z1993 7),(R Z7521 u24 24),(R u7 Z1993 7),(R u7 Z1993 7)⟩,Z3452⟩,⟨⟨Z269,(R Z5736 u60 60),Z269,Z269⟩,⟨(R u71 Z1161 71),Z6889,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u126 Z2377 126),(R (R Z7741 u28 28) u99 99),(R u126 Z2377 126),(R u126 Z2377 126)⟩,Z3784⟩,⟨⟨(R u65 Z427 65),Z6216,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1555,(R Z7023 u108 108),Z1555,Z1555⟩,(R Z2663 u99 99),(R (R Z4295 u26 26) u90 90)⟩,⟨⟨Z657,(R u58 (R (R Z6493 u24 24) u28 28) 58),Z657,Z657⟩,⟨Z1828,(R Z7300 u99 99),Z1828,Z1828⟩,(R (R Z3118 u108 108) u122 122),(R (R Z4944 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z5421 u42 42),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z964 u84 84),Z6817,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z2052,Z7602,Z2052,Z2052⟩,Z3528⟩,⟨⟨(R u7 Z305 7),Z5976,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u121 Z1274 121),(R Z6922 u28 28),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R Z2451 u127 127),(R Z7777 u99 99),(R Z2451 u127 127),(R Z2451 u127 127)⟩,Z3861⟩,⟨⟨(R (R Z515 u12 12) u43 43),Z6284,(R (R Z515 u12 12) u43 43),(R (R Z515 u12 12) u43 43)⟩,⟨(R (R (R (R Z1632 u24 24) u28 28) u30 30) u64 64),Z7074,(R (R (R (R Z1632 u24 24) u28 28) u30 30) u64 64),(R (R (R (R Z1632 u24 24) u28 28) u30 30) u64 64)⟩,Z2735,(R Z4364 u60 60)⟩,⟨⟨Z702,(R Z6548 u28 28),Z702,Z702⟩,⟨(R (R Z1869 u99 99) u108 108),Z7334,(R (R Z1869 u99 99) u108 108),(R (R Z1869 u99 99) u108 108)⟩,(R u126 (R Z3210 u122 122) 126),Z5005⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z5460 u117 117),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1049,Z6848,Z1049,Z1049⟩,⟨(R u121 (R u107 Z2123 107) 121),(R Z7671 u99 99),(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,Z3616⟩,⟨⟨(R u71 Z329 71),Z6032,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1381,(R Z6948 u24 24),Z1381,Z1381⟩,⟨Z2504,(R Z7808 u108 108),Z2504,Z2504⟩,Z4091⟩,⟨⟨(R u76 Z586 76),Z6352,(R u76 Z586 76),(R u76 Z586 76)⟩,⟨Z1741,(R Z7141 u108 108),Z1741,Z1741⟩,(R (R (R Z2872 u117 117) u120 120) u127 127),(R Z4440 u96 96)⟩,⟨⟨(R u71 Z739 71),Z6612,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R Z1921 u117 117),Z7372,(R Z1921 u117 117),(R Z1921 u117 117)⟩,Z3341,(R (R (R Z5321 u26 26) u50 50) u90 90)⟩⟩,⟨⟨⟨Z141,Z5559,Z141,Z141⟩,⟨Z1114,Z6869,Z1114,Z1114⟩,⟨(R (R u107 (R Z2240 u99 99) 107) u108 108),(R (R (R Z7714 u24 24) u99 99) u108 108),(R (R u107 (R Z2240 u99 99) 107) u108 108),(R (R u107 (R Z2240 u99 99) 107) u108 108)⟩,Z3666⟩,⟨⟨(R u71 Z365 71),Z6108,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1475,(R (R Z6988 u24 24) u108 108),Z1475,Z1475⟩,⟨(R Z2608 u122 122),Z7846,(R Z2608 u122 122),(R Z2608 u122 122)⟩,Z4228⟩,⟨⟨Z621,Z6428,Z621,Z621⟩,⟨Z1763,(R Z7239 u24 24),Z1763,Z1763⟩,(R u121 Z2959 121),(R Z4627 u50 50)⟩,⟨⟨(R u76 Z795 76),(R u58 Z6685 58),(R u76 Z795 76),(R u76 Z795 76)⟩,⟨Z1963,Z7456,Z1963,Z1963⟩,Z3390,(R (R Z5352 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R (R Z5395 u26 26) u60 60) u90 90),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z909,Z6774,Z909,Z909⟩,⟨(R u71 Z2007 71),(R Z7568 u28 28),(R u71 Z2007 71),(R u71 Z2007 71)⟩,Z3469⟩,⟨⟨Z288,(R (R Z5853 u50 50) u117 117),Z288,Z288⟩,⟨(R u71 Z1169 71),Z6893,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u126 Z2386 126),(R (R Z7749 u28 28) u99 99),(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3803⟩,⟨⟨Z436,Z6240,Z436,Z436⟩,⟨(R u63 Z1566 63),Z7029,(R u63 Z1566 63),(R u63 Z1566 63)⟩,(R u56 Z2672 56),(R (R (R Z4308 u26 26) u60 60) u90 90)⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R (R Z6508 u24 24) u99 99),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨Z1832,(R Z7309 u24 24),Z1832,Z1832⟩,(R u126 (R u121 Z3156 121) 126),(R (R (R Z4950 u26 26) u60 60) u90 90)⟩⟩,⟨⟨⟨(R u65 Z31 65),Z5426,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z969,(R Z6831 u24 24),Z969,Z969⟩,⟨Z2069,Z7625,Z2069,Z2069⟩,Z3575⟩,⟨⟨(R u7 Z316 7),(R Z5988 u24 24),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u121 Z1280 121),Z6926,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2463,(R Z7783 u108 108),Z2463,Z2463⟩,Z3880⟩,⟨⟨(R u76 Z522 76),Z6300,(R u76 Z522 76),(R u76 Z522 76)⟩,⟨(R u1 Z1672 1),Z7090,(R u1 Z1672 1),(R u1 Z1672 1)⟩,(R (R (R Z2744 u49 49) u54 54) u61 61),Z4390⟩,⟨⟨(R u7 Z707 7),(R Z6568 u28 28),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1885,Z7341,Z1885,Z1885⟩,(R (R u63 (R (R Z3234 u59 59) u61 61) 63) u64 64),(R Z5038 u117 117)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z5511 u42 42) u96 96),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z1072 u117 117),Z6855,(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨Z2171,(R (R Z7692 u24 24) u28 28),Z2171,Z2171⟩,Z3620⟩,⟨⟨(R u71 Z333 71),Z6048,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1388,Z6962,Z1388,Z1388⟩,⟨(R u121 Z2541 121),Z7815,(R u121 Z2541 121),(R u121 Z2541 121)⟩,(R Z4099 u50 50)⟩,⟨⟨(R (R u76 Z595 76) u108 108),Z6372,(R (R u76 Z595 76) u108 108),(R (R u76 Z595 76) u108 108)⟩,⟨Z1750,(R Z7155 u99 99),Z1750,Z1750⟩,(R (R Z2876 u120 120) u127 127),(R (R Z4455 u96 96) u117 117)⟩,⟨⟨(R u71 Z746 71),(R Z6632 u99 99),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1925,Z7390,Z1925,Z1925⟩,Z3355,(R (R (R Z5330 u26 26) u42 42) u90 90)⟩⟩,⟨⟨⟨Z194,(R Z5577 u117 117),Z194,Z194⟩,⟨Z1125,Z6876,Z1125,Z1125⟩,⟨(R (R (R Z2316 u41 41) u46 46) u61 61),(R Z7721 u24 24),(R (R (R Z2316 u41 41) u46 46) u61 61),(R (R (R Z2316 u41 41) u46 46) u61 61)⟩,Z3677⟩,⟨⟨(R u71 Z369 71),Z6164,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1490,(R Z6995 u28 28),Z1490,Z1490⟩,Z2613,(R Z4248 u60 60)⟩,⟨⟨Z631,Z6444,Z631,Z631⟩,⟨(R Z1790 u43 43),(R (R Z7244 u24 24) u108 108),(R Z1790 u43 43),(R Z1790 u43 43)⟩,(R u121 Z2963 121),(R Z4659 u117 117)⟩,⟨⟨Z811,Z6712,Z811,Z811⟩,⟨Z1969,Z7460,Z1969,Z1969⟩,Z3422,(R (R (R Z5357 u26 26) u50 50) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R (R Z5401 u26 26) u60 60) u90 90),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R (R Z914 u84 84) u90 90),Z6788,(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R u71 Z2019 71),(R (R Z7578 u24 24) u28 28),(R u71 Z2019 71),(R u71 Z2019 71)⟩,Z3501⟩,⟨⟨Z292,(R u58 Z5898 58),Z292,Z292⟩,⟨(R u71 Z1175 71),(R Z6897 u108 108),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u126 Z2393 126),(R Z7754 u28 28),(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3823⟩,⟨⟨(R u76 Z467 76),(R Z6256 u28 28),(R u76 Z467 76),(R u76 Z467 76)⟩,⟨(R (R Z1601 u96 96) u127 127),(R Z7046 u99 99),(R (R Z1601 u96 96) u127 127),(R (R Z1601 u96 96) u127 127)⟩,Z2695,(R Z4320 u96 96)⟩,⟨⟨Z683,(R (R Z6520 u24 24) u108 108),Z683,Z683⟩,⟨Z1837,Z7323,Z1837,Z1837⟩,(R u126 Z3198 126),(R Z4966 u96 96)⟩⟩,⟨⟨⟨Z35,(R (R Z5433 u42 42) u96 96),Z35,Z35⟩,⟨(R u20 Z986 20),(R Z6837 u24 24),(R u20 Z986 20),(R u20 Z986 20)⟩,⟨(R Z2079 u120 120),(R (R Z7636 u24 24) u99 99),(R Z2079 u120 120),(R Z2079 u120 120)⟩,Z3595⟩,⟨⟨(R u71 Z320 71),(R (R u58 Z6001 58) u99 99),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R (R (R Z1363 u25 25) u28 28) u59 59),Z6931,(R (R (R Z1363 u25 25) u28 28) u59 59),(R (R (R Z1363 u25 25) u28 28) u59 59)⟩,⟨Z2488,(R Z7791 u108 108),Z2488,Z2488⟩,Z3884⟩,⟨⟨(R u76 Z573 76),(R u58 Z6313 58),(R u76 Z573 76),(R u76 Z573 76)⟩,⟨(R u65 Z1703 65),Z7101,(R u65 Z1703 65),(R u65 Z1703 65)⟩,(R (R Z2821 u117 117) u120 120),Z4404⟩,⟨⟨(R u7 Z716 7),Z6580,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1895,(R Z7353 u28 28),Z1895,Z1895⟩,Z3319,Z5208⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z5516 u96 96),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1076,(R Z6859 u108 108),Z1076,Z1076⟩,⟨(R (R Z2186 u108 108) u122 122),(R Z7699 u24 24),(R (R Z2186 u108 108) u122 122),(R (R Z2186 u108 108) u122 122)⟩,Z3642⟩,⟨⟨(R u7 Z338 7),(R Z6060 u24 24),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1392,(R Z6972 u28 28),Z1392,Z1392⟩,⟨(R Z2556 u117 117),(R Z7825 u99 99),(R Z2556 u117 117),(R Z2556 u117 117)⟩,(R (R Z4191 u26 26) u90 90)⟩,⟨⟨Z599,Z6400,Z599,Z599⟩,⟨Z1755,(R Z7167 u108 108),Z1755,Z1755⟩,(R (R u56 (R (R Z2900 u24 24) u54 54) 56) u64 64),Z4527⟩,⟨⟨Z754,(R Z6648 u99 99),Z754,Z754⟩,⟨(R (R Z1945 u46 46) u54 54),(R Z7412 u24 24),(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,Z3375,(R (R (R Z5338 u26 26) u60 60) u90 90)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z5634 u96 96) u117 117),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1129,Z6881,Z1129,Z1129⟩,⟨Z2334,(R (R Z7728 u24 24) u108 108),Z2334,Z2334⟩,Z3738⟩,⟨⟨(R u1 Z389 1),Z6180,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1498,Z7004,Z1498,Z1498⟩,Z2632,(R (R (R Z4263 u26 26) u90 90) u96 96)⟩,⟨⟨Z646,Z6460,Z646,Z646⟩,⟨Z1820,Z7262,Z1820,Z1820⟩,(R u121 Z3048 121),(R Z4696 u117 117)⟩,⟨⟨(R u65 Z840 65),(R Z6720 u24 24),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1976,(R Z7490 u24 24),Z1976,Z1976⟩,Z3428,(R (R Z5366 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R (R Z5408 u26 26) u90 90) u117 117),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z943,Z6806,Z943,Z943⟩,⟨Z2031,(R Z7588 u28 28),Z2031,Z2031⟩,Z3521⟩,⟨⟨Z296,(R u58 Z5942 58),Z296,Z296⟩,⟨(R (R Z1231 u84 84) u120 120),(R Z6910 u99 99),(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨(R Z2423 u43 43),(R Z7768 u28 28),(R Z2423 u43 43),(R Z2423 u43 43)⟩,Z3829⟩,⟨⟨(R u76 Z481 76),(R u58 Z6269 58),(R u76 Z481 76),(R u76 Z481 76)⟩,⟨(R Z1605 u127 127),Z7063,(R Z1605 u127 127),(R Z1605 u127 127)⟩,(R (R Z2714 u84 84) u120 120),Z4343⟩,⟨⟨Z696,(R u58 (R Z6529 u24 24) 58),Z696,Z696⟩,⟨Z1860,Z7327,Z1860,Z1860⟩,(R u126 Z3203 126),(R Z4984 u96 96)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z5438 u96 96),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1041,(R (R Z6841 u28 28) u99 99),Z1041,Z1041⟩,⟨(R u121 (R u107 Z2112 107) 121),(R Z7646 u28 28),(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,Z3611⟩,⟨⟨(R u71 Z325 71),(R Z6016 u108 108),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1373,(R Z6939 u99 99),Z1373,Z1373⟩,⟨Z2500,(R (R Z7799 u99 99) u108 108),Z2500,Z2500⟩,Z4067⟩,⟨⟨(R u76 Z578 76),Z6328,(R u76 Z578 76),(R u76 Z578 76)⟩,⟨Z1713,(R (R Z7124 u24 24) u108 108),Z1713,Z1713⟩,(R u63 (R u56 Z2830 56) 63),(R Z4416 u60 60)⟩,⟨⟨(R u7 Z723 7),(R Z6588 u108 108),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1908,Z7365,Z1908,Z1908⟩,Z3325,(R (R Z5315 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z5527,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1103,(R (R Z6865 u99 99) u108 108),Z1103,Z1103⟩,⟨(R (R u107 (R Z2236 u99 99) 107) u108 108),(R (R Z7705 u24 24) u99 99),(R (R u107 (R Z2236 u99 99) 107) u108 108),(R (R u107 (R Z2236 u99 99) 107) u108 108)⟩,Z3649⟩,⟨⟨(R u71 Z361 71),(R u58 Z6081 58),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1447,Z6981,Z1447,Z1447⟩,⟨Z2599,(R Z7830 u99 99),Z2599,Z2599⟩,(R Z4203 u96 96)⟩,⟨⟨Z606,(R Z6412 u28 28),Z606,Z606⟩,⟨Z1759,(R Z7191 u24 24),Z1759,Z1759⟩,(R u121 Z2955 121),(R (R Z4582 u42 42) u60 60)⟩,⟨⟨(R Z780 u12 12),Z6664,(R Z780 u12 12),(R Z780 u12 12)⟩,⟨Z1954,(R Z7439 u24 24),Z1954,Z1954⟩,Z3384,(R (R (R Z5345 u26 26) u90 90) u96 96)⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R Z5685 u60 60),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u7 Z1146 7),Z6885,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2344,(R Z7735 u28 28),Z2344,Z2344⟩,Z3757⟩,⟨⟨(R u65 Z418 65),(R Z6196 u28 28),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u126 Z1546 126),(R Z7017 u99 99),(R u126 Z1546 126),(R u126 Z1546 126)⟩,Z2657,(R (R Z4283 u26 26) u90 90)⟩,⟨⟨Z651,Z6476,Z651,Z651⟩,⟨Z1824,(R Z7283 u108 108),Z1824,Z1824⟩,Z3102,(R (R Z4937 u26 26) u90 90)⟩,⟨⟨(R u65 Z849 65),Z6733,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u7 Z1986 7),(R Z7513 u24 24),(R u7 Z1986 7),(R u7 Z1986 7)⟩,Z3445,(R (R (R (R Z5376 u26 26) u42 42) u50 50) u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R (R (R Z5391 u26 26) u50 50) u90 90),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z859,Z6745,Z859,Z859⟩,⟨(R u7 Z1995 7),(R Z7522 u28 28),(R u7 Z1995 7),(R u7 Z1995 7)⟩,Z3455⟩,⟨⟨Z270,(R (R Z5748 u60 60) u117 117),Z270,Z270⟩,⟨(R u71 Z1163 71),(R Z6890 u24 24),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u126 Z2380 126),(R Z7742 u28 28),(R u126 Z2380 126),(R u126 Z2380 126)⟩,Z3787⟩,⟨⟨(R u65 Z428 65),Z6224,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1556,Z7024,Z1556,Z1556⟩,(R Z2664 u99 99),(R (R (R Z4299 u26 26) u90 90) u117 117)⟩,⟨⟨Z663,(R (R Z6496 u24 24) u28 28),Z663,Z663⟩,⟨Z1829,Z7302,Z1829,Z1829⟩,(R Z3119 u122 122),(R (R (R Z4946 u26 26) u50 50) u90 90)⟩⟩,⟨⟨⟨(R u65 Z28 65),Z5423,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z966 u84 84),(R Z6818 u24 24),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z2057,(R Z7613 u99 99),Z2057,Z2057⟩,Z3531⟩,⟨⟨(R u7 Z306 7),(R u58 Z5977 58),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u121 Z1276 121),Z6923,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2454,(R (R Z7778 u99 99) u108 108),Z2454,Z2454⟩,Z3866⟩,⟨⟨(R (R Z517 u12 12) u43 43),Z6288,(R (R Z517 u12 12) u43 43),(R (R Z517 u12 12) u43 43)⟩,⟨Z1659,(R Z7075 u99 99),Z1659,Z1659⟩,(R (R (R Z2740 u49 49) u54 54) u61 61),(R Z4371 u96 96)⟩,⟨⟨Z703,(R Z6552 u28 28),Z703,Z703⟩,⟨Z1871,Z7338,Z1871,Z1871⟩,(R u63 Z3231 63),Z5007⟩⟩,⟨⟨⟨(R u65 Z64 65),Z5483,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1051,(R Z6849 u99 99),Z1051,Z1051⟩,⟨(R u121 (R u107 Z2125 107) 121),(R (R Z7688 u24 24) u28 28),(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,Z3617⟩,⟨⟨(R u71 Z330 71),Z6036,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1384,Z6959,Z1384,Z1384⟩,⟨(R Z2505 u108 108),Z7809,(R Z2505 u108 108),(R Z2505 u108 108)⟩,Z4092⟩,⟨⟨(R u76 Z589 76),Z6356,(R u76 Z589 76),(R u76 Z589 76)⟩,⟨Z1744,Z7147,Z1744,Z1744⟩,(R (R (R Z2873 u117 117) u120 120) u127 127),(R Z4443 u96 96)⟩,⟨⟨(R u71 Z740 71),(R Z6616 u108 108),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R Z1922 u117 117),Z7375,(R Z1922 u117 117),(R Z1922 u117 117)⟩,Z3351,(R (R (R Z5323 u26 26) u90 90) u117 117)⟩⟩,⟨⟨⟨(R u20 Z160 20),Z5561,(R u20 Z160 20),(R u20 Z160 20)⟩,⟨Z1115,Z6872,Z1115,Z1115⟩,⟨(R u107 (R Z2241 u99 99) 107),(R (R Z7715 u24 24) u99 99),(R u107 (R Z2241 u99 99) 107),(R u107 (R Z2241 u99 99) 107)⟩,Z3670⟩,⟨⟨(R u71 Z366 71),Z6112,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1484,(R Z6990 u24 24),Z1484,Z1484⟩,⟨(R Z2610 u122 122),Z7848,(R Z2610 u122 122),(R Z2610 u122 122)⟩,Z4236⟩,⟨⟨Z623,Z6432,Z623,Z623⟩,⟨Z1764,(R Z7240 u24 24),Z1764,Z1764⟩,(R u121 Z2960 121),(R Z4635 u117 117)⟩,⟨⟨(R u76 Z797 76),Z6688,(R u76 Z797 76),(R u76 Z797 76)⟩,⟨Z1965,(R Z7457 u108 108),Z1965,Z1965⟩,Z3413,(R (R (R Z5353 u26 26) u42 42) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R (R Z5397 u26 26) u50 50) u90 90),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R (R Z911 u84 84) u90 90),Z6777,(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R u71 Z2012 71),Z7569,(R u71 Z2012 71),(R u71 Z2012 71)⟩,Z3470⟩,⟨⟨Z289,(R (R Z5855 u50 50) u60 60),Z289,Z289⟩,⟨(R u71 Z1171 71),(R Z6894 u99 99),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u126 Z2388 126),(R (R (R Z7750 u28 28) u99 99) u108 108),(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z3806⟩,⟨⟨Z440,Z6244,Z440,Z440⟩,⟨Z1574,(R Z7032 u108 108),Z1574,Z1574⟩,(R u56 (R u20 Z2673 20) 56),Z4315⟩,⟨⟨Z680,(R Z6512 u24 24),Z680,Z680⟩,⟨Z1833,Z7320,Z1833,Z1833⟩,(R u126 (R u121 Z3157 121) 126),Z4952⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z5427 u117 117),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u20 Z973 20),(R (R Z6832 u24 24) u99 99),(R u20 Z973 20),(R u20 Z973 20)⟩,⟨Z2071,Z7626,Z2071,Z2071⟩,Z3589⟩,⟨⟨(R u7 Z317 7),(R Z5992 u28 28),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R Z1282 u90 90),Z6927,(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2472,(R Z7787 u108 108),Z2472,Z2472⟩,Z3881⟩,⟨⟨(R u107 (R u76 Z523 76) 107),Z6304,(R u107 (R u76 Z523 76) 107),(R u107 (R u76 Z523 76) 107)⟩,⟨(R u65 Z1692 65),Z7095,(R u65 Z1692 65),(R u65 Z1692 65)⟩,(R u126 Z2815 126),Z4391⟩,⟨⟨(R u7 Z710 7),Z6572,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1888,(R (R Z7343 u24 24) u28 28),Z1888,Z1888⟩,(R u126 Z3302 126),(R Z5047 u117 117)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z5513 u96 96),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z1073 u117 117),(R Z6856 u99 99),(R Z1073 u117 117),(R Z1073 u117 117)⟩,⟨Z2180,(R (R (R Z7693 u24 24) u28 28) u108 108),Z2180,Z2180⟩,Z3632⟩,⟨⟨Z334,(R u58 Z6049 58),Z334,Z334⟩,⟨Z1389,(R Z6964 u99 99),Z1389,Z1389⟩,⟨(R u121 Z2542 121),(R Z7821 u99 99),(R u121 Z2542 121),(R u121 Z2542 121)⟩,(R Z4107 u117 117)⟩,⟨⟨(R (R u76 Z596 76) u108 108),(R Z6376 u99 99),(R (R u76 Z596 76) u108 108),(R (R u76 Z596 76) u108 108)⟩,⟨Z1752,(R Z7156 u99 99),Z1752,Z1752⟩,(R (R Z2877 u117 117) u127 127),(R (R Z4462 u60 60) u96 96)⟩,⟨⟨(R u71 Z748 71),(R Z6636 u99 99),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1928,(R Z7393 u108 108),Z1928,Z1928⟩,Z3359,(R (R Z5333 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z5596 u60 60) u96 96),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1126,Z6877,Z1126,Z1126⟩,⟨(R (R Z2319 u46 46) u61 61),(R (R Z7723 u24 24) u108 108),(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,Z3689⟩,⟨⟨(R u71 Z370 71),Z6168,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1495,(R Z6996 u28 28),Z1495,Z1495⟩,Z2619,(R (R Z4254 u26 26) u90 90)⟩,⟨⟨Z632,Z6448,Z632,Z632⟩,⟨(R Z1791 u43 43),(R Z7246 u24 24),(R Z1791 u43 43),(R Z1791 u43 43)⟩,(R (R u121 Z2964 121) u122 122),(R Z4660 u117 117)⟩,⟨⟨(R u1 Z814 1),Z6713,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1971,(R Z7469 u99 99),Z1971,Z1971⟩,Z3424,(R (R Z5358 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R (R Z5403 u26 26) u50 50) u90 90),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z915 u90 90),Z6791,(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R u71 Z2023 71),(R Z7579 u24 24),(R u71 Z2023 71),(R u71 Z2023 71)⟩,Z3503⟩,⟨⟨Z293,(R u58 Z5918 58),Z293,Z293⟩,⟨Z1177,Z6898,Z1177,Z1177⟩,⟨(R u126 Z2394 126),(R (R Z7759 u28 28) u108 108),(R u126 Z2394 126),(R u126 Z2394 126)⟩,Z3826⟩,⟨⟨(R u76 Z470 76),Z6260,(R u76 Z470 76),(R u76 Z470 76)⟩,⟨(R (R Z1602 u96 96) u127 127),Z7059,(R (R Z1602 u96 96) u127 127),(R (R Z1602 u96 96) u127 127)⟩,Z2700,Z4322⟩,⟨⟨Z684,(R Z6524 u24 24),Z684,Z684⟩,⟨Z1838,Z7324,Z1838,Z1838⟩,(R u126 Z3199 126),Z4967⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z5435 u96 96),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1023,(R Z6838 u24 24),Z1023,Z1023⟩,⟨(R Z2080 u120 120),(R Z7637 u24 24),(R Z2080 u120 120),(R Z2080 u120 120)⟩,Z3596⟩,⟨⟨(R u71 Z321 71),(R Z6004 u99 99),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R (R (R Z1364 u25 25) u28 28) u59 59),(R Z6936 u28 28),(R (R (R Z1364 u25 25) u28 28) u59 59),(R (R (R Z1364 u25 25) u28 28) u59 59)⟩,⟨Z2489,(R Z7793 u108 108),Z2489,Z2489⟩,Z3886⟩,⟨⟨(R u76 Z574 76),Z6316,(R u76 Z574 76),(R u76 Z574 76)⟩,⟨(R u65 Z1704 65),Z7102,(R u65 Z1704 65),(R u65 Z1704 65)⟩,Z2825,(R Z4405 u117 117)⟩,⟨⟨(R u7 Z719 7),(R u58 Z6581 58),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1897,(R Z7356 u28 28),Z1897,Z1897⟩,Z3321,(R Z5209 u96 96)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z5517 u96 96) u117 117),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1082,Z6860,Z1082,Z1082⟩,⟨(R Z2187 u122 122),(R (R Z7701 u24 24) u108 108),(R Z2187 u122 122),(R Z2187 u122 122)⟩,Z3644⟩,⟨⟨(R u7 Z339 7),Z6068,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1393,Z6973,Z1393,Z1393⟩,⟨Z2589,(R Z7826 u99 99),Z2589,Z2589⟩,Z4198⟩,⟨⟨Z602,Z6404,Z602,Z602⟩,⟨Z1756,(R Z7168 u108 108),Z1756,Z1756⟩,(R (R u56 (R (R Z2902 u24 24) u54 54) 56) u64 64),(R Z4539 u117 117)⟩,⟨⟨Z758,(R Z6652 u99 99),Z758,Z758⟩,⟨(R (R Z1948 u46 46) u54 54),(R Z7416 u99 99),(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,Z3376,(R (R (R Z5340 u26 26) u90 90) u96 96)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z5658,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u7 Z1141 7),Z6882,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2336,(R Z7731 u24 24),Z2336,Z2336⟩,Z3739⟩,⟨⟨(R u1 Z392 1),Z6184,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1499,(R Z7005 u108 108),Z1499,Z1499⟩,(R (R Z2635 u49 49) u59 59),(R (R (R Z4264 u26 26) u90 90) u96 96)⟩,⟨⟨Z647,Z6464,Z647,Z647⟩,⟨Z1821,(R Z7265 u99 99),Z1821,Z1821⟩,(R u121 (R u107 Z3058 107) 121),(R Z4704 u60 60)⟩,⟨⟨(R u65 Z843 65),Z6725,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1977,Z7500,Z1977,Z1977⟩,Z3430,(R (R (R Z5371 u26 26) u60 60) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R (R Z5410 u26 26) u60 60) u90 90),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z954,(R Z6808 u28 28),Z954,Z954⟩,⟨(R u56 Z2042 56),(R (R Z7590 u28 28) u99 99),(R u56 Z2042 56),(R u56 Z2042 56)⟩,Z3522⟩,⟨⟨Z297,(R u58 Z5950 58),Z297,Z297⟩,⟨(R (R Z1232 u96 96) u120 120),Z6912,(R (R Z1232 u96 96) u120 120),(R (R Z1232 u96 96) u120 120)⟩,⟨(R u107 Z2428 107),(R Z7769 u99 99),(R u107 Z2428 107),(R u107 Z2428 107)⟩,Z3830⟩,⟨⟨(R Z491 u90 90),Z6272,(R Z491 u90 90),(R Z491 u90 90)⟩,⟨(R (R (R (R Z1628 u24 24) u28 28) u30 30) u64 64),(R Z7064 u108 108),(R (R (R (R Z1628 u24 24) u28 28) u30 30) u64 64),(R (R (R (R Z1628 u24 24) u28 28) u30 30) u64 64)⟩,(R (R Z2715 u84 84) u120 120),Z4350⟩,⟨⟨Z699,(R Z6532 u24 24),Z699,Z699⟩,⟨Z1863,Z7329,Z1863,Z1863⟩,(R u126 Z3207 126),(R Z4992 u42 42)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z5439 u96 96) u117 117),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1044,(R Z6843 u28 28),Z1044,Z1044⟩,⟨(R u121 Z2115 121),Z7654,(R u121 Z2115 121),(R u121 Z2115 121)⟩,Z3613⟩,⟨⟨(R u71 Z326 71),Z6020,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1375,Z6940,Z1375,Z1375⟩,⟨(R Z2501 u108 108),(R Z7801 u99 99),(R Z2501 u108 108),(R Z2501 u108 108)⟩,(R Z4071 u96 96)⟩,⟨⟨(R u76 Z580 76),Z6332,(R u76 Z580 76),(R u76 Z580 76)⟩,⟨(R Z1735 u50 50),(R Z7126 u24 24),(R Z1735 u50 50),(R Z1735 u50 50)⟩,(R u63 (R u56 Z2834 56) 63),(R Z4422 u96 96)⟩,⟨⟨(R u7 Z725 7),Z6592,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R Z1918 u117 117),(R Z7366 u108 108),(R Z1918 u117 117),(R Z1918 u117 117)⟩,Z3326,(R (R (R Z5317 u26 26) u42 42) u90 90)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z5530 u60 60),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1105,(R Z6866 u99 99),Z1105,Z1105⟩,⟨(R (R u107 (R Z2237 u99 99) 107) u108 108),(R Z7707 u24 24),(R (R u107 (R Z2237 u99 99) 107) u108 108),(R (R u107 (R Z2237 u99 99) 107) u108 108)⟩,Z3651⟩,⟨⟨(R u71 Z362 71),Z6084,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1461,(R Z6983 u24 24),Z1461,Z1461⟩,⟨Z2602,Z7835,Z2602,Z2602⟩,Z4223⟩,⟨⟨Z609,Z6416,Z609,Z609⟩,⟨Z1760,(R Z7204 u24 24),Z1760,Z1760⟩,(R u121 Z2956 121),(R (R Z4584 u42 42) u60 60)⟩,⟨⟨(R u76 Z785 76),Z6672,(R u76 Z785 76),(R u76 Z785 76)⟩,⟨Z1957,(R (R Z7440 u24 24) u108 108),Z1957,Z1957⟩,Z3385,(R (R (R (R Z5346 u26 26) u50 50) u90 90) u96 96)⟩⟩,⟨⟨⟨Z247,(R Z5691 u60 60),Z247,Z247⟩,⟨(R u7 Z1148 7),Z6886,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2345,(R Z7736 u28 28),Z2345,Z2345⟩,Z3759⟩,⟨⟨(R u65 Z421 65),Z6200,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R (R Z1547 u90 90) u96 96),(R (R Z7018 u99 99) u108 108),(R (R Z1547 u90 90) u96 96),(R (R Z1547 u90 90) u96 96)⟩,(R Z2660 u99 99),(R (R Z4288 u26 26) u90 90)⟩,⟨⟨Z652,(R Z6480 u108 108),Z652,Z652⟩,⟨Z1825,Z7290,Z1825,Z1825⟩,Z3104,(R (R Z4938 u26 26) u90 90)⟩,⟨⟨(R u65 Z851 65),(R Z6737 u24 24),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u7 Z1987 7),(R (R Z7515 u24 24) u99 99),(R u7 Z1987 7),(R u7 Z1987 7)⟩,Z3446,(R (R (R Z5377 u26 26) u42 42) u90 90)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p23617 ok23617)
