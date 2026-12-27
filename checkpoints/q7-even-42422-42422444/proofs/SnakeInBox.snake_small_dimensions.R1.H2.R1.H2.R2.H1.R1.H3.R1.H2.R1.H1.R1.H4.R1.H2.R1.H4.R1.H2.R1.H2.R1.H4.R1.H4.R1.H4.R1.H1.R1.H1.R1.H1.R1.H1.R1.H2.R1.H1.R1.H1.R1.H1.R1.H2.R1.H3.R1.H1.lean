import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1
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
private def s33389 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3490125) (lf 7305604284502109274124) (lf 90117)) (node (lf 12013854883) (lf 9060401206) (lf 8781695121958818873412) (lf 12013854883)) (node (lf 56630687899719) (lf 126457528238156) (lf 56630687899719) (lf 56630687899719)) (node (lf 8121032777) (lf 1008926169741606998) (lf 8121032777) (lf 8121032777))) (node (node (lf 1663115) (lf 3219847) (lf 909828289731313684) (lf 1663115)) (node (lf 11068532857727317475340) (lf 123151745449991) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 1062962225558880396) (lf 918828889097732140) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 1859795) (lf 111058526748704) (lf 1859795) (lf 1859795))) (node (node (lf 1812127763) (lf 837755301658050588) (lf 7305793443383040573466) (lf 1812127763)) (node (lf 29140480991253) (lf 918828892184739884) (lf 29140480991253) (lf 29140480991253)) (node (lf 1117015867454455960) (lf 136347495612468) (lf 1117015867454455960) (lf 1117015867454455960)) (node (lf 2105569) (lf 891789696731021320) (lf 2105569) (lf 2105569))) (node (node (lf 6862900449933387776138) (lf 864785695783780396) (lf 972886382303821862) (lf 6862900449933387776138)) (node (lf 175926223028256) (lf 11543429164) (lf 175926223028256) (lf 175926223028256)) (node (lf 15369789635) (lf 105558888316992) (lf 15369789635) (lf 15369789635)) (node (lf 3326241) (lf 1044926379994693640) (lf 3326241) (lf 3326241)))) (node (node (node (lf 1138823) (lf 3391835) (lf 7305703363693911605260) (lf 1138823)) (node (lf 125355869642914) (lf 102263641784378) (lf 125355869642914) (lf 125355869642914)) (node (lf 4899528773) (lf 125358956118106) (lf 4899528773) (lf 4899528773)) (node (lf 13355929156955920744490) (lf 134700106678280) (lf 13355929156955920744490) (lf 13355929156955920744490))) (node (node (lf 112711552835717) (lf 123154362793995) (lf 891795194289324054) (lf 112711552835717)) (node (lf 6936768500368374268044) (lf 125353386082390) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 14966972619) (lf 1008900881645305900) (lf 14966972619) (lf 14966972619)) (node (lf 7986667575) (lf 1103489671985922086) (lf 7986667575) (lf 7986667575))) (node (node (lf 10182836931262867980292) (lf 85770967531548) (lf 127555697704992) (lf 10182836931262867980292)) (node (lf 16644571321) (lf 112160387448908) (lf 16644571321) (lf 16644571321)) (node (lf 999920078253801626) (lf 918839882200645686) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 3482023) (lf 1044916484389896200) (lf 3482023) (lf 3482023))) (node (node (lf 121506572230797) (lf 94567328989228) (lf 8560199070791429079082) (lf 121506572230797)) (node (lf 5570601027) (lf 15301640244) (lf 5570601027) (lf 5570601027)) (node (lf 130307766132963) (lf 918844280784126024) (lf 130307766132963) (lf 130307766132963)) (node (lf 3457325) (lf 107764488110088) (lf 3457325) (lf 3457325)))) (node (node (node (lf 1409392645) (lf 3391845) (lf 972888579582279692) (lf 1409392645)) (node (lf 126455515504774) (lf 105558888153099) (lf 126455515504774) (lf 126455515504774)) (node (lf 1044953874296258756) (lf 94563637559340) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 1957999) (lf 666609718516678668) (lf 1957999) (lf 1957999))) (node (node (lf 1187979) (lf 105563317919808) (lf 7305793441184017317910) (lf 1187979)) (node (lf 7449600047) (lf 1117015860944044043) (lf 7449600047) (lf 7449600047)) (node (lf 1728595) (lf 1116994970222805044) (lf 1728595) (lf 1728595)) (node (lf 9445854497302812360920) (lf 1103509463866605616) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 84023517546408279781031942) (lf 12886007872) (lf 7453250307880231714852) (lf 84023517546408279781031942)) (node (lf 105015911276715) (lf 126454307012636) (lf 105015911276715) (lf 105015911276715)) (node (lf 105784551419033653416149022) (lf 1008918473160097846) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3162383) (lf 747682203089190920) (lf 3162383) (lf 3162383))) (node (node (lf 6375596059) (lf 112155286732811) (lf 1044953872617766960) (lf 6375596059)) (node (lf 42336097181763) (lf 109963645616186) (lf 42336097181763) (lf 42336097181763)) (node (lf 57731273252903) (lf 1026930673317609544) (lf 57731273252903) (lf 57731273252903)) (node (lf 3522871) (lf 999907975236206600) (lf 3522871) (lf 3522871)))) (node (node (node (lf 581639) (lf 3457393) (lf 855765297221861396) (lf 581639)) (node (lf 6862972516324592599178) (lf 1117002668079775816) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 981897982089117834) (lf 7527136367765052981292) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 958563) (lf 1103509461987557396) (lf 958563) (lf 958563))) (node (node (lf 1140957193) (lf 123155503997024) (lf 7453232287984164061210) (lf 1140957193)) (node (lf 106114751766673) (lf 11543969836) (lf 106114751766673) (lf 106114751766673)) (node (lf 1531287650685190164) (lf 1117002666804314164) (lf 1531287650685190164) (lf 1531287650685190164)) (node (lf 17249001711) (lf 1103509465611436106) (lf 17249001711) (lf 17249001711))) (node (node (lf 32437673631771) (lf 15301927012) (lf 828759099599880230) (lf 32437673631771)) (node (lf 1564735) (lf 837755299711893532) (lf 1564735) (lf 1564735)) (node (lf 1153045214564942040) (lf 1117012562409111606) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3162395) (lf 127550328406024) (lf 3162395) (lf 3162395))) (node (node (lf 10625756950164884652048) (lf 136348502523956) (lf 1044946176573243466) (lf 10625756950164884652048)) (node (lf 125907840344261) (lf 12885770304) (lf 125907840344261) (lf 125907840344261)) (node (lf 131407143297191) (lf 9150621000632472748108) (lf 131407143297191) (lf 131407143297191)) (node (lf 3522881) (lf 828743704692031500) (lf 3522881) (lf 3522881))))) (node (node (node (node (lf 155659) (lf 3342673) (lf 855760899175350284) (lf 155659)) (node (lf 8338730055520019054755) (lf 119852807667723) (lf 1044953874362597450) (lf 8338730055520019054755)) (node (lf 98531217785703672605851654) (lf 14630469716) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 136904835899593) (lf 1117015860944044118) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 42334217805837) (lf 3441021) (lf 7453367392674450538516) (lf 42334217805837)) (node (lf 97318390292621) (lf 126452897726548) (lf 97318390292621) (lf 97318390292621)) (node (lf 1695823) (lf 1008900880974118956) (lf 1695823) (lf 1695823)) (node (lf 991349) (lf 1103478676735262756) (lf 991349) (lf 991349))) (node (node (lf 12013707411) (lf 918820095219302428) (lf 972888580521803802) (lf 12013707411)) (node (lf 11363716796102272647188) (lf 1116987275789402156) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 1558297154224275482) (lf 1117012562409111604) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 17248821441) (lf 675621309442588680) (lf 17248821441) (lf 17248821441))) (node (node (lf 1286173) (lf 94567060373548) (lf 8560199068592405823526) (lf 1286173)) (node (lf 106115691389105) (lf 126455380754476) (lf 106115691389105) (lf 106115691389105)) (node (lf 1035953273856082082) (lf 1116998268757901376) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3162407) (lf 855777391849848840) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1204363) (lf 3539291) (lf 891813890684928012) (lf 1204363)) (node (lf 125355869642884) (lf 1026922976333217803) (lf 125355869642884) (lf 125355869642884)) (node (lf 4899528713) (lf 125359358771296) (lf 4899528713) (lf 4899528713)) (node (lf 7315742797) (lf 91267317153800) (lf 7315742797) (lf 7315742797))) (node (node (lf 7527046280383705464964) (lf 85772107743243) (lf 828753600967917590) (lf 7527046280383705464964)) (node (lf 8707709974640019669132) (lf 136347495612427) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 16040845519) (lf 1035922479409578028) (lf 16040845519) (lf 16040845519)) (node (lf 2039929) (lf 1103509463195516966) (lf 2039929) (lf 2039929))) (node (node (lf 86321931657349) (lf 1116978478823964700) (lf 1044942872669356064) (lf 86321931657349)) (node (lf 136352328261784) (lf 125354526982244) (lf 136352328261784) (lf 136352328261784)) (node (lf 14832853197) (lf 105560230330422) (lf 14832853197) (lf 14832853197)) (node (lf 3178761) (lf 738672804676943880) (lf 3178761) (lf 3178761))) (node (node (lf 990878240020267148) (lf 3624304651) (lf 118759605272624) (lf 990878240020267148)) (node (lf 97322144410151951708749891) (lf 12482723894) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 130307766132933) (lf 9150503904843137646664) (lf 130307766132933) (lf 130307766132933)) (node (lf 3244337) (lf 122058139484168) (lf 3244337) (lf 3244337)))) (node (node (node (lf 4630683653) (lf 3539301) (lf 7305586274501646270484) (lf 4630683653)) (node (lf 32438613270563) (lf 1116998270033264704) (lf 32438613270563) (lf 32438613270563)) (node (lf 58829979623499) (lf 1026915279751774252) (lf 58829979623499) (lf 58829979623499)) (node (lf 16040911055) (lf 134702523580428) (lf 16040911055) (lf 16040911055))) (node (node (lf 1695889) (lf 112160387686476) (lf 8560199059796312801302) (lf 1695889)) (node (lf 16040468655) (lf 1117018059967332363) (lf 16040468655) (lf 16040468655)) (node (lf 6107619411) (lf 1008911876090232884) (lf 6107619411) (lf 6107619411)) (node (lf 25502318700) (lf 111063023394890) (lf 25502318700) (lf 25502318700))) (node (node (lf 86871620378758) (lf 13691314252) (lf 8560081973902582349860) (lf 86871620378758)) (node (lf 855787295844221098) (lf 6862963500321660567580) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 15101321435) (lf 119852807913526) (lf 15101321435) (lf 15101321435)) (node (lf 3293455) (lf 891797393312530440) (lf 3293455) (lf 3293455))) (node (node (lf 10671579287) (lf 9328820276) (lf 118760007991358) (lf 10671579287)) (node (lf 46734412161093) (lf 123157785346106) (lf 46734412161093) (lf 46734412161093)) (node (lf 108203214782563847118798886) (lf 1008918473160163404) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3473723) (lf 1044946171204288520) (lf 3473723) (lf 3473723)))) (node (node (node (lf 1188959098322862084) (lf 3424627) (lf 6493992585651732906004) (lf 1188959098322862084)) (node (lf 837765199679471754) (lf 981896874993221643) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 5167947789) (lf 8486367059599694495788) (lf 5167947789) (lf 5167947789)) (node (lf 974899) (lf 134704671146006) (lf 974899) (lf 974899))) (node (node (lf 2214731785) (lf 136349643497592) (lf 7305676349792728727578) (lf 2214731785)) (node (lf 864788446912544912) (lf 12886147136) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 12618104422856248672326) (lf 1008918473160097844) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 17248936127) (lf 1103512766159634536) (lf 17248936127) (lf 17248936127))) (node (node (lf 85231410240267290920763402) (lf 15436177510) (lf 882806693175001126) (lf 85231410240267290920763402)) (node (lf 34638576148527) (lf 9150503880653881835548) (lf 34638576148527) (lf 34638576148527)) (node (lf 140752589668568) (lf 136347495776310) (lf 140752589668568) (lf 140752589668568)) (node (lf 3293467) (lf 101166075904008) (lf 3293467) (lf 3293467))) (node (node (lf 1335331) (lf 102263909990454) (lf 7453367415764194721854) (lf 1335331)) (node (lf 1026932878649893058) (lf 13422477384) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 8781695141208057757862) (lf 7114244180) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3195205) (lf 7453151215494289850380) (lf 3195205) (lf 3195205))))) (node (node (node (node (lf 548883) (lf 3473749) (lf 8560027917512914272268) (lf 548883)) (node (lf 29140078338053) (lf 9060565046) (lf 29140078338053) (lf 29140078338053)) (node (lf 127007083520195) (lf 868436) (lf 127007083520195) (lf 127007083520195)) (node (lf 136355080093896) (lf 9150593986731289870426) (lf 136355080093896) (lf 136355080093896))) (node (node (lf 81000834017453136398098442) (lf 3383707) (lf 8191246162823429537812) (lf 81000834017453136398098442)) (node (lf 130303739125901) (lf 136348502523988) (lf 130303739125901) (lf 130303739125901)) (node (lf 909391) (lf 981879282807259180) (lf 909391) (lf 909391)) (node (lf 2040053) (lf 909817292534661156) (lf 2040053) (lf 2040053))) (node (node (lf 14161207443) (lf 85767678558219) (lf 909818389160312864) (lf 14161207443)) (node (lf 34638307581975) (lf 112160387203126) (lf 34638307581975) (lf 34638307581975)) (node (lf 122610379350171) (lf 125351439925300) (lf 122610379350171) (lf 122610379350171)) (node (lf 3227907) (lf 792714901499052040) (lf 3227907) (lf 3227907))) (node (node (lf 18143888187405) (lf 94567328825388) (lf 8560081977201117233194) (lf 18143888187405)) (node (lf 869299194305118384) (lf 12482723892) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 59930162520101) (lf 8412697187890150195264) (lf 59930162520101) (lf 59930162520101)) (node (lf 3309863) (lf 1044928579017981960) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1597587) (lf 3277151) (lf 7305766414088694906892) (lf 1597587)) (node (lf 10847144907794593103878) (lf 1116994970222805003) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 57729259970569) (lf 126459138850916) (lf 57729259970569) (lf 57729259970569)) (node (lf 892973) (lf 134703328296968) (lf 892973) (lf 892973))) (node (node (lf 385041) (lf 94568200896523) (lf 7305703369191469744150) (lf 385041)) (node (lf 3288719399) (lf 1026940568519524363) (lf 3288719399) (lf 3288719399)) (node (lf 647241) (lf 112155286749236) (lf 647241) (lf 647241)) (node (lf 206716307144808) (lf 1103509463463952426) (lf 206716307144808) (lf 206716307144808))) (node (node (lf 83572884127876) (lf 1105972) (lf 118760812396576) (lf 83572884127876)) (node (lf 1414164371814629418) (lf 10469425180) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 14832738461) (lf 109956934729782) (lf 14832738461) (lf 14832738461)) (node (lf 3293449) (lf 101165136265224) (lf 3293449) (lf 3293449))) (node (node (lf 990895282651824268) (lf 102263909990452) (lf 7453367408067613327408) (lf 990895282651824268)) (node (lf 15235326147) (lf 704566) (lf 15235326147) (lf 15235326147)) (node (lf 9003074085041039229092) (lf 109958277005384) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3391797) (lf 891817184522125320) (lf 3391797) (lf 3391797)))) (node (node (node (lf 13221601413) (lf 3391851) (lf 6272586620770541846548) (lf 13221601413)) (node (lf 58827831861283) (lf 981894675969933323) (lf 58827831861283) (lf 58827831861283)) (node (lf 99740291179273090748661770) (lf 864785690750533676) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 7449976881) (lf 134704671064076) (lf 7449976881) (lf 7449976881))) (node (node (lf 1302663) (lf 10201235467) (lf 855768595756744730) (lf 1302663)) (node (lf 12819226791) (lf 1117019160754192486) (lf 12819226791) (lf 12819226791)) (node (lf 6107586579) (lf 1116998268757737524) (lf 6107586579) (lf 6107586579)) (node (lf 2105533) (lf 1103492972131467326) (lf 2105533) (lf 2105533))) (node (node (lf 119309428007063) (lf 688139) (lf 7453367401470543560740) (lf 119309428007063)) (node (lf 855786745484361882) (lf 774704904928591900) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 14967070927) (lf 136347495596086) (lf 14967070927) (lf 14967070927)) (node (lf 3227925) (lf 96760244731912) (lf 3227925) (lf 3227925))) (node (node (lf 14966579351) (lf 119855827861556) (lf 909834889216999492) (lf 14966579351)) (node (lf 46734412128261) (lf 109964048269376) (lf 46734412128261) (lf 46734412128261)) (node (lf 131407277777095) (lf 1117004865827684428) (lf 131407277777095) (lf 131407277777095)) (node (lf 3244351) (lf 1071984262045827080) (lf 3244351) (lf 3244351)))) (node (node (node (lf 1138699) (lf 3375481) (lf 828753600833699860) (lf 1138699)) (node (lf 59926672416811) (lf 112157300195339) (lf 59926672416811) (lf 59926672416811)) (node (lf 130305886871749) (lf 900814489111822380) (lf 130305886871749) (lf 130305886871749)) (node (lf 13651122103079349665842) (lf 1103490770692259866) (lf 13651122103079349665842) (lf 13651122103079349665842))) (node (node (lf 270353) (lf 10470121500) (lf 7305703371390492999706) (lf 270353)) (node (lf 3691421747) (lf 1245270) (lf 3691421747) (lf 3691421747)) (node (lf 123709622395033) (lf 119852807913524) (lf 123709622395033) (lf 123709622395033)) (node (lf 16577716415) (lf 76967961526280) (lf 16577716415) (lf 16577716415))) (node (node (lf 102815008792731) (lf 16643981323) (lf 999900283486847014) (lf 102815008792731)) (node (lf 12953575599) (lf 1116978477548781596) (lf 12953575599) (lf 12953575599)) (node (lf 7181475939) (lf 102261695627322) (lf 7181475939) (lf 7181475939)) (node (lf 3440925) (lf 765703198936973320) (lf 3440925) (lf 3440925))) (node (node (lf 2886000675) (lf 109955995058183) (lf 1044953873557291070) (lf 2886000675)) (node (lf 1026932878448541828) (lf 126457259802696) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 1908841) (lf 1117012562409111636) (lf 1908841) (lf 1908841)) (node (lf 3227975) (lf 8781316788803793485836) (lf 3227975) (lf 3227975))))) (node (node (node (node (lf 1138821) (lf 3408215) (lf 828755799320117260) (lf 1138821)) (node (lf 10773348923200854310916) (lf 900822184887795723) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 1035937878814244998) (lf 15301640278) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 58830516477995) (lf 1117015860944126048) (lf 58830516477995) (lf 58830516477995))) (node (node (lf 112710479126669) (lf 9060122635) (lf 693636808134836246) (lf 112710479126669)) (node (lf 103915728511117) (lf 119856096297046) (lf 103915728511117) (lf 103915728511117)) (node (lf 6375989319) (lf 1116987273641639980) (lf 6375989319) (lf 6375989319)) (node (lf 8121147479) (lf 1103512761596231716) (lf 8121147479) (lf 8121147479))) (node (node (lf 1220629) (lf 1026906483658555403) (lf 909823886718533664) (lf 1220629)) (node (lf 11437512780695877238806) (lf 102264782798906) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 122610245001371) (lf 102260219002934) (lf 122610245001371) (lf 122610245001371)) (node (lf 3318163) (lf 891794094777597960) (lf 3318163) (lf 3318163))) (node (node (lf 86322065875085) (lf 1008900880973791243) (lf 8560172049193664806954) (lf 86322065875085)) (node (lf 1153027620096901296) (lf 688180) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 107598678076773038304280644) (lf 9150593972437638709312) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3244331) (lf 891809487940616200) (lf 3244331) (lf 3244331)))) (node (node (node (lf 872488965) (lf 3490145) (lf 8560172032700990390284) (lf 872488965)) (node (lf 127005338427555) (lf 105562176651328) (lf 127005338427555) (lf 127005338427555)) (node (lf 128107668906183) (lf 136354877866086) (lf 128107668906183) (lf 128107668906183)) (node (lf 15906676941) (lf 134703730999304) (lf 15906676941) (lf 15906676941))) (node (node (lf 385055) (lf 10201653302) (lf 909828289865531414) (lf 385055)) (node (lf 4228243499) (lf 1026943867054456843) (lf 4228243499) (lf 4228243499)) (node (lf 794701) (lf 123151745204276) (lf 794701) (lf 794701)) (node (lf 136905775325369) (lf 1103490772168654896) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 47832446984211) (lf 442379) (lf 828753601907441700) (lf 47832446984211)) (node (lf 105016045559979) (lf 10469687324) (lf 105016045559979) (lf 105016045559979)) (node (lf 53332690034767) (lf 109958276907062) (lf 53332690034767) (lf 53332690034767)) (node (lf 3244301) (lf 909809593067159560) (lf 3244301) (lf 3244301))) (node (node (lf 4228128799) (lf 109960223064116) (lf 972888581998198832) (lf 4228128799)) (node (lf 14161633475) (lf 15435874358) (lf 14161633475) (lf 14161633475)) (node (lf 1892455) (lf 9150566955237920948296) (lf 1892455) (lf 1892455)) (node (lf 3522869) (lf 118760409694216) (lf 3522869) (lf 3522869)))) (node (node (node (lf 1105927) (lf 3285391) (lf 7453178241490100633620) (lf 1105927)) (node (lf 90068884532267569981440010) (lf 109960223342664) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 120410282221763) (lf 981879282806997036) (lf 120410282221763) (lf 120410282221763)) (node (lf 893033) (lf 1103473178103300116) (lf 893033) (lf 893033))) (node (node (lf 1695903) (lf 119856969080922) (lf 7453223280784909303834) (lf 1695903)) (node (lf 4362477615) (lf 10470227996) (lf 4362477615) (lf 4362477615)) (node (lf 46734814781461) (lf 981894675969933364) (lf 46734814781461) (lf 46734814781461)) (node (lf 1941725) (lf 1103512763743715396) (lf 1941725) (lf 1941725))) (node (node (lf 972878684850667668) (lf 14630838362) (lf 972888581192892452) (lf 972878684850667668)) (node (lf 12953559213) (lf 1026906483658768412) (lf 12953559213) (lf 12953559213)) (node (lf 6510338081) (lf 7114244150) (lf 6510338081) (lf 6510338081)) (node (lf 3227927) (lf 108856349032456) (lf 3227927) (lf 3227927))) (node (node (lf 53330676293663) (lf 125351036878859) (lf 999907981276201030) (lf 53330676293663)) (node (lf 97926681115941660810297348) (lf 119859653066816) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 131407143526599) (lf 1008918473831350348) (lf 131407143526599) (lf 131407143526599)) (node (lf 3375425) (lf 6051198665889813790732) (lf 3375425) (lf 3375425)))) (node (node (node (lf 614411) (lf 3473785) (lf 7453250299084138692628) (lf 614411)) (node (lf 26941055082509) (lf 9060401236) (lf 26941055082509) (lf 26941055082509)) (node (lf 121509793800333) (lf 9150485875051465343020) (lf 121509793800333) (lf 121509793800333)) (node (lf 2007219) (lf 134701985955872) (lf 2007219) (lf 2007219))) (node (node (lf 1204243) (lf 85765396856843) (lf 909828290133966874) (lf 1204243)) (node (lf 3691405331) (lf 15436284006) (lf 3691405331) (lf 3691405331)) (node (lf 123159866572952) (lf 136347495596084) (lf 123159866572952) (lf 123159866572952)) (node (lf 140753998954686) (lf 792710503452475400) (lf 140753998954686) (lf 140753998954686))) (node (node (lf 120409073885339) (lf 94567328546860) (lf 7453340380972290916390) (lf 120409073885339)) (node (lf 864796144299262110) (lf 105564659515436) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 6913024035) (lf 9150485886046581620800) (lf 6913024035) (lf 6913024035)) (node (lf 3178785) (lf 882796790993436680) (lf 3178785) (lf 3178785))) (node (node (lf 11476967587) (lf 112155286749195) (lf 8560181070686570725444) (lf 11476967587)) (node (lf 47833655337027) (lf 13690912844) (lf 47833655337027) (lf 47833655337027)) (node (lf 8121032807) (lf 1035953265466703956) (lf 8121032807) (lf 8121032807)) (node (lf 3162443) (lf 6125012663782550487052) (lf 3162443) (lf 3162443)))))) (node (node (node (node (node (lf 155653) (lf 3178833) (lf 7453178237092054122508) (lf 155653)) (node (lf 15235080355) (lf 5771804683) (lf 8560199086184591867974) (lf 15235080355)) (node (lf 47834057990211) (lf 13691076684) (lf 47834057990211) (lf 47834057990211)) (node (lf 136904835916005) (lf 119853881704534) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 1155085) (lf 3375485) (lf 7305766418486741418004) (lf 1155085)) (node (lf 11068532859376786243596) (lf 123151745449995) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 1062970472097464460) (lf 9150503889449974857772) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 1859763) (lf 16443441184) (lf 1859763) (lf 1859763))) (node (node (lf 5570256915) (lf 864776894657298443) (lf 8560172040397571784730) (lf 5570256915)) (node (lf 1387137825643986964) (lf 94568201224236) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 1794139) (lf 1008926169741606964) (lf 1794139) (lf 1794139)) (node (lf 2105537) (lf 909804095508938760) (lf 2105537) (lf 2105537))) (node (node (lf 8043492070650799079562) (lf 900814492534374444) (lf 8560181054193896308774) (lf 8043492070650799079562)) (node (lf 175926222913568) (lf 119858310889516) (lf 175926222913568) (lf 175926222913568)) (node (lf 15369789603) (lf 1008911876090396736) (lf 15369789603) (lf 15369789603)) (node (lf 3178789) (lf 1071947978161569800) (lf 3178789) (lf 3178789)))) (node (node (node (lf 1204359) (lf 3440987) (lf 7453277316283856453644) (lf 1204359)) (node (lf 1026915284114751620) (lf 102260353220619) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 57729259987013) (lf 126458467762266) (lf 57729259987013) (lf 57729259987013)) (node (lf 1941613) (lf 82471224000520) (lf 1941613) (lf 1941613))) (node (node (lf 112711552966797) (lf 136348770959367) (lf 909809593067241494) (lf 112711552966797)) (node (lf 8707709976289488486564) (lf 126452897726550) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 16040714443) (lf 9150593961442522431532) (lf 16040714443) (lf 16040714443)) (node (lf 2040055) (lf 1103490771497566246) (lf 2040055) (lf 2040055))) (node (node (lf 10182981046450943836164) (lf 85769020735499) (lf 891817184522125344) (lf 10182981046450943836164)) (node (lf 136352328261784) (lf 10201415764) (lf 136352328261784) (lf 136352328261784)) (node (lf 990912328639266970) (lf 105558753935414) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3514795) (lf 1071938082556772360) (lf 3514795) (lf 3514795))) (node (node (lf 103914386137229) (lf 1116987273641295879) (lf 8781559999676346351658) (lf 103914386137229)) (node (lf 6644342851) (lf 15435874356) (lf 6644342851) (lf 6644342851)) (node (lf 128108474425541) (lf 8412634141893413404744) (lf 128108474425541) (lf 128108474425541)) (node (lf 3522861) (lf 108863999754248) (lf 3522861) (lf 3522861)))) (node (node (node (lf 2483134469) (lf 3424613) (lf 8781559983183671934988) (lf 2483134469)) (node (lf 1035923583015338118) (lf 1026926277217255488) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 127557845983430) (lf 94563771777068) (lf 127557845983430) (lf 127557845983430)) (node (lf 7449960551) (lf 1103463281961631756) (lf 7449960551) (lf 7449960551))) (node (node (lf 1187975) (lf 105563317338123) (lf 7453376400973216923670) (lf 1187975)) (node (lf 11879702699) (lf 1117015862219309152) (lf 11879702699) (lf 11879702699)) (node (lf 5839167571) (lf 900825483422728244) (lf 5839167571) (lf 5839167571)) (node (lf 9445854497302812360888) (lf 1103512762401538096) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 711652314142883974) (lf 12885426187) (lf 8560054952304818077732) (lf 711652314142883974)) (node (lf 105015911276699) (lf 10469851164) (lf 105015911276699) (lf 105015911276699)) (node (lf 12913153249393756454942) (lf 112157300195382) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3211535) (lf 101165404733448) (lf 3211535) (lf 3211535))) (node (node (lf 4228112407) (lf 112159514787892) (lf 1071975470382039088) (lf 4228112407)) (node (lf 46734143692867) (lf 112162668904506) (lf 46734143692867) (lf 46734143692867)) (node (lf 56631493189671) (lf 9150611991234194735176) (lf 56631493189671) (lf 56631493189671)) (node (lf 3359035) (lf 1044943972181000200) (lf 3359035) (lf 3359035)))) (node (node (node (lf 1237127) (lf 3482023) (lf 891794094777696276) (lf 1237127)) (node (lf 783720904639398026) (lf 112155823800331) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 1679437) (lf 864785692092792876) (lf 1679437) (lf 1679437)) (node (lf 958547) (lf 1103478675795738646) (lf 958547) (lf 958547))) (node (node (lf 2214731789) (lf 125354527219812) (lf 6494019610548032061466) (lf 2214731789)) (node (lf 864788446912544912) (lf 1245236) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 47834326425623) (lf 112155823800372) (lf 47834326425623) (lf 47834326425623)) (node (lf 17249001695) (lf 1103512764146368586) (lf 17249001695) (lf 17249001695))) (node (node (lf 50031738724379) (lf 15301959780) (lf 7305703377987562766374) (lf 50031738724379)) (node (lf 35738356244535) (lf 8265042150715703230492) (lf 35738356244535) (lf 35738356244535)) (node (lf 123709958095064) (lf 123152416636982) (lf 123709958095064) (lf 123709958095064)) (node (lf 3195163) (lf 130849265942536) (lf 3195163) (lf 3195163))) (node (node (lf 10625756967207516225564) (lf 136347495333899) (lf 122060287705182) (lf 10625756967207516225564)) (node (lf 112713432342661) (lf 136352327729216) (lf 112713432342661) (lf 112713432342661)) (node (lf 135805189808295) (lf 1117004865827848268) (lf 135805189808295) (lf 135805189808295)) (node (lf 3547567) (lf 7010429357724455305228) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 286731) (lf 3375445) (lf 891789696731185164) (lf 286731)) (node (lf 1351717) (lf 123151745204235) (lf 1071984269159415912) (lf 1351717)) (node (lf 98531217821735768226848774) (lf 15033172052) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 1117020816129425608) (lf 125351439925334) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 80999653353768227677749252) (lf 3473789) (lf 8560172037099036901396) (lf 80999653353768227677749252)) (node (lf 130304007577771) (lf 126453166162004) (lf 130304007577771) (lf 130304007577771)) (node (lf 647243) (lf 1035922479140995116) (lf 647243) (lf 647243)) (node (lf 958565) (lf 134702523777060) (lf 958565) (lf 958565))) (node (node (lf 14161191059) (lf 85770967351324) (lf 891802890870751264) (lf 14161191059)) (node (lf 1387172460461588500) (lf 112160387203124) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 1558297154224209946) (lf 123152416636980) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3162371) (lf 693635708220506120) (lf 3162371) (lf 3162371))) (node (node (lf 18143888236565) (lf 94563637493771) (lf 8781559997477323096102) (lf 18143888236565)) (node (lf 141300197744817) (lf 11543593004) (lf 141300197744817) (lf 141300197744817)) (node (lf 1876069) (lf 1026926274868330560) (lf 1876069) (lf 1876069)) (node (lf 3211559) (lf 882798990016725000) (lf 3211559) (lf 3211559)))) (node (node (node (lf 1335435) (lf 3162463) (lf 909828289194442764) (lf 1335435)) (node (lf 1368103) (lf 1035930177937129530) (lf 1368103) (lf 1368103)) (node (lf 57729259986953) (lf 126458870415456) (lf 57729259986953) (lf 57729259986953)) (node (lf 7315742765) (lf 134701314785288) (lf 7315742765) (lf 7315742765))) (node (node (lf 7527046286980775231620) (lf 85772108652572) (lf 7305658333195195957270) (lf 7527046286980775231620)) (node (lf 8707709976289488437388) (lf 1008926172358901850) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 1071978770998051014) (lf 1116987273641803820) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 1693419988264583272) (lf 1103512761730449446) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 702645114753925252) (lf 11543830572) (lf 909835981346619424) (lf 702645114753925252)) (node (lf 1531963) (lf 136349643374698) (lf 1531963) (lf 1531963)) (node (lf 14832853149) (lf 1116998268757737526) (lf 14832853149) (lf 14832853149)) (node (lf 3211529) (lf 747680004065902600) (lf 3211529) (lf 3211529))) (node (node (lf 990895282651873428) (lf 9328574516) (lf 999900284157935664) (lf 990895282651873428)) (node (lf 13356277955) (lf 13422362678) (lf 13356277955) (lf 13356277955)) (node (lf 130307766132901) (lf 109956934828104) (lf 130307766132901) (lf 130307766132901)) (node (lf 3260721) (lf 127555697704968) (lf 3260721) (lf 3260721)))) (node (node (node (lf 4630814725) (lf 3408231) (lf 7453160227091591118868) (lf 4630814725)) (node (lf 58827831877675) (lf 109960491597896) (lf 58827831877675) (lf 58827831877675)) (node (lf 58829174300739) (lf 1035922479140732972) (lf 58829174300739) (lf 58829174300739)) (node (lf 16040911023) (lf 891789699885613068) (lf 16040911023) (lf 16040911023))) (node (node (lf 1302667) (lf 112160387203083) (lf 747682203089240090) (lf 1302667)) (node (lf 11745452199) (lf 1117018061242564708) (lf 11745452199) (lf 11745452199)) (node (lf 5839151171) (lf 1026926274868150324) (lf 5839151171) (lf 5839151171)) (node (lf 2105589) (lf 134705074077790) (lf 2105589) (lf 2105589))) (node (node (lf 86871553228934) (lf 13690830859) (lf 891813892295540772) (lf 86871553228934)) (node (lf 855787295844221082) (lf 774704903452196892) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 123710025195679) (lf 123151745450038) (lf 123710025195679) (lf 123710025195679)) (node (lf 3326223) (lf 909811792090447880) (lf 3326223) (lf 3326223))) (node (node (lf 12819095707) (lf 9060401204) (lf 1044939579503476798) (lf 12819095707)) (node (lf 55530505183301) (lf 126456320278586) (lf 55530505183301) (lf 55530505183301)) (node (lf 131407277777123) (lf 112157300260940) (lf 131407277777123) (lf 131407277777123)) (node (lf 3506491) (lf 1071967769371164680) (lf 3506491) (lf 3506491)))) (node (node (node (lf 9740205138888510980100) (lf 3473779) (lf 828752501322055700) (lf 9740205138888510980100)) (node (lf 1417261) (lf 981896878281670732) (lf 1417261) (lf 1417261)) (node (lf 7315496973) (lf 864785693569187884) (lf 7315496973) (lf 7315496973)) (node (lf 811091) (lf 1103509462121775126) (lf 811091) (lf 811091))) (node (node (lf 3288473609) (lf 136349643374603) (lf 7453250302382673575962) (lf 3288473609)) (node (lf 105564995960976) (lf 13423018056) (lf 105564995960976) (lf 105564995960976)) (node (lf 12618104422856248672278) (lf 112157300195380) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 17248805055) (lf 666609712007053320) (lf 17248805055) (lf 17248805055))) (node (node (lf 85232590831888008332066826) (lf 868363) (lf 891813892429758502) (lf 85232590831888008332066826)) (node (lf 11732417495893935505438) (lf 85769021210652) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 140752589652184) (lf 7527172404258653405242) (lf 140752589652184) (lf 140752589652184)) (node (lf 3326235) (lf 882795691481792520) (lf 3326235) (lf 3326235))) (node (node (lf 2617548835) (lf 105562176487478) (lf 7453376422963449479230) (lf 2617548835)) (node (lf 918844288368394372) (lf 119860189937736) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 9076843046387410583718) (lf 136347495612500) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3227973) (lf 972858892767887372) (lf 3227973) (lf 3227973))))) (node (node (node (node (lf 548899) (lf 3490133) (lf 828753600296828940) (lf 548899)) (node (lf 55528894341157) (lf 9329000502) (lf 55528894341157) (lf 55528894341157)) (node (lf 127007486189767) (lf 16643981396) (lf 127007486189767) (lf 127007486189767)) (node (lf 136355080077512) (lf 1026940568922259546) (lf 136355080077512) (lf 136355080077512))) (node (node (lf 86321394720901) (lf 10201653259) (lf 8560181044298291658772) (lf 86321394720901)) (node (lf 103915728511141) (lf 136347495596043) (lf 103915728511141) (lf 103915728511141)) (node (lf 5302214727) (lf 1008900880974135340) (lf 5302214727) (lf 5302214727)) (node (lf 2007269) (lf 1103492970386636836) (lf 2007269) (lf 2007269))) (node (node (lf 12013756563) (lf 85771235803164) (lf 891806189405683744) (lf 12013756563)) (node (lf 65424633159703) (lf 10201251894) (lf 65424633159703) (lf 65424633159703)) (node (lf 121510733373595) (lf 1117018059967332404) (lf 121510733373595) (lf 121510733373595)) (node (lf 3252619) (lf 101165002031112) (lf 3252619) (lf 3252619))) (node (node (lf 1279039888305635348) (lf 981879282806915083) (lf 909828291207708714) (lf 1279039888305635348)) (node (lf 1153027620231151800) (lf 12885426228) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 55531981545509) (lf 981890278997311552) (lf 55531981545509) (lf 55531981545509)) (node (lf 3326247) (lf 101166881308680) (lf 3326247) (lf 3326247)))) (node (node (node (lf 1597603) (lf 3318163) (lf 7453340366678639755276) (lf 1597603)) (node (lf 10847144912192639614982) (lf 1116994971498381370) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 7047028745) (lf 15301689444) (lf 7047028745) (lf 7047028745)) (node (lf 7315693645) (lf 108859503460360) (lf 7315693645) (lf 7315693645))) (node (node (lf 647185) (lf 94568201674796) (lf 7453277321781414592534) (lf 647185)) (node (lf 4228259887) (lf 119853881704459) (lf 4228259887) (lf 4228259887)) (node (lf 794703) (lf 5637586996) (lf 794703) (lf 794703)) (node (lf 141303956300009) (lf 101166881873968) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 85771907383428) (lf 425995) (lf 999910174259494944) (lf 85771907383428)) (node (lf 1414164371814629402) (lf 102265050841116) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 1008927827197264028) (lf 981894675969933366) (lf 1008927827197264028) (lf 1008927827197264028)) (node (lf 3326217) (lf 855766396733407240) (lf 3326217) (lf 3326217))) (node (node (lf 1302559) (lf 105562176487476) (lf 8560172052492199690288) (lf 1302559)) (node (lf 13624729795) (lf 14630469686) (lf 13624729795) (lf 13624729795)) (node (lf 9003056068993060733092) (lf 1117002666804412488) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3424565) (lf 909831583300042760) (lf 3424565) (lf 3424565)))) (node (node (node (lf 11074183301) (lf 3441003) (lf 828747003763834900) (lf 11074183301)) (node (lf 90067113590792198824411146) (lf 1026930672914726919) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 99740291233317385788735498) (lf 900814488306368556) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 909417) (lf 1103509461450686476) (lf 909417) (lf 909417))) (node (node (lf 1433735) (lf 10201686100) (lf 891797393312579610) (lf 1433735)) (node (lf 16040452263) (lf 136348502524010) (lf 16040452263) (lf 16040452263)) (node (lf 14698569923) (lf 918844280247222324) (lf 14698569923) (lf 14698569923)) (node (lf 2007277) (lf 1103509464806129726) (lf 2007277) (lf 2007277))) (node (node (lf 119309428007061) (lf 1138772) (lf 8560172045895129923620) (lf 119309428007061)) (node (lf 12953559227) (lf 9150359765465805717532) (lf 12953559227) (lf 12953559227)) (node (lf 14967070879) (lf 119852807929910) (lf 14967070879) (lf 14967070879)) (node (lf 3277077) (lf 12348293128) (lf 3277077) (lf 3277077))) (node (node (lf 14966841503) (lf 119852807651339) (lf 999906881764573252) (lf 14966841503)) (node (lf 55531042021381) (lf 112163071557696) (lf 55531042021381) (lf 55531042021381)) (node (lf 131407277777063) (lf 8412697194487219961932) (lf 131407277777063) (lf 131407277777063)) (node (lf 3277119) (lf 5534689831825006821388) (lf 3277119) (lf 3277119)))) (node (node (node (lf 106507) (lf 3408249) (lf 7305658332095684329492) (lf 106507)) (node (lf 24741897609229) (lf 112159515033676) (lf 24741897609229) (lf 24741897609229)) (node (lf 112713566560397) (lf 900814489246040108) (lf 112713566560397) (lf 112713566560397)) (node (lf 2023669) (lf 909811794976522266) (lf 2023669) (lf 2023669))) (node (node (lf 401425) (lf 774704906874748956) (lf 7453277323980437848090) (lf 401425)) (node (lf 3959857203) (lf 14630977626) (lf 3959857203) (lf 3959857203)) (node (lf 136904298930329) (lf 123151745450036) (lf 136904298930329) (lf 136904298930329)) (node (lf 16040845503) (lf 738667307118723080) (lf 16040845503) (lf 16040845503))) (node (node (lf 120407194837147) (lf 16644137080) (lf 1044936279760633894) (lf 120407194837147)) (node (lf 12953575583) (lf 11543150636) (lf 12953575583) (lf 12953575583)) (node (lf 6778806339) (lf 1116994970223034426) (lf 6778806339) (lf 6778806339)) (node (lf 3473693) (lf 792724797103849480) (lf 3473693) (lf 3473693))) (node (node (lf 3422871587) (lf 109955995058187) (lf 7453376426261984362564) (lf 3422871587)) (node (lf 1026932878649892996) (lf 13422641224) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 7047274597) (lf 1035951066443415636) (lf 7047274597) (lf 7047274597)) (node (lf 3260743) (lf 5682272791614206427148) (lf 3260743) (lf 3260743))))) (node (node (node (node (lf 1204357) (lf 3424599) (lf 7305676342096147333132) (lf 1204357)) (node (lf 125905692565667) (lf 918836583665713163) (lf 125905692565667) (lf 125905692565667)) (node (lf 1035941177416278150) (lf 868438) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 13355938164705535475786) (lf 9150621013826612281444) (lf 13355938164705535475786) (lf 13355938164705535475786))) (node (node (lf 112711552868493) (lf 102263641554955) (lf 828747003898052630) (lf 112711552868493)) (node (lf 130304007577741) (lf 123154362794070) (lf 130304007577741) (lf 130304007577741)) (node (lf 7449731143) (lf 8265123224305089069100) (lf 7449731143) (lf 7449731143)) (node (lf 8121147447) (lf 1103478676869480486) (lf 8121147447) (lf 8121147447))) (node (node (lf 46732801122323) (lf 1026906486276390940) (lf 108863999754272) (lf 46732801122323)) (node (lf 93696104730988573316399126) (lf 981894680130830408) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 120410684874907) (lf 102260353220662) (lf 120410684874907) (lf 120410684874907)) (node (lf 3326211) (lf 909808493555515400) (lf 3326211) (lf 3326211))) (node (node (lf 103914386186389) (lf 1008900883859898412) (lf 7453376411968333201450) (lf 103914386186389)) (node (lf 1597507) (lf 704564) (lf 1597507) (lf 1597507)) (node (lf 107598678076773038304280612) (lf 8486529200181396406336) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3260715) (lf 909823886718533640) (lf 3260715) (lf 3260715)))) (node (node (node (lf 1409359877) (lf 3514795) (lf 7453376395475658784780) (lf 1409359877)) (node (lf 95668720124038) (lf 105558753935371) (lf 95668720124038) (lf 95668720124038)) (node (lf 128107668906181) (lf 16643981418) (lf 128107668906181) (lf 128107668906181)) (node (lf 15906676909) (lf 16443441160) (lf 15906676909) (lf 15906676909))) (node (node (lf 647199) (lf 102264783036474) (lf 118759605059606) (lf 647199)) (node (lf 7449468971) (lf 123152416636939) (lf 7449468971) (lf 7449468971)) (node (lf 794697) (lf 125351036895284) (lf 794697) (lf 794697)) (node (lf 141303956185305) (lf 909823889604427824) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 10256632915856606773254) (lf 1138742) (lf 7305658340891777351716) (lf 10256632915856606773254)) (node (lf 105016045559963) (lf 119857237147676) (lf 105016045559963) (lf 105016045559963)) (node (lf 53332690034719) (lf 1117002666804314166) (lf 53332690034719) (lf 53332690034719)) (node (lf 3260685) (lf 118757322309640) (lf 3260685) (lf 3260685))) (node (node (lf 6375612447) (lf 109955995041803) (lf 8191264192615101841456) (lf 6375612447)) (node (lf 15235375299) (lf 868406) (lf 15235375299) (lf 15235375299)) (node (lf 57731273482311) (lf 8486511190180933402696) (lf 57731273482311) (lf 57731273482311)) (node (lf 3359031) (lf 1044942872669356040) (lf 3359031) (lf 3359031)))) (node (node (node (lf 73735) (lf 3309935) (lf 8781343814799604269076) (lf 73735)) (node (lf 102816082665643) (lf 1117002666804314119) (lf 102816082665643) (lf 102816082665643)) (node (lf 8043708269824413548682) (lf 1008900880973873196) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 892977) (lf 1103478675661520916) (lf 892977) (lf 892977))) (node (node (lf 1695919) (lf 119856968712203) (lf 6272640667264605274138) (lf 1695919)) (node (lf 4362477613) (lf 918820096091717660) (lf 4362477613) (lf 4362477613)) (node (lf 1531287650685304900) (lf 1008916274136809524) (lf 1531287650685304900) (lf 1531287650685304900)) (node (lf 1941693) (lf 1103509465343000646) (lf 1941693) (lf 1941693))) (node (node (lf 118759605084310) (lf 14630871130) (lf 1044953871812460580) (lf 118759605084310)) (node (lf 12953559197) (lf 85769020948508) (lf 12953559197) (lf 12953559197)) (node (lf 193520556818464) (lf 136347495612470) (lf 193520556818464) (lf 193520556818464)) (node (lf 3277079) (lf 111055640723464) (lf 3277079) (lf 3277079))) (node (node (lf 53330676293661) (lf 125353654517812) (lf 1044943977549987910) (lf 53330676293661)) (node (lf 112713432342723) (lf 123158187999296) (lf 112713432342723) (lf 112713432342723)) (node (lf 131407143526567) (lf 9150593979034708475980) (lf 131407143526567) (lf 131407143526567)) (node (lf 3408193) (lf 6124985642184786214924) (lf 3408193) (lf 3408193)))) (node (node (node (lf 1155211) (lf 3506553) (lf 7305703368091958116372) (lf 1155211)) (node (lf 59926672416781) (lf 5772050443) (lf 59926672416781) (lf 59926672416781)) (node (lf 130305886822541) (lf 918828887621337132) (lf 130305886822541) (lf 130305886822541)) (node (lf 2023651) (lf 16443179040) (lf 2023651) (lf 2023651))) (node (node (lf 1543675923) (lf 85771235524636) (lf 118759605092378) (lf 1543675923)) (node (lf 12550824099) (lf 1245290) (lf 12550824099) (lf 12550824099)) (node (lf 136354476007576) (lf 119852807929908) (lf 136354476007576) (lf 136354476007576)) (node (lf 140753462083774) (lf 101164465094664) (lf 140753462083774) (lf 140753462083774))) (node (node (lf 102815008776339) (lf 94567060127788) (lf 7305793449980110340134) (lf 102815008776339)) (node (lf 1581121) (lf 109962706092076) (lf 1581121) (lf 1581121)) (node (lf 7181459523) (lf 8412634137495366893632) (lf 7181459523) (lf 7181459523)) (node (lf 3211553) (lf 891803990382395400) (lf 3211553) (lf 3211553))) (node (node (lf 12013838499) (lf 9060384822) (lf 972888583340376132) (lf 12013838499)) (node (lf 56629748359235) (lf 119860458373196) (lf 56629748359235) (lf 56629748359235)) (node (lf 7047274569) (lf 125351439925332) (lf 7047274569) (lf 7047274569)) (node (lf 3195211) (lf 6272586616372495335436) (lf 3195211) (lf 3195211)))))) (node (node (node (node (node (lf 286725) (lf 3211601) (lf 765688905285763084) (lf 286725)) (node (lf 12013887651) (lf 9328836662) (lf 1044953874094161990) (lf 12013887651)) (node (lf 56630151012419) (lf 136353133035596) (lf 56630151012419) (lf 56630151012419)) (node (lf 128108608659657) (lf 1117012562409111638) (lf 128108608659657) (lf 128108608659657))) (node (node (lf 42333143965709) (lf 3391869) (lf 7453340371076686266388) (lf 42333143965709)) (node (lf 97318390292645) (lf 123154631229524) (lf 97318390292645) (lf 97318390292645)) (node (lf 8707854107422429315212) (lf 94563772039212) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1728691) (lf 134705744511008) (lf 1728691) (lf 1728691))) (node (node (lf 10134659219) (lf 900805696709787676) (lf 7453376403172240179226) (lf 10134659219)) (node (lf 1387172460461703204) (lf 94568201240620) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 52232909840411) (lf 1026940568519524404) (lf 52232909840411) (lf 52232909840411)) (node (lf 17249018081) (lf 999876089398525960) (lf 17249018081) (lf 17249018081))) (node (node (lf 8043618172539944263818) (lf 918828887084204043) (lf 972888581327110182) (lf 8043618172539944263818)) (node (lf 106115691421881) (lf 123156845821996) (lf 106115691421881) (lf 106115691421881)) (node (lf 15504007363) (lf 1026926274868314176) (lf 15504007363) (lf 15504007363)) (node (lf 3195173) (lf 792726996127137800) (lf 3195173) (lf 3195173)))) (node (node (node (lf 1335431) (lf 3473755) (lf 8560081960708442816524) (lf 1335431)) (node (lf 125355399856260) (lf 981886979388424203) (lf 125355399856260) (lf 125355399856260)) (node (lf 40136939708425) (lf 14630600794) (lf 40136939708425) (lf 40136939708425)) (node (lf 893035) (lf 134700240912392) (lf 893035) (lf 893035))) (node (node (lf 6346382602072256233604) (lf 136348502523915) (lf 7305649325995941199894) (lf 6346382602072256233604)) (node (lf 8707655931444491223180) (lf 9329000534) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 14966972615) (lf 1026915280154820652) (lf 14966972615) (lf 14966972615)) (node (lf 16712130791) (lf 909818392046288934) (lf 16712130791) (lf 16712130791))) (node (node (lf 10182981059645083369476) (lf 1116978478555529244) (lf 909831583300042784) (lf 10182981059645083369476)) (node (lf 16644513944) (lf 125354526933078) (lf 16644513944) (lf 16644513944)) (node (lf 999919527894007962) (lf 1008911876090232886) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3547567) (lf 693636807732150280) (lf 3547567) (lf 3547567))) (node (node (lf 121506572181645) (lf 1116987274916986924) (lf 1044953872215113770) (lf 121506572181645)) (node (lf 5033746499) (lf 868404) (lf 5033746499) (lf 5033746499)) (node (lf 128108474425509) (lf 8486421118188385828936) (lf 128108474425509) (lf 128108474425509)) (node (lf 3178801) (lf 111063023042568) (lf 3178801) (lf 3178801)))) (node (node (node (lf 4630618117) (lf 3457381) (lf 1044953870201847820) (lf 4630618117)) (node (lf 1400875) (lf 1026926274868150283) (lf 1400875) (lf 1400875)) (node (lf 127557845983428) (lf 981879282806980652) (lf 127557845983428) (lf 127557845983428)) (node (lf 7449927727) (lf 1103472078054785036) (lf 7449927727) (lf 7449927727))) (node (node (lf 1302673) (lf 105563317952576) (lf 972886381230080022) (lf 1302673)) (node (lf 11879702695) (lf 1035953267949748324) (lf 11879702695) (lf 11879702695)) (node (lf 6107603027) (lf 105558753935412) (lf 6107603027) (lf 6107603027)) (node (lf 9445854497302812229816) (lf 134703329247300) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 711652314142883974) (lf 13422878792) (lf 828759099465662500) (lf 711652314142883974)) (node (lf 105015911211163) (lf 136349911810076) (lf 105015911211163) (lf 105015911211163)) (node (lf 12913153249393488019486) (lf 1117004865827602486) (lf 12913153249393488019486) (lf 12913153249393488019486)) (node (lf 3244303) (lf 855768595756695560) (lf 3244303) (lf 3244303))) (node (node (lf 6375596055) (lf 9060384820) (lf 891817192172601406) (lf 6375596055)) (node (lf 46734412128323) (lf 12482936890) (lf 46734412128323) (lf 46734412128323)) (node (lf 61029808136231) (lf 9150620998433449492552) (lf 61029808136231) (lf 61029808136231)) (node (lf 3391803) (lf 1071965570347876360) (lf 3391803) (lf 3391803)))) (node (node (node (lf 1368199) (lf 3359091) (lf 909808493555613716) (lf 1368199)) (node (lf 837765199746654346) (lf 112159514853452) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 5167996997) (lf 864785692227010604) (lf 5167996997) (lf 5167996997)) (node (lf 974947) (lf 134702523662358) (lf 974947) (lf 974947))) (node (node (lf 3288473613) (lf 126454038847590) (lf 828755800259641370) (lf 3288473613)) (node (lf 105564995961004) (lf 1245238) (lf 105564995961004) (lf 105564995961004)) (node (lf 52232641372183) (lf 112155958018100) (lf 52232641372183) (lf 52232641372183)) (node (lf 17249001663) (lf 134706148081774) (lf 17249001663) (lf 17249001663))) (node (node (lf 32437673615379) (lf 15436144742) (lf 7453277330577507614758) (lf 32437673615379)) (node (lf 35738356244527) (lf 8265060165114212745244) (lf 35738356244527) (lf 35738356244527)) (node (lf 1153045214564942040) (lf 1117015860944044086) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3244315) (lf 765702099425329160) (lf 3244315) (lf 3244315))) (node (node (lf 10625756967207516225552) (lf 136348770959412) (lf 127557845844072) (lf 10625756967207516225552)) (node (lf 125907571875973) (lf 112163608428616) (lf 125907571875973) (lf 125907571875973)) (node (lf 9076870068535266394310) (lf 123151745466452) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3457347) (lf 7231790286609372577804) (lf 3457347) (lf 3457347))))) (node (node (node (node (lf 548875) (lf 3391829) (lf 909804095509102604) (lf 548875)) (node (lf 29140078338083) (lf 126452897726518) (lf 29140078338083) (lf 29140078338083)) (node (lf 98531217821735768159698950) (lf 15301640276) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 136355080093924) (lf 1117018059967332438) (lf 136355080093924) (lf 136355080093924))) (node (node (lf 81000833945388945089052676) (lf 3506557) (lf 7453376399873705295892) (lf 81000833945388945089052676)) (node (lf 95119232770189) (lf 7114227723) (lf 95119232770189) (lf 95119232770189)) (node (lf 647239) (lf 94565114216492) (lf 647239) (lf 647239)) (node (lf 958549) (lf 1103489671851704356) (lf 958549) (lf 958549))) (node (node (lf 10403111059) (lf 85767544340491) (lf 101166210138144) (lf 10403111059)) (node (lf 34638307680279) (lf 10201235508) (lf 34638307680279) (lf 34638307680279)) (node (lf 1558295504352788506) (lf 1117015860944044084) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3187075) (lf 81366008102920) (lf 3187075) (lf 3187075))) (node (node (lf 18143888236557) (lf 94567328809004) (lf 7305703380186586021930) (lf 18143888236557)) (node (lf 106115557171377) (lf 136350985551916) (lf 106115557171377) (lf 106115557171377)) (node (lf 57731139264581) (lf 105560230510656) (lf 57731139264581) (lf 57731139264581)) (node (lf 3227943) (lf 891806189405683720) (lf 3227943) (lf 3227943)))) (node (node (node (lf 1597579) (lf 3211615) (lf 118759604977676) (lf 1597579)) (node (lf 56628540203047) (lf 102263641948218) (lf 56628540203047) (lf 56628540203047)) (node (lf 7047028805) (lf 15033253984) (lf 7047028805) (lf 7047028805)) (node (lf 893029) (lf 134701985955848) (lf 893029) (lf 893029))) (node (node (lf 139275) (lf 1245319) (lf 7453232285785140805654) (lf 139275)) (node (lf 1433647) (lf 1008926169741606923) (lf 1433647) (lf 1433647)) (node (lf 6510207053) (lf 102258474139700) (lf 6510207053) (lf 6510207053)) (node (lf 1693419988264583272) (lf 1103478677137915946) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 702645114753925252) (lf 11543085067) (lf 118760543928352) (lf 702645114753925252)) (node (lf 34638576050203) (lf 94568469331996) (lf 34638576050203) (lf 34638576050203)) (node (lf 15101305037) (lf 918844280247222326) (lf 15101305037) (lf 15101305037)) (node (lf 3227913) (lf 765694402843820040) (lf 3227913) (lf 3227913))) (node (node (lf 990895282651873420) (lf 102263641554996) (lf 7305766433879904206896) (lf 990895282651873420)) (node (lf 13624713411) (lf 13690830902) (lf 13624713411) (lf 13624713411)) (node (lf 128108474179749) (lf 981894675970031688) (lf 128108474179749) (lf 128108474179749)) (node (lf 3309873) (lf 130854232637448) (lf 3309873) (lf 3309873)))) (node (node (node (lf 10000375941) (lf 3457383) (lf 693635708623208468) (lf 10000375941)) (node (lf 32438747488291) (lf 109960223178824) (lf 32438747488291) (lf 32438747488291)) (node (lf 58829979639883) (lf 94565113954348) (lf 58829979639883) (lf 58829979639883)) (node (lf 131407076245678) (lf 1103490769752735756) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 1433739) (lf 112160387719244) (lf 765696601867157530) (lf 1433739)) (node (lf 12819226795) (lf 1117019159478976519) (lf 12819226795) (lf 12819226795)) (node (lf 5839151123) (lf 1035933474257109044) (lf 5839151123) (lf 5839151123)) (node (lf 2105581) (lf 134705745166440) (lf 2105581) (lf 2105581))) (node (node (lf 101715094462613) (lf 13691347020) (lf 909828290805055524) (lf 101715094462613)) (node (lf 855787295844155546) (lf 774704903586414620) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 15101321423) (lf 125351037141046) (lf 15101321423) (lf 15101321423)) (node (lf 3178773) (lf 90162369658888) (lf 3178773) (lf 3178773))) (node (node (lf 14966579355) (lf 5771788299) (lf 1071961177267748926) (lf 14966579355)) (node (lf 55531042054213) (lf 12483117114) (lf 55531042054213) (lf 55531042054213)) (node (lf 128108608643271) (lf 1117004865827668044) (lf 128108608643271) (lf 128108608643271)) (node (lf 3522875) (lf 127557845188616) (lf 3522875) (lf 3522875)))) (node (node (node (lf 9740205138888510980100) (lf 3506547) (lf 7305649324896429572116) (lf 9740205138888510980100)) (node (lf 26941055131685) (lf 1026932871938015243) (lf 26941055131685) (lf 26941055131685)) (node (lf 12249124496039062568972) (lf 9150449846254446313516) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 811059) (lf 1103472078994309146) (lf 811059) (lf 811059))) (node (node (lf 139273) (lf 10470088732) (lf 8191120065332397817882) (lf 139273)) (node (lf 105564995944592) (lf 13691453516) (lf 105564995944592) (lf 105564995944592)) (node (lf 12618104419007622332438) (lf 1117004865827602484) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 16577847519) (lf 675616911396012040) (lf 16577847519) (lf 16577847519))) (node (node (lf 85232590957989897477251082) (lf 1138794) (lf 909828290939273254) (lf 85232590957989897477251082)) (node (lf 11732417495893667069982) (lf 9150593952646429409308) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 1859683) (lf 918836584202731578) (lf 1859683) (lf 1859683)) (node (lf 3375389) (lf 891802890870751240) (lf 3375389) (lf 3375389))) (node (node (lf 2885984291) (lf 105557411676171) (lf 972888582937722942) (lf 2885984291)) (node (lf 8412634141899923931268) (lf 123158724870216) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 9076870068535266164902) (lf 1008926169741606996) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3162439) (lf 8191020978444014092300) (lf 3162439) (lf 3162439))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3539285) (lf 7305658327697637818380) (lf 77978150488493595035746308)) (node (lf 55528894275589) (lf 136348502523958) (lf 55528894275589) (lf 55528894275589)) (node (lf 927851487757353094) (lf 14630469718) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 59930564976683) (lf 9150621008329054142554) (lf 59930564976683) (lf 59930564976683))) (node (node (lf 95117487743109) (lf 85770966892555) (lf 972888580119150612) (lf 95117487743109)) (node (lf 97318390243469) (lf 136348770959444) (lf 97318390243469) (lf 97318390243469)) (node (lf 6375989323) (lf 1026915279752052780) (lf 6375989323) (lf 6375989323)) (node (lf 2023543) (lf 134704671260708) (lf 2023543) (lf 2023543))) (node (node (lf 14161240211) (lf 981870486713761803) (lf 909820588183601184) (lf 14161240211)) (node (lf 11437512784544503578662) (lf 119856968712246) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 122610245066955) (lf 1117019159478976564) (lf 122610245066955) (lf 122610245066955)) (node (lf 3260675) (lf 855765297221763080) (lf 3260675) (lf 3260675))) (node (node (lf 1279039888305635340) (lf 981879286095626284) (lf 7453340383171314171946) (lf 1279039888305635340)) (node (lf 1153027620231151792) (lf 13422362676) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 57731139018789) (lf 9150566950839874437184) (lf 57731139018789) (lf 57731139018789)) (node (lf 3162411) (lf 855780690384781320) (lf 3162411) (lf 3162411)))) (node (node (node (lf 7158066364012550996100) (lf 3342687) (lf 7305793435686459179020) (lf 7158066364012550996100)) (node (lf 10847144912193109417990) (lf 900825483422728203) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 119310502125765) (lf 136354743648356) (lf 119310502125765) (lf 119310502125765)) (node (lf 7315693613) (lf 134703462531080) (lf 7315693613) (lf 7315693613))) (node (node (lf 253963) (lf 10201653300) (lf 855785094336987158) (lf 253963)) (node (lf 7449485359) (lf 119856096428122) (lf 7449485359) (lf 7449485359)) (node (lf 6510190665) (lf 5771804724) (lf 6510190665) (lf 6510190665)) (node (lf 136905775456473) (lf 134702523875376) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 85772108734596) (lf 1138740) (lf 1071967769371164704) (lf 85772108734596)) (node (lf 1414164371814563866) (lf 105563585773596) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 1826911) (lf 1008916274136809526) (lf 1826911) (lf 1826911)) (node (lf 3178765) (lf 882787994900283400) (lf 3178765) (lf 3178765))) (node (node (lf 2214846491) (lf 105557411659787) (lf 7453376415266868084784) (lf 2214846491)) (node (lf 14161600707) (lf 15033172022) (lf 14161600707) (lf 14161600707)) (node (lf 9003074083391570215076) (lf 981894675970048072) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3473717) (lf 891820483057057800) (lf 3473717) (lf 3473717)))) (node (node (node (lf 13221666949) (lf 3457387) (lf 7010456383720266088468) (lf 13221666949)) (node (lf 90068884478223274941366282) (lf 1026930672914726923) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 113813212455107) (lf 918828887084285996) (lf 113813212455107) (lf 113813212455107)) (node (lf 7449944113) (lf 1103512759985618956) (lf 7449944113) (lf 7449944113))) (node (node (lf 1695879) (lf 10201653334) (lf 909811792090497050) (lf 1695879)) (node (lf 16040583343) (lf 136347495776267) (lf 16040583343) (lf 16040583343)) (node (lf 14698569875) (lf 109956800512052) (lf 14698569875) (lf 14698569875)) (node (lf 2007261) (lf 1103490773510832196) (lf 2007261) (lf 2007261))) (node (node (lf 101165338640532) (lf 1106006) (lf 7453376408669798318116) (lf 101165338640532)) (node (lf 12685107373) (lf 1116978477548339228) (lf 12685107373) (lf 12685107373)) (node (lf 1008928926708908190) (lf 123151745466422) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3162391) (lf 104457765650440) (lf 3162391) (lf 3162391))) (node (node (lf 999903581552459926) (lf 119856096297012) (lf 909835988728627270) (lf 999903581552459926)) (node (lf 97926090784102505085681668) (lf 12885590080) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 135805324288199) (lf 9150566957436944203852) (lf 135805324288199) (lf 135805324288199)) (node (lf 3309887) (lf 5682263784414951669772) (lf 3309887) (lf 3309887)))) (node (node (node (lf 221195) (lf 3424633) (lf 7453232284685629177876) (lf 221195)) (node (lf 59926403964965) (lf 1117004865827602439) (lf 59926403964965) (lf 59926403964965)) (node (lf 121509793849485) (lf 8043681230626878980140) (lf 121509793849485) (lf 121509793849485)) (node (lf 2007267) (lf 1103509462390210586) (lf 2007267) (lf 2007267))) (node (node (lf 11879456909) (lf 774704907143184412) (lf 882806692369694746) (lf 11879456909)) (node (lf 3959873587) (lf 15033630816) (lf 3959873587) (lf 3959873587)) (node (lf 136903761928345) (lf 125351037141044) (lf 136903761928345) (lf 136903761928345)) (node (lf 140753999085790) (lf 747674506507681800) (lf 140753999085790) (lf 140753999085790))) (node (node (lf 102814874558611) (lf 94567060111404) (lf 1071957877524906022) (lf 102814874558611)) (node (lf 12819325103) (lf 11543167020) (lf 12819325103) (lf 12819325103)) (node (lf 7181492323) (lf 1116994970223198266) (lf 7181492323) (lf 7181492323)) (node (lf 3490077) (lf 101166210138120) (lf 3490077) (lf 3490077))) (node (node (lf 6644097059) (lf 112155286749191) (lf 972886384317087812) (lf 6644097059)) (node (lf 1630279) (lf 136352864600136) (lf 1630279) (lf 1630279)) (node (lf 66527500755045) (lf 123152416637012) (lf 66527500755045) (lf 66527500755045)) (node (lf 3293511) (lf 7305586270103599759372) (lf 3293511) (lf 3293511))))) (node (node (node (node (lf 1335429) (lf 3490135) (lf 7453250294686092181516) (lf 1335429)) (node (lf 125905692565637) (lf 102260219002891) (lf 125905692565637) (lf 125905692565637)) (node (lf 1035941177349128326) (lf 16643981398) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 13355938164705535475754) (lf 1117018059967381604) (lf 13355938164705535475754) (lf 13355938164705535475754))) (node (node (lf 95118293049477) (lf 112159246352395) (lf 7305604289999667413014) (lf 95118293049477)) (node (lf 103915460010125) (lf 123151745466379) (lf 103915460010125) (lf 103915460010125)) (node (lf 7449862223) (lf 981879283881033772) (lf 7449862223) (lf 7449862223)) (node (lf 7986798679) (lf 101166210785318) (lf 7986798679) (lf 7986798679))) (node (node (lf 46732801187861) (lf 1035913685262712860) (lf 111063023042592) (lf 46732801187861)) (node (lf 136902151184537) (lf 112160387268684) (lf 136902151184537) (lf 136902151184537)) (node (lf 999920078253867210) (lf 102261695397942) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 3350935) (lf 118757188075528) (lf 3350935) (lf 3350935))) (node (node (lf 121506572230805) (lf 1026915279751708683) (lf 8560181056392919564330) (lf 121506572230805)) (node (lf 4765294659) (lf 14630469684) (lf 4765294659) (lf 4765294659)) (node (lf 107598678076771388835266596) (lf 1026926275271098432) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3309867) (lf 1044931877552914440) (lf 3309867) (lf 3309867)))) (node (node (node (lf 2483101701) (lf 3539297) (lf 972886380558991372) (lf 2483101701)) (node (lf 1035923583015338118) (lf 105562445086784) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 118760746303684) (lf 900814488306352172) (lf 118760746303684) (lf 118760746303684)) (node (lf 15906480301) (lf 134705744510984) (lf 15906480301) (lf 15906480301))) (node (node (lf 647215) (lf 102264782405643) (lf 999900282413105174) (lf 647215)) (node (lf 4228243495) (lf 1117015860944044039) (lf 4228243495) (lf 4228243495)) (node (lf 598033) (lf 7113982004) (lf 598033) (lf 598033)) (node (lf 141303956185273) (lf 1103492971191943216) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 10256777031044682629126) (lf 12483354682) (lf 7453232293481722200100) (lf 10256777031044682629126)) (node (lf 103916399648923) (lf 123155772080156) (lf 103916399648923) (lf 103916399648923)) (node (lf 53332690001999) (lf 112155823800374) (lf 53332690001999) (lf 53332690001999)) (node (lf 3293453) (lf 1044917583901540360) (lf 3293453) (lf 3293453))) (node (node (lf 2080595991) (lf 109960491499572) (lf 8560199074089963962416) (lf 2080595991)) (node (lf 8338874188302428700867) (lf 16643981366) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 61029942616135) (lf 9150593976835685220424) (lf 61029942616135) (lf 61029942616135)) (node (lf 3408183) (lf 909835981346619400) (lf 3408183) (lf 3408183)))) (node (node (node (lf 188423) (lf 3375473) (lf 765693303332274196) (lf 188423)) (node (lf 102815948431523) (lf 1117002667811340360) (lf 102815948431523) (lf 102815948431523)) (node (lf 927853687049044106) (lf 94565113970732) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 860209) (lf 1103490770289606676) (lf 860209) (lf 860209))) (node (node (lf 7600842271574581133446) (lf 119856969113690) (lf 828753601236353050) (lf 7600842271574581133446)) (node (lf 11215908654132681342992) (lf 85772108202012) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 1531287650685304852) (lf 1026930672914726964) (lf 1531287650685304852) (lf 1531287650685304852)) (node (lf 1810621) (lf 1103512763877933126) (lf 1810621) (lf 1810621))) (node (node (lf 118759605084308) (lf 15033491552) (lf 828755801064947750) (lf 118759605084308)) (node (lf 12684992669) (lf 1116978477548355612) (lf 12684992669) (lf 12684992669)) (node (lf 123710025212121) (lf 1008926169741606966) (lf 123710025212121) (lf 123710025212121)) (node (lf 3293463) (lf 14495776776) (lf 3293463) (lf 3293463))) (node (node (lf 53330676293649) (lf 9329000500) (lf 118760813297738) (lf 53330676293649)) (node (lf 125907571876035) (lf 125357211287616) (lf 125907571876035) (lf 125907571876035)) (node (lf 135805726941383) (lf 1026932872340865100) (lf 135805726941383) (lf 135805726941383)) (node (lf 3440961) (lf 6272559594774731063308) (lf 3440961) (lf 3440961)))) (node (node (node (lf 1269899) (lf 3539321) (lf 7453277320681902964756) (lf 1269899)) (node (lf 11068532859376786292772) (lf 9328836692) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 1062970472097464516) (lf 8265060173910305767468) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 2023635) (lf 108859503460384) (lf 2023635) (lf 2023635))) (node (node (lf 1812111379) (lf 85770967105564) (lf 999900282681540634) (lf 1812111379)) (node (lf 12550824083) (lf 16644243576) (lf 12550824083) (lf 12550824083)) (node (lf 136354006106264) (lf 123151745466420) (lf 136354006106264) (lf 136354006106264)) (node (lf 135255903944894) (lf 855760899175186440) (lf 135255903944894) (lf 135255903944894))) (node (node (lf 120409073901723) (lf 94567328563244) (lf 7453367402570055188518) (lf 120409073901723)) (node (lf 35738356162593) (lf 112161729380396) (lf 35738356162593) (lf 35738356162593)) (node (lf 7181459491) (lf 918839884214009920) (lf 7181459491) (lf 7181459491)) (node (lf 3244321) (lf 909818389160312840) (lf 3244321) (lf 3244321))) (node (node (lf 15235063971) (lf 5637586955) (lf 8560199085085080240196) (lf 15235063971)) (node (lf 47834058006599) (lf 123158993305676) (lf 47834058006599) (lf 47834058006599)) (node (lf 8121032805) (lf 1117018059967332436) (lf 8121032805) (lf 8121032805)) (node (lf 3244363) (lf 828747003226963980) (lf 3244363) (lf 3244363)))))) (node (node (node (node (node (lf 548869) (lf 3244369) (lf 101164465258508) (lf 548869)) (node (lf 15235113123) (lf 119855827861558) (lf 8781695123058330501190) (lf 15235113123)) (node (lf 98530627489893313900199942) (lf 704596) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 136904835915977) (lf 123152416637014) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 42333143932933) (lf 3416479) (lf 7305793440084505690132) (lf 42333143932933)) (node (lf 103915728511147) (lf 125351037141003) (lf 103915728511147) (lf 103915728511147)) (node (lf 1062970472097415308) (lf 981879282807242796) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 1108019663920054450) (lf 1103473179177041956) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 10403094675) (lf 918820094950866972) (lf 972886381498515482) (lf 10403094675)) (node (lf 1387172460461703188) (lf 981879286968041516) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 1558297154224275530) (lf 119853881704500) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 17249018049) (lf 1044912086343319560) (lf 17249018049) (lf 17249018049))) (node (node (lf 8043618172539877081226) (lf 918828891312324652) (lf 8191264187117543702566) (lf 8043618172539877081226)) (node (lf 106115691421873) (lf 125355869110316) (lf 106115691421873) (lf 106115691421873)) (node (lf 15504007331) (lf 105560230494272) (lf 15504007331) (lf 15504007331)) (node (lf 3309861) (lf 101166478606344) (lf 3309861) (lf 3309861)))) (node (node (node (lf 1597575) (lf 3490139) (lf 882806691430170636) (lf 1597575)) (node (lf 1026915284114751620) (lf 1008908580441292858) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 7047028807) (lf 136354072559706) (lf 7047028807) (lf 7047028807)) (node (lf 7315742821) (lf 134701180551176) (lf 7315742821) (lf 7315742821))) (node (node (lf 7526974222789667537028) (lf 85772108619804) (lf 7453223278585886048278) (lf 7526974222789667537028)) (node (lf 8707709976289488486540) (lf 136348502523990) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 16040714439) (lf 9150611975841031946284) (lf 16040714439) (lf 16040714439)) (node (lf 2023655) (lf 1103492970520854566) (lf 2023655) (lf 2023655))) (node (node (lf 86321931657363) (lf 1116978477548142603) (lf 891820483057057824) (lf 86321931657363)) (node (lf 136352328261784) (lf 1026940572009267290) (lf 136352328261784) (lf 136352328261784)) (node (lf 15101305051) (lf 1026926274868150326) (lf 15101305051) (lf 15101305051)) (node (lf 3383707) (lf 82465519747080) (lf 3383707) (lf 3383707))) (node (node (lf 846763051944411276) (lf 9060139060) (lf 909828291610361904) (lf 846763051944411276)) (node (lf 6644359235) (lf 16643981364) (lf 6644359235) (lf 6644359235)) (node (lf 125909316706469) (lf 918844282260521032) (lf 125909316706469) (lf 125909316706469)) (node (lf 3211569) (lf 14497021960) (lf 3211569) (lf 3211569)))) (node (node (node (lf 2483200005) (lf 3506533) (lf 5682272796012252938260) (lf 2483200005)) (node (lf 32438747504683) (lf 105560230330379) (lf 32438747504683) (lf 32438747504683)) (node (lf 1663051) (lf 1008900880973856812) (lf 1663051) (lf 1663051)) (node (lf 13503516619794991923246) (lf 1103478675124649996) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 1433745) (lf 109961364430920) (lf 8560181045397803286550) (lf 1433745)) (node (lf 12819243183) (lf 125351439925259) (lf 12819243183) (lf 12819243183)) (node (lf 5704933443) (lf 981890277923356724) (lf 5704933443) (lf 5704933443)) (node (lf 9445854496202495295672) (lf 134703463465030) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 83573018345606) (lf 13422911560) (lf 7305703376888051138596) (lf 83573018345606)) (node (lf 102816351084699) (lf 774704901304713244) (lf 102816351084699) (lf 102816351084699)) (node (lf 12913148743045081579550) (lf 5772050486) (lf 12913148743045081579550) (lf 12913148743045081579550)) (node (lf 3260687) (lf 882790193923571720) (lf 3260687) (lf 3260687))) (node (node (lf 6375858207) (lf 5637570571) (lf 909831590682116158) (lf 6375858207)) (node (lf 55531042021443) (lf 12482953274) (lf 55531042021443) (lf 55531042021443)) (node (lf 108203214782563847118798918) (lf 1117002666804592712) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3440955) (lf 999910174259494920) (lf 3440955) (lf 3440955)))) (node (node (node (lf 1630343) (lf 3391859) (lf 1071938082556870676) (lf 1630343)) (node (lf 837764100167843978) (lf 112159514869836) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 5167996941) (lf 8043645201829859950636) (lf 5167996941) (lf 5167996941)) (node (lf 974931) (lf 1103490770423824406) (lf 974931) (lf 974931))) (node (node (lf 139277) (lf 10201686122) (lf 7010528444612839030810) (lf 139277)) (node (lf 97318457409680) (lf 12483493946) (lf 97318457409680) (lf 97318457409680)) (node (lf 65426780905495) (lf 981896874993221684) (lf 65426780905495) (lf 65426780905495)) (node (lf 17248936159) (lf 1103509466953613406) (lf 17248936159) (lf 17248936159))) (node (node (lf 50031738740763) (lf 15435874315) (lf 855785095410728998) (lf 50031738740763)) (node (lf 35738356211759) (lf 918820093004709916) (lf 35738356211759) (lf 35738356211759)) (node (lf 140752589668572) (lf 1117018059967332406) (lf 140752589668572) (lf 140752589668572)) (node (lf 3277083) (lf 792723697592205320) (lf 3277083) (lf 3277083))) (node (node (lf 10625756967207516209168) (lf 102263641554998) (lf 1071984267011932264) (lf 10625756967207516209168)) (node (lf 125907840311429) (lf 13422461000) (lf 125907840311429) (lf 125907840311429)) (node (lf 9076870068535266394278) (lf 125351037157460) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3178821) (lf 7305577262904345001996) (lf 3178821) (lf 3178821))))) (node (node (node (node (lf 286739) (lf 3424597) (lf 7305649320498383061004) (lf 286739)) (node (lf 55528894275619) (lf 126453166161974) (lf 55528894275619) (lf 55528894275619)) (node (lf 113812943986883) (lf 15435874388) (lf 113812943986883) (lf 113812943986883)) (node (lf 128108541542600) (lf 126450951569494) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 81000834017446539126980612) (lf 3539325) (lf 972886381095862292) (lf 81000834017446539126980612)) (node (lf 103915460059277) (lf 9329000532) (lf 103915460059277) (lf 103915460059277)) (node (lf 778319) (lf 1116987273641623596) (lf 778319) (lf 778319)) (node (lf 958517) (lf 1103490771363348516) (lf 958517) (lf 958517))) (node (node (lf 12013723795) (lf 85770967367708) (lf 891803990382395424) (lf 12013723795)) (node (lf 30239992635415) (lf 136349643374644) (lf 30239992635415) (lf 30239992635415)) (node (lf 122610379350219) (lf 1035953265466703924) (lf 122610379350219) (lf 122610379350219)) (node (lf 3195139) (lf 747678904554258440) (lf 3195139) (lf 3195139))) (node (node (lf 15944730714125) (lf 94567060389932) (lf 7453277332776530870314) (lf 15944730714125)) (node (lf 141300197695665) (lf 442420) (lf 141300197695665) (lf 141300197695665)) (node (lf 59930162520133) (lf 1116998268757917760) (lf 59930162520133) (lf 59930162520133)) (node (lf 3260711) (lf 909820588183601160) (lf 3260711) (lf 3260711)))) (node (node (node (lf 1335443) (lf 3244383) (lf 1044936278015803404) (lf 1335443)) (node (lf 10846928735012479320070) (lf 102263910383674) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 4899512329) (lf 136354475212896) (lf 4899512329) (lf 4899512329)) (node (lf 893005) (lf 16443179016) (lf 893005) (lf 893005))) (node (node (lf 253969) (lf 1245195) (lf 7453250300183650320406) (lf 253969)) (node (lf 3288719403) (lf 1008926172627337306) (lf 3288719403) (lf 3288719403)) (node (lf 6510207049) (lf 109955995058228) (lf 6510207049) (lf 6510207049)) (node (lf 206716307161204) (lf 909820591069544490) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 85772108734610) (lf 11543863340) (lf 1044943972181000224) (lf 85772108734610)) (node (lf 32439015923739) (lf 10469408796) (lf 32439015923739) (lf 32439015923739)) (node (lf 15101304989) (lf 109956800512054) (lf 15101304989) (lf 15101304989)) (node (lf 3260681) (lf 792716001010696200) (lf 3260681) (lf 3260681))) (node (node (lf 8117414155484147122316) (lf 102258474123275) (lf 7453340386469849055280) (lf 8117414155484147122316)) (node (lf 14161584323) (lf 688182) (lf 14161584323) (lf 14161584323)) (node (lf 9003074085041039229124) (lf 1008916274136907848) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3375413) (lf 882809985133166600) (lf 3375413) (lf 3375413)))) (node (node (node (lf 11074117765) (lf 3359083) (lf 6125012668180596998164) (lf 11074117765)) (node (lf 58827831894059) (lf 109960491614280) (lf 58827831894059) (lf 58827831894059)) (node (lf 99739700883462732043010058) (lf 1116987273641361452) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 909421) (lf 909804098395127820) (lf 909421) (lf 909421))) (node (node (lf 1695883) (lf 10201653332) (lf 101165404782618) (lf 1695883)) (node (lf 16040452267) (lf 1117019160485757030) (lf 16040452267) (lf 16040452267)) (node (lf 6107586627) (lf 105560230330420) (lf 6107586627) (lf 6107586627)) (node (lf 2105565) (lf 909831586185822270) (lf 2105565) (lf 2105565))) (node (node (lf 119307280507029) (lf 1106004) (lf 7453340379872779288612) (lf 119307280507029)) (node (lf 846779546229620890) (lf 8486276978811053899804) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 15101321375) (lf 7114227766) (lf 15101321375) (lf 15101321375)) (node (lf 3195157) (lf 91262015504392) (lf 3195157) (lf 3195157))) (node (node (lf 12819095703) (lf 119852807651335) (lf 891820490707484740) (lf 12819095703)) (node (lf 55531042086981) (lf 136351925076026) (lf 55531042086981) (lf 55531042086981)) (node (lf 135805726957799) (lf 112157300277324) (lf 135805726957799) (lf 135805726957799)) (node (lf 3211583) (lf 1071978764487606280) (lf 3211583) (lf 3211583)))) (node (node (node (lf 1188989885118226438) (lf 3252619) (lf 7453223277486374420500) (lf 1188989885118226438)) (node (lf 26941055131661) (lf 112157300195335) (lf 26941055131661) (lf 26941055131661)) (node (lf 121509793849541) (lf 7527172396562072010796) (lf 121509793849541) (lf 121509793849541)) (node (lf 679987) (lf 765696606900404250) (lf 679987) (lf 679987))) (node (node (lf 3288604689) (lf 10469212171) (lf 8781415875692177211418) (lf 3288604689)) (node (lf 1466419) (lf 1245268) (lf 1466419) (lf 1466419)) (node (lf 136904298930377) (lf 5772050484) (lf 136904298930377) (lf 136904298930377)) (node (lf 16577847487) (lf 693631310173929480) (lf 16577847487) (lf 16577847487))) (node (node (lf 85232590957989897410068490) (lf 16644104312) (lf 118759605190694) (lf 85232590957989897410068490)) (node (lf 12953575611) (lf 1026906484061798428) (lf 12953575611) (lf 12953575611)) (node (lf 6913040483) (lf 918836585679126586) (lf 6913040483) (lf 6913040483)) (node (lf 3391773) (lf 1044925280483049480) (lf 3391773) (lf 3391773))) (node (node (lf 6644080675) (lf 105562444922934) (lf 8191264200311683235902) (lf 6644080675)) (node (lf 1026930679425286276) (lf 125357748158536) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 9076870067985174806694) (lf 1026940568519524436) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3211591) (lf 8559955859918876213260) (lf 3211591) (lf 3211591))))) (node (node (node (node (lf 1106053) (lf 3359063) (lf 7453232280287582666764) (lf 1106053)) (node (lf 10773132750418740527108) (lf 136348770959414) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 8486430125394151096454) (lf 15033172054) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 61030076604459) (lf 1117012562409242714) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 95118293082253) (lf 1105931) (lf 8560199058696801173524) (lf 95118293082253)) (node (lf 130304007577765) (lf 119852807929867) (lf 130304007577765) (lf 130304007577765)) (node (lf 7449731147) (lf 94565114232876) (lf 7449731147) (lf 7449731147)) (node (lf 8121147495) (lf 1103509463061299236) (lf 8121147495) (lf 8121147495))) (node (node (lf 7748434236364146507923) (lf 1008892087498440732) (lf 891809487940616224) (lf 7748434236364146507923)) (node (lf 11437512784544503578646) (lf 123155503644726) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 122610245066907) (lf 136347495776308) (lf 122610245066907) (lf 122610245066907)) (node (lf 3293443) (lf 882786895388639240) (lf 3293443) (lf 3293443))) (node (node (lf 1279038238836817932) (lf 1008900883591462956) (lf 7453367404769078444074) (lf 1279038238836817932)) (node (lf 1153027620231119024) (lf 13690830900) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 59930162274341) (lf 1008911876761583680) (lf 59930162274341) (lf 59930162274341)) (node (lf 3195179) (lf 882802288551657480) (lf 3195179) (lf 3195179)))) (node (node (node (lf 1089541) (lf 3440993) (lf 7453367388276404027404) (lf 1089541)) (node (lf 88859811120685952352403462) (lf 918839882200645643) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 128106595147973) (lf 15435907174) (lf 128106595147973) (lf 128106595147973)) (node (lf 7315497005) (lf 111058526748680) (lf 7315497005) (lf 7315497005))) (node (node (lf 647179) (lf 10201686068) (lf 891813891356016662) (lf 647179)) (node (lf 3154468903) (lf 1117012563684425818) (lf 3154468903) (lf 3154468903)) (node (lf 630857) (lf 119852807667764) (lf 630857) (lf 630857)) (node (lf 136905775456441) (lf 1103489672657010736) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 1237015) (lf 1105974) (lf 127557845188640) (lf 1237015)) (node (lf 1414162721943142426) (lf 109961632350236) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 53332690034775) (lf 1026930672914726966) (lf 53332690034775) (lf 53332690034775)) (node (lf 3195149) (lf 891795194289242120) (lf 3195149) (lf 3195149))) (node (node (lf 2214846487) (lf 105562444922932) (lf 972886382974910512) (lf 2214846487)) (node (lf 15235342531) (lf 15301640246) (lf 15235342531) (lf 15235342531)) (node (lf 9003074085041038983332) (lf 981894677043822664) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3506485) (lf 909834881834975240) (lf 3506485) (lf 3506485)))) (node (node (node (lf 13221798021) (lf 3244399) (lf 7305604288900155785236) (lf 13221798021)) (node (lf 90068884532267570048622602) (lf 1035937874786959432) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 120410416455883) (lf 94563771793452) (lf 120410416455883) (lf 120410416455883)) (node (lf 909361) (lf 1103472078591655956) (lf 909361) (lf 909361))) (node (node (lf 1433759) (lf 10201686102) (lf 7305649328194964455450) (lf 1433759)) (node (lf 1450033) (lf 136348770959466) (lf 1450033) (lf 1450033)) (node (lf 119860928987282) (lf 109956934729780) (lf 119860928987282) (lf 119860928987282)) (node (lf 2007229) (lf 1103509465208782916) (lf 2007229) (lf 2007229))) (node (node (lf 118757524684948) (lf 1138774) (lf 8560181053094384680996) (lf 118757524684948)) (node (lf 12685107357) (lf 837755296490635292) (lf 12685107357) (lf 12685107357)) (node (lf 1843297) (lf 125351037157430) (lf 1843297) (lf 1843297)) (node (lf 3211543) (lf 107756703186952) (lf 3211543) (lf 3211543))) (node (node (lf 35736342749213) (lf 123154631229492) (lf 118760544862278) (lf 35736342749213)) (node (lf 97926681079912863791333380) (lf 12885606464) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 128108608413863) (lf 8412724216084984234060) (lf 128108608413863) (lf 128108608413863)) (node (lf 3350935) (lf 666609712812425228) (lf 3350935) (lf 3350935)))) (node (node (node (lf 352267) (lf 3449251) (lf 7305676346494193844244) (lf 352267)) (node (lf 59926403964941) (lf 1117004867103031372) (lf 59926403964941) (lf 59926403964941)) (node (lf 130305886871693) (lf 900814490588217388) (lf 130305886871693) (lf 130305886871693)) (node (lf 2007251) (lf 134701180551200) (lf 2007251) (lf 2007251))) (node (node (lf 11812348044) (lf 85770967089180) (lf 891813891624452122) (lf 11812348044)) (node (lf 3691405347) (lf 15302066276) (lf 3691405347) (lf 3691405347)) (node (lf 136354476007624) (lf 7114227764) (lf 136354476007624) (lf 136354476007624)) (node (lf 140753999085758) (lf 765688905285599240) (lf 140753999085758) (lf 140753999085758))) (node (node (lf 120407060603027) (lf 94561490010123) (lf 7305766428382346068006) (lf 120407060603027)) (node (lf 12819325087) (lf 102266124582956) (lf 12819325087) (lf 12819325087)) (node (lf 6913024067) (lf 900825484228100160) (lf 6913024067) (lf 6913024067)) (node (lf 3522845) (lf 855775192826560520) (lf 3522845) (lf 3522845))) (node (node (lf 11208532131) (lf 112159246352438) (lf 8191246189211708604484) (lf 11208532131)) (node (lf 43435608825923) (lf 13690896460) (lf 43435608825923) (lf 43435608825923)) (node (lf 57731273498697) (lf 1117015860944044116) (lf 57731273498697) (lf 57731273498697)) (node (lf 3342663) (lf 7453160222693544607756) (lf 3342663) (lf 3342663))))) (node (node (node (node (lf 1597573) (lf 3359067) (lf 8560054939110678544396) (lf 1597573)) (node (lf 94569074278532) (lf 102263910203450) (lf 94569074278532) (lf 94569074278532)) (node (lf 1646665) (lf 123159932829786) (lf 1646665) (lf 1646665)) (node (lf 13355938164705535279146) (lf 134699569741832) (lf 13355938164705535279146) (lf 13355938164705535279146))) (node (node (lf 112710479093893) (lf 9060401163) (lf 7453178242589612261398) (lf 112710479093893)) (node (lf 130303739076749) (lf 123154631229526) (lf 130303739076749) (lf 130303739076749)) (node (lf 13893198023) (lf 9150566939844758159404) (lf 13893198023) (lf 13893198023)) (node (lf 7986798647) (lf 134702523793446) (lf 7986798647) (lf 7986798647))) (node (node (lf 46732801122309) (lf 1035913685531148316) (lf 14497021984) (lf 46732801122309)) (node (lf 12886417560) (lf 1026932875427872844) (lf 12886417560) (lf 12886417560)) (node (lf 999920078253867162) (lf 1116994970222805046) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 3449251) (lf 999880487445102600) (lf 3449251) (lf 3449251))) (node (node (lf 103914386186381) (lf 1026915282369413164) (lf 8191264189316566958122) (lf 103914386186381)) (node (lf 5033730115) (lf 15033172020) (lf 5033730115) (lf 5033730115)) (node (lf 107598678076773038304034852) (lf 1116998268758081600) (lf 107598678076773038304034852) (lf 107598678076773038304034852)) (node (lf 3326251) (lf 104465953177608) (lf 3326251) (lf 3326251)))) (node (node (node (lf 4630585349) (lf 3375461) (lf 8560181039900245147660) (lf 4630585349)) (node (lf 126455045701766) (lf 105562176667712) (lf 126455045701766) (lf 126455045701766)) (node (lf 127556839325892) (lf 918828887084269612) (lf 127556839325892) (lf 127556839325892)) (node (lf 130307430383788) (lf 134706147213320) (lf 130307430383788) (lf 130307430383788))) (node (node (lf 81605370723245044590002182) (lf 102264783069242) (lf 7453340372176197894166) (lf 81605370723245044590002182)) (node (lf 7449468967) (lf 1117015861950873696) (lf 7449468967) (lf 7449468967)) (node (lf 12396644405983100600336) (lf 136347495350324) (lf 12396644405983100600336) (lf 12396644405983100600336)) (node (lf 136904835801273) (lf 134704671359024) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 10256777044239291965446) (lf 12483387450) (lf 7305676355290286866468) (lf 10256777044239291965446)) (node (lf 103916399583387) (lf 125354795368476) (lf 103916399583387) (lf 103916399583387)) (node (lf 53332690001951) (lf 981896874993221686) (lf 53332690001951) (lf 53332690001951)) (node (lf 3326221) (lf 84664543035400) (lf 3326221) (lf 3326221))) (node (node (lf 4228112411) (lf 112159246352436) (lf 8781560002974881234992) (lf 4228112411)) (node (lf 1613893) (lf 105565599039546) (lf 1613893) (lf 1613893)) (node (lf 61029942616103) (lf 8486529204579442917448) (lf 61029942616103) (lf 61029942616103)) (node (lf 3424567) (lf 118760543928328) (lf 3424567) (lf 3424567)))) (node (node (node (lf 319495) (lf 3408241) (lf 101165002129428) (lf 319495)) (node (lf 102816082649251) (lf 1117002666804314123) (lf 102816082649251) (lf 102816082649251)) (node (lf 981897982156300426) (lf 1116987273641377836) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 1657385143260479536) (lf 909808496441638932) (lf 1657385143260479536) (lf 1657385143260479536))) (node (node (lf 1187857) (lf 123155503644683) (lf 7305658335394219212826) (lf 1187857)) (node (lf 106114751783085) (lf 85772108218396) (lf 106114751783085) (lf 106114751783085)) (node (lf 12544308434414017740820) (lf 109958276907060) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 1153055660864929980) (lf 1044946172076949578) (lf 1153055660864929980) (lf 1153055660864929980))) (node (node (lf 1269787) (lf 15033524320) (lf 7453250308979743342630) (lf 1269787)) (node (lf 864795044787617948) (lf 837755298369716252) (lf 864795044787617948) (lf 864795044787617948)) (node (lf 141302345490649) (lf 119853881704502) (lf 141302345490649) (lf 141302345490649)) (node (lf 3326231) (lf 122052099178504) (lf 3326231) (lf 3326231))) (node (node (lf 10625612834976808796176) (lf 136347495333895) (lf 999910180299456586) (lf 10625612834976808796176)) (node (lf 125907840311491) (lf 126456722931776) (lf 125907840311491) (lf 125907840311491)) (node (lf 135805726941351) (lf 9150611993433217990732) (lf 135805726941351) (lf 135805726941351)) (node (lf 3506497) (lf 6493920523659648335884) (lf 3506497) (lf 3506497)))) (node (node (node (lf 1400971) (lf 3187075) (lf 891813891221798932) (lf 1400971)) (node (lf 11068532859376786292748) (lf 119852807913483) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 990904631520952460) (lf 8412634126500250615852) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 2023603) (lf 134703462531104) (lf 2023603) (lf 2023603))) (node (node (lf 3422724115) (lf 85765531074571) (lf 7453340374375221149722) (lf 3422724115)) (node (lf 102266595197074) (lf 94568200962092) (lf 102266595197074) (lf 102266595197074)) (node (lf 1117015867454455960) (lf 7114244148) (lf 1117015867454455960) (lf 1117015867454455960)) (node (lf 2105593) (lf 882782497342062600) (lf 2105593) (lf 2105593))) (node (node (lf 120409073868947) (lf 837764092583575563) (lf 7453376409769309945894) (lf 120409073868947)) (node (lf 175926223028272) (lf 11543412780) (lf 175926223028272) (lf 175926223028272)) (node (lf 15504023779) (lf 9150503900445091135552) (lf 15504023779) (lf 15504023779)) (node (lf 3277089) (lf 999890383049900040) (lf 3277089) (lf 3277089))) (node (node (lf 11476983971) (lf 9328820278) (lf 1044953873959944260) (lf 11476983971)) (node (lf 56630151028807) (lf 125358016593996) (lf 56630151028807) (lf 56630151028807)) (node (lf 7047258185) (lf 136347495776340) (lf 7047258185) (lf 7047258185)) (node (lf 3342667) (lf 7010456379322219577356) (lf 3342667) (lf 3342667)))))))
set_option maxRecDepth 524288 in
private def p33389 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x48a29bfd37f08c109060328240a71300e4047538781920baa9c2d30b0f314e06245805b074a4e029c1c05b270310a4204537da6fa02fa9bfc02701b94df63a2930b00d94dee14a92e0a653016c01e81ed265209623a5c74b017d4de613582e6a6ef016c09e5375818a035c173537386f60b8a9b8c36303bd4dbe98588068e2710ac02d8712a6db09c4914536b81ae034411d53698e8202fa958d2b10461219e44388670ce14d9e1d583eaa6cb054c095535f80b64d7a3d4d30b0f514d8e074936180b601ba9afc03d00d14d7607482b1257d4bbe1bd82eaa57f016c97788330f2208bc0078005257d4bbe02d87310eba4bba973d2e704691f4e42c87d2a58702fc96181e4a6b709ac17152d3a5a60b8a9acc29505d94d5e08081bd00ee0cb4188816926864d569758764a58f005405f92c70e1d4d4e419879ca59701fc96547eb90de1faa0a1c10502851fde3eb87f6a6a30e24175471d8e3a02fa9a7c04f051a07e410f534d8e8602fa9a5c32d259302fc96481688e9f00ec02d80e9031601ac3a78120a6574cac1c15349a61a077a9a3c05b01c2022c0359345a6161ce29a1c1010275094e1968252a683132429b8508a637019498d533781ae4cda99fc07704a54cf616382a2a677123c05f47c5910e1f1299cc8590f354cde06282eaa66b03d4993473f90121f5c39f441587561052999c05302614cc63ce88330e794cbe07a829505c54cb616282eaa60301ec07a829526014cae43a87dca6531e7400a871790661c5a993c29505cd4c96162823a8d5b1ab4991c6c910e6221c4425321823a353a98fc6bf06494c760318147820a051a391c72310254c6e16292a8906f20dc2ad4821910e208298cd2eb0f3121d643b88748e931d2405f480d910e203297fc68f05e60c1a933c79524ce0b723e1c1f125fe4aba393c37f0e4e1f0a98bc2f306091d3e3a788810e554c562629228a60f1a3c983414380c6073c0a1530785e64c1a989c87f0f294c460f885c5046d4c3e437878ca61b1df4985c86f0e594c0e02f9302a613017405f92e902814c1e182820306654c1644887c2a60700ec034473791021cda914c6710d9248a443241678e821e5405f816704b14ade33892b7107d4c0602780a4a5ff095497ec78b25f722043cb52e7a5ce1e3297cc05f25e14b8e0da818d017e023438ec74110fe1cd238cc7f7017e1c743a5470d8f121e4438687190e521fd497147f18e8a02fa389c0bf0e821d1438687130e521fc4971d2e300d94bde43787f0a5eb1e2497852f38f2220cc3fa52f183e208c2977c069000604ea3d3c8810f4d4bb697480bea5cb4b9405f52eb90de1d62974c75925cf21bc3a252e58e8e496409d47ad8e321eb2971c00708114b86027821ea5bf21fc3aa52dd80ba00f407492db80d24ab605f92ad0e514b6616892d780ca08ea96ac8590ecd4b4e1bd81dea5774aec3c452d1837a04ea967c87f0f114b364408762a59707e413447ed90fe1fb2964c763258f22043a152c58ef20782961d2ad0ef1061603e8184a5830314171478f817e12c4037475b8eb621643c752bf827601a495ec755257721fc39452b991021d3a95bc89110c908a603f8228a493020492452b58e321e42428c88710a14ace16380f505cd4ac63c880bf0e321d22114c2cd04c90886110801d0451061e03e8186a55f07c41174187821a061a3d2c2dd017e1e94956c87f0e814aae03282d1255307dc11d48618cbe1c863908860a54f019c1d58418a54b007c019821e9107220c364529580fa061a3e0c4a50ac11c9639287c084074a543e142018402080c34352a386b64a02181c11904160c0a391c72310f54a8604c8486a53f058c0c9529d90e61ec644387b08e3f21d438f87dd06fd4a6e34684c309b94a6634e840109d11c9e39387d88f7722443dd529783b60e023d9c7b307021c7c3ee529591221eba949c307249b1b2492687b28d5f1a24357486990d219c2948c771101f21dc407481f903e22443b6528f8d461bda946c80b2517224440f52898ce2208c43b8868902f224440b528786960d3417d8262a50b1dc4941c8770f654a06298927ca4ff081c1678262a4fb02640d6527b86b61b7a93cc2cd04c149de1658262906f21d443b8836a4eb1bfc36152738d1a130c26d5271803600c41f5526f86960d3c03f81f9059a098a936c36f069548de1d99236a4d7020424f83b308c149a62138fbea4cf21fc3d2526586aa0d3a931c0c501921552930c4a503a2155292fc70324bb0d6436f525b80ce105292cc8590eb5495e20b92558b9a1754343525383a2052a928c0cf01aa00d2927c6c91086493643b888883fb07ec0fe8686a497019c24f8414a4931284230524780ce1b04352841ca48b12a406e52438216135a920c52d09051b1e38386c6a47f00c4099482b90fe20aa91ec52d090d48ee34886a30d8948e625f87ed10fe200a305c6a30d4e182a91bc081093e116a91ac6c906fe221444387daa46714c41ae86dea46314c436f522f889218a4916c50724571b2440f92299122220a913c2cf04c9489631484490c3d488e4398841910e2102910c6c90f42218c445521f8892143290ec1150355486e34486990d5d486608a8182a42f1a2434d86aea42b1a2435786690609484e17a83630661090e0ff82cb0485484629b920f8992141a355c6890d55483625b84bb1bb5) (ReplayFast.packedGroup 6 0x523a0c0e900b61d0293ac05b036a03ac01d818b0e81499e02f939ca497040402e92d087f706d41fd521980ca4c928f7c68f262d46be03f927e8f9f01fc93b47a780fe49e23d0c69124e91b1e34886c688b7020422d40ab80f602aa054c07b015116c634985b088bb020422e423f80ca08fa11ec065047909a603f826884c301fc130426380fe098a132c07f04c9099e03f82668d831a44360441780ce105a0a5c0630295029e03d80a6814b01ec052414580c605122d7c6930b5d16de34985b68b671a4c2d945b58d2616d2361c6910d851b1634886c48f3b01f490c418380fa060a0c0c07d0301106603384188837019c20d4143829a050a3cbc3b32495090e032824280df1c0436f406d80de01b48bc91af224a43fc8ca8ecf1f661d84842931d029a471a3cac77d03bd1e2693382548ec303bc0da81f100ea0ac402f80fd031600ec981872910fe1c2c3b087890f2a00541fd816b25e24abc12a8577099e0cbc34f936c8f1b18e436f4769829a4c723a0d34900d101b6037806d21e645948c78075037e0cb415e81f104b21e744198769234e44641fd907d029a0fec98e907c87f701d407e818b02d101b6037806d21d6457c7c781bf222a0df41fd9079263a05348c943fb81d6062c9a49302828f1ed405fc8630f4101b6037814707f601b47a590d5017e41640a690f880db018c0368741029e05348ee4741a1021cb60a8909487f70acc7be90e1222203ac0df832d06fa1e9c83a814d22d9051e03191ef07f63d2c86a80bf028e416205fc37d037203ac02f807705664c0c394872d10fe21bc3a0877d017e1d0e25981e487f7018c03681470f9d01b6159807703e20cb412c879711021d0c3cc886f0f1a1cb438881bf00be03f43aa818b1eb603ac01d80bf25e2005403684890b720e6c1fd841f082e44aa3e7c2b300ee07c419682590f2e22043e781bf278241928f7c2b300c63df4870911101d606fc196837d0f4e051c83a47a783161d9e3a281de835303ac981414980c605220d3c1a90dba069a3b1c63d05451cf603b832d04b21e74419873d0eaa000c0454759856603bc1be82dc8eab01dc0df832d277a05a23a2c0770efe1dec42c88810f361d8c9c6441d8f4e1e5a20ac2dd080b0dec18f42578c7a11f20b3c1bf00be0c449a1406f8eb2095c8bc91af21fe46547d990bf0ece06f407581f100ea0ac402f8167210a1d140de81f100ea0ac402f8ecf03124494037836b820206f407580750e521cb443f886f0eaa1e543be937704aa0784138922b242101be075806f080a09543cb88810e861dec1b5440581d601bc970842923de47ac03384a50829059e08080eb03e201d4158805f00764c0c394887f0e161e240b38015046212241cd840523d6019c20e4767837a03ac0f880750562017c89287670312062c84287458e8a1e3e12a87990f2e21bc440872d0e861e3a3a2c0eb03e20ac402f807b04d609b48a7804f014a030c064933b10de1d1405f848d23d648fc20ec05f082a107439485b910fe4bd220ac06900de00fc20f841523d14cee02f872d0f1a01bc118841f085216e420d91eaa5c34cec2ac874110fe1de416d81e48ecf04040de807500be05ac3b2876310de220439687430ef601bc1b5c0bf095e078212bc759277645948af90e1215a0acc03b832d037e04043b3816922220df40c5907504ae1e5c44087cf06d5095e02680770566096412b81e903da09ac10f913c8ecf0cb403b82b30ece21643cd825904ae07a40f6826b25c244f29ddc2bd27760c4484f90b3215e01d40df832d03e209643cb88810f9e4efa9e0c37d06d54efe1b5837d21454eee9dd8f4b21e6427c0e1935d21a94eee15e805f00ea4f0c0df93bb231d1f0e02681348eb34efc3ac87c322ca457c7be90e1202e0acc03b832d01d600e413782570f3a20cc39e808b0fab063488847c386221f5484f4759a77e1f0c9df8075037e4f048b2915f1efa42b480b82b3065a016c13782570f3221bc3ac9342a78306fc03a805f057a4f047cd918f2166408c19681f10202038401c82590f321e5c43788810e221e343a18015046e02fc9e3c39b080a16e424491b5278b019c20e53c1857a017c03a93c127870cb40f882590f3221bc3c692aea78306fc9ddd0af27763e3a9dfd179235e43fc8ca8fb3217e40cc02f82b100ea07c407581bd007209bc12a87990f2e21bc440872d0e8601b425880be8f874384879900321d6017c15e807304de1f0a9ded33904b113fe35f84fea7774d7488a5339a6721d9a3eac07500be0af418890b31e7242bc7fb80eb065a07c401c82590f3221bc3968068872f20cc3ea4391872e1b441c853b983864afa3ffc7d70ffd4ede39a879190fe1d8238bc0150e2e1e4211dc065005e08ea9dac0fb02754ece15493b181ea0baa9d7c03107e14aa603292a8a75b07dc16992d6a75707dc112522780fe489a99dc0f326751d1e3a380bea6af017c9ab53a989e215aa9d3c4ab01b94e9626192288e3b1c7404753a385920baa3a9c8590ea54e862248beaa73f1fb4394471980b601e438c9380a5cf4b9c05f539d856e4aba3fdc8810ff54e6e03f82c301b9117e040845ea733016c05f874110fe1ca4036800525614ba605f92e9027911860408460a72f019416280dca72b10bc25f539381924e4606d82e6a71f0c4495f538d84b2003c0b4538b8d42)) (q (ReplayFast.packedGroup 6 0x4b3c989822f04aa096413882f506661f0e98288828e5b1efc9e480df018a031c8df805f055e01dc0369331036a2bec9bb872d02a63a44135865d24121f0c3a1c7290e5e1fe4898877f06f61d0a3e1c069007e47ec3e191588e5b412c32e93cb0e5a06d476f8156a097031406382af24ea06a41bd91310e513b7e06f80c900be0abc03b8edf0e524b3c3fc92f9091a16e4957908c9dbf037c0649361271a107c214908d1cbf0eac92d47bf95f646fc03683611cbe3d2c3df905902a6442272fcafb279246fc036933127a2397c0a181531d2209ac05280a9031206948258edf2712088276fcedf0cba432276fc0ef212a4d84124865d1dbd42562199208a0974ddc8ac4e91836a03bc0f8805f0f1d397e0da80ef03e2017c748878f04d6029405481890a6206ac36d847d0f86017c0f880ef036a1e3c72f9097212a05448254e5f80be07c407781b50f1e397c84bc2db24e9397e0778e5f279a425a3dfc1f1055e00ec0d493770e521cac86c92cf26264ae4027822f25f2095412c869f04d64c1c17a80a5066606243e381210f7e03ec18b53d1809a013c748478f855e01dc3c753cf80d6001c2034e91a6ee3a440c5906ea79b10cc1249360a7973b7c3b09096a793058486a51bf880a43828ddc48f237e074c8dd51bf8912124406e82d5237d4b163fc92c4a787062409953c18dd61b7a998c06d080a05840da81f100be4cc29dfc1b50f364bec96a877f269a05ac0f084890a0614e42ab8fc703a61552998c0ef055e01dc9df825524ae3f1c3799330a77f4bec9a6848f09224efa9b6d36d06f11d4e3a98714a77f3f1c3798fcaa77b0eac9e253bb804a087a898c1f126260964195837882c3058488e8afb02a644c299cc5b927893a060b4933904b105867ad93771d0203ac20281f100be0abc03b806d20ca03f40d4803b0e521cac96793130e164ae411792f904b215dc34f832f270a05843fc8491091e44d43799132a76b4c2c035539d894e4e561d58416a70b04849c28122a71b03ac0d48069007e42229c4c6390b5a11f29bbc0eb055e09b497a4e9183e2017c157807726ee09b48378e9101fa06a401d87290e564b3c989870b257208bc97c82590aee0484091869f065e4e168f784c727071c6c3d7537781d607c415792f504aa41bc3cc930b03514db616a86f4a6d30e74204535d81b60de2152c4a701b90a8615286db05414d1e1f0847ca6870eac21b83eea677200c25f53318cae3f2a994c5ad07dd4c7e0a9931ea64b13a440e8670a63b04040da87350e761e443bf816903be0cac1bd8378a62f4a2c29c8506880b4444077806d1efa101480b826f031a00e40459311a30a1ce2202c40522d94c0e9859360a30b4c2c0344651836a062c01d8740880b194483a8143215a10140a991848f8716b41104405809a03bc752840504da44f43e18189049201a49b0803f0f1345f420f8433085246248bf84158b5a0dae1d583ee849304040da82af0e521e440b5816904920daa202c0ef00ee10540348005080a1e2220ac2af01de1cc43d68414a5eb07b401e825525e74e14034465180b603bc0da8ea5055e01dc0c580fd007601a4394872b0e5e1e443fc92b90efe05ac09181e1098a14e4283918725161bcc441865123154bc602181ed25cf022c998825487631b243f08380875f0ec41d78686a5c707043fc52e180d24af492552dd8dfe48ea968c18f24f14ac626283c909b54abe21c841aa4ff1afc308527981fa1d5293bd2f30811495e07992e08f130abc3c4473d85721cf291fc01f247d1c76039871ca4a7017c958524780be4b9a448c0e325c5223e0339256911b01dc994471989261c62386c0610e19222e0db92dc8eab0ae43aa425380ee094a444c0ed2729221e03093108e9f03f43a7488180e64d1a43fc691248d21de0db93b490df06dc9bb486d836e4d72434c48d2705218e039938890b7014c10f485980c6494a034c05b00d101ae02d806a8b3b1a2c2ce416980ea05a2117c05f045d023e039808e84ab01dc12a416b80ea05aa0b7c07502dd10260308408811701cc045445180f21142203c061080d1036030840c88170184205416d80ea05b2119c05f046508de02f82368463017c118423580be08d20a0c05d028104f602e813c827f017409f413b80ba04ea227c079089d0236039808c812301cc04843098d1e0c22183c68f060d0c2e347830a89c31a3427044df8d1a137a26ec68d09b90c16347830484b301dc12c445380f2114a358c6890d61136e34684da8b3f1a2c2cf45998d1616622cdc68b0b35215643b8868903721dc40d47bf90ee1efa421c877108520ee443886c8edf221c3b7471190de1c423a8c86f0ea11fe643f93688e1721fc38547e390fe1fe23f0c7e30fc11f363f187cc8f731f8c3dc47a38fc61e8a3bbc7e30eed20e641d8838904f20ec413481d90762072409c83b1025200641d88008eeb20ec3ba43a990c60ea2427c86310a92136431884c908b218c422471b91221c6a41ac891109d1f5e3eb883490131f5c40448339066216a3c3c8330f0d20c642c88308eff21643bf470f91021c3a3f4c8810fd11e1644087848d93223c3644885911a1b22436c8850d9121ae44586c890cb2224364467190da19c23f2c86b0ce11c6e432867087531f941d440158e36005238ac71500291c4638880148e1f1c3c00a470b8e16) (ReplayFast.packedGroup 6 0x1014819873d04d60a5497a914e8e7b3b4402680a5015206240d287410dbe00fc23d91e8801f091c036800f1e960adc0f8873d018a03d47818f5b031a06d43a28f391f4a050c1fb8f1b065603f47404745836a0b1c15b81f102023a04195837907123e9239ed0b31f490fde0e782c707120de2081c1b5037a428a007c247056e07c403b805f00da040c07a8f4b1f663d6c78184af065a06343a28e8104b2003c0f0800325f61cd49a684ad0119040e7a58247056e07c403b805f07ee12bc3c48e371f663d6c19687550e7a1d1412c810304ee07843cd92fb25aa4d34441931702d91e260c68f5a8a730b2417343f7848e0adc0f8807700be01b41fb84af1f663c0c7ad832d26ae01ec3a282591e7207843cd92fb00c6155c96a934d02da122428185391f8e074493080dd1f7a0b2424d8fca8ecf06fc0de90be87ef091c15b81f100da3ecc7818f5b065a0fdc0c5825905323c6c3cc834d25d62c640b38f39029a3e92257c1bf036a44921fbc189014a3d6c026818b1e35091e0368ea521c2457c7be83f7202e00e407084af058e1f5488881b50f121d9c15d918b05d60324856806b11021ca43978277048e1e443bf816902da07840818559245942b620f8433085e10a48c4917d22fe0eac2e884168ecf43848af8f7d07ee405c2579111036a1f54070803900b601d4864913d0ece01ac394872b0e5e1fe439b877f20eb023425681e08ecf038401c805b083e10cc2178429231245f48bf80570b5a0eac3b383ed0e6a118c0464789871245b23b3c0750ff21244247918b0de6461a257cf7d07ee405c070803922be43848bc82b9095e4324007913d0e6a1ca4045808d00d609ac3b3907500a610bc3c44767801e1d3407e92d1024607a41e4821f00ae45f2257d0e107ee1f5480b43f780da03d41fb82c726a245b21fbc3f722be43848bc90b921c2457c888917905720fdc7be80e9065a1d9c1bd81b50e8a0784007872900da03d403a806b095e4d6489e44af80b607b412c92fb095e4d321fbc06d01ea45b4859806d01ea06248709111031641d402680a504d63df407481b5260244f48b6803d22be07b402d807522f20ae419682530f324bec985934d00d60fdc07c8101215a22360a6812c87ef107c244915f111a0e6c1fb925b22fd45960e98378a233016c3fc92f50a7209d491650f3801e1ca403490b9800600143aa400f865a0ae43c893132172003c12c50b9865a06fc0b450b387120b1c175509783a609223b3c1b50ecd07ee1ce840680db07ec03691a6a12b04140a54ebb80ae0faa748c1e1011a1d8639b877a80db07ec0369192880b00e40c68740875312949e2427b87521f92124c2d524890586252841a80db07ec87c840503e20ac4036826f03f605840c68e4f1f4901b60fd90f903f640ac0b0840503f601b47d2827b049242e40e7810523ba053c0a24743a61a0782124c27b009a4ddc0da80ef229a092406380c50cba47843a1806926c200fc21491d10f7e47523a1c0ef00ee0ac402f8742849309ec0268ec9036a03bc03b82b100be3a4413580a50312092492b806926c2477c01f841f085247448ea83ab0e5b129492d427b9d921d8484041fb80da07ec13d916521e6463c8118075223206d40718f9b00723aec83e81430e5a42ca75dc2b703e2063472782770072038c86481b500ea017c75d836101fa3a0419790950e161fe41cd8489221201ac20f83f7212d4426071872f0efe48d40ef50c984e64bc2727c03901c24b9a20ac18f01fa00e407081f100ea0adc02f80690e521cac96793130e164ae493392f904aa096434f857704e60cbc9c2427b83f601b420282b1082a03bc13d90eb200607c413782550f324c2c7a5803900d109ee8848e4f203a00e40c68eaf036a03bc1b0874100d21ca439587910e6e4ae4045827b0d921f348649079028642bc080886d242605a2864c0fd07f60484820c2f30661393e15881f11c9e00e48644e4f9c9e1d847f48afb02a64102884d1091f1d465e234808ca2b303141bc5109a2b244247818f390082050c78d515983e20ac402f810100ea03bc781826f031a4efc12a510983e20ac478190c981de063413792e6882b43540b09114880b4384202915e83f701b40fd916521e6463c7cd84152231425e92d91b4a12b1d343bc812103be1e3e18287b10fb60dfa396c1010e59105607481b500f61e3c85981cf028641f401d80e9036a01d415b865100d20dec3948415018e44c2825c43724b53b7e2e893c48f7f16b49a1478f820201d4396803f007646c483e878f0e524d8421991bd263e46e23c7c2b700be4b3c3fc92f9091212342dc93bd23691cb615b81f100be01a439492cf0ff21c2c9e392f8882b03b415b805f00d21ca489887f901a646ea0fdc06d03f6457c7c7805f056203ac3969079222a050c85790eb037a013403a84150922123c8d186f3233d10563fc888b0e5245040349361007e107c2198429232e468420a919a8e5b03ac87580750562017c1b080fd007644540da818b03521ca4395872f0f221fe495c877f07f605ac090812303c20bcc19884c50a721f2c4138506853f0a7c14e86de84e31afc2dc861083f71efc06f91bf03e2017c036836127921cb47398f4b04e241640268143213e06dc9bb878f21b209ac42d802f03f604cc0d1926f174a4c1c5e6427183e20abc1b081a90e52))) (q (q (ReplayFast.packedGroup 6 0x40ee0ed8194a06f4d0441188750d5d40ce2b88620a0571314286500d80be1fd497b92b50fe2002c1184ff78036087a7e5c53125460d6c06e807b03593e3e29485229e070eac21a925a9da3172442687e48ec3077c3b0808a9d9f01440534ec988be11841d6923c9d5f014c1124ea5874a10ac4464e818d260892218c03f01d610c40354e4f8a5e06c258cc03f084a223620487d5a73e01aa3ced0430b8a40ea3b4c5270a5a060c00d80a68eab072408681808e8b18f4242473d8a2e1e722b4c4f10ac715a43678562898f0b1c173425983860c4409d4125a6ee0adc0f8805b00ee00ec0d480fb0e521cac38592cf26264ae493392f904b21a7c18783110aee4c1c19981250f8e131c42a471781ce0114234808e8ca306040c281150a39177602681308ae71c5c1184405807a01aa201c5030aa90fde018810902164f141dbc5d90bba1a1a124c3b7076a1a1a036c07705724d2a007c00f00da3e3c0749114848f4aec1184143a4ee08c2036c00f01da01b2081c3af07d501b6007806d01e24352036c00f00da050c081416590aa208c2834143828603c488e4147870e0ba20a1c2c701be4d42081c103048e003c0588fa50ed2050a081c24703e2040c7d992791e35050e0f88fb31e720cb40b3931904b1040e78d818b1eb5003e123806d001e040c0a3919306c243ac75782d702ca41e40a190af037a0fdc80e803900d21cac39b82490116023431b910922290fde83c8143215e04040de8389058e01d4757805f01ea4cbc026914103d600f49af92e10e521cac3978313061e4b7c3c8870b0f0a1dfc09e84cb07ee05a40b5832b06f2074c8cf911507ff14dc0f043f783120294135821704320c1c2b9938282cb43ac01d80690e521e440b2901d031e0fdc85792e1061e0ffa0b2c03b00d21cac95c87290f2243ac07e8389058e4cbc8a0816502420c041ff90af07ef0fdc88a832b07f50ffe01d80690e5e1dfc394879125be03f41b081bd027a05a40b583310f96209c88a921103c105960c59114828f003c8c9800f048e040c03690eb232a06fc15e938f215e059480e803900d21cac39b8249011602341358637028e41e40a68105028a445406b80c526e610120a3c0690e564ae43948791057a06fc16b80fd07fe04840b483630ca2051a124c18d222905968ca82bd21d606fc9c790af01ea0594124840320f2053456c8ae903460d3457383630ca24d648a0465183d64d7c95d822e88070af40df938f215e059407e803b00d21ca43c892cf02d20ffc1b1822f03d207ac9bd914087ff194488a424986f64454328875520f105960c4911503161cf483c4147a3de051c13e41039f1e003e123806d001e100c0818165200600e4034872921f207c415b931304aa09ac1638389258244c20b2c10321f203d41638389265e436416382b726b64bd2081c3ff038206d415b81f100ee017c081900d226600e40348729259e4c4c97c82590b72059438586f3073644d42e283a92255040e1ff80f500f607040da80bb03660b1c15b81032266018c3b38249094a44d489585c508521c3497c4415886e105a1ffc41507fd12be24787f887ff07c415b83ff04aa12bc1b082d72056447420282771d9248d2257c1f1056e0ffc12a826b04b20cac163838922b20b8a20ac2b7082a1ca40f8931304aa09ac397877f095e44743ea90811d921d123eac2c701ea0134052818925a51d9e03181cf01b912be20a8729056e07c4989825504d603d4163838905c5105607a82c726be4ec41c493272299100e20190ff095e003c201806d048e10543b390fe8f1316b43094767a00600e415b81f107fe4e3c034825904aa427c3948273259e4364933836321f243543a0818903221d9c82c4415a1fe1054257c1b921a9105687f90d521f20adc9c7909f03e2105425787290e5e4b3c989877f24ce4dc412c44af80d200ec3aa9058882b03d415b807700be062498090d925ea4d7c1358729014a4b3c3fc801f25f216e420a438d871a1b7a20ac489091a4f148824403801e091c036840301ea12bc3c49033082a44923cdc039085e11a40358799a68a023220ad1c71d9e1054202908506f647b40a9831e8f1312bc15b81f1065a0ffc12c476780a60414446473d820a01344464403895e091c00782b703e201dc02f840307fe09641969033007201a4394872b0e5e1fe439b877f224a063483a43ff856e01dc02f879925f64c2c987934d00d24d8497c8489007e00e420f83ff0b7240dc9ca903a880701b4123800f08061cf48e3873d224a3b3c3a290850eab053457d4745856e07c403b805f01fa00ec0c580691d021ca4395872f065e1e44967870b25721dfc0b5926725f215dc0f084cf0d3e44649c2473d856e07c403b805f065a43cc12c81890f324bec980930b261e4d349af806926c24be4244803f083e0ffc2dc9151272a4552201c2b703e2100c85f832d21e609640c4879926164d7c03490a700721d12201c767056e07c416b92bf06223b3c8928403206600e40c680691c9e09dc8844403856e1d9c95f83110202100c8a7873d26b1100e15b92bf062207c403b805f007a4d7c39492df259e1fe4385813d25f212241cd84030b724f148f5473d86f60adc0f8873d217e0cb4879825903121e6498590a326be10148538745a6023fda39ec37b056e4afc18891c7071e0e348928651210a) (ReplayFast.packedGroup 6 0x20403e852b0a412426484835b11ae1c1c06780cb01821a8c83585550dea14e41cc506b86b601ec03e8a858a5606b2532c16321f9292e06689bd80564b5a484c70711ae1a8c36186c5137a40244848987933612e44c349098e0e1b0c3629009044624245428a65096a292a484d00913fe2422111c7070d8a1b0c0148019005613d43048223025a234c9c4906aa013020403d9009087611fa804c08100f600b400c9009248b020403d8639090540261f7847e937b235c36e8707019a030480449098d1a4564261929b09b6234c27a89bd023a24241e48904937b270c1e489bca0a749142ad427785ea43947fe909b04ee1b243e6833306224b5c86e500985ce0e62338c67114e7204c26d4a13902619c2502c531090527fe31b8a72932b155437d497d92fa1a244ca869b0d5e21cc318883a932b1a24509883b10e61abc34c8a0492fb235c4be898d132a23d403d8029003201f44bc8133023a275682f9053031a3f824cac69b06b6265246bd0cb11ae25cc4ff893f13aa25f480482f50d36263447a8979278f047484cc307208f1ee443e86aea01325f434d835b131a26563578873101a01ec03e81ad034e14ac08c89ab1329275649d93f3019a00ac96b838913aa402484c8eaf27d5402647893c7201127569f980cd00564b5c1c4838f06b201ec03f807d0d2618ec15486df041627540d3900911e1275608c93c70d3614ac35788730f6220348f789c913562752804cfcb20120cb482353f386b201ec03f82a7054218ec86853f18b364fbe42287b4a7db0bc418353eb80f601f40d349ff93fe24fa7ffc35b27293fe62fe89629fe73fcc7fc83111ffd461e8c386c8a08f01ec03e904720114fa634d8697141d4f9e92691eea7cb21cc3d891eea71324d41098962a0bb092c3e149ff91ae25cc4ff93c711e23f2c125896ca0a315c42cd5005810201f42a485209f9701fc8288fcb031a063c82e4fcba0a201ec03f8fdd03164012539c62b14e527fe1ad80cf019a032c010807b00fa069c0d68fcb023214ac9c492ff0f6e1ee440989ff14ca26ac53549ff8d1227fa9c4c689138627244ea86372711235e18e93d711ad4f8e224861aa7c34f644d549ff8c6e1b224f4c4490a0d26ae26284dc91af0c7446988d713d226ac4ff82f3060e1edc409929b1409234e45588b7023a234a46bc8d7063a234a46bc93f063a235a9efc7b71026137246bc2f5126a0c1c3db88132536235a9eec4dd27b70c1c9ecc7b910294f5e03d8029003201f409881a6a1330d6c827c07b00fe01f415486d90359411e8278311208e42640c88ff2a197032c014814a8b97172c343504f80f601f4865904f03223fe23e1c07f00fa0cdc73787c2a7ab0d6403d801900fe00ac92f93d39d020aa29e8c62b04960cdc30e884f0f912186430886aa79b21ac4228598a0a301ec03f807d1ff643340c89050a6ef033406082ea9d4b124c75250d1803200ac1125061a172187282ac6250c622682804c07b00fa402482a47258d361c92804d37720c2063c8045055a0aa43429bdc7b926f54f2e03d807d219e3ff40c890528e4b0c5c357872510f9284e3158a12a7930bcc94953c78052006409953bf807201ac9a28862a72b01ec03e852f035926c608e89b0a71b033406082e6a7131314888d11110c94e168ac84da8d5b1a24356537b90fa1aaa82ad05503223ffa9bbc18b031a3f8a9b9c05101510cc6315824b11064c141985371840a081c34353598da21b2c17d8687040e0d3a9abc077055e1d229aac05f03d61c2a20ac3ab08294d2e24b83a50b8a10329a1c10123bd4cc603c84950ff14cbe15e81c70fe1085e0f58216a64f03d414480a8a63f072c1a28180a633129c20d531785860b9a983c2c3050a07e413051a18c5a468297ac4c50a1116762b8859ca5e347ec06e807d069d4bb623384651fc94ba634492e7a646485a970c2db24694b4e32f872110f14b463ea8406a5831ffc00a52bf863e1b12957c48d08521f5420552798072119c04652778bc208f239dd2d50e76023293ac4c5245d49863f08828a48b20e444251fb80fe0b3406e51ed81f604047ea51e982264a528f0c70f0e55477e02e92e8a3bb06f40b493550279471e13781f1267d46fe0f68273267d46f617083590c7a026c153441d855e0b7420e933ea3770724086814aa313127c8c4413f836e4bb409f51b983960d141668378a36b0d143d351b185360bb607a80a885cb0bb406382e48fbb4a0c3ee51a78a62028c0d851a3974e17f45d051a18ade166a8cfc4f30a5e159209ac7070dbd04be09a801b025d46563168882a3170c7436251898766105a8c3c777032d45f6421885287e71a3c43543e987d2007c1f9517980a211cc1d683eaa2bf0bc43dc8304a2b3204c44251558c4e42128a8c80d1082166433584daa29f130c8a6c80d09b545063158883106a187a89ec86b109e188289ac7c725064bfa899d11d09b944c6295912b82f2147a892c58300694476409911990f61aba88ac07500f240ac26288232223203c26e51098c56188287fc8730d5d43e62c18581006943ce26e8119036143861aa86dea1b30b6c13f50bf823a065a85cc84f10d542ce1b08380a15f4c143b650ad82a606aa853c88305e64c1419b50a385e60cda84fc1f904c5421603c80772065420643a8852a0f34c8c35750758de20d2a821c07500e6)) (q (ReplayFast.packedGroup 6 0x1dfc0db832706f607920f9c1f503e61c6a391c6ab0e3621c22d1cf0d00ca3c3c78f80631e12107c0338027002e055ca2384f3285250e4213842107de168c5678f230b8a1c8c35385ee959f388403181570aba157ca14841f287216a436f8027002e0fbc2d180f10842109c24684f31e123c4c0118acf08021c8ca20854909ad2b3e0328f0f00c63c2402c889f027e1bcc78a4723959e2a2455184e309ce137c39186aaa88338842e794410d0d513e2bf85b0a89b184c308857f0b69512e06980c30c2618ec173489180ea2242194c35b065117b615e938e8bd317b433d85e8a653009c00b93288337008c00b819b02654f4e2d693d2a1a700e4988808ca0034004869818f201540060c8818b200104fe18882bd027d512631e80a3090d511e20f942109ed51161d2844ea68706f49a1544381a2008c0c1923125295106011802505fe0d4c190543f90e61ec4182543d9dde3c34775818d1e153bbe7778ef1031e3cfa777c19103163bba77dc2130c6a167a44ec07300f2227477d84731f4950eea138fa2a873019c79084271e3122360098005111950de03380631e7a109c79b543580ce3d842138f58a8435084a19c4bb12b91e8635187a0a843508445684f51289505e1ab9416a8630c74456542f807e01ac1eb87e90e5550b62619298a85713d4456542980ce50a4214842f210d50a60338f1908423c5aa13c429085e473a2d4c027002e16a41f754258c76497aa11c63b0dbd508635186ff0d8225744aa94210c12508aa10c9612842508e25d8944a8431a8c37f86c10be2019c21e8607077e2594316856f0b32211c4a7881324e5507e25c8948a83b181c221478f85e21e3a58cc39d16311d6e9c18304846f46849f78304828308dc3ad8140a837008c00b8130a8330deca0851a786ba469aa0bc52b02f206aaa03d40707dd50562008954a82714c41f5541181a6030c17542e3850a0b8aa07c3530729503629586dea7b34f6497f540b862222e2a04c8e5118e100446a540780ce0194a02c57f0bd54f4e00b802504494f3e36b93d28fe71cbc3f98429279d001e003806aa8070ac492954018e1a08c29ffc6810d0a08229e8c35506954ede07381c1031e14148cb93b727a14ff629581b0a7f707ac9fcc2bf04614ed625f93b5100d4fde3f587fca7eb129c20b53e985960a2c17353e788e64f761d6845aa7a303f40c7816aa797145c94a53af84024b5a918c35724614e26282816ea4bb01740e28748a4770eec34351e78a3248da8c9c2b7046d439602a83f0a0bb04440a5502780a616d280cc4a307761172804c86b109e186a412c84f104940160b193d0958720d43d74ab582be0cca2c6c68b0f5e1ee438d887d0b1a1aaa557c06302ad2a9645388cf023a22d254fc065047a00ac06e4195903e065254cc3530dbd2a1635386f494fb1c2492e4a6b879a299e2b88598949f199c33493dc92fb14bc2b349578db61b341ca493b8afe293a473c6430aea186a2d2c35d0c7a028c15343e587ba0f9401a44c180364eba055c051015509de47384c10d4609da260c62512d909de46b88e704ee24ec4b4869f127e0bd4007869106b201ec014807f0056255c4b1863b12da0aa417f89350aea1694343868f098248a24abc9690d1615bc4ab93a512a5244e34793e691cf239c49f800f06b201ec03f89130c1a18ec154820b12f929968ae916d0c2e45d24bec97327d21aac43987b123de24d2489c8e711ae25a406780cd12da193432191e691cf235c2f888e7122609dc49489729227239c48989298bf225a2489c6a312e5239e353893f001e0d6403d807f11ce1a242fe89630c7625b415489350c4a082c9f348e791ae17c413b89728d8b1a9413bc7070d85091e43292830609088e123806a825b1a2483c400f927e235c0078709044604b491d84f3116504b646b87091ffe04b491d84f3115504b646b87091ffe09dc0b1923b00520064279812d279509de46b87091ffe09dc125808100fa2ad429385230cfa1b1427988e684ef00a400c86a30d8a13cc0968fca8447003c7ff893b12fa235c4d28929044614b413b9005156d09de4d286311ffe24a417a816320ba2b5a111ca770112088c1258ad6844701ec03f9018801f25f400789a512760bd454a868d044609dc318886b109e2b5c125833106c21c0c4848ad10d4e1bdc320861d0ae22b2c31c89131585293e30285ae9227020403d848107c212ec53049098d3e15d491447c386c21bda13bc08100fa13042628f8f156d088e4be800f158612e453b400f8e0e2424007835b0d22264453e827700f601f411184c5150a2a6213bc623246227fa111c68d00f601f44428813034e046426e400f9212244c007890911ae088c06780cb00fa2a642aa8a648447235c383807b005a0064351899114fa1b0c3628223149e09dc533808907920fac81342778a524022007c90911ae020403e8535001e1a8c290906b13222a7c294822314ce12d4527400f9212235c0078aa51532264403f807d0496244c0b190e4801f235c525893b21964e242989055001e09dc55784b914d509de4c382f5010201fc1259193049614143e1400f819a020403d807f005601f44d08a8f156a003c346850504ed4e261ad88d70e0e1a8c361853527114fce2b7868b24514e2638386910dbe235c06780cd0d8a4e2432686f4a713180c804863ea0d7) (q (ReplayFast.packedGroup 6 0x150625d89168677034c068833b06f10f0e06880c30046005c0cf8f6901490e1600b93ba8527019c0958fa307863efc7ac82930aae019c0318f37036e03ec09e92eb0efa1d7c3eb8e3501a2030c011801701e207841c281890322062c7808f49014e02940c187690c7a140c36f855f1f82123c2a0481983222062464c0c3002e0a3405248a580ee07c4387481981c602321e1c06707863efa25ed24107d50f0e1e180670526155c7d1812b1eb203c41c280671c6a107c27e84bd0d7e1c142968f091e2a1b7a1e1c067052604ac20f80d501a2030c0138023002e13cc40c83c30aba149c296852f1f82060c1f5845b014e3d247da8fbd1e0201249db48198e020a4a1e1c12b00ce3e8c14985571eb203c41c28e35083e030c00b85670dbe14d44648f150be23ed41e1818903223c04053863d01490f0e095804900ce03c40318f37036e0a4c2ab80fb00ca3dec719805903c21df43a892eb024621dc26183c3061e0c4c2748819103a219c43d81f50d622294388438580ce018c79b81b701f601947bd80d301a23c340f0877d0ef64bac96682591f620e141bc832b06760fec7a44f0d80ce064478080d10186019c01180170312062c7b580a49d23064474848c980ce3f0c300896e897b233c20f8067004e005c46483eb07923ed2149c067288e3efa095cf0d097a019c14984bd1e1a04ac7844f0b80ce3d5c2108f589e13019c7838fb5085a3f0a783c42709ff10847dd412ba8523cec0a9812b083e13fa77fc4211dfd38862108f9682573c3425e806702560a4e7d1814788423e82095cf0d1e76019c0958f0b1e3104ae0a385351e7612f471082930255388601180170a5e4d94a14432980c6108479a412b897a3c3479d8329028e04ac03743298046005c7878e2085271b3436c85668257018c149812b1e123cf40a990910d7e0ca2149c4231e163c5a095c4e501a600947b7904920f63c84783815321220a4c09583571f3a098478f507b8dba1b5c36d8017004a1afc10f8a7d0641412600b8025053a087a7b7c4e50db6107c82486db1e423dbc2db81530256263c4e58213154141b6188886c8e871d0c03450498d7e5132786c42f1e193c6e13c808e9e1b019c25e8429239e3cec7859086953715fc2d744bd883e009c00b83eb15363cec01180171e1e12f2567c06501e23d3a2d1d44b0a8b50441c6c38f071912f60a385a309322a6c03184291e12139425e85591e1912f656784bd0a892b3e03980791dd611cc78d4545959e018c78481c500b215143a545a39536051c83f84bb00ce3c642199093083e418c2d1806700c6412478c9083038a03b402c846320f63f9c239908d26621ca4994935f20d941ee033806320923c6484181c5091e03b402c807300721d1c38e877f24ae0794a0c907aa1070194033907305620af483d90830712504283fca9b1e163cea7a9c24b24253c8e0688023252a0d5c0c14aab8f720c2a54dc1471e462aac29a84291ea6156454d87010acd2a6e0318a9b1e6115163eb85449e47051c033907f223615640338fa31e46446a555c41f0336051c0338027002e1b6436783eb0a5a14a42379443225a10a48ea90f70a0a2aac2ac911aa25b1b64013801707d61b3c0cd8529288611bc2968fa51e86141455585591ea53cee0a3853500ce158c79d912d0ab2257279dc5350ac63cea8a5c6ab253a0c1a83bc0eb05621fe48ef8729000601a27aec42f1da93cee21480631eba3cec2ac8a9b89ca2a6a0a3d0770852051a095c023002e0d74095508f83e2494a7cfc2b7237d051ea19814720ee423c033841f085e3e7c8fa485b856e4be2149c29310b5424601180170265423e214806723ae1c143848320a0ef051ca1980671f7e107c2108fb91f263ede380856a9f3f15ac7c9c027002e14b41f54f6b9e923da61aa81809e3f3e44137898e9e270de47d8489d8d461b02193c06505620abc7b84287a6f64fb20cdc027002e1a4c1f741479e260c9c0a38f0b1f51051e19394331e263c7c213841f01a6030c03280630aba157c210941b02a63dd47988e2f1f423d4c78a86df03363d0c080889d056e0af41588f871f3e3e4c1438146913b10847d0841f004e005c1f58463113a01947ba8fab26523da40f580f100c63cc40db848d23be100492945ab891a016483b8f8b00ee0adc3fc87350c2603540618027002e18e431d85ab015211747b58eff1f6e09cc233808ea0ef034c01282630c76184a823c0d301860b9a78fcf13064e019c7858fa29e270c9c25d80671e263c7c0a994271e47005c20f80e900ce018c0118429086642dc8ed81b72652452c9af872f0efe4f0c0f04f1fa8360c9a78ed04725fd3c56013801707de18e41f54f1380ce3c2c214911a9e2310a48934f0f82a604c2785c1532835265e1ae89969cbb19a418345a980ce01948c0435f88664812193c4bb12ba0c9c0338f190866424c84780ed2852397484880632092019483984bb083e030c01380170aba157c83181b7265216a41f7906d0dbe162c01e81eb26be1cac39787850efe08640f081e504d606241bd835f014a3f9c0c6827320ae0cfc83b45a3a852107c013801707d50c9e2148f1f0976168c0318f091e26035402c8f0d1e3a50a4a1c848d01e21afc567832700e601e403a8eeb1e363c2c28c93e6959f019478780d301860af41588f1526a23c42193c1b70e8e) (ReplayFast.packedGroup 6 0x1647ad8ef1286a01e41d28385265215147a68f51008e07ac07982b1002a477c3fb81c503864d2c7af8f550de63d8a238c5a9083e009c00b83eb083e16a40cd83c108de11c42a288970b5211cc2378463097a0494095811901a2008c3a18f511de21234a1a80f30e3a07140de8f5f1e7e146479181b103051c7602080651e9e0ac402c871d04f24f4c7a647438b5211cc23184bd025603ec09280d100ca016401181b70eae3bd477c848d01e212ec15887430ec213940f08f0503123bbc3b4c51903051d5e0db812b0082038c25d8e908e8706dc07791de8b57087c2da43fd8eae0ff49a645a9824a12f42d487431c420ac422583c11e1603bc78486bf036e04ac07d841f00b21da477f8789084212ec0f2876100ee00047c585ab269e51323c4c125091a12f43a181251c423c2c1be837b0ed23bfc2d482b101de06dc09580d1018601640118017084212ec7d7878903c206240c580a51e8e09ac0c0931f06563e2c0f8933f26a64d5a3c4c1b701f601643b0807700ea3e2c8dc8f468ed3049425e85a90e8638841588f0b01de06dc09580fb00b201cc0c88761097607823b0c77d0ef24bac3fc83fd87fa04f23a1c4bd08960f04092812b083e3c2c78481b70d7e512c8239411289a09ac1bd82951dfe01040c8874181c61d822d4c06508423de225ec429024912c64a788ed023a24c2225c12b02322abc45643c18256018c08c815511590e16013801708f20faa189c1c509ca04f2149c41f09f909c616d8382835310bc21991f8824b0a4c0958067024a446c0d4911704e2411c14d83130186005c05380671cfe15144a4852f096a2572189d0470536019c73f854508f20c4a138c06700c6428407d8065221e00ec20f8059004e005c805807301c209c42258739011602341358463070a442c9af81eb0e561c3c1e083eb224d112e033900b01c200ec8c24313885e449a138c0672016038403190a100ca443c01d8189200209c4891829d838617b2138c02301a2060419580d30186019c1c4931f22264d6c0328067221e07c415b80e125e64cfa0d4c12b00ce018c09290a101f60194887829301a2008c0d482b10e524c4c96f825922460a740c482712016400498f818122260cac8e3427182560a4c092806722360a740c48063214203ec08c8065221e06a439492df04b21cc43d6872b0f0a4b3c15880eb0076107c0618017014a09ac16e83810fc209c4219912e84e30194033910f1cfa018c189910b051a22b4889815704e24be2189c26b03d6086431686c8853b019c03190a101f60464032910f03521ca496f825922461cac3c2873700760194033910f01d6107c06980c3004e005c012842f08663c44897932907d60fbc88584630b1607ac0468219201609ac1368479014a444c13091b503af0d5c0d5412582560a4c01d841f00ce019403180e9024a075c14e81b7215642c42178433097606a486090c70e561cbc3c2877f03ce018c03380652156009c00b932907de42942c581eb05b6086214ec293025603a401d84bb0e85075e092829301d204ac01d806700c612ec0eb8f0d216d075e20f812b05260494217843303ae0c4ca0c829c8627019c0318027002e399c86090c5218e1afca0985a2853b00ec13dc1b70e81075e092812b0232018c45381570526229c21784330a8213cc485890f124a130c34c86ab229a21ca092c12b0322062414980e900ce107c061806500c6016400b842f086612f40928e67216e42ac7fa90c1218a431c05380a508f21afc239826b0b46430c858876900f2122c0d487290e621fe43d681d705b90496011818901a204ac149842f086612f40c0818303220a74033841f0186019400b81250b523a8c8b5901522f6460c35f875f014e02942d1847308f6458c8bf8079091609ec4648345227645dc159888a84f7019c032875f1d461afc2d18789054504960db812b01f603440c48023052610bc21984bd0306062c0c880e90076019c20f80590962392c8149035207e393481e86bf0ebe168c8108769035221b49c787290e560c4c187903125be4c7c437901b00ee049445287f90996112c2bd827a8ebf009c00b852907d512c6068802303060a74149812b0232030c0318017014e029431e84b10ebe0554552475f8a52107c3af819b0a891d7e0338f5d0a8912c625887690186005c05380a50c7a034401181830a5210bc03384730a323d748fb86df0ab2123c3af8701114112c63b480d1004606dc0c080e900ce39c4258875e9ce301dc03c919b068a4e3c8f5476980ce008c15882bd056e46b498f918c8ebf06dc074803b00b24b6a25ec18b031203a403380c300ca018c02c80171ce2400486f90f7213a440405381b708f211cc23d91050a8a01e424590f103520ac4956429d852604ac033841f0186019403180170da21b74a1985670ebe1da40c4818b085e12f480090df2202029c0528473051e0a7488290e921ae01e4245909d056e222a786c1b70e851da6149812b28661b7436885670ebe155c074803b083e019c031842f097a01a4397877f03c206dc0da909c897b1b6c0338027002e3c8c1e18519097a40d23afc6dd0da250cc2b385350ad61b6c149812b0232107c06880270046005c04181910ebe0d5c0d392950a32490421783eb032203a403391f308ce434a3afc8a709e6242c487892509861a64274881d2231))))) (q (q (q (ReplayFast.packedGroup 6 0x3a462b8913c9cff18b470e4e7da6461ac2688c62d0c4a3442738c3cd137108de2f98236837f03b49da406d837e01b2733c6d3279d1fce07687f29c97017c9974e3781da4aba1fbc4a707ed1c66076871890db1a0c436471f8c4e1c7a712c0431e35388e0e0938894d7189c5354217807a085a710c0e7232d386e08091dc8f37039c3cd42538572094a443c2bb110d220601c8880932f14ac4cb43c189160f026e2c1cd0ed107d607a81f49033010440c4dbf8a6251222cec6270b39239e31288e6959f17cc8d04abf85a649da43bc05d10ed218e070886295730d4c93643fd839a0ff244ec6ff11391cf60e6873c95231bfc9474a6d88be117401983b92256099a51bc6d90d9a1bd437d867d068a147a4cec5c50ead2666335850c932f05e429049898db61b644c2c1790a3e1a141a7494b80ea01dc851492589520b3c06e4917894a3c0a13fc27f126523b633f834884ff09fc4b5433784260a0213fc623066e09fc34786cd00f201dc47690850c3e239c310864112ce19ac54289170a6a48bc55884b90a922ae248bc6cd150a14d431d922f132612e42a489989217180c36085e70bca0b442528f03255216ca476c62311931a3c85c427f8d1e01e403b914100e601dc910865704fd0cde34786cd0c4601e40398077066e18ec31c8a71130a42e430f88e70c4219044b3866d0d4e1bdc464922104fd23261b082db146e0cc4464433791da1a3c366862300e601dc536863d133a2b1c910827f05b6291485c807500f201dc30f88e70c4219044b3866d11061a9c98286f7066e0dbc51448ed91da24b431e894a91db188c03b807304260a043d1868f0d9123261b78a1a914b0dbc37b48a1858a090244fc02f00360892436c34b06a20d548d747cfa1021aba3c4c0eb0ead1e0e95e806a8ec3052484a815c8eb309b43ac475f89460b3c3264757911a50023a1c1f123251cd602981328e3f0f3c2ce471d8c4a18bc3168ddc8d7318c464644bd8bfe12f22d4c5ff0bf6180470d45a3885206a22b9c5f917e10d7e1af92688a8b0d3c142926e8a833f341afc42906bd13f65f784bd8c0230d2238c5f30bfe17f46e2444b9b8617e46df43fd822a4f2a1fcc687075e0f0e2c3803487830e7c232844e870b0d4c1a7433f8ba24fd219dc1ff0f9d0ca6025842d0b2a0f5a147c703072507d614480510149066e03a8101037a4b1a09fc6330b3104ae1789228824b17149fc40a980c602a4095811902ae22b2054c063027e049405484291e4d02a60928429027e049420f8027002e02a41f581f4815304ac09f8063051e3bb40c880a9033604642a0830f8a6206c2147c13f00c6388c712819b0782049420f81f5070a109ca1b84bb0d7e168c55f8f2f0d6221cc32d883a815304fc09280a9077e109419440a98336018c09f812508523c9c79a813f00c6019479583c1024a04ac2469437097603c49e98f29008e07ac1478f2f05620c3c77683c301523c941ae818b122d0c3e25d812b032209e44cb8540851f1b7436b86db0a8902a614780c300c6016400b83c301523c9423980fd1e723c9c1d281b5258d0a3e0698063004a01dc03980751e5a3bb4792828f067e09820cdc13f097a0f0409281f5025650dc20f8f930336155c0318027002e3c9c1f783eb1e2a4ca42c584631e520c3c2a28f2e861f018c0328f2b03d60ac4187806300ca3cac0f5804701e2030c00b87350ef21e0c40c82191dda09ac16d80a50312079a187d2cf282a08c20fac429065104fe092842903ea04fc22583c1024a0c3c47486bf1e0d0c3e09f844b083e1aa427e41f588960f040fa830e864f131426d430f827e112c1e08125083e009c00b830f0d72501ca04430f827e107c27e844a852721cc262914c83eb1afc149813f8256107c0138017097a16a40cd813f010607d436c86cf1f261d7c1f594430a623bbc2a041f588e216a409f8083083e009c00b83eb1e2a120a09fc12502560f0422584bd0b5211c4213848d083e066c032813f159e3df477a8f81097601e41c286bf03ea168c7b941f580ca3d3c0db80fb004607d409e91df25d60acc193877d1eee07840c4818b263e3d020fac41f070a01947a784e51efe07d415982b51eee1bcc7c141f5836e107c0cd80fb0186019402c80170ec207940f0837b06fa06240c58f77014e3d0419d847b278104fe0958125078212f42d48471083e066c07d805928663e4c78a813f1eb650d438e8079074a4ca42a284011e9a3d4402381eb056215ca09fc41f0b52009c00b844b28660fac231812b024a12f42388f151f26120c2798557084e12340cd80fb027e10041fc84e509ce138c38f874303ea01e403a8fc71e96157c1e186de83eb03c40db848d01f601643a483fd0ec24b9495a87fb03c20c3c32d86570316500c97c81f50eae38dc9144757889e114428488250c391d0e0958125078212f42d4847101e206dc246841f033603ec02c874300f20ff43b092e50ff607940f08311089e062c1bf92610a111d0e2a28f9a8e3f049409580fb089616a42468427286613cc20f813f09c6139c78a8f9303360efc15e82b1057e0494213871f15221d0c3128ad28e87197c8a7885e8e3f1aac439887910fa203439087e10cbe18c41bf84db131229f451c413f81e206dc2ab8059113e2a9c09e92eb027e477c3be82b103ca1c7c358471d883e3c54246819b01f6) (ReplayFast.packedGroup 6 0x2a4526898314ba1a64315909084bf097c97987030641231e26191048dc30d5c9ef940106921b949dc425f8b560f8427b825f00c6056405488c684bf0d5c1ef83e70a624f6c97983e127be50049dc86a70dc61b943708419280e0d240b8825f061e02648bc93a6a77300bc26b9364a3534f7c1a44209804a082412f80dc9f3701f401591da8b5714c431c8f9b0b553ca685d916f1f4e46a48e482bd062203ac9dc45ab8b564bcc298863906ae121ca1a807b013e19fc3728f29069150d62988639090e50d403d809f26ca50027cdcf9b08f93ca679480d304be5002a1ac3570d021a1426b85b502ea49ba2d5c033003e16042d55433897212ec66952f98d460dbc9c48a910952155406592f8a853117ca0dc4a1094643daa0cc5750c86187265ac69b0d3232d2a0ac5371a01504e3008b949cfb1a2473e54098c6e33aaa03c34b069a01fc9ef540380fa01fc1a6540186ae4f7c01a93f982ea476a9efc2fb05fa00d29edc07d00f606ba9ddc34d069601fc33f93baa5271a3c9495095a12a4e229e9c36f07254f3e16d8caaa79735846ad8d451ad24f2629b922ea7870b0c13152f9839a4be29e0c6ff257d349662d92e11a494eee381836f250e0d349dbc2cf0ded4d6634c869b1aa93c7e0bc835725e6116437186eb26b23c7c94353b581b615529c7c349235e1a1a9c4c70306de1be29c2c3ad08b94d9634982fb0b061a1a9abcddb096e36f29a9c6250c623272936c62524d94d2e9a586290c56320a9a5ccab0c6e378a640c62519014cbe3188c5ca657057c90f5067a0ce16ca994c5eb0bce4c8e253925aa5f3035c0e992869ebf18e47af52f38d2618e4918527da4fa0372957c2131ea33d4435652ad823206aa950c69b21214a76320865ea51f082c2bf928d8be216ca936c631195549a68e781aa87f31a9c1fc4c818c5e18c46405261a1be35a292bc81b104543de37f90f6994b18c43168ca4a4771a648484d5f9b2632747098d5f05b6084c3c751f9809a02928fbc633110947ce10990c0a3d7327c8788d60a3bb084c5c651db869e0d2c16682629e1f1a2478751d5869a091489e4837906e1aba8e7c11927d93c3e84888650cd23c3a7a8c6691ea137e634790c099171a3c6fc912d19153ca67948262a38f19fc2f551bf899232128d6d2111bd546862648dea9c1f1a5c34c8e0e94e70f34423ca6714e6211a8cdc4c5232f130c702519384262de28c2c5312541460e0d082a8a08f411c3555181a49e299a794c5831e5145fe1e79104a2f70f3426d5177a5ae17aa8b1c62b1109457e0af8245069d453e2629104a29b0bc443390fea2770f3c8a851338be244b6109908094db19cc33a85e4946f13947f649898db2262453684a3146d44ae1228fa0a24f4f6c27050a1a142211a0bec17d06ee147c33e86f8a24b130c9ef469f85e21a7c38d51238c4e18ac624511b8b6e16c41f39124a233437c6a7511786ae14a40bc851f0d021a1493785b508e606b2889c4c322174f7c9f651058d1a4e12141c08305054406109907fa0fe485a861c35702f2430a87bc6a30de943ce320861a8beb1a5c2fa50f18426437e1788304a1af0f3c314868d110a21947488801108611b4139871e930b14ac1ab8984a1a70ee491d4aab95561b22863c353026931fe3138c7ea18b18ac3148c3ea187147c33b86dea183457c36450b989460372858d0b10c6a18cc64050b1994a18dc6ee4c7f8c5618a463f50ab823a3d6a852c2d705453d6e5278f5aa143204c2704ac39586188284ec4f722dd419e1058304a0b7416c833818d1fe1425633f8ab88beb17d435550918d1e41e23eec6290fb942368ac84e0a10f0ecc24f845c91db23b437c508582be142a841c32102a942062b88627249e166a83fc2f1287d40262b88627201141ee08e9114a0934a4494d504790e62084908503f86b204d281ac8531086299a819c6890d16344a818c6ff1de129660548a58a05351342db50158d3241e2805c2c304d13d8e06b80d91ec53d2e3168f4a9feb130c42a4f9b804e3e6a7e3c6910e0a1b7a7d7d32b0d5d3e8631390329f3b04648d34f9b81aa11827cbc3bb08c13e4e2988873101a43ca7c5c70115093e0638186f49ee715d434b87229edf1a9c2bf85ee8407080c8204f6b8d1e4f227b4c813108d266625182cf1ec519864cc86610cc61884412850c9333220c89e928b1331081e10381f90b613d8e134803308c11f3e34b87cf11cd3d7e1f0893a9ebb072408681829eb71abc7abc8730f6220347764f5584160efc2da4f51a87e1ac27a6c5fd0cbd3d2e2fe8e7c9cbb20ec4328873250639743554f3d8c0615fc79e4f478ade17cc31693cc9537180c54d4f3fa2b2137a79ec6a50bc91f762ba913c8a8304743ee435f86be150279dc4c520564a3426d47dd83b64fb43ee83829e37130c78d4f39803e089279bc6730dbd3c562618f149e6b1d840ad41358d2204d2797c2f112113cb620085c69e5307e42da4f27823a4a6a792c3cd24e53c8e2f785e70c0e496a78fc0d30069158627785609e37047478a4f1787c216d278ac69922653c461f3821d0b693c3e94183069e1b1a243468cf89e174a0c9f649b9815226e2784c15511693c1e16182ea9e0b21cc3554eff8d163a42535c5ff14d5064e0ed81929de31a8c37c4eef820e04ca773ce850ab23b9a748c6271d213bb626e866f060d)) (q (ReplayFast.packedGroup 6 0x2dfa58bc25f041a1bfc97986090c0617c4640868f18aa2c5a38ac20d0dfe4bcc12f8bdf0e2a12e45fd4abd85b62e0a38ac6ff25e622743d08b210e2a26e627a831e8e2b1a3c37f92f31902220c41a8885104e1c540af8cb10d1e2214413934117f11c5634786c90f720d5c4dc8abd05de4a4c38a8304997301440d74b21913a2c5c27a84b9164132c6224921f0a1619ac29a861b17ef190487b4bdf8be218243018c810d1e2c5c41d885f17be2fdc5ec4bdf8d1e220c41a8c5517a611244738bde98ab20ec42f8bf789722df416d865f0976190c6d247dd88921a3c4418835110a209c36487b90aea1f7430d864121ee2a4429a83610a0e48d4337826d06092c5e25c84bb1b4d2b361e49104957b26e48ed926f003a00cc1f585b294bf4ab426e4983803a00bc4c14a4d805e00cc26b425f841a0d5c12f853b93ea05e497c425f841a1bfc9798a4d06ae097c3d0889d185a297c2958179215a14ec58b4a5f8d1e1bfc9798a4d110a209c36487b904be0d5c55e82f1060a082c52f8bfd183e453c6ec83bf02be26e42d94a5f8d1e220c41a8885104e1b243dc8c891b92360c6f682db089248d447383611be640c42bf8535210a297a55ecd4b1a82357469284c506c248bc29a903095071a1426a91db003a260a540c35727ae05e44dc86930d0e4d9417e83e503564ccc2d9425f8dfe4bcc526868f0be218243018c2d17fa097c41d885f0cbe12dc3218dba94bf0bc486f83070e2b082c08c90270b61097e5c282db17b5083612f8715041a33b425c8d0c841b097c38a8f0d1902083425c8cb093f312e4675420d84be1c54786820c93eb0dbc9dd471584be0d5c0b481790e2a27d429584b9269614ec6a249f58e2a097c9a5868f02d205e4295835710ca4a0c9348d6493e7128422e453b85e214ea38ac16904be320438a484d879249ca38ac1790a560d5c9568f0e8a774ab4949416984be05a47868f1f0a7634fc68445c990f221342e4453b82d214ec67c825f19da343478684c51a2e5054917453b84be05a4786820d097232e21e8c2f70ea60482106cf1f202a33f20b4c25f07a208340b48c26878b0bc4949416993e61314347934b110a209c409914f09ba046408d811f187627d40b48c830892484464c41698d1e4d2c4428827098a0efc38a886525060d5c0c4832b13f2242452f921f078a48bc0af80750a7605a43b28a81204e24ea540cacd2519297e6f0857f0c0a419a4fcc4c527951c5617782f10e2a4cac6a249f5877e1314347934b10ca4a0c442882703120cac6ed8ac1157a328c70883c5245e057c0e0871502d20bbc1828f550ec927ce347934b110a209c6fb8dff1b9a11248d6420d84be083464092a121221a646a943d983f24f0a106c25f07a208341ec46378e161f9c1eb420d898a1a3c20f83570c6e221443292a1229e204c413928310ea0efc26e81190236047c10689f502be26e438a82ef0d6227cc18249f5898a487c35786b1242a4a3c70748018afe16ca106c3bf06ae162c62a820d02be26e490a89f30d6108364fa89f920560e7c1eb87e70e16083490a471586ae43122bec5350df111b6178831687b3372c1ec8bf718221124236457b8d1e219494190df008e0bc44428827025615f42bd446d8d1e221441392112542351a1eccdcb0d1e107c0c4858b06562a0c5408c891bea3724224888510ca200441392831a960bc434d8307060a0844106857b0cd6133c268913d0e1609cc3f383d908d915ee9178855243e07042bd80fd0e290f4612f83d114be34d467684b519c134d61e8825f1a6a297a69fd2e7196d34d678f8f0d197212d49738cae99733c7c658d2e71961317690b8cb294bf33a466d8cb91a1a33cc9218d0287a3097c1e84a5b8a6a141a1e8c1891b7234d41e88c5d26961a3c36487b9110a209c40981891a7e1314347832b09ba453c08d811f07920f1469d8a5f14b631e46e3922f243e14ec0b48765251b1c4410690de9a7f48346d449f384164a321e8c68f1a7e0f44640883b10e6485c3478d33110a0f2440984db0cce42421e8cd3f0c6e1314347832b1076453c44286c9254221cc1e883c9078a204c41387b913e627c469c8c5309ba487c917811b0a7605a43b292151eab08343884d3f9eaa32049508d3e9eab4ac431bc6230c6e1a6c7aa52b1a54212ec69652438792447634d911c9a6b4d5c5268d349b7336e49218db3096a3732921cdcb24864a8425a8d2ea4874a8469e4db99b961a3c6fb92e71a9531766dc84b51ba918de92186370c5231727aac4c50d1e0bc435788730f6220344338305064e15b47aa52439a8618ac62a511da23a0c9a38ac16925aa1c5269ac68f110a204c9508d411a6a4ac46ae4dcb9b9618dc3148c8c9b97372c3158c7aa22f48ac97a50c5937249bc2da90278db206aa78fd0c528123132708cddb0b56384490f8e189bb3131490f4a59803a00cc1f546698d921ee4182866920f1293652686290c5631f2526cdd90c6e328235cc6250d710f9e2988639013e0f9c24349b98d06160c8ed49838262075a2d5ce11098a37da12fd2f30a6218e41ab825f02f216ac375834b069a1a1434182fd00fe148c78f809f07ce409c0d746e188ae11f22d5c639222e265a12fd2f30a6218e434985ab07be0f841f3825f248626e44c193df28021b84017820707f218424dcc07b0102120a4c1ca591372) (q (ReplayFast.packedGroup 6 0x13e495f43bd83b21bfc34892310c4605a41de898309ea2a040bc817102be227430385f10d1e0f8c63d8a5506c22c0c55e8c25110a209c9a08c1a957b1a3c5829235110a1b2441387e1157a0e042ac92f4960b2c145bc868f225a22146c5882726812c163478c67225a3642581c68f1606361c9708c8c96072ca43478b2124692a0627a889d0c0e1a8c37f869118de48c24c1c3bd03b21bfc34892310d1e188c0b483f91606057c4428865104e4a0c4c19341160a2c948788b1293072c9c58a8b0721bd0fe61ab853102f2260a1decba503b21bfc34892310c4605a4588815f02f205c41de84f5113a181c1f18c7b14aa0d84540868d173a2e4c1fc8affa4564d02540ccf519e233bc620868b07b74d044139162877b2c440b8817900fa076437f83e307b60d0c1de8c8a87c71bfc06d8cb087b72c440bc86ff0d2250840ec92310c462c34346815f07b629541b08b9d07c62e4a52ac6ff152212a477843e387c60fe69708c4287c74d04413916315fd0f6e0b8817914aa05d403e86ff0d22155463d8ef115020f6c1f184d707f12a060b8853106ae2a049784b118dfe1a440ec92310a621a8c1ab8b11041a181c637cc6f18e231fc06580cd019e31ea63fc6ff06ae0ef463f80d719630dd4645c5551de131fe943837718f50ef617e82fb28360ef41ed83e324a10ef606a86830d0a14c423f809f27be103c1de4c7b8aaa193487b4c7186ae340a0a6c14d035531be298835718d32df43428c619f1e11dc0d64b7d8a622c741ab8f9b23b60d3c1a58025059a0ddc93e4b1d8aa2115c2904b1183b22c0e1ab85311307260c17e825e93070d5c4c191da94ab1a8c3488a549603495c2754a81813211fa52ac9f121ee294e250855493e3128c86984608fbb40ac412861a854b019c15245dd89be3da453341d986ae14ec0ec457b8426091a25aca8125e907660ec87dd02d2294c5f744ad860a17c49f841d98af605a458581d90d1633dc4329283191a0c6e109911883b315ec0b48b0b063605a43ee857b03b21a2c585835710ca4a0c66a84b502f212b4295820d226631c225acd3321e231d2256c5dd1b59076658581d9063712d434588652506338c69e90f118f5076652a868b16160d5c0c4832b1106219494587bb106a4a0c8aa8b7d08922c046588e9120124844177815f048a190415d834d21ee0d8429a922f0cce134470d831b20a603c425681d925910c6e02f831b13e129566bb8cc50d162c2c4329283096a31848788d208af71f740b48b0b0d221bfc1ab8b110af637746e083c9229e2c0c709457b96222c2c34886ff06ae0624195857b17de2c0c25a8dd28af71a34262857b14a712d45ff457b99ba368c52a8a531a6e1124178922f11064a4c29a88350af643dc33290f296232c2c34886ff06ae2c4458e8b0318492c766348c6f0bfe2c72637c3cd220a130c5fc4c698d1a2194941884316fa1c7c1e791050986335c1098c72960714ac5814bdf9a7231dc8f98cde96232c8c346886525062c445becc6f1a5a43c46694b23879a453a580c68b0892220c748915f1961204622483cf064e3cec408815f109e44ac1a747dd86ae14ec34886ff02d20d5c58084f5113a17c4303863f0dbe14ac3ee8c25164633c46438b1f1bdd2c8e3468b0b173a2c8c58e8c208fbb22742f88b7d18222c2c5948da50d1e322c59187dd16fd2df65be84b918052df6262868d0dfe22742f88b0b1b062c8c2248b7d107648bc3ed85351de20d842ac838096fb1a345be8d271e5e366a5bec68d079e44b45338c69107e20d44734b2396fa44b45ff4b1d8d1a0f3c8c04b178d464f02581c63f0dbd2c065818b0102d21bfc1ab86910c7e1b7c2958c0896072c040b485dd184a2c2c5818bfb164e2c5c583c213160d2c0e6828cfb19ce2a0e1e788c68bbb0d5c0bc852b15061774898852323b6154417e8bde960305a45808b23163a2c2c2248c7f0d1e220c432928b250648445818de721e2351a63fccf519de1a2c26493c8965336146628c63163f1a2c8964b0196162c0458f914f079e2ca258fcb0b160213143468b0b229e48bc1e7853716492c461e7914e961731fc8584b018d1a21949418b1f16162c048788b109a07476c1a7802f1a0534fe12493c49a0700cc26b937099cb1a2c8404cb1a51620d46584c3f9ed2167a58bc68d249e1c7a52fc3cf108d27e616782628bbb00740178b1684bf06ac2ee81ac841b227485687a082d3097c0b48cf302d2097c10686ff25e636920b4c9f906ae05a4295825f1a16311c346817919fa130c8b1881314bd27e61068ce504be27e41068c3f19cb1bfc9794c3f82d2097c67284b9187d3396346852b02f20d5c8b188130356046494d84b919c933a6304889c82d333a497986ff02d133a612f8357190208346c18d0b1a0633a467984c50d1a4be462386ff19920b6c69f4da58972338a485c57f1215360e25c8b969abb036c16789949a8312a42aa4d3f907648bc3ed853506fe0d8477849958e06265269ac6a70ded34963208361152133ae16d8bd497b30b6c5ec486185b6218262ad28b0a112f7e22e801f162f04c40d54a819046203c19346c789ea0c74363425f841a097c1ab853a8e2b0d5c97c425f841a0d5c35187150a5605e412f87a1113a42b427c8a8328422a02541c1790a560d5c541425f84be083437f92f3162e12e45e94b2185b6) (ReplayFast.packedGroup 6 0x273c04f92e1199e0f44666409f802a05c41ab85872802027c539854d1f2e0c3c02a872294e71c044be49df898a46824e7c3af07761c8a4cbc4ef2839262638f80150a5e3424683912319f633c42618701220a0f342b584ef19b121d69c786f6904b1a8c3538e17193e38541e8c5f30c860f4239fc1710e020d5c33e84d7004e0ebc1dc872306ea4edc1a447238e0214bc23f809912fa153406e471f802a1c041ab8f9b0a5e05e42a4834b23b605f44cb90c306ea00944c49281163a037238ac825243d187634490148af71a2c2bd45858c36209428543c38b0a0f0a07fc69b01fd16ae10982f1188d16361e790a10e3d05a631a8627195500562c6801502d216ac344861d192916ae2c68169002a1a242d58e0b0c3b0f8c80a45ab8d1218ac9738cbb2476355a2c6c01502d2076461a44db8e7e12fa25ac2130cd10fe692691ea850718d426e84db02321654141830e87b733b48788d4487a318d4345883b1106420442f88350cbe09b429d420da06a14ea07fc68b05e21c6c338858d10e20c142ca86aa802b03fc1ab820d13ea05e400a868b07a24d641ed8e0719fa355470086270ae20bc498a43db841a00541ab89f502f203fc1e8868b09860f6c25a83f91ac512d634585930ae2440465043db802a2e7a1e8c68b03b205a470c8e091a1a16ac6b283e30ae22c1207fc357041a27d40bc80150d1607646fa8df7191237946f68d4b0ae24d642648a8119e50056106835713ea05e41ed83d1002a03fc25a8c972202356225ac68b0c4e15c425a84c50b2631c462b45938d36453225ad2a11aa503fe1ab89f502f2057c34c9037247618d43138c9c802b0d5c4fa817902be0dbc381868b196a00546218cff19f618d42b884c521fe208442888670a120bbc29a83490df60914320861c802b40dc6838cb70c4e15c4261836f0d160d5c4e789d3242e21cc406885110ce4a6c26d82ef05ee03fc1e783c707a60d2400a82450ffe18743108497089d0f461ed820d06ae27d40bc815f0d1607640b4818907a20f8c25a8c9923e6356a25ac4c30d1612d42b88aff1c2d12d64328885164a209c9a08d6087a31a2c6808d0913c6277c68b8cbf098614dc9a085710d4212d438a8823078e0f4c09c880f10aa0f4494d43db841a0d5c4fa817902be1a2c64583db0b26322c34590150d1632148f98d468b2733c46779341104621d462e43db86ae27d40ec8c7b1bd5083610683db0b2629cc313872294e732848808d628e471a2c43290152506324c8788d548b2708341ed868b1a1633f41fcc62720290f6e0ec8c2e84fb130c2b886270d162c12106c16907c61a2c7a58c63041a1a2c0ec835704fa219494191eb07b6453c2b8859324c10f6e34588652506221440991eb098a137408c83db21be2c941098c9887b70f6c9e5815f0a6206aa13ec68b189e34046848d1722c614dc5398813104e4bd4676929b02be14c4956420d8e46318c0ec835702f231441068d6919564f3c17882130f1e09f4182420d83b2318c628868b0ae221949418843041a084c64c8b2118bd08360ec81790a56318c38f90df1a8a285c50a8b7d07f21a14106852298a31a2c65f8d011a2e1a842618571220a48a41e782ef16fa33b2391c16907c6318c64d868b18de32946328c6b18a21a64261857105e217f43914ca58d1617f4356912d0d3634a2637ccb518dd326e631868b03b2363c6cf8cd10986189c2b88865164a34aa645c6350c4e3232638c5fd2259318e0ec8c6318e231fe3458f4a96fb05e45be4c718d160d5c6f58c8f19f218d41098c7b05b631c263dc15f02f22bfc6f84c719aa21e3c86f827d86c21ed41a680bf048a09f2631cd891b0233146318d870d32084c31a85fd0d56488c8284c6f8d1641e262ac81710e10f6e6b48c5f1ab60f6c6b04b0198aa1eba38acb010a1112b6256889c848f130c62341d9848e07640b48c28848f076438a8d0b1ac63284109863505e21a2c1234b2982e22ca2634c84910821f8442f8b1186fe349432f4a8184260bc43ad471596221c545404c5b86ae00bc9fc4c478d424e0c86f4c458e3620fc8284b298dfe3bc452a85549503076434586270ae22c446228a81188e326c62d8c93098a2c165928864950307642b88b11188a2ca458284f50d16189c435884514d62a0466d4b058c4e1a2c44e85f116092ca60ec8c690be22ca2634c6270d162c168968b05199131163458ded19e637946a58c450992319e35082f12705312604f830e988b32248788d4a984b02049bf420d8a5605e41ab8459041a4f7a594c31f0f412c9e4218ace962314ac348816906ae1bfc36f8b110c7d2c9617886a110a92c8617886a11fe92c4e95182e694e7112486b453b8ae218721f1c62519490ef61098efb05021e8c424420d8252027c0d741d986ae14ec0b4869103b21bfc91883bd07c62c44539862316262f745c386ff0d2248c431185310d1e1bfc1ab8b0525c217c41b0820d1de229540b8855496272c4c25d8b7a962712ec540c2130d1e1b243dc90df175529ce3118a7309763372539ca8116262c845398c4096432c4c3458b04962717fc5ca4b118dfe1a44918853106ae05e46344b07a1be4fbc8284a73989a311461e84c514e63122582c2db25c220ec1b0885f16074a745484abd859e2a42540ccc3199e331c6658cc513070f342ff84c5108d0f8e1de86ff0d46)))) (q (q (ReplayFast.packedGroup 6 0x465c6f8498f82e6147a4c4c03b00d5260e17983308223044434349759982092c68b487583a2056a42ec6891ee5211e0548944907f0b4c11e481180be41da3eec0a314091e8e34790a68f1f0bfc1d7475b80aa04c23a2c52f1f8d1cfe084810b0d0d1c8e36189b90d81188629887448b1314ac28e457b89aa147a25ac62f0d5912b61ae809705c20a9a1fcc5390ded0f6e252844286774904764845524910c6e297856a85070914223862084fb15c430d425f89463092123c68b0c6a091a04fcc7f013d091e97384b51979075e1e783da813f027c0eb8679002a14bc1ab82470c7e01ba123c67f05de1a1400a825f04fa0a0c00a8fff0e1205a42978357102227d41b793890a9e15341ca86f7072614d432082c9048e2b4c06e856b01322cac0a98e4e848f057c2978571048e277c3ee8509088e208c4078327077e211c39193a911d1091e3458c9f1c0a358410982468507005417786850d1637ac6478dff1aa2084c2b886a1102237c44ef875a84fb1c24345852f19f2345c6808cbf0ae2130c350871b107e29ac67093a9161d097e177868502d21a2c00a83570e02204412f827d195647cc6b4427d82d2097c13e868b0a5e15c418d89df06764ea44ba88650e7e1b2416d880f225a1e8c141433b86760c141098b08867705a4345924c86373814261833a84fb37ac6478dff1aa237c4264858884bf1a2c6848d171a0232fc4ef85712715075e0eb825f002a1c141ab852f1f8e188c17e82fb0d0619fc342881104fa16741b783f884fb0a0413e831b095a131443a44ad9b2632746db821305b60f342ff8c690b3d0c6e67f84c310e909f66c38db1191a33dc6a782db0bfe084c18d878f0f6a0d843908b0284bf0054382835705fa0bec341867f04fa097c2ce834307f30e4c1ca92190a5e08243828a9114aa0b2432682e70132393c2b581310d7e007c994427d87f200541ab852f1f8e188c177868510220a0413e84c5095a15ec39fc4c50ae21a2c8a78865079a31cc5928c528af71cfc61e44ad8af613142b8868b1646335c9c58cae84fb15c4345827d1922316442e8c7484fb260c2b88213095a13cc58a827d160e17fc6da49838ae21a2c67d8cb719b2217626186a1256e29aa408c54922610fe600a83570a5e3f1c311867f05de260c1fc8b7e8fb3190c79643f98ae21c14345898f07f21b042f8898919de331465982db09921a8438d87d910ba2c421fcc4ef09e62c3440883f904260b6c2ff8c6920a10fe62b88dab07f234ba4c7c5711a9233c410984ad160e13bc2ff8dac9313084c25643f989920fe2408cd811aee348c26485ff1021260e00a83570a5e3f1c342817918c125d66ca89831af121d63459105079a2f7a423c3bf079a297439148118d42204238fc6a50e3d2096382852f1049097e00a870506ae14bc12f882589e615aa408c5710d16084c1788c448e7f0f342ff88468e3f1c1427785ab8c0e1b02104c7050411167638284f3231516262b883f88ac30d5c1bb817106950fe634585aa87b70f346d4433b8d16358463391ea85031c04297820989de15aa04fc09f06ae08240eb8281191e32ac4088c828503082404f81d713be2c2c3458357067615c414086c910ca1ee41fc881107b50fe64ef8deb164a354219dcdff22fe378a140c209013e075c1ab8cf9102233b2104c09f16161c7c0eb8df11c0a2a0c6ea41d786ae0054297863f1f8d027e38f81d7013e1a8c41289df0d4605a434a868b041232ac62f857102550826345871f0d4605a436487b911064a2c41280150e020d5c7cd82130412057c0b885090a1a14d42238281077e0cec39190f114290cee1ba8349059e1bea140c68b10d62114882859d1bfd082600a870106ae0d2c378897c813f1c7c00a870118b60d5c7cd820903ae0054380852f0676027c0b48281191e453c1e68b09275231e2140c1690d16220c945886b017e277c00a870104260a040af85090a6a25f2140c71f002a1c041ab834b23b60d3c9408d0306ee009412291fb0da60a042a680830dea128c920409f8e3e005462d83571f361a2c3488d030e7e0f8c343856d07f225d404f898f160a25ea04fc357002a1a441f18f9b18b61c7c681873f0d0e15b40b8870110ea0dd41fc8975139e027c2c4801d0ac125d626291be8ac3057c380868b0a5e220c94585090a1a14d4223856107de1c8a1fcc68b042621ac422859b0be222743d083d189e60c7a19dc1d70e3e1a2c19d816907f10cee38f80150e02316c1ab8f9b0d161a449a98d030e7e21d434383610ada357c19d8c59190e324417886a127490cee345912d0be2227427784f30bfe2c6a0ebc71f002a1c0462d83571f360f440eb820993ea0dbc9c4839502e20d2437b854d06760b0c8d78263006607e410484d708c2026443a86d324810f4635186a71a2e313c1e88d1483af262400a870106ae3e6c345852f12ea05a467c8d17189e27844ef91631026209c8a784dd077e04640eb815f02e240ac28484470a6a1c8c1ba86f892eb1c7c00a870118b60d5c7cd86911a060f8c0af81710e7e21d434383750ada265c6268c4112ea13144e7809f189617cc321884715fe1f724cbc357002a1c043488f9b18b61c7c681873f10ea0dd41b0868707c6265c5404aff877e111c3914997804a009c03389c50b12265c738914e950305c41ab801507c61a4438f8f9b0d16) (ReplayFast.packedGroup 6 0x1abc43987b1101a077429b90911402188c86f820b14f20c9c1df85970b6a2a820eec959011e050c0ee852b0046005c09986a900c60e0c8559083119d0e0e01180170266018c84188a683bb1a544ae808f0d5e21cc3e2819b0a6a19f428f815f070606ec0ee81db0a7a14fc4288363063114fe0a1819b011e19f429a851f02be0e0c0dd895d03ba076c29e86a901a6034429f8323114e44c41bc88bb06c6156a29fc95d0336023c34a81430cfa14d428f815f070606ec0ee81db0a7a0bc430c90988a7b257433e85350d2a1abc439876f0f8a14fc3d8868900b2280429e88fd0f9e44c44f389fb0b120bcc18c91ef06ca428c261811b023e1fc40f688670aee1c421c1c383011d2146487913114411f3e3538a0c87071a54357887d0fc20e0c32d90908a7f410c44a408f833614d44ae86950cfa016444c89a7242e21cc43e876f0f8a1f844e5853f0a6e14f44e887cf06c20d9c1b189ad226223dc0ed8faf01e64d3439b885102be40ec0c9804110f6118c138808e90f712e44df48518cfe19f428f86dd06951f3e3e791310a5626b428f82f515691f3e94b88f68ab7019c03190b509ca47120f9c0fb099a13aa0cdc6950d5e156c439880d0336050c3e789c50d52018c0f9929a8f9f1a542ad81430336162430cc1190d52018c84145898d5e21cc406929b21320bc44fd455b8336050c34a86a900c6272c50082f1213207ce08c9082833723540f9869512ba1aa40a186af10f620e443887bb0646019c35388b51182239445c819b187a0bc437686f1114e426408c941711760d8c63a91cd0b8a47120f9c14301a21aa406a85550d4e0c8c45a819b8d12019c0328063217a47648b884e311ca32bc45c4143828624c4645867312ba035406887030336155437886190b121f3c33f8ab90d2a1a9c357887b107221cc42887b10d1219cc33e80c3002e226c7c78529088e497c05288d90ab620ec0f98a110c5625ea0f9c1f327d92366480891d12422c1c479489b8d5e21ec41c80c3002e029c2ad89f705e242640f984b9120d1f3e2888c888b131a542c48c8a8c3319cc1ad87030a561b7c34a85898d5e21cc31183338d1220ea0cdc6951916257449886a70d5e21cc3e28703028619f4199819b0c3214ac2c4851f088e057c64d86fb06c20c6451587cf145918660cd86950d5e21cc40683171402327447e93c713f50c5e17884b1213107ce0328063031606447f9419b8d2a1a9c357887b107221c4439868906f6226c1b086ef0ab603c44ac819b10421f1434a8a0113ce132490882f32082219c30c8a10833702a440b87bb10421f143d8868900b20bc418a831711b22a8c51584c924224d0497f91ef208213a40f983a50926011c15b819a91b323640db88210f624d84394872f25be1dfc0ef93ed03164d0454048d980ce3f042e28fce91371c0c37d86a719351c964aa9273129d0cce38186a706de326c37d414392622574645814306662552276c11d27d90cce34a86af10e6139429b83330e06071429a894f101a4a6c08e84ed0e49225644a894b2262226a392c673140e23f4295835b0dbe188c30e44ed81521f1433e84ed02320dec03184b112b214ac89881570a3e24f4649815f06220c62276c11900c60552199c6950d5e21cc3d8833311722a949f643338a6a1c0c34a86af10e61f1419988d50a6e2362199c6a70cfa14ac898851f02be326c37d836111760c66179833282872554353893112ba322c34486950a7a325450682f124361c9443887bb0632050c2618a8882870af440b80a909da07cc38d83a7028532564ae8537191614d449886890d2a325435788710f76205c2768c9f05e20c64657c5c30b253296076806a993f1a54357887110e620343448a07193a1c6c2ba8a1093ef12e44fb4c9d8cfa0bcc4f3913111fa3c9c4fd4c9b81aa034c3264c958986253a649c06700ca3dec0a99073221e047408f8c9181d2077c647d30d00d5322e351896e991303440118a990dbe0d6c0c0413fa49e04fa643c06700ca45ac2729170990b0bcc38d4c7ba3c201aa63ac2f506c60c5229dc53b041609141514c418e063102310c0a30c410826296820884fb189c13e453b8c4e14ea639c70912f931c631e8f1094cf189c5334c6f81ca3892634c705233d316e37f8c5a8af714ac2bd4b1d8c762c72633c68f206504ae347812a9217017497244818d4a242a23fc4810db211fa437c1b715011fce217803f00d5000e3f9842924b221bc008800325a13196345883a98c70b8416f80dc98871c042938c4298c301540814c5d86de0e5417089f498b71a8c37a82d51de13166938875a98a71a9c32586f698a3047497f4c4d80aa0faa625d29f250a4bfa623d32125fd12d62fc84b4988b0dcc1b880dc92af1c041b886f70592255a621c5490acd31061a993d2987b076c2ad4c258c4a18bc6f14bdf85560aa416f826896fb0a141c4834c965719f433f811696474b343954b2186b6393a58ec583043616c258dc1b1035a041c9994b15806a05d4a034b1184da0dfa587c24520812c3636881b0950702045414b0b83a60d2a583c575049644222bdc1770af509961618264960b015c2d74b03808a388257fc1cb25292b4e0178ff695070eb401a4a8181f604f2535c2cd04d125d64ba8c4e84ab185c12a4a5d89ee055a3d9c7b30609273e3478f0c937313949a1499793be)) (q (ReplayFast.packedGroup 6 0x2adc5198351069a24144f286830db626942d8862b0416430255bc90106c617047bb4a9580da033401585f10d462a542bf9176952b2a4406780cd0c9929de71985c11c51240603f807d1f1a33247a4486da552513a42bc07b00fe22ec007863b06b20a9a416c0c10042032c06780cd11fa1fee2bf85e98d4e17aa2a3c355054d113e06680cb001e0de2211c5e900fe01f41a8886d238d0fb603d807d034e020483790890b2a24047f4438580f64bb20eec07b00fe3f747ec826d1fbd01b60ee8385019a00ac11e808100fe01b41f68f711efa29dc7c18493074a16f415d8647158a215c97b85ff081101b603683ed8b8225a2036c02901960334015823d00da052c795406d819a00ac11e80811efa124c03d8ef500fa3d0403f8f7100c204041f68f7f0de63ddc7a780e7031a01b21f6c07d1e8206f40408f7d074a124c016801909ca14142a3882f105a4bdc3fd8407089e107c211846307da3de253bcf710c2e3e0a530c18d03c122ee03f807d118107761c288bb03ba25ca482c07f00fa0d541a641dd80fe01f42f887a103ba235c460c3530699077654885f10f42227437f86a70182033417580190056089406780cb004201ec03e85f111fa0c7c39185eb02a621b40d3842703ba3f2c48248bb8be229dc3d08ad7010201fc7c38fa51176185c7d648bb94ee02047d2807d1e8617c43d08acb0de617fc53088bb11822ada53bc38512e629dc1b788d694ef1bfc3538a7683bb25b40ee824b127d29de2f88723084e251a45dc08100fa22ec29049639dee3d9413c8f84917700b400c852907e210fa1c2c08100fe01f47de8f8d1e92258c1c28acb19861b746638ad70c2e3f1437988bb156e14a453b8a94998701f47a4807f1f1a38d406680c1198a330c37386f31f62331c19686db14662a648708a4905d2269416d8f9899930cb47d84cc580fa3d240408cc4998f01f47a4807f1f1a008401680191f62501c1968a32998701fc7c680811f7a3f1430b8ad694ef29dc6648cc6870b17c43d086a50b72033403f802b00fa17c496b85eb0d06330c1c288d69987033401592d71ef60064661807f1f1a332c97e885a999701fc7c681f100fa3d2403d8f01019a032c1398f9f04a60cac789496392d217cc4b14cc9805a00641f84cc7879e3ed2662c52111762ada661c2251ed932f631c911a996f00cc01882fe996718e42d74a078afe281a658c6290d1e13242248b2510a6186a585c35d161532be1aa8caf04ba46a2657c03502fe501a64fc625025932763168f4c992b325471e4c8b991633e2552c429085e2a9264dc11d16612a965528eda992b10a476d4c938bfa17e46874c8b879e33b2644d3970bcd08ce0f5823298eb1a6c9bd90de986319b41824b6d8d261a443094b0b98c60e52583c635255d2ad695b8598954b3b5c02b8a2c95470afc1588ec2954307ac544c2b104612a0623983f094f318b42b793cc948703b43f94a3f8c4e460251ccb6d023a37da516c69306d528ae36a86cb0ad50e5e3ae8311072e0db22c2c62908921612510c46511cd287e1b1921306fe09148524a118ae204aa506c363246914ee16b853a940f0b2c2f749fb8772145423047c38c821f0a4fbd1511e0927a64f485ee93d7097493249e985a24eba4f3c63b0b61120637f8a91090243da4e8c1cd16151f662fd87d8938b016c07582af0e8d26fe36c86db03591ea63d4935e937b149c297818293630e7c22893f707ad247626489e8831f26c40c7891c936718e42db49b1832224724cec49b133926b6070806a934f193425486f8933f0b3c1344727a4260d8c393497b8e06311437c492192423f9a4acc9b1143d2486831818d20ad2476803818b1ff9246e018814a831f063c8674907920e30d42f98c38921f30d48ee8ba6920f17f42fc8c309203246c4cf82731f9523f64de80dc8f571dfc3d548f7820204f2479c1fd1d5d2396080816a91c70d6c0d648d9a6e20982467c4a10a324f72460c5051f5122ee7e085051f7922d625093dc914f06dc64847a98f520b7244dc2b3258522661d284930811225634d86991a6121ee03b80751ff51e3e01980310f1d010e0c6804301192146382856a8fff15fc30185b0859707fc16592d68027127c1d993c4801b003400992528f9f0eec291851f0b661e261d689f28edf0b4c120471190e2486a2c9c68f0b2518663668a9a87771a0428f8523077627ca2cbc4a108b5084610891ee8a7715c4422884f0a76166a2c4cbf10c862fca2bec2b10f11156e312862f180514fe12d801481230e94249806100f206f43a5934d0ffe4bec39b844f267e058c048432380b64df20eec07f00f60a844974143807603f40c580e902d62c8c03540d581fa06d40b540d192aa50842ad895d126e23a449882f10a7e1a8406a80d10646230488f814323c6076c2aa9099114e077408c94168ab724dc2ad853f00ca07741b7832522de0c448e4455b8a7e018c19290ba8a7f508427d453da24a4bfa1c1c3610af90c9e075806a83bb22d447488bb05e61a3c34c921b10e61ec440691ef119e082c261901524e6219c3118597077e15b42da88e2833719fc33e817922620d5c83a408f8d46023c4b7414380ce018c8eb84e52175023e0a1808f13661a5433d8a3f13d641fc10586af10e6203483f8a3924e60efc30e86230b2e16d4521408f8336257434a867b011e) (q (ReplayFast.packedGroup 6 0x41b47e981d111f5088e000800b044523ee0a5905d021e0eda47ac1491fc205447f548f19fae06d4470d1bb1fa90c6689a83188b97173c2e5433f886e0cfa46ec35d012e06c2469c42108523ee2466c18f13a9231607481de917f14ac4c748bb88d211947f448b7831a4c72459ce310bb238e2451c4a7114522ae34993aa91472afc2f0803327891fee02b83f08d8f03849df4615809a04ca2ecc0510d2617622f4c055026517661d68a808b670afc9cc43ff837a496496a877f027a0ffc0b5458d95c62bbc08e8ad889ff129c9e2446f8d220c8471743ed893a222a1e8c69106423b321a8c051145900460088406865f1b041e886c2843f2bd457481db15b107660898180819f2e4c8c98bdc81230d6c0974089885213fa036c46f0a1e22d2010c06d1ff2033c0109055019a03044b6821f065e0ba4048846303b20224036868910ca4a0c2fc85f107da15fc525835087db2a2c50784ed123d0d463448883106a20ec43984490d4e179c320861b0cca1aba044c979136e0b6c04441d986ae0762197c07d044f0d4c4fa421f80da008482a80cf0d12220c41a896d019a030449f82e7043e092c497421f81221124040807f244a19548c741d9a72a0052067c02100da006401585f10c0217e44a6821f0c7226cca2783e114ad008601081d90c76024406680c100f601fc175832f054e3d7c1ae894d12da112400c80290266020432e895311e224d408e907c8043076431d82270be20cbc1a8893b0afe033c06680cb0042030421a88fd0bd10d4631d807b00fe0d6415382a906a2032c014814b02b50d461ac807d16fa235a044c08100f627744e188fb0892022481141d983b2251a048c08100f600a400c807d0122046409989bf12b614ac0d6852306ba1a0482a806d0d1217c41f683510bfa0efc2d789da87db3c3c0364351a11a27220ecc60100d902464ad896d00da01ec03e81a707da23c43448625012224d4432928306a2076449f4351947a04749f689ee83b30dbc1a8409180f601f40d383ed11e218941bd809103b224d2048c0cd018224fc175809083b301b434481d9202a26420ecc06d0d121c9c1b0835112b207621a8c08100fe01f41a683510dba1a1429143ed80f601f40d388f1126a0bcc4b689530c4a0e1608e9292844f089c49a432f925201b2113c06d003200a4098807b00fa069c4698f0f1eb6189454741d9a5260bcc49f41938a5e01ba036c97300da033c01693c5019e00b4036925b00da033c010808100f600b4014801900fe00ac03e85f103261c1c36386c5001e21fc46b834f280e3c0c0988683071211fc0d388cd0122234c10f85b30709064e2f8819309ea22720c9c1d9114601ec03e8019005204c40d388d30102231419781930b1a0bcc4558a27044e28ba197c8c5003200a4098807b00fa069c46983ed117e0bcc4eb88fb03b63f2c197904c832701ec03e8019005204c40d388d30b1a0c1c3db87b10eea1f6c45588e10102076c7e5819320ca0e0430a832d145d163603d807d034e02044eb88fb13ba089e0ed8fcb0c2a41920eed29b0d1a45620ecc06d0d4a1a44067808100f600b401485f103b2140c0ee82270bb2227427a8f0309ae11fc34389ff05de0fb645b807b00fa00640148131034e234c94941dd83b2140c03686a50d22228c067808100f600b4014801900fa17c40ee85d9113a13d478184d7026211fc34381a70a660bbc46688b3120a0d541b086e90dbe188c31d807b00fa00640148131034e234c03f87fb07da0b5c150820b252627744e4858d13b51fee94989b687db4a4c91a868d1391077606580cf11460764281855521ed076635288a3019e00b403f807d03ba0fb40ec92650d06292c79141d9810201ec014801900fa25e44c0899b03b2268409988f5131a076c08e8fcb20ca185c82d43ed83ba01b445180cf010201ec2f8889d09ea3c0c23f8987010201fc03e890507da49920eec06d0be2089c03d807d113a006401484f50262069c13580cd00420304040802d00fe0ba40ee834f280e0fb634286f30a4a2372113c26b114601b406680c10be2076417483ed03bb09ac067802d0052006401586db0da221fc27a8f030266234c49d822703ba1fec139826f20d10fb635280cf019a00b403f802b00fa0d3c34192d71e450e161c283ec914701b4067802d12e6496c38f93c490db1a2c80448578c7a48ca416c67f0d061792393c63125c1151e1258726801f0d641a9800e835317c421581a880db01b42a389728ff73f2c45545478a8e1fec416885711e201ec03e85f10d461bfc39189470856108a42bd3eb105b17c418f815311391fee2f887a08a8f17c42a388d70d8a09da2a3c36f1175024603d801900fe00ac1508547044901b603685f1105a02449c687fb04ee0dbc48247fba6ee0242211d0011241024603680910ff6215c211854780f601fc31d854688470064015821f084624ba42bc0cd019609dc1bc47fb80da033401585f125ae1fea211c07b00fe03964b180e51de609b477c40e584de09cc7b3409180da020403d807100fe01f42f88857152a228c50b8ad71492269421190cb146624041b18f451f123bf47d98f951e66093c125825101ca124c1d281bd020202443a392c708924b54043816a8847033403f807d069a108c36d886c934b01b456b8a49142e033403f802b00fa17c4568823d14ee) (ReplayFast.packedGroup 6 0x3e401880230052002472180dd01be3bac7eb81b70276242c92c807500021cbc7ea806b0226045420f8433111e3fba494c49124ee3fc247ac2c504751fd698793390e8510c62188fee8fe7002447a476b8ed63f523e9cfe90b72004a3b5c1b51fad151621a8fea867309a49e8826281630ab401792d7016106fe01889dc817310a477540b181620ab407c80310036008c0148fdb057e0af415882b71fe23f8c7ef8fdd01723f5c775876b06564f7c1a283391faa15147ec86f30c9a00f47f686ef0ab206fc26a84611fd24d7c5918e22837f16e405e80b11c861a1c1db85cb1fce3fbc2148ea5037e3fa423190188f4f3f9c7818fea8ed73f6c1588fdf001200a415680b9057a3f8c01180dd056e3f7401787a705c20de205ccfdb057e3fc42518fe909523fb415b8fdd057a3f8c05e80b9055a03e4017826906560d147ea85051c461dac3eb85430ab23f5a3e8c03309fe10647f889c30f5310e47f547838c1a241c7f7476f89220b043f8475792a63f8a389c5d10025001e470849b057601dc38980070b8a0962003c0770576126c030822d0e961fdc3fc87290852001a389c061045a1d2c3fb87f90e5210a42dc8007800e21a2323c48d094207547f493810fea20cc1658fdd05760db630b864684ab0aec12a41d58b72075412cc8a11fb507562dc85c51fe212a40e7c2c90c99044615e80631fa6070c188941106f60db43e887d325d624a43a3405f9fbe3fbc32a8ff080133bac00481cf1fce0364217876f1fd500261168009091e3fb43898eea80133bac11681111fb6017c03a800100123f540e481cb1fa63f8c3c1825880bf3f5c11681d502223f6c0d98e4100be3fbc38993991fda0af4158855926c21cbc3bf81e50cb248d22edc809097d017e0e78fe700be3fc42e88fe11fd610e493f405f845a073c7f381111fb6017c0d980d9057e1fc498587f31fca0eac825422d81e23f5a0eaceeb0b72073c7f381b301b207542ed841723120eac7f48fe500f227ba0eac1111fb60af41168fe30f5207522edc5b91fd6073c7f381b3086a3f9401f832300f2176a0e7c1111fb606cc24689a51fa6073c0e48fe31faa3f5c15e807501e23bac21489e51fd61d5c2e08fef08763f944f7c03f064527960888fdb134a3f4c0e78fe3057a3f5c0788eeb085212343ab89a51fa604447ed81cf03a216e42e08fef206218420fdc42103f5269624681111fb606cc7eb80f1134a13947f681d3039a3f8c7ea91ed057a0c4403a890a934b3f5c078848d129b000c775488b81d23f5a3d4d2bd26c11dbe7818fe48b670afc2d94759a6e209a2389c1111fb606cc0e881d31fa6177e2f68fe28bb7004c7f443ed81de3f5a100c0eb26bd07560e781cb0e263f4a088ceeb03aa04447eb80e903923f540e78fe3018a035c03487290e624c4c3d692d7059607a40fb8fdd1fb21d6412993791fbd075606b803d129904f62eb823c82233f5c7e98eeb01d20fb47f8936b03ee3f6401e80690e524b7c08881d5040104460d981cb022247b409e420184023fba1f6c0d725ae0b2c0fb8fdd1fb201dc15d85db07da3baa2edc2cb1fba0aec03b80d725ae07dc7ec82411dd607544458fef0936175c7f3420181b2035c2e9864c83ab176c0ea8ff11dd603a47f181b301b2035c02d8e4326363f6401e876f25ae0b2c03485b90bbe17847ee930b04023f9c4cd8ea509323fa44fd8fec8e27492c7ea45db81ae3f7c7758fe306fa0acc07492a91fb21ea4135826d1fba07fc13141d58bb63bac07481d51faa07344d28fed093a4c6c7ec888b0bc70b2c03b8fdc8b7b0a1417341d5934a06cc775807503aa3f9c2de849b0e25075609b815f03aa01d44d280d91dd6390c9b5803303ee3f649e285e31116080424b89fb1fd1269606b82bb1fba07fc96b496381da0c8a1f6c1d31fae0fb47f6411183fe3f740fb8fd9005600944d285e10222258c7f349a583fe3f740fb8fd9006600ac01284ff1fce13947f689a5212d27762f084fe93b70aec7f881111349275e0e7814a93ab0b2c7ee445189160e7c2284929801204ea2edc6551fbd07b61628fdf02830b4c4ad400b8012002c0a041119dd617847f385d31fde037c01e842b00d61ca4088848d09223f9c2f08ff082233f5c06f80c5007a16e403b8e4303da3f9c71b892905720aec7f18ff10bb6177c0888fd309ca27263798fec8223052c08781109253016c44589290ff107b601e85d71fde10cc65285b90e524b3c0f68fdb0bc2175c7f889c38ca63fba0f6c1ed056e08c24dbd2bb00d526964db80df1dd63f5c4d28fdb018e27247f389c3047927267eb8eeb036e01dc02d80df0852000c27284051fda1ca498587f913360aec4c88fe2938700cc06493c4936f122c2468fe900263f9a4d2c077036e0adc44585ed091e12447f189911fd926862728972933b06e415987f8933701dc15c87f093231bcc7f8498fa5de07924c6c403078123860e281c111c1261e32b8fde930300f4652497987123f824b9c14b1fa5258e84b8a3692b7195c7f849598cba3f7a4a9c1b91fad25369548fd8928f12844fd42e381920b34171493f80ee423a49acfdd23723f52497c1b7125306d4470c8e11fa5248607982bf123f10a44ce49018a3249aa2d9c5bf044616ca47dc5b90562088c01082d71c864e642468491091e3f9c7f88fed00ce3f5c07b90971fc6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3f6c7f3848d045a0174775805b047e3fc416480dd004a018c7e981bf1fba09a41b781111fc506fe2468eeb045a016c7f083891fc61d5c188899b261e1d0a003cfe701b6001c175848900ba3bac11d8fdb1fae03a411f8ff10952128c0df8fed1fd24bdc03c8e4b04b325e47f1423f857e3bac116891e837f3bac25181be84774e4436e86d9024b0b2c98d82a8800f01747f38eeb1c86001c29c93a309463fa49c087f70e66075401e8fd9052e08fa003c4891fce3bac02e822d08521c3444680db1c863fc40928fdb04763fa42508fed000e3f749f482eb047f0e347f0423b89123f9c02e8eeb085208b4446870d1fe204947ed84470c8e12aa0eac4291949017602e8f0701a63fbc02e93a31fe208ec7ed85c51fce16e40ea91891fd23bac7ee823f254e3f9211fc617092e00fc21788bb1362162c307405d84763f6c2dc80d31fde017429c82e71fe20b1c2e28fe703aa2a4430841d581a61ea47f7405d81a63fbc11f805d0f523f9a02ec23f04763f6c2dc81d51fda017412c878280bb12341fa841f045a09ac0698fef1dd6002c004858b04323f642d682851fca10f47ee839d00ee25e47f18e4b25ee3f8402e8406847f034c16f85b91fde184411f8fe703aa09664bc9030843307ac01e8ca504321e1c398423f81a63fbc2dc8611001208fc2528bf7094e3fc211fc06701ba00b420b423b8b722282069c0d30b7209640698021001216fc2e08ff11fce08d616482a4846708cc01e89b681a73f8411a823b01a64d4211dceeb00ca3f6c031888b1fa60a747f14235846a194c7f8423580423bac00482c901ba128c7f484a71fce4e043fb8733086608b49b08eea845f0b0c2de417f856a1fc209ec48d08424da205ccfe71fb60ac4030822d0912002c00486571fe2128c2548fe91fda01e41d280b9027905167f884a31fd212a47f680b9074a01e4030822d0912002c00481ff1fba0abc09ec8e10fe24bdc4d08406822b1f4409e40b3914212947ef93c5006620fc4ad40b185620fb402d85b904461fe447d84911fde17447f8405f8ba2193202ec4e51fa605440a2402387560cfa006c1bb2661002e01880231fce017c7ea800b09121264249817f1fd9002e7eb822d0016008c7f387f3129a3f4a005c22d0fe63f4c3fa8235001a3f6c0598fe300463f9c0058fed022a00347ed805f1faa1fcc7e9805d016200bc49f92531fba07ac1a291b523723f64983826b06f61e947ef41158b8a2642059c0231fce1fcc7e9800d1fb601740588311016608ec7f881150fe24c2c987823f080208bc775423f816200349238fda847700347ed80231fce02c42e29247046b002c7f6805f1faa00c403c8fe902df12840b740b380163fb402f8fd50062036c059807902ff3fa40b7c51908c102ce0068fdb0fe63f4c02e80b10fe24c3c0598ff1059e499c7ee40b380463f9c05885c50469002e0058fdb001b00bc0f6400b8fe63f4c0058311001a3f8a005c0231fce02cc7f885c50fe63f4c0e284e5016203e4116800b261100367eb800d1fbe008c7f3805f1faa1fcc7e980b101f23f841c491b91fba01dc0b780e91dd505be0e284e523bd02ce0068fdf059202cc08ac05f1faa00c4017807700f23f7408a8fe8816708b4059400d87da1fcc7e981c500463f9c272805f1faa02c4018802f001a17147f880b300ee01e47ee8fe9059e0456251826902fe1182059c7f31fa602c40e280231fce139407c91de801b4034006840c80bf02cc7f8805f1fb61fcc7e981bd00ea008c7f380b101f208b424689b9121604547f640b380be3f6c3f98fd3037a008c7f380b10b8a126c0b7823b1fbe0fb405983110b663f8a11dc16f00be3f6c3f98fd3058e3f8c188822d016505be11689870fe63f4c02f8fdb01663f841888fe300463f9c24d81bd016201d402e874b0fee4d3496685c501f200c4004838906f20cac0b785031dd60bac0648461037f4e047f440b380463f9c24d87f31fa606f4058807500be3f6c2e2924680bf017c017823e80bf00bc96c85b91fc6017c7f785d300463f9c7f8849b0fe63f4c0de807500ba02c407c8031005e23d47ef83ed25ae0b2c9a6874901b63f749668833065a05bc281846106da3fa202fc7f30046057c2f8805f05a608ea02fcb2b105a1794340811680471fcc7e987f500be3f6c01887f31fa6008c1888fe3016202cc2dc81bf1dd63f843ae8fdf071208b449f8fdd23723f5403a9253273207ac20f8fd905c6496a3aeceeb037e02cc2dc80b100620fb44ad84a724b6107c11193988b670b1c1668fdf1fba0fb449f405f816600bc2f085d72432017a0f6c1ed25ad10c62478fec837f008c3f98fd30922123c7f88fed037e3f6c08ac3110de63f8a059c031278a1fcc7e98031005e036c24484a5094e08f47f68ff11fb607141168419083e3bac7f585b308723fba011c023094a3fb43f98fd30912071411680f90162127c7f480791215008e018925b022a49643978eeb01663f6c0118fdf1fd610d421c84311fc906fe24881bf1fe1008e0178023058a24a2059ceeb022a4964397875d256a107c058888f134a3f7c0598022934b107c058822f845e01aa447c327045f001411741158fe63f4c08a87f5836e3f5a08ac7f31fa603e409d40238fe63f4c02e80b10062008c16282c705863f6c7f18fdd038601dc3fa822d0fe1008e3f98fd30162) (ReplayFast.packedGroup 6 0xdb6380836c839301cc43d41878392061a338c68d0ce11d761ab8b148eaf0d645ef47518c4e297a334c68f0cd1177631385dc8e971a3492647498d4a3c8a31ac68f16490ef631a83bc866f18d419b474386e2357239dc52d27510836313820c82fb154c0be47158f2e120a116c51904591c360718a60871706f447b4145839a041c0ce8144870f0e1c1c586de83ff234c0ff91f48dd314b431c93468c8f0f3c4fb4637898a22148a7882708ca141a2f6c4c31f2512d634b84b48bc700542efc63d24611706342867d2712145c55c45bf8ade15e431b45bd8b1618322d9c70306a631722d4c6a51e7a50149d6944e83e7130c34c86af106e21cc438880d102e4a6c93984eb03e601240db812101e21d443ca459b888a4ef422145878c0e1b1218dc70906351516296806e8a274b4c35544af8c7a438224dc6932845125e109823688b314a431c845907be1212238c58704d1112e22487150c3510c63469110882f1a6c356441585ea219a206c68f10d61b2442287b91862166a001c48d00050fb60db81e086db1a9c2a686490de90cfe1f089b2865b092492d42d185a24592191c02f0066296465e83ee8623121c294846108fd0b8e35386f885ab4db437c42cf835a01340d541ed849607b215fc10703050ade02680a6854b092420c400b8b52002a088c6730221011602280e3031a1cec0b5429d8d1e48d214bc36f14a909661ae81aa84ab18bc566423f8102019416990b8816702cc812901104da407a11dc6dd072508b60e68a5284471c241ad839283ff234c2178fbe83db1894a0c41bf8c7616d20bfc7b90c621b220a0c68d222d045631e87dc81a703bc0bf40b986b60e52059c0b3232209cc8a440b384f209bc8a140b18d9e2c32034c0f1095d002e238844a80130144541400781ea0a2498b400580163f6c3f98fd3000a001c004931b1fb2276c4ea400b9fc21fcc00282bd1fc60ac47ef83890016017618f83210d7e055a005ceeb1fae00141588fdf057a3f8c1c482bf1fe23fbc21986f30dd20c847f686ef0e460cbc2ac8bec801303dc0034005800a02ec3f98fd3000e037c77584911fe2123c0048fed1fb61bcc2ef4009891a3f9c24784911fda3fc42f080b2800b1fcc7e987f500ba00147ed8009000e037c775805b01624b6a004c0070016002403b807900ea3f747f48fd503fe0d1498f91b5252a144c46e40058fe63f4c00380df1dd6016c72080b91fbe04541bd80050e521cbc398877f0f5a3f5c16e81b7118a18c43fc8075230d001600380df1dd601a406980010009045602e87f31fa604543fa800581723f7c3f98fd3000e037c0648eeb00b61fe43f892db10221ca4987800526c208c420f84010b72106c7f340b980ba3f841c481150fe63f4c0038fd7036e037c0648eeb00b61fe496d8729007e4d8405c8fe4822b01dc03a8934817310a43d3405d8fe63f4c00380df1dd63f8c0e1805d0bda3f6a02eceeb00ba02c601e8fd903ee07b202ec7f31fa63f8c0e18eeb00b6001c06f92db0fe63f4c7f185e31fb60c4449c400780ba02e47f38067000e1fcc7e981c3037a07147f18fd51fda01f484b895a80bb02c405c8fe7000e01747ed82b11dd60fb408a8fe5007e10bc191822300f21f4a08ac1411fba01fc05880b91fce019c003805d1fb60ac477583ed00b600241d581150fe201e47f4849f01ba0b3c7f881bf0b72088c20f8796837f02e47f380791fd2127c02e8fdb082a259c2df8fee822b02e47f3811524b602e47f38007094e256a0a0c0b101723f9c003805d1fb60ac477583ed00b601dc49f87f10b724c2c5218fe5075604549fa895a822b3bac9858a431fca02e42a28fe681633fac21880b91fce245c7f28eeb007e02ec05c8fe7000e01747ed848b085e32947f487290162004a069c92f1fad02e61fa800700ba3f6c1588eeb07da002449080b9085212347f881151fba01fc16780dd00c63f4c0a0889701a505060e181bf1fc5045602e8fdb1dd6001c4908ff107ea02e408a8fe305aa05040df8fd30ece01f43b541bf838a27220a2c5110305050602e8fdb00ee12347758429000e0ac41f680d380b6034a08ac05d1fb601dc2468eeb0852001c15883ed00b6254c069c7f90e524d8202ec0070282001c16b805d12b23fba02ec00700ba174c4ad405d80ba3f9c00382d70012261c11e8145153d01762eb8114800f3f7c0698fef000e01747ed85d7114101761168fdf000e019c02e800904764e6c0df8489094a127c2538fd91fda3fa47f881eb00f24fec15f92b504aa494a11dc22d1fbe001c033805d01a63fbc775805b00123f7403b82b710b64c3c95a823f0476037424484a50e923fb412ac8f124ba3f4a11dcfdd010225a411d8fe8847f3f7403b822d1dd6016c16482c71fe23f8c3ab876e847717447f8861712d906fe1178fde822318f453e4007800e3f9c02e800902223fa40df8fdd00fe4e6c9cb8fdb0476018c7e98eeb0fea1c6415e8258837f3f9c02e8eeb02223fa411f82551fb60adc0df871911e23f4a12ac0070012019416288fc847f04447f48fe7047e4cb47ed423f80ba3bac9c087ef25f607c415b871927463fc43ab8255058e4d6a088cfe7091a3bac116800700b6002c0048081272e3f6c088823b1fba0bac9d182c71fe23f8c3ab899b261e221c188897284770024a08939a8223001c0048081272e)) (q (ReplayFast.packedGroup 6 0xd744b6c0a30a6206b24b2c7090171258634593cc832b0654286495d934e1bda4aac6a707861a1a4a7c4c707252526227885e928b06dc01f8c9092830c941cc493da52a238a13ec35d04f924de9d982a2926332dc19648f18d021a14478492b86de1c0c9c48d410ded1cf639e818305fa4e3a492c52f1f6d005e00b892491f7005c4db48e9802e25b226ac01709a90c8e00b83228787005c1e14009802e002246ac0171615231600b8cae9173005c87c48ad802e25ea44bc0172351224e00b8c6290bf005c622475d802e1d72423c01715051f6600b93de8f53005ca034725802e32f21f2c01707c9199e00b91fa8c0b005c9784577802e425a06ec01701b900d600b80348a7b2f9c5f7862d17d22eac5f98b9509861a84508453ba7422fca29ccf9d27d912d6257809e8963047429e44158c7a497a1bfc37f048a0b5c2d2438fa20a199c09643178c7a40fa166c269133e0b3437b428f8a6a48b213ec63d01460aa213dc7210c5a14ec32f41e78c8221b20ebc44904f9047e00b828f06e6318c1cc411b897236ba068c3572819030e6d981d71b85023e16d8b7a80cf319442f4065802e2614898825d09a9005e00b80652862275400b40638aea1f6202cc03d04f500961ce83d4802f22b400b80650186018c01285f112de01644ae89550d321aac439880d00ce03440aa838f0712023c37b8539234e507a068c11913b5019e4b780250be2255434c86ab10e6203425889dc80b300942f8896f108e24c44dc893701a2009e1788119229500964b7884700ce10fc1df89b90d5e21cc4068724802f24c449b884712de079c34d86af10e601643d88067004e005c012894f12c20894878892b102a0fc44a487a9087d0166423896f03ce1a6c3578873101a107c033894f062e10fc3028847129e225c406896f0d361a2420f806500b2255447d84c3253649cc49e811f023612d420a4317877e49cc4aa41e78d360c5a0f1c62927c503ae08e910a81a313c455740af83ce02bc0f140a98bf215da032c0a9128a019406880eb112613bc4b74893912602a445c896501d625bc30389448c0b259430289449173224c42388b912c217c43458067087a0efc53c48b981d602a444989450c1225ba449c0eb113a25ba43dc3631622484a2bbc6970aed21de3218ba480cb019442345778c4a190c28944b5896a15da40bc2f1118920561ae88148f5317c43d44815814618f4155464786ba18ec3a244e98c562422032c93700ca018c190893109ea0bc4a10820902ae252408c862f2525070e3808d3482b304cc0ab413f8c66191a075c87b00c902ee319856f027d01964a789d500ca278405d8065139502ee03280632436130c439880d09ba04647844065908e27544a08063102a0464032815501a1019608d811f023a046420f806500c6155c0ac84f111d2235434c921b098621f43f081c30a6a13a407580bb190e42a205dc06b0e5e1dfc449806700c6205c05d849903c242dca05838081d703a40758fae902f01ac397930b0efe392c1c084eb83760782274c06700c63cc42728fa28387486c43e87e110e2205c34c88930aae019427484eb03860e041bf81b701de07843be877926164bac03588771eea41fc2c983a726a9070e449855700ca01640e1940b1eea22e41b3910d01d2123496241598aae107c0ac88e911aa018c34c921b21763e9c43e87e113ca06dc0748c8f03c1279603280631f5e0e0416b83611e5120564ea8f5b154e4a6c40a87b927da28524eec95513b74a6c4a749d5908e50ac96e45c98c5a17f434d85128b7f15bc2e445778aee16fa4e4c055197127163458f4693871a1c1a388d893731a6434d8a00936f311414749b18d2e1a6c5dc415980c605622d1c2cd0fdd02262d180891f8526b625d84b91ad526961f08cb28e971d2c183866f1e7d2686233886284fb299c8be827c8fe71fcc5b7499b8ca619748e14991a252440c0c5908a89fb26442fe84fc932312f45fa498787de0fac31c944e930301cc03c9002801b1564006497986aa0d224b9c62f246925a64b4855492db1a1c26ac4d509a600d24b4c7010ded256e5c682db17c525668e0865724151cd639a85e90b69254e23c8ece929b013c112493f8c661e8a49cc4a308b9249603f8924926b01d4971400d891603c4006933a83b3072c1a181d88afb10a42be492fa7ca1aaa494c36f06a60d22490d2012332185c8fe4187830e069a48fc1a7036214ac57f4187a7fa061a485c077055e1fc247ec6d90d9a15aa47dc70306de02e20b4c169194e18ac70e48f786ba2d1247ac62f110523c619685ee91c31a2c51f48d3839a0612462c69b229522ee3448e5c914314d461e488f8c0a513a446c57f037d1f0603d82a08da31b7436887c0911718945d2488782c62c0497f487b8d520c8241fccad16ae047468c47bf80ae1efa3d5c0ef05ba1eac0f24837a4e217a2419d3d913550ec60ed8363076120b60ed905290231a343478b988feb3c2c3b842b9857a0ae48ae47f3a15637ea3f7c67f0fbb19e434287588fa7043c4eb47d18d32132429b86ab18aa13a2386c1b50e191ea6319913a828706d40a14089884e02223d3c0771389010e07180428f4b03ac9b0409f8b16027a3a1c0d70e851e56249944488a31194228478788662602088c52d022107ee24681fa8f0700e44d6476b89e228aa06ac18b01a9) (q (ReplayFast.packedGroup 6 0x32d435648bb823a22ea123c625048d2d9e312862f16cd2a3e5478ba496cb14d494c47ab85660df43d54b578dba0aaa5a8cbd917052cae21d84f6964f2bec5708af903da2b9a2e5c625265d11062e583b708812c96044843f0a792c8e28d8114953f189454f4b1594d60b0c19c4b1189722bb24d9c3df13651f0e2a985172546037230bd1a5031219f437886ed1f1e47c4905861703320b0489b904501c64322198c3a525821e52176c24b06621f0c830404f809e0bb2586d37105992c2e381837118a5112e2ba816308952c1e5e484b9178502ee1e780ba9603052c0ab42f585ea4fca56bcdf7079e376a1e9c5ff07a52186318886095a3189473f4acd8c4a190c8304485a1a61212565d28b241d137e8cd84de958b2c9c4324abf803a02921edc3db0b350f2e62d864c81870f2c0614ab788921982553c4bb096e2d92114d22704521bda0c2c1850396073437c48bf8aa622fa0eac03d03a91b46368841a90eb21d479a427b8be609ea474c01f00660204474845e87970f2c6fe83c9079a377a1e5c3cb079a3732545d20d151518063008e7c838b071487e45018c2613f428091e48c2f482430b91a486bf0d7c9b3842c943f12ec25b8bfc885b287c216842f1f992a562538f80951736a425c8dbc94df3dd4214916a943f47fc2198fb89337486496c839492b31394001487d88fe14ca43dc9b10d59041608283928c2f185c90548458baa0cb23f0c1050fc20e421ecc28507b11f869ba8f34800b00ec01c8004835303a40f24089835202223e2cfc91f22185c7e846c5a40e480c30b919c828f051ca1d45ed933625622ccc161263243da2c9cc050892309a2c7c6030d89051ea1381468a730f3461f8f2487a71a344358845079a16643359104878f3c0c23f42f98a56126a123c62f1a85009e0138a951775009e5458ba5071e1a6c178914b004e04fa07fcb51023a3232013ca8b174a009c07f82470d360e3c17c8be10d5621cc43e87b10f8a1f8443d870125e50be61c780271902105a07fc0ff1516009c5d2869b071e1aac43987b110fa1f843e2887b17c103fe5458027174a1a6c1c786ab10e61ec400a80ff15162d0a123c69b048e0e3c35588730f62009c5458ba505f20f1c5b784ed1bf50f1e1c7869b0d5621cc3d88b0716a213b464642f985f2027c61942f98d360e3c35588730f621f1443e87e110f5091e5458d9d1516009c1238c6a804f2a2c5d282f1004e1a6c1c7914b027f2d0c08e8c1081ff13b4608402795161a6c1c786ab10e61ec401385391749009e54580270bda03fc31d869b071e1aac43987b1154e21f43f0880d0f8a0d745d28c750416287c55f813f1ae2505c701413f8986164c93940ff8bda1a6c1c786ab10e620340c48a8b0d1204fc5388ddd1b9e29bc261927307a60f1c562858f01fe2adc17c8866958b4a845d2413f8bda1a6c1c78a8b027e382c38e861c8bdb2a2c608402795161a6c1c785ed004e469a2f6ca8b1b1a17b46cb835d158a1a4c31d8192958b2a2c6be869b071e367409f8d868bdb2a2c1ae869b071e1aac25c8d7d014617b46c34abf898a44742c9c593077e15b42da4ab980fe01ec154499f80721d023a9c67f133e168c37b42f985f20bdc3a94ab7901a1a6c34484c32536219c17c812090b3216437c4aaf8c4a20ea4d9c639289a26ca1f2c3e5037d2a9e8e78ba4804f009c5d24aa58c4e105a43dd0df171621ec5e64a9f8c5a30ca54ac38f151f189473e4a8b8c4a4ba2541c2a920160aaa540cdbf108e04523cfc7f70f3d217604b80dc82f7130c42e4029805205ea53cc68f190925261b7894880cb41ac03244b58a6212d2191c02b0645298620f8a60800703a400147258e4a27fe2c089fe930301d44c045a38682168a53bc05b25b528463138a10933b016c63d405f894e017a197c705065d0ffe08083fe8b53180c2d4444b8c52112a191c01d064503be077899c80d306ec0344a6188662a9234fc68f0d3d231648288c4912f500c44b40638d3a018a141c27d0506188252fc6390b6123c633e88f094af0e3c73e4a4b875e4392524c099061d18161bb83750c0928fe1bb89d105c528f6381836f12b926162978b21020e238a2fcc6d90d0e1cfc90e438f930a0e3c2fc8a3f147a18745d84a3f930a17f45db4985947e17f435491a3130a4a8251fc38f0bf24ba451ec625186e3d7c2ad42ed852a0bb2082c15b020a275a51bcceb16fd28ce27887090ad503fe26180fe8e771c2439d415d8d321a6c6ab410582ba04140ad454b8886111420883f082f70d54018801b112e1ea412d817b01b90e3e1c7854a945f04748934a2785e20e1239ec1cd0e7906a60d48427085a3ed21c7ca270afe0e3c2f894130c02279c105907f17550e3e1c7860117cd200634986390a890e3ea098a270c0228ac2f8866904160e3c1df8800945b1e3c1f54a2b8c4a18c463b4a278d5213f250bc11d224928560a98392941f035c9da4a0186ba126a27fc4ff07521bd24ffc3df196527ee1ac839493ef013c02981b093eb15fca0283ab265127be297870924f5135626a851c93cb18ec53e45738c4a18c4654454b8c0215ca293c5270a96159a4f0c6cf0359277608e843093b70eac99149d58546253415349cb83a603724dcc4f11f6d26de278892491ab12a446a464b8c96192406e49858c4a30ca08dc11b1b4125ee296856a92df) (ReplayFast.packedGroup 6 0x1f40518aa707be1164310859f1ec64a522cfd1a706ba25b40838b31071b19ec63891a706ba25b4083827d062f086c5404173804e367c6b483631ae9045608a859f0b5a36fa08ac1150a621a4c051835d0c7609f440a91a712da041c61e8265117216d41f083df006a27bc18b838d04ba05cc94a8f63140905ce0b984f71e6930f68d3835d12da041c05185310c7625922cfc59f022b020408a459f93fe0d742cf91a7020e25b244bc361112d0dfe8d3811925fe1ebc3d893050fb60dfc820474b8d1a1d2a619c4c90c69238e07492c48d2f16b41f445f591c62d722cbc5190b2d045e3408683022d0f0e1e18d128b7f1a5c2df85f4986303a49a49362971708844878e9693671aa44d9824696cb42bc85f4b6386b61a4c3818500963714bc58d4b3184ba0f9c540420384064bfa361c6a50d850b4e2bf86030d4a4ca495480db05a6496c79e4ac58d460a5c9c486ff0c762b1454d89170b512b161b783530dee073c1ca4aab8c4a418241dc68f1075297e52f82468903120429e400588520012553c21d043600d2002c00500d52a9607884bf03ca18bc16c9234950b018403c84930fe11fae23485bd88421ce43f592f7073a04f41eb85b90b792a0e30189e6942b015c0288a8293d33e947d485051e85267e3168ac48507189c34588e119ca21ac1df820b109e0a0a12ac4c304a909ee321827a932b18e478b49838f2e4a9c23e43c78c4a0f1c30d49618416244a498c93124b5238e08e8d5091ab1a3c55548bb88d248e409e4841a1562f9a40ec4ed17cd1f862458465111112661a191e880234b7c3f684e50932004418941fd949a07f23e1c24909fd185e30b832c8f832e0416d8bd68f1b036c9c346b7a1a6116a152c42d03fe1adc152475b858e2a42211d43d0852108a370c68f13051b0e30186c28c2f12942b343cb879643da2f3cbe90a6e2faa2cfcb1d006a0874392458b954e2d8a050c63b003a087405087568ac318ec2c1821b0b69156e34886ff10ad152698083908a3715d4830427384e6463211dc6310d1a21844428641103a08ea280c5310f19131e31886251715115608e8c12889f4414335896088832bb41e78aee838b071457043d38d9a1b6c1cc43c7888e095a05dc68b01750f0e2f98d14869f18b41e9426586b6152212fc4c30d3a19c211dd0f709862d92111c6cf047507161098ae2838310048ab41bd80fe01ec153416f99ca2e920a6c07f0f8104fe0ba834e823f17bc21c85e6808f17f409f82470a620d6c38180470c7a10549ea8f370cf2047c381836f0ac24e2446a86f6823f0d6c29887030c7a4f5420a80a30d52162c8d388e3020e267c3708aff029a3b3408f84410c1905361c48aa480b301640e2909a80b306f40e090bc808f04fc123822304ca0dc41b9836f089e162c11083c30d520d6c3818399064a14c41e386df029a0dec0c491bb0d6221cc4208059061e0264023894880b30e640a98058808f162c1f181570b1613dc20f816f077e2cac2cf8e851cd6398471e8047114d05be20f80c90ab611f445d845502de097c542860c829b0d6c38183990a620624856814d00b30dec02c44418aa2192454243c78c4639f21e1c58b04ca1c0c09f82470a620d6c354838907861b7c76683c701324a8c309918508761f8418783f9820e1d6a1e3c37105cd0f0e132838906de0dcc3818223027e091c1ad86a90b16188c36984c701324a8c1878107252a0f0c28081310eb6007423f82ff0a32146c35484fb10f6110454243c3827e0d6c123854904ca0dbc36984c725460dcc04c830f020e4a549c9862307120b5c22783710e061f8443d86b10d4e0f0c43c8721193a190454287c30a320f1c4f442658e0604fc123853106b60e54132809907f2188c1738b0b10f50fe679b83f884cb04fc1ad82470d521c0c1c9858b04460c94110839505ae14c418788e3142a049c00a8265132a188c9ba92950d6221e4390865f0c821bec37b85190d4e183430b915a932b3cdc37c81cd252a146424149658eb6121a370d1a7014609ac1bd81890dc2184c20f89650e82265431e8531071a2a962d2881503f23aba4cfcb1b0262007454149959f4e22048164965887636fa3a0ce3b11023942370c6e12242472c81781b90e8200e47d546e182a644dc8f890451f9a06e44cf455b8dc2037202cce691c763a5402c8e828a9304a46244223827e091c19d813f1ffe1aa42c5809f18e615242a6854f0ab602644a480dd0446259458583250592183439d89950a7a106c23d80888677028c31e8c73067614c405188e30c7a1464920494580663ce245dce851dae38f44a28e6a8d5b15bc34f413f8bfa04fc3568b31154a189c45d8bae966304fc5528b308d5b04fc31386ac827f2e945dd869b027e0a1a07fcbbb01fe205a3a9c2050ea5149e3848526823f0d6408f4ab58d162ad22bec48d0af901160da804497ef0d6c18d8a15164126561ad870301721bdc9ba93930ce6064c4ca4bdf8c5a10325eec89305452ea617882f317512f661b783530e060e525e1c5fd170d2ee69f78efa96ff32dc869484786b6503217cc35d05f1135642384d494f3130c53c49858e7e1cd22f6c4f70bd924f630889e68ab714bc4c2893c848f156c1238a568ab71a6c1c786890d5621cc2ad883a96df18945b74b7d86ba069c144839496df18bc6b74a4f823a293c7ab86aa8d5b)))) (q (q (ReplayFast.packedGroup 6 0x1c5a0c0c503055e060486e81a92026063488641a98002140c0c090dd055e0624886818b20e2042430a4181855e06240779171091e0004062811303b206048b38347038e45741db901301ea3dd48b0910d0f4e15641be877f03510ede00082af0312044c0628181068e457403b81d922ce0ae40779171038e3dd40779171091e1fbc01c8962855f0abc886439188d2136c58142af81de45c40dd855901be0784077917103761564247877903ab20ac2a1416d8f020782077c0010fde037c886839101de45a47ba8a43007e1ca4395872f0f221cdc3bf83b721ba05b45818c9103c2404c2ab80f524c64584281837d02d6459c08082ae82db05b4809910d076e43740c59071000204240ea8614876f03bc8b48f7514861ca43f181d50002031408981831b8a101a0b6c0ef22d23dd452187290fc607548868001018a06340b690dd22da044c0c18503078107560ea90dd031203bc8b48001221a0e443f780df1eea290c01f879b0e521cbc64890130f221dfc07a81e122c2155c1be926322ce140c3e9816b020242a20eac18901de45a4000910d07221a0c33f868501be031c74f8f7500b6290c3cd930b202603d40ea8097013245844e191e722ba45b4245890a81df03bc7ba4391837206dc8b382af8fa642a2077c0ef22dd05b60c882ae81df443422d90a9036e016c00080df122e45ac246816d01ea45841c8930b1216457410280ef00f201d48b690dd02260022077c001221a245c8b5816d01ea458402d845b215206dc24680df07224c2c485915d01de168c8b340efa21a245c8b5816d01ea4584246805b01de1ca41db445b80020314087814a880f140c1e0916c876f3dd41c8c7ef26c50afe245916c855f1acc8384001800245ba022c2bf21b900061c8804522d60004886816da0263dd401c848d0fde037c15780f70e721d943be87fd100e0b5c3c1872903ba45a40b684bf0e1a118c23381dfa1ba233c8b6416d80e6123403080df1d3a155c9318503076e119c235916d0a3243740c681b503be05b43fc836524690ede06f80c5103202343ca895483bb1e0c39587e90e521fb401c84690e2e07ec40c80250c6207721c8c7ef01ea3dd48b087a50e52000402281d522d2443407a916122d6123403087ef0cae19748ba917308760e44379916687230d841be80ef072228d20eac0f522c23dd48b5848d01be03240638b190b72195c3269174808b00040648e9f03aa45cc022901301ea04e632e9160808b3a7c064800103aa45cc48b910d1eea101c3299175008a1bb469f4045a2d211a4041917300021fbc06f80c51d3e0edc4a3916d08fe122c25f855724c61e842818517071e43746e8905d1a8a011409c90a883ab10e44228160800345c40008559221900068b8871322d600048098f7503aa123c3f780df055e201c25f846308ce11a48b69169075a24e20eac48f0fde037c7ba81d522da119c25f8407855e201a0ead17500c2075488681bb1eea123c3f780df0192191445d9169055e201c41784bf0a86118c28193dc855f1fbc985878283ab443403987ef00d21ca433e40018e2645ac8b880f522c200040ea865722e907568b8916d221a06ec07a91611eea032406381d522ba0abc203871883ab45b47ba80c708b60754146909e83ab3dd40ea913888b7032406387290fda4e04203c5b90c99000607a9161091e1fbc06f80010e521ccc3f68809080e12fc32b839b08c624e48ba4001a21a06ec07a916100c2123c3f780df01923a7c00084bf0cba195c231917322ea11748ae890b08b64bdc203445da03224e43af85cf11d1116e064839d270a45a2203c7ef01ea458432b9175091e037c25f8463221a06ec7ba80c9018a101c43484e50b7242a43af915d0f4e20c42a185031236116a000d10d1eea1fbc06f800101ea45840648e9f05660ad48b3917512d2117480c86ef11d125a661e8f748e2745c45668b3122da25a480980f50e26458261ec473187925a68b88f75091e1fbc06f80c9187e1ccc4048968987f1fbc3c14b31891e1fbc5988807261630fc8b080f50cfa404a61fc7ef0f4a3dd261eca4322d12cc63f780df097e119c232901322d203d48b082b516612b368b88acd202603d47ba9161187a195c32e871322ea45cc8b680230fc245a261ecf75221a1fbc06f800180b6201c401930b00d2000403547138cae19748ba871322e52b36566910c966319748ba802322e52b360399171091e2b340348b2380b63dd2566c7ef01be03244018969897e11a48b48f0322dd1fbe3f7916e92ab41c4359916c8fdf29bc06487691e0645a23b4c42f1ee91c96064846308ce4e148b646b38312063486e81070ed119f63c18f748c4346ec854459f8d164652280c6ff0d4643dc8b286f688b31a4437f85e286ff1a4c280436386c60dfa1f3c561163a182452c43df8d4a1b021e3c52d078d0cc6030807906610e36333801712d10c5e2ba8acc85871f643f741158d26215c8d3835d12da041c08a827d043a0c5a08ac38d234e0d744b6810700fa028c3498115154e0f7c22c862121a60d1c7b191e8822b469c1ae896d020e01f408a881505860f9c45c81bf07be00d412e859e85872054161835d12da0e34349817916461d621c6d1a706ba25b4083807d0d2619f433f867b18e20e3439281bf0d660f844aa86108b3f4cdc94a438d871a469c1ae896d020e) (ReplayFast.packedGroup 6 0x14b48fc8131008a095c0698796808b03cc05e804d02620eac21a85e9254e01144c340f38006000405e91f902623dd474f9301051a04e48b0915d22e203cc247910d00b207648b484330f7e45ca098c0031eea155c8b5810b14de1234076813108c612fc08d8806827315742af829e826301648b480ed017a000c2ab80011d9e313480983ad0f0645b439984670bb5042e00180bd01a713c40974059817a000c2ab805914864dbc44440bd8006155c0c480bd2026066488690dd036a034c8b480f103c204063be930b14863dd2069c0bd202644340cc90dd036a0624001855701e207843be930b01a63dd4537936281a73dd405e9013221a066486e81b50006155c0c480f103c21df498580d326c503e62318473057e12fa069c3ab017a404c886819921ba06d40018557031203c40f0877f0346013403d841f086645cc62687bf008a25b41308034817b000c29781890aae020c05e91691eea4434021841f01a629bc36683ab0e2a3132021c0e10f06010c39791710efe13aa069c52f0ad625f448b8a6e817b0624046c79b1ee9014e3c180e10f31000e001916e808703c401c87830e561cbc39b877f011a49e4386846303bd00960789303100d000e012841f0086053c8868f752152000c8b58435087245a48b98a430e521f8c05e917100da43740298138817b290c39988090e5e1dfc0788559091e0fb4444818900b101b6252822d039a26348b6405394861cac3f4872925be008401f916b036e016c07880011d3e3a7403a81010716492c350806d00d21fe48b88491091645d48b6857707ee0ecc8b3830d017a1c3c0f4803500a604a489c8059065102f61d083a3264901b6521872925be492c39988090e5e1dfc01f81b700023a7415680bd00da459c552855922e212944e5406d80020d9c15c88a703120634809828923f1000e021910d029e42a40db8f7500b603c4012841f1d3a123400184e509c645c407c843b22e6008408590dd00ea046c39c87650fe2034c8b0806d202600e40c6808d08d6239493c922c81a7000406982b322ea15dc8b3406d80863dd402d910d029e42a40db80f1004a000c272917101f210ec08590dd00ea123420f811b0fe204048b983bf09c6139c27a8e9d26c61ca43f692df249604c489c803d028a45b423983ad00da22d428a87cf21c905161d28899133a16ec17b86710e361c446094131883e4d8c39492df24960b5c0db9301052a013c0c483e118620d9c91a838f02d1046e9818f74821745cc7ba8025083e08b40e6916d260600840008a85055a037425480ee81f3010c0a790a9221a3dd400184e522e212341fa80f1004a107c0008e9d22d210fc01f8a43073a2c642f887290e564c2c96f873703ba404c07c90dd0332051411691f904ae0ada07cc00309c6139c0db805b01e201d4080924b0e1e0bdc2bc88671da21ef43b7831480873dd4021812e80b300042318469056e404a021c04322d24434012841f03121e6c02c90128087009421d87a109f50096886916f021604bc0a790a9036e427491f80011eea010c8b4803f00b6046474e876914862fa4394872b25be1fa408d804d056e1854777846301f2437409d80750d4204c48b6879722d60e7401284e307ae18b421841318fc60e7c22883c107ae0f543858571098a26ac17b8a12823745a4521872b0e6e404c0ee916b08324c8c240410b9eea010c8b4818902161e6c809410b8ed2062402cc19921ba01d40da80f100023dd402d803f14863244394872f06f61dfc0f084b30ff20ab416c82eb22c1010e8b7810b08c613e4886814f215206dc7ba805922d629bc00184e522e214f48b580e909ee1e842d686030d761ad489c84050e521cac98587ed0e6e046c8b69179045a404c02190dc82372a1444c82ad0c8a45d437989a682173dd427c910d01d2053c85484f700b245ac0308055077e046474f8c4d07360eb48b68079092629bc00184e509ce138c08d84e110164a2c3d086970d6a44e4081803d080a0bbc394872b0ce21fb43f181ef10d21c3c2ba81010a12114a02cc0551d3e0dac02c85e9254e15fc39f86a521390116085810907563a7c022405980aa0eac1f5836b0a62491402a836b07560fac08a805915a6049c017805506d60eac1f58115026215fc00a826723124e745328afa826301541b583ab07d618e474f873f0b62175420c405980aa0eac01a813122de01541b583ab07d604540c4820521ba245c0a7917100b23dd4854910d01d20ffc13087bf254e13dc35289f484c31cbc074805b00ea000489c83230402008c8b0917505ce12441568746840b01541b583ab07d618e403e810711721cd402a836b07560fac31c853103321c520e3c79722d90606322917481df194c8ba4045a4aa1062000c04520263dd402d80f522c203bc8b8910d037615640c0848f00021fbc06f80c503b245740e3826b26c61eac394872f22ce1dfc24c81e521ba0b6449a41d980b606ec247890b26164d8a0e3c04520263dd402d80f522c203bc8b8910d0376156424780010d0619fc34280df018e3a7c102826113860d0486e916700ea0df444d404581de45c48868559091e1fbc06f81d9097e201439b8045011a00e47ba4045838e41c48868181018a06240c6804483b311a43929168838f03bc8b8910d0ab2123c3f780df008206441c891690e4a136c04641a9a68a)) (q (ReplayFast.packedGroup 6 0xa63128631194100965d483068043090435393ae80231c0c452400d8db61b344a783d280130bcc80240058196073408b80348007031c1648c88800344340008011037600140788559202600848b4800308c63b3c0c481e10efa0124010916900060094004916d075602f2001cb2300221564078800922da12540dd8079000641c4014800d00d21fc49a692c50ef24bac97d81890316079486e8a6f000a404c01091690002254c02880a50012004429a8e9d0756010c854803b22de45d478186570c9e03648b092350ca207d414c8896808700040029013004245a402880a504d601ec0868f5d0eaa00d4462832b068a07a499f915c805300848b48025005242a4022804913b645d415a804322c10126537930b01e2000c83889891ee901160029013004245a4028807b0022156407881bb0a6a0024001907100021df40f081e50312062c16c80a512a643748b08289052a04347ae84d527fe1472014c2ad0022156407881bb000200a48b0804322ea00ec975877d131d00ee001907101f600848b4802500760042021c2ad000a404c010916900a2000474f82c10576459c8ae9327051211ec23c838705d100a632b802922e900ee18989db22d500a6001907101f600848b480110ab203c40dd865d05b245cc0f280230efa45ac9758312804b00840129168804300248b680110ab20082012c41f000a404c008855901e206ec000811b0efa201c0f0818901f23b3a008d16f22e20044537800320e245c47ba803b01d201ac394879125be00248b6801122d6124c0308079000a404c01490a901f606dc09d87f9004a07340e990dd22ce0da41fd4029a2e20014809801122d6000c8388f75007603a4035872903a200940da804c804b01ec004916d09260e943f6840900c201e400087f9055a03742548180800b000c0029070804301547ba4011801245b403c800320e2245c8b48049073e03c424584650022107c21c8f7522e60154521942f0aae1ca42ca87910fc644e4036865d21ba45841ec80fd036a0fec53b899d049a4572008c02102c2245c8b484f70dfe1b0c7ba842f0a7900260019071221a0024809800583220012004c045221a00248b88559091e03c4231804300490026004916b221a000c83887971202107c86e8f750286140c9354009a21a0114231800320e200248b48e9d0052437403a80fd036a062c02d808300b200440408001055a03740e9916705720acc8b08289157e098a041c00320e2443401490dd031606d407e807500b20044022847508c600248b4808100023a746df81ab06ae016c15680dd03a6459c16082b9244e45d202dc421091a0e7403080f100921fe43f892c70e9a1f9c97b812107ae04f4107899e80530164022847708ea45bc74f8029033e1b7c2af822c80530044000808100b2073406e85191b8a234c00d80a506ea00a202cc045001245a4210848d221a03c423191710ab2009625f80251ee90046022800922d21084246910d01e2118c00190710942115c8b88083037615640f084bf0312062c40190dd00223d748544045a21a00248b4800320e20004078804501b212242509171010606ec2ac81e10312062c05390dd1eea006c52181830e52140c0ea4045808a44340019071008601648b5923723ce140c86e81431ee901667ba848d001245a41ce80610086011429a910d01e2000c8388049088e3a745218b190e521fb43c881fb0d3a01642ab822d21ba01d407e81b503161d3c0b583fb0e16483c26482f30af24a2202cc00922d2290c397877f091a0184022910d01e2020400190710002016406e82ad00b6437428c845e80b701d40da818b11c5011688680f1001245a4001907122e2123c0dd8559010607840c590dd1eea10bc521872900b601148b5405b8012016c8b44083801204048b44043801245a420f84210f2e45aa020c50308c1002600190710012404c020800480130eb4239805107e201440008473014e010c9f3852b0011010e8b79179087645cc25180ee801345bc8bc843b000211cc9b98b1d0012014405393e702ee000c12c404183224432002c00320e2001407d90a901fa0132002d16f01ce000c83880411eea00148b6931124f100167ba808d01ce000c8388041010603cc8b58a6f000a1ca439587912572048c886800320e20104029846b011a0efc069804322e2155c116914f01aa4372046c08d22d103ce21a879681a7000c83881910ab2010a022c0110c41008602283ab00424a9c1b6925a817b118c23383eb00a2404a010cf7501da000c838803b083e10dc21a806b22e61cbc3bf80bd0042000432e865322c208d48ba40bd8aae158c02cc00320e207440e690a9221a43740c583ec808b155c001907122d245bc02c81b31eea290c07680550e5e45b43bf8797087201142479171039a443486e818b03c101168b98f7514861ccc404855700aa45b4444865d08c64584022923680b7290c02a873322da20244448463210d01668b791690aae000c8388001221a03c47ba805b14860154394872f22da4b7c3bf8081093e1e5c06e84ef09e210e41569173029242a443783ed03164374480917100d2196430e88ea80ab290c9b787e0809b46ec86e40458a4e4cda001d16f000604c4022810b009a45a402a83ab06d6313429686390e29013608581311eea016424581c6808b000c00080bd056e) (q (ReplayFast.packedGroup 6 0x1a4414ac27f0dbd0a06140835d05290a0600b828112660abc14a870500e601dc1ab82ad056a0a6450e8a1905661a9407786c1145217c41e683bc853331a429a870500e601dc4a587c70f92206c05f8337053229045228a35147650b40778966853301cc03b8298856b01d403c898b12fe252c3e588272056310c4c942b386ae2864511807500e6259c3688401207a067c88342af89e60a54156c35712a20ab44da89770d1a01cc03b81430c624882156c07300ee230c45888bd0533252c3e48283817e050a00bc01712e2081427988d1040a13cc14188a906b60a5613f874485070a0c3b89283101e2b8c08e8eec850701d403990bf15c5005e00b828312e20a5414c88d115c601e403a902b10521f3488a87070d2204744a588bd1152178c25c88ca8533236c14ac20500ea01cc18e84f5052a274c54b8a5114fe130c6208a2512961f1c3e5880f0eea45ec42690bf156229a45b18914852b081427a831d0e0e0a5418e8707040a13d414388290f9a252c6208298852b0a1c411881b101e27344dd89c7099214dc8bd942d052a276214cc2871046206c4078a1d14462864262853722f650b451482958d86259a143c07500f240ac9088a7a8507005c5608aad153a132403a80790a1a2e7c41487cd12962f24620831d11bd005e03a80730506278c00b8a3112961f2c3ba8287124e42fc549428793c6005c518894b0f92213c1438ac922aa2b52143c35b0e061a4c13140178e060d4c1b785c115520a1c4938179033644c445f834d0dee16cc00b428793c601d40398a93023a412485f428392660a0c477827f00ea01cc14a88af0532252c50e811d217e4a44143429980ea01cc3e58775217e254214ac6a300ea01e46209389218e0c74288850f025e234408e9058850f0c746208a1d2536288a141c6910e060d6c131c27f28190986294841483c307845cf40fb81f62e7a12fc30b1115096601a87d913d5095e3098b2484a349b44ad923517c5093e5688c25022a49b2126c7eb0e2d08ee0fb894c8427084c39642358d221a8c3e14213894a0ea4303887e840b4b740fdc31d00b507d65dc90f083df500c46b41e58972302a0f1c38f1ea22e920f0d2ff1791077e2e8872d21ed07765f08b4303b630b20ecc2c90eb507563028978838f051c02c41c5a3de2f220dcc35d0db2460a0d1c6a50b55020e347829d12261b2416b820b0f9a2c3c151405b80b62bdc0418aed0c662bbc220914f15e6310c0d141b780b606e457b408380b62bdc0418ad915ca2bbc0db862715f506e663f8afc81072b8c02d8af715f6189c0dc8083013e244c57341b980b62bdc57d857105060e3c2ad8afc836b14bc500405b95e2016c57e8699193e2bea02dc1b500b6058e2778ce880b7016c5768091896e016202dc1b50c720824048805b15f102460da8c4315e6082402c86390a5a16e44c18aef15e217ec20086930a8a1a8c3828ae301222ba411d8ae10c8e43842c6883315cd0246579835b1532024456c858d15ce06140b19056836b068c0dc8115036a2bd4577868d002a21ac4278b271ebe06ee25d805883732b640dc862515f506e65778ae5036f289c57141b58c5e18c4576811515c1068e5888af483334f849f641978cee23c20c5c69b08d9014e01c8052830701fc16141818d32411a0bbc57f150505be1ae904e82d7072c24c41658db617e20a7c73d11a5052620f835e828b1c245fb41438c62436209dc11d098a058c4438383063104e6279831a824718c4300408f80b212ec60540598a7a04ec5f6812300b22f445b1814280b304ec5f6812300b214c40a1405986f604e437f8b9500b22f04347812314022dec0478631141a2eaa09dcaeb0246209409c405997562fcc09c869102461bfc09d8be5172a14f45f4805917e215d40a28c4317d6162465841458a7a2e5409c805917e22fcc2ba8be90d420bc434881230dfe04ec5f2868f17da005417c8be717d614ec2f384c302c9050e25c8be482770d5c25a837f17dd048e09d8b95166e050c6208122828704ec09c831d15d504ee5f38b9517560bc409d8bed166e2f442a0865b070904ee5ca8c4317d62fa42648b371756207429e813900b22fc45d587af0d3e15d45f9413997ea091c098c53d17ea2e54098811510822cda098cbf516f60e3c3188e7d17e9048e5e08be909622f9a02cc6030d4a01643ff863917ca048c25c8bec8247048457540598c060b4c4ff8059254904862ce832e82370bec4ea41178aea078a086cba504f621aa085c2e5236d021e1ee893a810b1124314816318960c6497f81b90f6a1ebc3db884f25164c143ba921f0a16428c0cb866b099e13441278251010e021430d849d258d04063499424811f023c5e840fd8c760aa207dc3c51ac903e62528a9481e70b4c3ff40ef8c060f7a074c2cb25560a8a073c11d0e950356178825e81a72c142d840bd89e221d2053c5810b6902965c78b7504262eda046c90f1d15020e0e28af680db1a4c4f2406b8afe16bc78185a880d301a41f1862d197635346ab8f1b1e2a3e745ac4069804e344403486250c5a1fca034c3e306b21a6c051830f02320e3c1438d1080c3324c1e1405b8ffe180c4ff82d280b318ec026ca9b0ffe16a402b9366808b011402183e31cf901262968246808b010c5e185fd176e18c4974404385ca256c110890f0642451201dc40d02dd) (ReplayFast.packedGroup 6 0x17c116808480bf1a9c2bf86d9050616c43818185161605dc02f86f707122332141c693130908b611682a882ef108c02c4085968a39f4358935305261ae2010c177004202120bbc63b06b219e492f8683037e1c0c33f8685040a2b140bb8479161a0aa20bbd27114b20bfa042c6831279008638182830ea6168ca0781770d061c0c31d81bf05061d4c620832505fa19fc9c486850cf22c2c01080850c920d6455c925f112607442a7828d0bd22972146c531050f091c54542838c761a0c0df86850cf22c2c01080850c920d640bb8ab924be19fc151806505c2224c4a988ad11f607442a781a514ba0c92042c35915721c0c341867f0dee17bc7c085a306e612945ee401380260212140c9ad179109fe0aa8afc84f315341c642698ac229aa131c60d032a183a130c345030d08fe36186cd0ffd08f60e581cd2061051e35f814682431a8c2a78563063e1afc090422d8eb22934134410b845a308411e86ff033e107c57984f301de166460a823f16a2308c200810a847f2ecc5ce86ff036a2cec6048a1709d908f6351859d15e508b6604834f033d074e1028b16839318ac17982ec838b1a8c391419f833e009c0e48b9d048e2d8c0e241c9808e30820cfc19f184d071659d90ab1811067e5ce80590dfe067c44e8ce9034617c46048c211766308c31682f1092e2e0c05d838517f6156c59d41a1840a067e27a805a832b13d4102417d84de09e489f416d93ce0f94308416b8c1a18442d6843c81fb18344ca861081a31a3c44288272682057c1a58bce816b2ef45d38b45144e304a056c92f16de19a203cc1c5173d01de130824680eb12e4617407388aa2e9a038d38912560d4c4e8406586b203f200bc6db08f626fc1fc81b08027004c00b869b0d32280a00bc0130d5e21cc4b586250666004e00980171285004e009892d00e601dc03282830ee5019605a807500e6254485f8932802701c40328013002e01d403c8073015a274c4da88f9173e271c26281db032902b6056807100ca005c0688a7f181628ec143881f2085034603a8073217e41ec3b88a09250613b2056c68f00ca004c03a8079122a24348158823104e4a0c0b5888480e301d403c80710ee21db4941928b01a20194009891513a629fc08e93ed141101c6032801300ea01cc03880ad122a274c85f8a7e80e3004c00b807500e6240c03889b4815b004c477807500f202b4068d02b0a1a132453d40ad92a220a43e6928b04fe25c4348807500e601dc34690bf1352484c4d783550a8a23d44e0406580ca25c40098017188623e44da8b9f2086076c3ba87df21660342032c01700ea01cc05a816d00ca28ec85f811d0fe9019605a806504fe25c437f816d015a1a4403a80792086076c3b8877525061f7c276838106c240c450e90e10a22143c86a4065988605b405a807500e605f43db877500c905f662184ed181505b66218a0b016a005c4f689fd208604743b8880f2536280a05ac01311dd02b600980ad11f21a3c4a587cd016a1b220b5c8ff21be2444105880f098618d4939856d0b220efc0df8918816b004c3128922815b02b403a807318862e7c05a8c0a815b02b44b8807500ee410c3b69305066a0d84068d0430eee20f405bc8a1206102b6009801700ea01cc0568902816b2d944a540ad936a252c3e5877500e342fc51d4065a17e302a009c971002e0a0400980650029004e0328691031202b405b80b500ea01dc35186ff01a2506c0b58013045243b45bf90cd08c2140c2ac85430fae05b2009c16b01a2506c03286a30d2201d403b817d033e2a448738b7f0c8201d403b8e6f039201c40d0855313e6026486680dd0c9608fc16489670026436c87190e906fa170c5558a46834327c465b9248833f01d403b816b00ca03440be81c90de643bc0e9941b0d4601c42aa852b033e0eec04c80dd058e195c871419f928e1a44343807700ea43bc65b82d121b61d244b380130b8a43a20bec6ff0d4608a20b5c0d1045a40c462d81cb06f1034603286ff0d4601d403c807701a208a487540d180ca034437f8691033e068414a40d18dfe1a8c03c807300ee08a480e406580f201cc03b806501a208f40be816b203a26048188c5b15fe00bc134416ba83605f406880650d22098c0e486a30ab640c40b586b684c705f411e80d1133243da0bec23d01a2019403a807300ee05f40e681d313023fec4cc8a9082fb034411e806514a61a8c3488981252a47a41fe802f0d0e1554039807900ee407406d84a9094a11c40be8966847b1164068942900ca01cc068807900ee40744c08345165105f63ce823d202d03461ae86910dfe098a032c35d0d221bfc13180650146034403a8077051a05f45348a25127e274a0bec07500f205f4815428d80ea01dc5318a1d127e271a0bec68b104e05f48fb89c082fb20a43e688270d16252c8fb8a1a81a3019403a807901a228a455889d912961f2c413902b150d0346032829901460f9c37f86a300ea01e403b9429059a43aa032c6ff0532028c348807100ea01e403b8065285243ac739828d01a205dc4b3831714e212e455d40d180e21a4414c86ff00ca028c03a807900ee1c741578ab10cc22b1a032c097013a0d74295817d01a201941488551069a0dd406e42af81461a2c03a807900ee1c744418eff25162a348158ab285331bfc14c42ad8112016214cc1a106ba))))) (q (q (q (ReplayFast.packedGroup 6 0x1a8c9a58c1d0cfe0cac0cd8357184e14dc03b832112b60b9406886f1235501de19586a32696307433f836f01a1017e02f863b00e2019435186a71872273c33d8c1d098601da043c6a318750216178885510a6164c4734077984a21944419105250620d41df85b50416437c6b48a211a8901c6032805f0d461a9c61c89cf00e2307493684c313ba2d1400a8b6304a2220c0b985750d3e2ef2038c05f022a1a8c034cc3b0c4a02d2032c6a31825017e02f86a31869017e3518bbd05e218b435186a71872273c60e8c130986242461d4049828e0222014ca1f00b100860028069005201240804005813600141b8802900424cd41c4807106b2017c0328119030e055402d406580d2017c5b1838f0d6221cc40687b100e201dc0f084b90976067c4d58d6d25fe338a02fc0690052040403b853308c6001404d870300420e3c038820b010e06141b8933507120dcc13586a900be13dc20f8f5f07c2067c4d880cb031e02a202fc761205a43ec7d390bb223e038445b8862804301a401480710136021c3818077048e2d8c0c28021111a26c431d86a92052107c0cf838f0d6221cc406805f023226ac73e888b1e3a205c68c405f80d200a41c78005010e01c404d83730c760d6455c889301f21c0c03b824716c6061401086a9205210f435888710f7621e439088730f6222341c489b109f60b5c1b08155026e017c327812c80bf197c445862503162d6c6238d1c804301a41238b6300520b84080807712a60f84032805f004202142c18b14813700140388069005204041ac863b0136091c3b182ab08f209a204dc0ad00520d64034821b0c7606f40028071020201dc53582a70142217c04d8532814300a41ac80690c76001403880ad01d2021c07c80a1071e082c4d886b110e61ec4065838f151e437c497883e81970e3c35888730f6203fa056c6a900d21c0c014835907320c9410e821b0416001431d80e9037a0dcc1b8808700e2040403b837b16c629ac15384ad034a037407c80a1015a05440b5844302920162056c18902ae0e3c358887310421aa44d884f7083e067c583892f015a2e7a050c6491edd0016014870306b20e5403486a90196001427b83e1048d001635480690e0600a4080808700ee088c19281530df20a542aa81d100e2158407e8247037e02842c0800481fb01a40148703071e1ac443c872110e61ec43548101010e01dc111832502a61be414a8555039a0b7c16b86f70c8201c4349820b266a069c03c84bb0972197c31280fd16fe21f207ec2950c76257449d83111b4d032e01482df010e1c0c37b86f9052a01c403481010d2601dc35485550446032c0e8832502ae03f43c78123048e2d8c1f0847900be1932091c6930b4e1cfc55340fd810e01dc38186a900d200a40808223064a1be414a855503a2055c08c82d70dee1904038863b0d260e3c0e786b1111a24ec439820b12621ec412f81ff112a144a054c47f088e03f2043c069005201c4043838f0d6221cc3d880a881ff097c73e40a98cf61a9c04282d704160a340548ba523de2f3207ec6ab10e61ec403c8181193e2daa043c6a70d52021c30880fd0dde17b207ec70313f600a2043c02906b21c0c1ca8077083e067c03480290cf61a9c042820b00e20dec1c786b110e61ec4410808703122d8c03c80ad23de2c1a056cba517360a4448e81f319c5021e1c78a8f00d200a433d80870dde0e3c35888730f6201c43538085041601e403b86f1083e067c1ac863b054e09dc34a8101015a47bc8de847510be12ac1fa87d102ee2d7a043c069005219ec353808500e201dc3a192ca80e301a401480710cfe19ec3538929010a0a145ec40858d52091c07e89e680e301a4014836f0e060d6431d8077271224ac0388a0f24c6503c0e6868312ba0d340428183045e021c4d9402980d2091c5b1814f00522654098838f151e048c73e862501fd00a6034857f048e2d8c014817a829f082c014870303c500a6034824716c600a2098c6a9026100a6014870306de1bdc9c4869306a601dc0a782268053091c01480690c722d8c353867b0d520acc13385af0b6a184439d923d064a1522133c2b504161a5464f829904cd0ad6353806907c219ec354861114bd0ace29687030de2159a014c695025a19ec03482991902082c4ca8028855f25bc42b81cd0ce61be214ac6f909521bda13ac3af0909099e1c784171775057644982e102b901a61c78e7d00d21c720aec54f115901de1238077008e0574034812c840f217c37b4077848e310c354807709ee1a4c3818529082a2d8c31c8f5f153205ee1c78e7d0d72222c855817a80ef01dc103417b84ce05ec5b0862b1691099e5d2862b168d05ee179817b0c562d0a0bdc0ff169a2d2c0bd8b4e80ef17c43498077098e39f2103c38f040e1a4c03b4207852a1a4c381826706a60dbc54c82270a2223b437d820713f1099e14a82af048e16dca27833f22b614a44c18323240a099c8d2887b04ea15cc51584010c4a325a014c029097628aa157c7030416078e0f18299911641fc2e542958c72091a0f1c12d0d12199434a86990d3632d40f18d1b0392315a149c69d14f10a465cd853717390a365d191ef1795066608e819885071a3c18b41c58dfe0712116d2930cde10c20bbca4f193e37a2042cc71048d017e353857f0db216d41df85b10be21ffc36e8b0b0d26) (ReplayFast.packedGroup 6 0x38b421980590be216e43298ec30bc23ae421f844300aa03b400080531d121e1c395873700ce391c01e8ea50bb23af2033c72f0efe1a44192800102a6054472d8e791cc620640c884b907d90156000865d1d69014e02b88aa80973a5c0008ec10d261b5c34886d30556394c487824708c631ba019c0331c62012c713404393aa0882015cc3518260f3c60240039bf22ef2000c00300560004349869109fa38f2015c00100861e5c36a86d300a600ac38a405380060004021879700b21a4c34883e9085a13dc2ab84fd1dc2015476b404380022db40008059192a000401dc43300b100ce01f803d1d1900ae1a8847c80072db4000c001003201fc015807b1cce4e32000c003000217c401086930dae1a443698c13174e30d460e8c3b00d2130c58f8751171a30140518124800300cc000805b00061a4c13140338076000c000805b0daa1b5c36586910da600cc02180f505c204145958487048e0232021c05b0076022401986d700021b2c1c980030b72010c3b38489082604143488b2b1cf638bc7628ec701e22c62021c6d70d960e4c33a867302b610e408f86f31cf638bc7638e6512b23b2a01dc021008600ec029404380020e2400186730d96174437b403b8cea19cc2f78641000617c416b862d00ce197a019c6d50d9613c405e85648003000416286910d261b5c369804527620492000c2d7083e016c01986d51372000c01d93b10d221a4c30685b905d6037c022826b00421a44190846f00023a2c724823311022f8c6098ba70a8230ba01dc0210d2217c4349820b15a200843488693007630d2019c2c90ce619d499b805b00061a4c348860d023e0c8479a4003806602b40018691064900ce3488afd0007107c0218021000603d421f80330d2619d433986d70d221b4c1e880a1024a17ac4834033877e03d406480c50d261a4417080a902d2243c0428e271c8a3a3c60989070f0612342dc87290fda102420584cb2209000e04380210086107c33a86730dae1b2c00180851db609ac065889300ea16e42f5899b059600cc0f48eb110be1be42a98ed3039a118473a8ee104a61e7c44c40cb8042021416f8043019609043248a6c819700840218edb0daa19d433986cb0d2217ac7548c390b8a0a544dc8ee90de63b9c617400380861a4c348890714da192402186910d26241c33986750bd6021c01080032346304c20f86d50cf21b5c365889326360b2c90c88fb10be28fc37c8553003a067c5e781cd0276032c856827d0a9502b61c78ecc80a71a443498c348087008402180530ce603e2029c04300a6000c16f841f0daa1a4c33986790dae1b2c34880dd00ea104405691a3182623ec42f88ad147e07342a98bcf033e04ec06582af059e42b41f8844481971a445a240ad81ba06cc1bd86730d96217c45686f71da607440e688a31cd639d47548167057a0e5a03ac6730d96073c10340038d2619d4339869126ea4e4c17380850006241a029c41f0d261a4406280c901ea0b84054890f010a389c73b8e45120e10440299087015a119c74940539c8a1e0c39587370da6118c1888053103206240c68e571cda041c2f44043883e1a4c34886d30f1a021c07a876b00ea421c1d9846306220efc7818043019609ac71e86c71ca5032e348869300862b448d18c1304d6039c3a040758daa1b4c24180ad0d2201d2056c6911809021e3c693370ce61b2c04380dc81531a4c868889304410236349869104420232050c69106421a4c1108e8b0137008448740898ce61b2c043c2c705921bda042c6930d222e2a038ce3d00b232549ce842f1dad01963938d2510c10186a198b9e80bf0914321851a804b008461d400b973e41045e440098ade0a4a002c6a300420024353860d0d46008457e8005001613c435383db0ad1002e0028061004a044429686a700420024351800b0c1614f461c87010ace0584487822103823072012c021001214f403286a30d4e30e403880051886265c02f8695184a030c04280250bee2ad417883010a72356a042cd6701aa3832032c6a300c700845d34061804200240028c430d46265c3538c390e02273c34a867315a2018c65f8d131a122e94668887700c2218462780850a5a18f48708064810b322c0eb8cec80c700845688c3900e2018c0958d6680c700845688c3900e2018c03bc2f127e5018e2f98c4300422eec6b08d2b0c86218404489c50b3e317c6a283bf106a0f1a012cc4300420f342fb84df0bba202c34f8bba80131a8c0048077010e2e9c312800510021a8c62189970d4e30e4380802518be06d41aa85f51ed6347a012c575139e1a54178869f10ce1f943d7884b109e239c22386e9004a32640318c78804b23dc1aa8073004901de00480050d46017c3808c2500ee2eec5d28cab05e206d41c28b7080ef1a8c0028c43132e1a9c61c89cf0d2a2e9c2ba8c43010a310c6b080891a8900263518ba7000a310c35186a71872273c33d80771776358432180891a8a20040048d2b10c217c42fd89a51a75002635186a7187215d45b1835316ba002468f40898c86045c41a88f480ef0bc435186a7187200146218997139e13a461d405f8d46009e60980218042009a002c05f000a009a038c56f0aea3872032c2f51981017e3518ba70d4630bc03286a30d4e30e44e7807100be30749a584c313ba2d1403b8bcf11060a4c2ba8c3a80ef)) (q (ReplayFast.packedGroup 6 0xc491f8110809300b42cc8e5f009500b602c88510e0a25ec0ff9271106e26f40a5842302ae2b6c56e825515bd006601781d9003208141754019805e1a8c277805900321b6436e852d0aba43dc01684a70f1a012414b80ff14b22852016c6d90dba2ae40ec86a3115a4cdc06e401980321c142a68566803313bc02c81d900ba0064016925b00ea0fac0244075815a0baa02ec1d90d4603740ae9336805f1a8c382802f0542042c02e85671886153c13c405d81ee00be08f92dd040a048c36c86dd05460534090802f025615342b1402f823e081496e812302421b6429686dd054614bc0928c43018e025403a80f100ba3d740a5802f021e0ce202ec1230db21b74296852f0546047c092820525ba227404a807500b903c644e92dd040a03c402e40758ac6081496e8121113a1a8c30a923f02120ea403a40f1840a4b74090889d0d461c143e9823500eb040c02c807501e104ae06e866715790496382871f01de0fa4025c71f00b20db444e86a303fe17442e685d71522065c2d1804a8247214408fc4f300b504460a5805c82171b645ab41058b3248fc0ef41038c12081421e84c1029617a402e4101988600da000c00104e903fe0008a2c81fb000430b40f180020a92076c00103f903a6000893081cf000442340e18002292a06fc00118c10356000925481a300040c940cb8002059205ec00113dd02b60008414815300042f140a1800212ba04dc0010bbd0236000832c80df00040374089800223ca043c0010f1d021600088d880ff000442b40758002040a038c00114f901a6000824880cf000414f40558002497a029c0010dbd012e0008686808f14a401b4045840a0c7a021c5fb00b100de0108c27021600da01fc3cd00b100de60f8037037500f61a78058806f107c0cf4033888611142cd840f07e100762538ede800300cc00086930d2200fc2dc8037003a38b47568e9b01da216c967872926c2107c25e86131d81007601b803f0066012c02180ed008a016432e86d300021b5c349822113aa07a400e82a7128a227c2dc93610e524b3c544803c808b1a4c348841f0c262982021c0370da6000436b8693009608844ea81e9054e1a4401f85b9006638ac32e8657151238f471f87930c2617443fb841f00a900f620f8ea90b7200f47508a430e521fb409e8ea30ba2195c755403d8d261efc2ec87fb1d463a9c051938102661fdc72c8733131100de01e934f03f23a0402b80370d260884135803f00661a4402180451c3e38c432e86570e2e11a471e8e3f0b7a174471a40458b72197432b80451dae3a8476c857d0ba23b52022c5b914861ca439587ed0e6e04f438b8e531caa17447264043800238b47238eb70352290a01ec03f0066000434986750ce61a440258e2d1d123a6c01e85eb008a3b0413584fd097a08642ca80431d6d00f6000804b1d1200cc74d81eb1c5a00f40768691007e16e434985f10c26011c20f826b080a08cc10c87290e5618b43f692cf0f0a08c49fd82171546172417885d118263ae471b813d10d21a8426183a71569012e3488033007e16e400086930dae1b4c029804b1c56197432b8aa11c7a38fc3c98613008e17443fb841f0556015671a8899027a22ca025c03f0d2200cc02985b900021a4c36b86d301da012c32e86571d523aac30980470ba2107c1558ea3080a1ca43f69381027a3a9c2ec8ea0809700fc3488053007a16e43498aa10f164b3c39b8729064e107c25e80870c26012c52183511dad014e2dc80331c4e3a1c2be865d0cae3a3c74b85d11d31011e01f85b90d261a44309841f0be200cc00083e3008e38b47448e9b01da08cc202890f0d361ca428992cf27f5011e2dc8657008e389c7438e990afa174474740478d261a4404d404580fe197434886930002026c7444043886a3afa01fc03300021a4c348860d120e38f47608ea901da0ac432b865b1dd201c420f803f0ebe3b840218e97080a1cc41e887ad06f60b741358a570109010e3498221269e09ac7298783268a268201fc6910d26241c30680ed1d6200fc0f880430416008461c8c35159e21243dc8691174e000476083d106f647bc20e4043807e000434986d70d221b4c74b82a30432243c02380448067000434986d70d221b4c11580330c1a241c1218ec1007e010c74b82a3121e2e245c386570b7d010e00086930dae1b4c0fb8042807f1a4c135822100023b0474b826d1d6100ce033805500a601540348087007e019c03a8032810f1a4c348841f0c26325203ac0750ba601fe010808480eb016433a86730bca10ec32b8ee480671a4c034803f0442019c02a80750ba600ca03acc95087e0162019c0330b721a4c33a86730d221794309841f0cae3b740438ed880d3019c02a85d70bc2195c774403f80ce015401f80539c7a174c32b8e3e807f019c02a803f1db6174c32b8edc807f019c02a85b900021b5c369803f0ba6325402c843f00a60aac74b85d9007a0c9c0348ee0807f019c2dc86930cea19cc34885e50c26107c03a807f1db200fc043c13d0fee1ccc193407f8cae019a03ac0010dae1b4c02982ab0bb2195c74c8ee3007a0c9c034d39f2701019e00080551d82175c75c80671d120004716803d1d7210a402c80ed0b7201a421d8eb70faa04f2034c0011d7d019e00086930d22014c455823b04423adc01b8e4704d6093202ac0010cba) (q (ReplayFast.packedGroup 6 0x5340bc8007011101b603e86fc80cf01fc4b780b102ea01b4033409d80ea027440a83570a62028c31e825d120a25bc4fb83470eba0014000409d80ea096c1228905004a018c001815706ae01f4044817902e60d2c34282ef0cfe00dc0c386f70302060c22386cd01ba3e8404b8853055606bc94183028113055c2b886270d16001409e86fd0a6a2194917812b1866048203ec00302ae0094313857100ea0914320868b20c101d60018157004a15c43138357069a0d240af81790cfe01d42d2807d0d9a046a03ec6f90dee14d43208585028204b203ac357069219fc1a6817902be000c0ab80250ae201d4366863d0df21bdc29a86410b0a038a03ac35701a20d2433f8685069a05e40b8813f000601d419093b1126e0224058885902a101d606d82c908061bf202ac4490d1e219444288832506209c41a861b244a19ac3368245243e0c140af820b069a4cf449b40038c76000c02a8173000a03d49c440078c821a3c28d80248007000c1ab80cb01ea01f431d8063004a001c06480d90f1a0a8c1558245013a01d4141814c80eb045431d86a7111a192c4479367140d001e00183570c7601d400382aa80eb18ec06580f50006030408a835700fa034404e809701ba05c41bb87a9014e0f74143400786ae18ec00180cb01ea030449b825d022a01f4068806300ea0b5c00380c702260d841a580cd02ea19ec353816c82271a3c0ac829d01bf12e409840cd822a18ec37c86fd0162073c446888f01bd031e003825d00060d5c06580f500fa1a0c17e8341068e05b44f082e281830d5c06880c70a7e0dd4151816b059219fc37e40038416018c03a800280fb18ec03e80c1019a06f484a82ea81eb0d5c31d80f5077e14d406880630d1e009408a80750226453c0964113a4ea079207ac02501ea04541ab863b01a2018c03a82871276044c0a640cb80c6009408a807506ae05e40b9849b019606040c186eb0dce1b8c482834d0696091412d868505de1a0c06e8187012e111c8438789035e281c0df8119029a082c18485751585032e0b9817906ae02f4038803701021a041dc80ca8227190c464811681eb045407140cb8c76096455389c90b6902f60bc8173031102e622480e2810b001437b403180620214049807380e6042a049c4f3040902162c680318e1214bc2b3801902322c840cd80990e1203d405c80930192031c297835b0356073401c80bd035228cc080800517b21bcc0c580ff01d20ff404280310226032c2cb819083530d6c38481191642066c07a89408337066c0d1418d894206320cdc039035106460c8819a835315344a441a380721c241ad839505ce068c05e419b8c7e00942d086c50f8a066c49041a3800a255a006c39900a603d414d800c8323010c27e857f0299056e0ad819700b23d820adcf59007644ba072c0e50322056a0cfc5690121016621380588337109402c4197885201620c9c42f00b106462158058831f140c26b418d8a06117a0c5c503252900de28f80368313148401b41878a4600da0c2c525006d060e2a980368303154401b417d8a3200da0bdc511006d05e60bc803682ef134c01b41738a5600da0b5c35503a9003e00781ee82d3006422c413f86ae04fa035c6bf00d503ee345899e804303ec0108b9e82cf0f14095415b82b6059c80d826d2041059e0be827282cb17fc02c4163838a0fa20aec1c90159056e89f900f04de451a0acd235023d04fe17e813e82370d5408d40338a9600ca015c15700560832010c0211471055e0108c34800700840014151804209fa05ac021016901ce010807281f7008407d414f80422c220a6c0211871052e01089748293008456b41478042256a09ec02113bd04ee01089a2827300846ad4137804235ca099c0211a0104c60108d98825b00846e6412b80423512092c0211905048e0108cec824300846e8411f804235fa088c0211bb5043e0108a74821700845a2410980422da2082c02116a5040e0108cd081ef00846a840f1804230ba077c021194503b60108c6c81cf00845e740e380423012062c0211931030e0108c1c815f008462740ad80422e32055c02116a9027e0108be2812b00845de408b8042027c9798c3480ef024c8d840758042093a038c57b006d01b60948a8080cf14c40ba896480bb039c01b405787920162025c4ef040900e602d81390096015c19d80390042030a01cc05700960cec1f48709027214bc2ab826b03120dec27e8613225202bc038877d0ef64c2c39b805d2072038c04580391f750176033829b1f76454c10091b280af14bc036404b8a5e28ca015c247005501261b788c0808b505c01b402d8d1e220a011d1d323a2141487a401d810e0fba00cc11f004600740e992dd040a00643828045104a04844bd80ab0059011696e889d03a6008c1028121104a08240814023803a227401183ab00ae43da00ed2dd003a011200fc4c90d3a01da00ed2dd040a1a8c382801d034600bc090882509fe00c400f814b02b1007644e92dd040a04842b18825005e015c018810516010066024811f00322274025894500ae007487b40578e0a084a025c70501de058c2cc4049823e00bc00c8057023e22742d6822518861a8c076402f83fe10f402c4019823e00bc00c80f505c2032406286a30e0a4b7444e892512f6214447e86dd055201240d1804b09fe040a025c89d25ba) (ReplayFast.packedGroup 6 0xe4c1638007001a06940aa8767002a1a8c07c81c6802b49c44eb40078002007400b801306b61c1c1cc8393002a04640938c4100360a2c81f819d000e29643ab400780020d6c383839900260a2c020801d07260b1c10281c70f42008c35a87dd000d006e000801d002e004c01c835b0e0e0e4c1b0802d055226fc0af8319050100560d881a702aa09840dc40138002007400b870706b60e649c9801507d2004c3528c4101d2071a009c01d002e0fa4009401580021c1c1ad83930732005c00e92b3006649c400d8c591c9e005448f401b8002005c00e809300360fac00a80010d46021a019c0010b1e00041ad870707324e4c00e80128047071c02491890045006e000801b0e0e0d6c1c9812913ae055200ec1a10001005e000870706b60e4c1cc82c70a6200cc00e804b032a161c054803703964e4c1738077013204d40838017031611fc0be83ca806f00041ad870707260e64163803316250076000803700021c1c1ad803307320dfc9c980930152099435180e9003a071a024c161038d0106000870700b900de102801909f100ce000870700fd00c6000801900e100b60168001032a2b8a016c00115c6024c038402b80320002013c165174100960fd80008043130c59c40138836071a007c0010d4a180c36189f50c31001e00086a500d2063c06a400385aa01e49ae84028003018c00780b50d1e000400380050e062d8c03f8157004a15c40ae80070006039a000c0130002042a009c063004e003c008c11d0459002e01f800a800700cc001400180220cac00180330001004604f80630d1e003c0738883260a009400880951ea602b2008c063000e0d8c04a400f8c4a0092003c0e30972001a005c165089d001e00380f1004a002c0ab8c6701c6040422488f510da4a2c320807a80171c040008037036a002c09180731ed5002e38081b50002009401b800b029a018c31d8961111e0242005c1010892000401b864311ce213c1f9886b0156198c2254007801603c401280370022003c092810108921a3c09e8007029d003e00881010e020094000824b0d1e00dc1f9883b0f461b8436480bf109e1f6c1b087b9001e489430f810f023e11341b2814304e20844448401182060404012812308920004195814b015e1c044e791410e4e0d84007400b801603c2007c6410c86012437b400b804a002c01280630002092c018810125fe080c3da8361109e07b40a681c30c824894071400b806204040008037015e049409d806725fe11243da87af0026213c94581050c3619ac283853518e5001e9168535033d000600080e701c600dc00580b518820c941b78353000600ac003400b801600dc0078003000e1b3401281010892018c04f80c30d1e00b491a84c9245e20d41b0853511ce0b8c0a6400f85ca002c01b83211d661b243dc806300820252005c2d717b2051a000c0e7004a00dc031868f00162f6416f80210002053451e867f00be24a2000c063000231045ec82e106de003c01b86a700da00441f986410c96213c0e681831182091491280728043018c3478037110a0f1440980f7253604e2005c00100c600dc005806f00020404010400b80160004031803700de0004010c4b90041002e00080630d1e009401b800b0c76055c037844900a901be01b807302cd01560f38701000a1bd409e828e80170d54012803700de002c22480630d1e0d54442882700f6190402a407b8e02001437a813d14b5002e005812a80f30a54201407786b62922011c023032627a203ac79708f9002e296800a80e704b408e810880e306ec5cf406d8e061bd432488ac80cf0404320806d0062019c0a68f8b038614d41b0802508920bcc101830704961ebc56580c480db040423186410e021a3c19580250892190c0a686a71f16070c114818d06c20b940a38973231e092c07640678c860092024c6a70299002e03180370016273c36487b9008301cc9f6400b801614c401bc62f01c5002e0138173006e273c0058636806f14c4071400b8a5e05cc298800b022214dc090400b8c5e1b3c29a80050df20d844e7852f02e61b6400186dd001600dc29b81311792020c5cf40378db2000c36e8133026e020c5eb400b8d921ee44419305006e14dc098800b00f203bc1369234806f04cc5eb80c505b60a72019c6cd0002022a015c709072a051403b81a2800f000400a400380020d5c06880148003001c1b780030c7a028c298807f0dca00ac0bc834506861694000878d00822812015c96f0007001c1b7803700660ddc1ba8361000600940318357005605e40b98181035a01ec42e4037800e00cc37586f106ee0dd400183570a5e15349ca80dd012e23740d6834301c200dc4db81b6806f14bc07e8256806729cc003836f06c20094031800306ae00ac0bc8173006e02f4038817701020b3c12c402b82ae038c06f84490c4e1a2c432886d108612e40a4829d0caa299a003c00718820c94381809b18822f640128039120a000c033889302e20124042828716fa19040a98129006617c4122802a80cf001414a40078006055c012862700ea091412e809d05160a24033800700da14d403e815f02f2050455b812c80fb0d5c03a809d05160a2412e80670006055c01285710c4e1a2c03e80b923a901f60b981ac800f01d4122825d013a0a2c144806706ae000c0ab80250c4e018c33f86a70696)))) (q (q (ReplayFast.packedGroup 5 0x4412013c023077e0084517888b118e2e6a010c023077e2d9c0109104801b01a402d805900be0014040803901d2023402282ef001a019c19e817b00a6188c015801500d60e14030400d80d2016c02c8005010200e407480451022496c1da8797005606140c385350db2003438e801500d6009c02b804f007e20b46eb402780b6020401c8005011a0bbc0348f0300b228bc013899080d700ac051406780de017c0028343013601f2024c0db01b20124039400d80d60032031c063001901660a9800c804710fc011403b80ce016401d8f1880cf3c840cb9092809b03940594043809a27fc04540398c921294038402f80be2fe403f8b80804700340178023055900d6048807a801f18940dd8c2c801b01dc033806d008600340158c0b173e2ed44af8029001e30a40b2803f03ea020c5c2400f8afe00e404c8639022a27fc056800f01a62b4c11c8034815b0264954800e80db010c0dd803700d9010e03b804300cf019c02d4043805600a4015800d03762e7c3478c2b0086020c056407b837631f2006c02b00ee01ec015800d002a00ac26181bb173e2ed40758b3c8163326c5c7407b80ce04bc2c6807b20bd02be0578bb722263062057c03f0c5a1d2a056c02b170a019401640ab8c4a029e01591050986003204ac05d175e2f1404a8a0c814706ec2c5409f878a2eb2027c03f00ae013a003c62f17f9000e00380028003001c0b1800080cb0194000409d8002001c0e2409b847a000204cc23f0001025e00387c0812b001c51b4093800e0772045c0f3000101ae0358000809b0134000408982d20002042c0070a020002041c55b000102062cc800080fb001c16a407b800e087a03cc007019d01de96e800080e729540004071a1ee0002037d031000101b63d0800080d32274000406789ea0002031c6bd0001017e37f800080bb001c5ea4055800e2f4a027c0071af5012e0038b348093001c1bc4041800e2f8201cc603000100de30380008067001c172402d800e2f6a012c6090001008e35f8000803f001c5bc401d800e2efa00dc00717ad00660038b92802b2ebc00a8b98802f000417881db21be1ecc3db8361107202da00ac007000200ac0098c0b180e07142f886090c0e3034178868f0d42303c316856f046e007c1078215182228443218aaf10da212c2e384cd09720cc2009c02b011d001e0128006801b06ec60b40078002001c0d081ba800f000400c8c41179200b40038c0b167a047462887b7102613742618c16800f0004003835b0e0e0e6400b804f001a00041ad80931635003600b801d0051001e000801d040a004c01c84f90002007400b801306b61c1c1cc82e102de) (ReplayFast.packedGroup 4 0x30b2003c02b173e020c0038df88043000401081bb006e00945d180fb1741008600b8021001a0004041801503760094011862d0cb6150459f40238106000a010c0010be206ec25c8025172e2ffc38e840c802f20440068001003e2dcc86f87b9002e320436440178002018c0068811003e00ac5c28b73002e2cb40548b77098e244a00fc5f100c9006e025807f00a900365c780010be200ac5da800d002700940dd400d97be2eda002c68f003e05fc86f4003802a1a3c36488d50f72437c0584001813a00ac0008003037630a2001c03d011d000601580130002001400181bb173e2cf40cc8bb4800b00ac01440038002017c01580050c724bcc02180490006035c326808480030054000804700360efc010801b007e003459f8ba1023a02ba010c63900ea008a00dc001008e017c00d80a1098e029a00dc00d0056001402480e902b602ac049400d803600841df800c804301a402d8059008a017c000807f0d72204404a400d80d2016c02c804500be000403f84630019006e002806900b60164022804901d2008a006c4c7220a130c00d802f1836025c5e3854717610006034805b00b2017c0158005001a008c0008a59004205cc0228a01010e03fc16680331d7601440268034804301a402d8023077e016400a8021004e19bc01d811d1116)) (q (ReplayFast.packedGroup 3 0x1ee40dd8bb509da2cf2004c025011d001e00a8007000200440318013001201fc006400991062ccc59f800b006e2d040048b38802721ac0008355001a020c31e8b3f168609ec00580371681003600085f1175a2ffc04f8c0305e2002c470803709b224246004007800217c400383cf11c202ec0058037186d001e01584b918510016015800100c601740028017000e12e401640078022006a002c02b005a000c000801300f1000e006800100c6000c003804b000a00ac01680191226007404484b900a9001600c862f00360012003c003000e005e3128040800f01740088018800700ac006801700422e7c00380030c4a) (q (ReplayFast.packedGroup 2 0xec45c883550219001e3168b990be2113a002c00300020064408801e800700040018005004a2a7a002c02b001e000e0028811000600042f88007002a002401b8025014a019444183c517122e1c4e284d90d59002601588110be206ec0328b84800f00ac0008007004a00a404180010056001c00480250d92) (ReplayFast.packedGroup 1 0x2000c0028b73000e2e840128030800f2e3c0158b9f17320064408862d000e00fc1e78037172e2e8c041863d165e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33389 : (runProg 6 (evenMask 217) (s33389,get4 s33389 0) p33389).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1.H1 := by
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
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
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
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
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
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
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
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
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
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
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
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z611 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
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
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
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
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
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
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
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
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1034 := (m.upC 20 0 [22, 16, 28] (by decide))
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
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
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
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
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
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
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
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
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
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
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
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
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
  have Z1766 := (m.upC 34 0 [35, 32, 38] (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1776 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1883 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2566 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2567 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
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
  have Z2616 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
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
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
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
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2881 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2882 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2890 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2894 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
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
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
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
  have Z3102 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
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
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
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
  have Z3417 := (m.bitC 9 3 (by decide))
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
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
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
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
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
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3899 := (m.poolC true [13] [2, 4] 1 0 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3911 := (m.poolC true [25] [2, 4] 1 0 (by decide))
  have Z3919 := (m.poolC true [28] [2, 4] 1 0 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3966 := (m.poolC true [59] [2, 4] 0 1 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3979 := (m.poolC true [11, 19] [4] 0 0 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4000 := (m.poolC true [11, 31] [4] 0 1 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4007 := (m.poolC true [11, 37] [4] 0 0 (by decide))
  have Z4008 := (m.poolC true [11, 37] [4] 0 1 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4016 := (m.poolC true [11, 42] [4] 0 1 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4050 := (m.poolC true [13, 19] [2] 1 0 (by decide))
  have Z4051 := (m.poolC true [13, 19] [4] 0 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4054 := (m.poolC true [13, 21] [2] 1 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4066 := (m.poolC true [13, 28] [2] 1 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4078 := (m.poolC true [13, 37] [2] 1 0 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4106 := (m.poolC true [13, 52] [2] 1 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4122 := (m.poolC true [19, 21] [2] 1 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4134 := (m.poolC true [19, 28] [2] 1 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4147 := (m.poolC true [19, 37] [4] 0 0 (by decide))
  have Z4148 := (m.poolC true [19, 37] [4] 0 1 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4152 := (m.poolC true [19, 41] [4] 0 1 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4156 := (m.poolC true [19, 42] [4] 0 1 (by decide))
  have Z4158 := (m.poolC true [19, 44] [2] 1 0 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4164 := (m.poolC true [19, 47] [4] 0 1 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4175 := (m.poolC true [19, 52] [4] 0 0 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4190 := (m.poolC true [21, 25] [2] 1 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4194 := (m.poolC true [21, 26] [2] 1 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4245 := (m.poolC true [21, 59] [2] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [2] 1 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4270 := (m.poolC true [25, 37] [2] 1 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4281 := (m.poolC true [25, 44] [2] 0 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4305 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [2] 1 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4321 := (m.poolC true [26, 35] [2] 0 0 (by decide))
  have Z4323 := (m.poolC true [26, 35] [4] 0 0 (by decide))
  have Z4325 := (m.poolC true [26, 37] [2] 0 0 (by decide))
  have Z4326 := (m.poolC true [26, 37] [2] 1 0 (by decide))
  have Z4327 := (m.poolC true [26, 37] [4] 0 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4335 := (m.poolC true [26, 42] [4] 0 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4406 := (m.poolC true [28, 52] [2] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4483 := (m.poolC true [35, 44] [4] 0 0 (by decide))
  have Z4489 := (m.poolC true [35, 49] [2] 0 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4505 := (m.poolC true [35, 59] [2] 0 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4507 := (m.poolC true [35, 59] [4] 0 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4520 := (m.poolC true [37, 42] [4] 0 1 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4537 := (m.poolC true [37, 52] [2] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4545 := (m.poolC true [37, 59] [2] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4561 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4572 := (m.poolC true [41, 50] [4] 0 1 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [2] 1 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4665 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4701 := (m.poolC true [50, 59] [2] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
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
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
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
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5961 := (m.poolC false [3, 10] [57] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5977 := (m.poolC false [3, 18] [57] 0 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6001 := (m.poolC false [3, 34] [57] 0 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6005 := (m.poolC false [3, 36] [57] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6073 := (m.poolC false [5, 34] [57] 0 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6077 := (m.poolC false [5, 36] [57] 0 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6145 := (m.poolC false [9, 36] [57] 0 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [57] 1 0 (by decide))
  have Z6245 := (m.poolC false [12, 20] [57] 0 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [57] 1 0 (by decide))
  have Z6269 := (m.poolC false [12, 36] [57] 0 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6321 := (m.poolC false [15, 34] [57] 0 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6325 := (m.poolC false [15, 36] [57] 0 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6377 := (m.poolC false [17, 36] [57] 0 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6425 := (m.poolC false [18, 36] [57] 0 0 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6469 := (m.poolC false [20, 36] [57] 0 0 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6493 := (m.poolC false [23, 27] [57] 0 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6509 := (m.poolC false [23, 36] [57] 0 0 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6545 := (m.poolC false [27, 36] [57] 0 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6577 := (m.poolC false [30, 36] [57] 0 0 (by decide))
  have Z6578 := (m.poolC false [30, 36] [57] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6665 := (m.poolC false [36, 51] [57] 0 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6670 := (m.poolC false [36, 54] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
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
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 36, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [23, 36, 46] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [23, 36, 54] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 36, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h12 h20 h28 h30 h40 h44 h46 h56 h61 h64 h68 h80 h84 h90 h91 h106 h107 h117 h120 h127
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u104 := (R u40 Z2030 40)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u63 := (R u127 Z3211 127)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have good : Claims4 f s33389 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3677,Z6925,(R u1 Z4 1)⟩,⟨(R u65 Z851 65),(R (R Z4334 u91 91) u107 107),Z7817,(R u65 Z851 65)⟩,⟨Z1773,(R (R Z5143 u20 20) u84 84),Z1773,Z1773⟩,⟨(R u56 Z2683 56),(R Z5789 u107 107),(R u56 Z2683 56),(R u56 Z2683 56)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3868,(R Z7131 u28 28),(R u71 (R u65 Z233 65) 71)⟩,⟨(R Z1101 u30 30),(R Z4561 u106 106),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R Z1973 u104 104),(R Z5264 u117 117),(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨(R u121 Z2961 121),(R Z6325 u80 80),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u1 Z398 1),Z4066,Z7370,(R u1 Z398 1)⟩,⟨Z1296,(R Z4773 u12 12),Z1296,Z1296⟩,⟨(R Z2294 u106 106),(R (R Z5388 u90 90) u107 107),(R Z2294 u106 106),(R Z2294 u106 106)⟩,⟨(R u127 (R u126 Z3293 126) 127),(R Z6724 u68 68),(R u127 (R u126 Z3293 126) 127),(R u127 (R u126 Z3293 126) 127)⟩⟩,⟨⟨Z646,Z4204,(R Z7614 u44 44),Z646⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z5064 u20 20) u84 84) u107 107),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R u121 Z2541 121),(R (R Z5608 u106 106) u107 107),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3475,(R Z6816 u68 68),Z3475,Z3475⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3735,Z6985,(R u65 Z24 65)⟩,⟨(R (R Z912 u84 84) u90 90),(R Z4386 u107 107),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R u40 Z1819 40),(R (R Z5166 u20 20) u84 84),(R u40 Z1819 40),(R u40 Z1819 40)⟩,⟨(R Z2744 u61 61),(R Z5958 u68 68),(R Z2744 u61 61),(R Z2744 u61 61)⟩⟩,⟨⟨Z292,Z3947,(R Z7195 u80 80),Z292⟩,⟨Z1123,(R Z4598 u107 107),Z1123,Z1123⟩,⟨(R u71 Z2018 71),(R Z5294 u117 117),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u57 Z3034 57),Z6418,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R Z461 u12 12),(R Z4106 u117 117),(R (R Z7451 u28 28) u80 80),(R Z461 u12 12)⟩,⟨(R (R (R Z1442 u84 84) u90 90) u91 91),(R (R Z4855 u12 12) u117 117),(R (R (R Z1442 u84 84) u90 90) u91 91),(R (R (R Z1442 u84 84) u90 90) u91 91)⟩,⟨(R Z2345 u125 125),(R Z5432 u91 91),(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨Z3335,(R Z6746 u68 68),Z3335,Z3335⟩⟩,⟨⟨Z687,(R Z4240 u117 117),Z7676,Z687⟩,⟨(R u1 Z1668 1),(R (R (R Z5082 u20 20) u84 84) u90 90),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨Z2587,(R Z5653 u106 106),Z2587,Z2587⟩,⟨Z3531,(R (R Z6840 u28 28) u68 68),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3776,(R Z7023 u44 44),(R u1 Z40 1)⟩,⟨(R (R Z968 u84 84) u91 91),(R Z4435 u107 107),(R (R Z968 u84 84) u91 91),(R (R Z968 u84 84) u91 91)⟩,⟨(R Z1868 u68 68),(R (R Z5198 u90 90) u106 106),(R Z1868 u68 68),(R Z1868 u68 68)⟩,⟨Z2825,Z6029,Z2825,Z2825⟩⟩,⟨⟨(R u71 Z318 71),(R Z3998 u12 12),Z7265,(R u71 Z318 71)⟩,⟨(R u7 Z1149 7),Z4667,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2083,(R Z5338 u90 90),Z2083,Z2083⟩,⟨Z3118,Z6526,Z3118,Z3118⟩⟩,⟨⟨Z519,(R (R Z4138 u20 20) u84 84),Z7506,Z519⟩,⟨Z1484,(R (R Z4916 u20 20) u84 84),Z1484,Z1484⟩,⟨Z2423,(R Z5457 u91 91),Z2423,Z2423⟩,⟨Z3382,(R Z6766 u68 68),Z3382,Z3382⟩⟩,⟨⟨(R u7 Z720 7),(R Z4271 u90 90),(R Z7728 u44 44),(R u7 Z720 7)⟩,⟨Z1713,(R (R Z5103 u20 20) u84 84),Z1713,Z1713⟩,⟨Z2623,(R Z5694 u117 117),Z2623,Z2623⟩,⟨Z3579,(R Z6866 u68 68),Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3829,(R Z7073 u80 80),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1070,Z4508,Z1070,Z1070⟩,⟨(R Z1923 u117 117),Z5236,(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨(R u57 Z2935 57),Z6162,(R u57 Z2935 57),(R u57 Z2935 57)⟩⟩,⟨⟨(R u7 Z335 7),(R Z4024 u12 12),Z7326,(R u7 Z335 7)⟩,⟨Z1222,(R (R (R Z4751 u12 12) u20 20) u84 84),Z1222,Z1222⟩,⟨(R (R Z2162 u44 44) u46 46),(R Z5361 u90 90),(R (R Z2162 u44 44) u46 46),(R (R Z2162 u44 44) u46 46)⟩,⟨(R u127 Z3242 127),Z6666,(R u127 Z3242 127),(R u127 Z3242 127)⟩⟩,⟨⟨Z602,(R (R Z4166 u20 20) u84 84),(R Z7578 u28 28),Z602⟩,⟨Z1553,(R Z4975 u117 117),Z1553,Z1553⟩,⟨(R Z2501 u104 104),(R Z5486 u91 91),(R Z2501 u104 104),(R Z2501 u104 104)⟩,⟨Z3441,(R (R Z6791 u68 68) u80 80),Z3441,Z3441⟩⟩,⟨⟨(R Z780 u12 12),(R Z4306 u90 90),(R Z7757 u28 28),(R Z780 u12 12)⟩,⟨Z1750,(R (R (R Z5123 u20 20) u84 84) u117 117),Z1750,Z1750⟩,⟨Z2658,Z5745,Z2658,Z2658⟩,⟨Z3619,(R Z6891 u28 28),Z3619,Z3619⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3696,(R Z6937 u80 80),(R u1 Z12 1)⟩,⟨Z859,(R Z4339 u91 91),(R Z7838 u44 44),Z859⟩,⟨Z1788,(R (R (R Z5149 u20 20) u84 84) u106 106),Z1788,Z1788⟩,⟨Z2706,(R Z5800 u107 107),Z2706,Z2706⟩⟩,⟨⟨Z267,Z3876,Z7146,Z267⟩,⟨Z1105,(R Z4570 u106 106),Z1105,Z1105⟩,⟨Z1977,(R Z5270 u106 106),Z1977,Z1977⟩,⟨(R u62 (R u57 Z2966 57) 62),Z6358,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R u65 Z421 65),Z4080,(R Z7384 u44 44),(R u65 Z421 65)⟩,⟨(R Z1312 u28 28),(R Z4782 u12 12),(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨(R (R Z2318 u46 46) u61 61),(R Z5395 u90 90),(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨(R u126 Z3306 126),(R Z6731 u68 68),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨Z652,(R Z4214 u106 106),Z7621,Z652⟩,⟨Z1637,(R (R Z5068 u20 20) u84 84),Z1637,Z1637⟩,⟨(R Z2556 u117 117),(R Z5615 u106 106),(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3498,(R Z6820 u68 68),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3741,(R Z6994 u28 28),(R u65 Z28 65)⟩,⟨(R (R Z916 u84 84) u90 90),Z4399,(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R u40 Z1825 40),(R (R Z5172 u20 20) u84 84),(R u40 Z1825 40),(R u40 Z1825 40)⟩,⟨(R u62 Z2780 62),(R Z5977 u68 68),(R u62 Z2780 62),(R u62 Z2780 62)⟩⟩,⟨⟨Z296,(R Z3975 u12 12),(R Z7217 u28 28),Z296⟩,⟨Z1127,(R Z4615 u107 107),Z1127,Z1127⟩,⟨(R u71 Z2023 71),(R Z5303 u117 117),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z3071,Z6442,Z3071,Z3071⟩⟩,⟨⟨Z477,Z4116,(R Z7466 u80 80),Z477⟩,⟨(R (R Z1446 u84 84) u90 90),(R (R Z4890 u12 12) u117 117),(R (R Z1446 u84 84) u90 90),(R (R Z1446 u84 84) u90 90)⟩,⟨(R u126 Z2382 126),(R (R Z5439 u91 91) u117 117),(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3351,(R Z6750 u68 68),Z3351,Z3351⟩⟩,⟨⟨(R Z700 u80 80),(R (R Z4255 u90 90) u91 91),(R (R Z7693 u28 28) u44 44),(R Z700 u80 80)⟩,⟨Z1680,(R (R (R Z5088 u20 20) u84 84) u91 91),Z1680,Z1680⟩,⟨Z2598,Z5661,Z2598,Z2598⟩,⟨Z3547,(R (R Z6845 u28 28) u68 68),Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3783,Z7046,(R u1 Z44 1)⟩,⟨Z1028,Z4464,Z1028,Z1028⟩,⟨Z1879,(R Z5202 u90 90),Z1879,Z1879⟩,⟨(R u127 Z2868 127),(R Z6062 u28 28),(R u127 Z2868 127),(R u127 Z2868 127)⟩⟩,⟨⟨(R u71 Z322 71),(R Z4006 u12 12),Z7281,(R u71 Z322 71)⟩,⟨(R u71 Z1165 71),Z4687,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u57 Z2095 57),(R Z5345 u90 90),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R (R u62 (R (R (R Z3194 u30 30) u46 46) u61 61) 62) u64 64),(R Z6545 u28 28),(R (R u62 (R (R (R Z3194 u30 30) u46 46) u61 61) 62) u64 64),(R (R u62 (R (R (R Z3194 u30 30) u46 46) u61 61) 62) u64 64)⟩⟩,⟨⟨(R (R Z544 u91 91) u107 107),(R (R Z4146 u20 20) u84 84),Z7520,(R (R Z544 u91 91) u107 107)⟩,⟨(R Z1495 u125 125),Z4923,(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨(R u127 Z2430 127),(R (R Z5465 u91 91) u106 106),(R u127 Z2430 127),(R u127 Z2430 127)⟩,⟨Z3388,(R Z6772 u68 68),Z3388,Z3388⟩⟩,⟨⟨(R u71 Z742 71),(R (R Z4276 u90 90) u106 106),(R (R Z7737 u28 28) u44 44),(R u71 Z742 71)⟩,⟨Z1723,(R (R Z5108 u20 20) u84 84),Z1723,Z1723⟩,⟨Z2635,(R Z5710 u106 106),Z2635,Z2635⟩,⟨Z3594,(R Z6872 u68 68),Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R (R Z162 u12 12) u20 20),Z3837,Z7084,(R (R Z162 u12 12) u20 20)⟩,⟨(R Z1075 u117 117),Z4523,(R Z1075 u117 117),(R Z1075 u117 117)⟩,⟨(R u40 Z1937 40),Z5242,(R u40 Z1937 40),(R u40 Z1937 40)⟩,⟨(R u57 Z2941 57),(R Z6218 u44 44),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u7 Z339 7),(R Z4042 u12 12),Z7336,(R u7 Z339 7)⟩,⟨(R Z1232 u120 120),(R (R (R Z4755 u12 12) u20 20) u84 84),(R Z1232 u120 120),(R Z1232 u120 120)⟩,⟨(R Z2210 u44 44),(R Z5366 u90 90),(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨(R u127 Z3246 127),Z6710,(R u127 Z3246 127),(R u127 Z3246 127)⟩⟩,⟨⟨Z620,(R (R Z4172 u20 20) u84 84),(R Z7589 u28 28),Z620⟩,⟨Z1564,Z5010,Z1564,Z1564⟩,⟨(R (R Z2505 u80 80) u104 104),(R (R Z5504 u91 91) u117 117),(R (R Z2505 u80 80) u104 104),(R (R Z2505 u80 80) u104 104)⟩,⟨Z3447,(R (R Z6796 u28 28) u68 68),Z3447,Z3447⟩⟩,⟨⟨Z811,(R Z4316 u91 91),Z7770,Z811⟩,⟨(R Z1759 u106 106),(R (R (R Z5129 u20 20) u84 84) u107 107),(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨Z2662,(R (R (R Z5757 u106 106) u107 107) u117 117),Z2662,Z2662⟩,⟨Z3633,Z6895,Z3633,Z3633⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3712,Z6957,(R u1 Z16 1)⟩,⟨Z881,(R (R Z4354 u91 91) u117 117),Z881,Z881⟩,⟨Z1794,(R (R (R (R Z5153 u20 20) u84 84) u106 106) u117 117),Z1794,Z1794⟩,⟨(R (R Z2717 u84 84) u120 120),Z5821,(R (R Z2717 u84 84) u120 120),(R (R Z2717 u84 84) u120 120)⟩⟩,⟨⟨Z271,Z3881,Z7155,Z271⟩,⟨Z1112,(R Z4582 u106 106),Z1112,Z1112⟩,⟨(R u40 (R u7 Z1987 7) 40),(R Z5277 u107 107),(R u40 (R u7 Z1987 7) 40),(R u40 (R u7 Z1987 7) 40)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6377,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4087 u107 107),(R Z7417 u80 80),(R u65 Z428 65)⟩,⟨Z1358,(R (R Z4802 u12 12) u91 91),Z1358,Z1358⟩,⟨Z2325,(R (R Z5404 u90 90) u117 117),Z2325,Z2325⟩,⟨Z3321,(R Z6737 u68 68),Z3321,Z3321⟩⟩,⟨⟨Z663,(R Z4220 u107 107),Z7641,Z663⟩,⟨(R Z1653 u80 80),(R (R (R Z5074 u20 20) u84 84) u90 90),(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨Z2567,Z5626,Z2567,Z2567⟩,⟨Z3505,(R Z6827 u68 68),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3754,Z7002,(R u65 Z32 65)⟩,⟨(R Z940 u20 20),Z4415,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1834,(R (R Z5178 u20 20) u84 84),Z1834,Z1834⟩,⟨(R u62 (R u56 Z2787 56) 62),(R Z5998 u68 68),(R u62 (R u56 Z2787 56) 62),(R u62 (R u56 Z2787 56) 62)⟩⟩,⟨⟨(R u7 Z305 7),(R Z3983 u12 12),Z7241,(R u7 Z305 7)⟩,⟨(R u7 Z1135 7),Z4627,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u56 (R u40 Z2036 40) 56),(R (R Z5316 u90 90) u91 91),(R u56 (R u40 Z2036 40) 56),(R u56 (R u40 Z2036 40) 56)⟩,⟨(R (R (R Z3097 u28 28) u44 44) u64 64),Z6486,(R (R (R Z3097 u28 28) u44 44) u64 64),(R (R (R Z3097 u28 28) u44 44) u64 64)⟩⟩,⟨⟨(R (R Z490 u90 90) u106 106),(R (R (R Z4126 u20 20) u84 84) u90 90),(R (R Z7475 u44 44) u80 80),(R (R Z490 u90 90) u106 106)⟩,⟨(R (R Z1469 u30 30) u61 61),(R (R (R Z4906 u20 20) u84 84) u91 91),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R u126 Z2394 126),(R (R Z5445 u91 91) u107 107),(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3357,(R (R Z6754 u28 28) u68 68),Z3357,Z3357⟩⟩,⟨⟨(R Z704 u80 80),(R Z4260 u90 90),Z7706,(R Z704 u80 80)⟩,⟨(R u65 Z1695 65),(R (R (R (R Z5093 u20 20) u84 84) u91 91) u107 107),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2608,(R (R Z5668 u106 106) u117 117),Z2608,Z2608⟩,⟨Z3564,(R Z6849 u68 68),Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3803,Z7056,(R u65 Z68 65)⟩,⟨Z1041,Z4483,Z1041,Z1041⟩,⟨Z1894,(R Z5209 u91 91),Z1894,Z1894⟩,⟨(R u56 Z2882 56),(R Z6086 u44 44),(R u56 Z2882 56),(R u56 Z2882 56)⟩⟩,⟨⟨(R u71 Z327 71),(R (R Z4011 u12 12) u106 106),(R Z7298 u80 80),(R u71 Z327 71)⟩,⟨(R u71 Z1172 71),Z4704,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u57 Z2102 57),(R Z5350 u90 90),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u126 Z3203 126),Z6578,(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨Z582,(R (R (R Z4151 u20 20) u84 84) u106 106),Z7540,Z582⟩,⟨(R Z1499 u125 125),(R Z4933 u117 117),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R u127 Z2441 127),(R (R Z5471 u91 91) u106 106),(R u127 Z2441 127),(R u127 Z2441 127)⟩,⟨Z3415,(R (R Z6782 u68 68) u80 80),Z3415,Z3415⟩⟩,⟨⟨(R u71 Z749 71),(R Z4282 u90 90),(R Z7742 u28 28),(R u71 Z749 71)⟩,⟨Z1730,(R (R Z5115 u20 20) u84 84),Z1730,Z1730⟩,⟨Z2645,(R Z5723 u107 107),Z2645,Z2645⟩,⟨Z3609,(R Z6883 u68 68),Z3609,Z3609⟩⟩⟩,⟨⟨⟨Z194,Z3858,(R Z7097 u28 28),Z194⟩,⟨Z1080,(R Z4539 u117 117),Z1080,Z1080⟩,⟨Z1956,(R Z5248 u106 106),Z1956,Z1956⟩,⟨(R (R u57 Z2948 57) u61 61),Z6266,(R (R u57 Z2948 57) u61 61),(R (R u57 Z2948 57) u61 61)⟩⟩,⟨⟨(R u40 (R u7 Z343 7) 40),(R (R Z4052 u20 20) u84 84),Z7346,(R u40 (R u7 Z343 7) 40)⟩,⟨(R u57 Z1239 57),(R (R (R (R Z4759 u12 12) u20 20) u84 84) u107 107),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2286,(R (R Z5374 u90 90) u106 106),Z2286,Z2286⟩,⟨(R u127 Z3256 127),(R (R Z6716 u68 68) u80 80),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨Z628,(R (R Z4183 u20 20) u84 84),(R Z7594 u28 28),Z628⟩,⟨(R u127 Z1588 127),(R Z5052 u117 117),(R u127 Z1588 127),(R u127 Z1588 127)⟩,⟨(R u57 Z2512 57),(R (R Z5555 u107 107) u117 117),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3454,(R Z6806 u68 68),Z3454,Z3454⟩⟩,⟨⟨(R u1 Z823 1),(R Z4321 u91 91),(R Z7792 u44 44),(R u1 Z823 1)⟩,⟨(R Z1763 u106 106),(R (R Z5133 u20 20) u84 84),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨Z2666,(R Z5766 u106 106),Z2666,Z2666⟩,⟨Z3645,Z6900,Z3645,Z3645⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3718,(R Z6972 u28 28),(R u65 Z20 65)⟩,⟨(R Z887 u20 20),Z4375,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R Z1815 u107 107),(R (R (R Z5159 u20 20) u84 84) u107 107),(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨Z2738,(R Z5848 u117 117),Z2738,Z2738⟩⟩,⟨⟨Z288,(R Z3911 u90 90),(R Z7173 u80 80),Z288⟩,⟨Z1116,(R Z4592 u107 107),Z1116,Z1116⟩,⟨(R u7 Z1995 7),(R Z5283 u107 107),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u57 Z3021 57),Z6398,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z440,Z4099,(R Z7438 u80 80),Z440⟩,⟨(R Z1365 u28 28),(R (R Z4822 u12 12) u117 117),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2336,(R (R Z5421 u91 91) u106 106),Z2336,Z2336⟩,⟨Z3326,(R Z6741 u68 68),Z3326,Z3326⟩⟩,⟨⟨Z683,Z4227,Z7665,Z683⟩,⟨(R Z1658 u80 80),(R (R (R (R Z5078 u20 20) u84 84) u90 90) u106 106),(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨Z2581,Z5636,Z2581,Z2581⟩,⟨Z3521,(R Z6832 u68 68),Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3762,Z7014,(R u1 Z36 1)⟩,⟨Z956,(R Z4430 u106 106),Z956,Z956⟩,⟨Z1852,(R (R Z5185 u20 20) u84 84),Z1852,Z1852⟩,⟨(R u126 Z2815 126),(R Z6006 u68 68),(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨(R u7 Z314 7),(R (R Z3990 u12 12) u91 91),(R Z7251 u28 28),(R u7 Z314 7)⟩,⟨(R u7 Z1143 7),Z4651,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u56 (R u40 Z2044 40) 56),(R (R Z5320 u90 90) u91 91),(R u56 (R u40 Z2044 40) 56),(R u56 (R u40 Z2044 40) 56)⟩,⟨Z3107,Z6506,Z3107,Z3107⟩⟩,⟨⟨Z509,(R (R (R Z4131 u20 20) u84 84) u91 91),(R Z7491 u28 28),Z509⟩,⟨Z1475,(R (R (R Z4912 u20 20) u84 84) u107 107),Z1475,Z1475⟩,⟨Z2403,(R (R Z5450 u91 91) u117 117),Z2403,Z2403⟩,⟨Z3375,(R Z6758 u68 68),Z3375,Z3375⟩⟩,⟨⟨(R u7 Z713 7),(R Z4266 u90 90),(R Z7719 u44 44),(R u7 Z713 7)⟩,⟨(R u65 Z1703 65),(R (R (R Z5097 u20 20) u84 84) u91 91),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2613,Z5685,Z2613,Z2613⟩,⟨Z3570,(R (R Z6859 u44 44) u68 68),Z3570,Z3570⟩⟩⟩,⟨⟨⟨Z88,Z3823,Z7062,Z88⟩,⟨Z1049,(R Z4498 u117 117),Z1049,Z1049⟩,⟨Z1902,(R Z5214 u91 91),Z1902,Z1902⟩,⟨(R u56 (R u40 Z2890 40) 56),Z6118,(R u56 (R u40 Z2890 40) 56),(R u56 (R u40 Z2890 40) 56)⟩⟩,⟨⟨(R u71 Z331 71),(R Z4018 u12 12),Z7314,(R u71 Z331 71)⟩,⟨(R u56 Z1191 56),(R (R (R Z4733 u12 12) u20 20) u84 84),(R u56 Z1191 56),(R u56 Z1191 56)⟩,⟨Z2145,(R Z5355 u90 90),Z2145,Z2145⟩,⟨(R u126 Z3207 126),Z6626,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R Z596 u68 68),(R (R Z4158 u20 20) u84 84),(R Z7553 u44 44),(R Z596 u68 68)⟩,⟨(R u126 Z1541 126),(R Z4960 u91 91),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R u40 Z2463 40),(R (R (R Z5477 u91 91) u107 107) u117 117),(R u40 Z2463 40),(R u40 Z2463 40)⟩,⟨Z3425,(R (R Z6786 u68 68) u80 80),Z3425,Z3425⟩⟩,⟨⟨Z768,(R Z4291 u90 90),(R Z7751 u28 28),Z768⟩,⟨Z1736,(R (R Z5119 u20 20) u84 84),Z1736,Z1736⟩,⟨Z2651,(R Z5734 u117 117),Z2651,Z2651⟩,⟨Z3614,Z6887,Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z3862,Z7112,(R u7 (R u1 Z207 1) 7)⟩,⟨Z1088,(R (R Z4554 u106 106) u107 107),Z1088,Z1088⟩,⟨Z1968,Z5256,Z1968,Z1968⟩,⟨(R u121 Z2953 121),(R Z6306 u80 80),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨Z387,(R Z4059 u90 90),(R Z7356 u28 28),Z387⟩,⟨(R u57 Z1251 57),(R (R (R Z4763 u12 12) u20 20) u84 84),(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨(R (R Z2290 u106 106) u107 107),(R (R Z5380 u90 90) u106 106),(R (R Z2290 u106 106) u107 107),(R (R Z2290 u106 106) u107 107)⟩,⟨(R u127 (R Z3260 u125 125) 127),(R Z6720 u68 68),(R u127 (R Z3260 u125 125) 127),(R u127 (R Z3260 u125 125) 127)⟩⟩,⟨⟨Z635,(R Z4192 u90 90),Z7599,Z635⟩,⟨(R Z1600 u91 91),(R (R Z5060 u20 20) u84 84),(R Z1600 u91 91),(R Z1600 u91 91)⟩,⟨(R u57 Z2522 57),Z5596,(R u57 Z2522 57),(R u57 Z2522 57)⟩,⟨Z3469,(R Z6810 u68 68),Z3469,Z3469⟩⟩,⟨⟨(R u65 Z843 65),(R Z4327 u91 91),Z7801,(R u65 Z843 65)⟩,⟨Z1767,(R (R (R Z5139 u20 20) u84 84) u107 107),Z1767,Z1767⟩,⟨(R u56 Z2671 56),(R Z5774 u106 106),(R u56 Z2671 56),(R u56 Z2671 56)⟩,⟨Z3661,Z6919,Z3661,Z3661⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3689,Z6926,(R u1 Z5 1)⟩,⟨(R u65 Z853 65),(R (R Z4335 u91 91) u107 107),Z7821,(R u65 Z853 65)⟩,⟨Z1776,(R (R (R Z5144 u20 20) u84 84) u117 117),Z1776,Z1776⟩,⟨Z2694,(R (R Z5792 u107 107) u117 117),Z2694,Z2694⟩⟩,⟨⟨Z247,Z3873,Z7138,Z247⟩,⟨(R Z1102 u30 30),(R Z4563 u106 106),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨(R Z1974 u104 104),Z5266,(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R u121 Z2962 121),(R (R Z6334 u44 44) u80 80),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u1 Z405 1),Z4071,Z7375,(R u1 Z405 1)⟩,⟨(R (R Z1309 u28 28) u30 30),(R (R Z4774 u12 12) u106 106),(R (R Z1309 u28 28) u30 30),(R (R Z1309 u28 28) u30 30)⟩,⟨Z2295,(R Z5390 u90 90),Z2295,Z2295⟩,⟨(R u127 (R u126 Z3294 126) 127),(R Z6725 u68 68),(R u127 (R u126 Z3294 126) 127),(R u127 (R u126 Z3294 126) 127)⟩⟩,⟨⟨Z647,Z4206,Z7616,Z647⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R Z5065 u20 20) u84 84),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R u121 Z2542 121),(R Z5610 u106 106),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3488,(R Z6817 u68 68),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3737,Z6986,(R u65 Z25 65)⟩,⟨(R Z913 u84 84),(R Z4387 u107 107),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1821,(R (R Z5167 u20 20) u84 84),Z1821,Z1821⟩,⟨Z2772,(R Z5961 u68 68),Z2772,Z2772⟩⟩,⟨⟨Z293,Z3966,(R Z7196 u80 80),Z293⟩,⟨Z1124,(R Z4602 u107 107),Z1124,Z1124⟩,⟨(R u71 Z2019 71),Z5296,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u127 (R u121 Z3045 121) 127),Z6422,(R u127 (R u121 Z3045 121) 127),(R u127 (R u121 Z3045 121) 127)⟩⟩,⟨⟨(R Z462 u12 12),(R Z4107 u117 117),(R Z7454 u80 80),(R Z462 u12 12)⟩,⟨(R (R Z1443 u90 90) u91 91),(R (R (R Z4864 u12 12) u106 106) u117 117),(R (R Z1443 u90 90) u91 91),(R (R Z1443 u90 90) u91 91)⟩,⟨(R Z2346 u125 125),(R (R Z5433 u91 91) u106 106),(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨Z3337,(R Z6747 u68 68),Z3337,Z3337⟩⟩,⟨⟨Z695,Z4245,Z7677,Z695⟩,⟨(R u1 Z1669 1),(R (R (R Z5083 u20 20) u84 84) u90 90),(R u1 Z1669 1),(R u1 Z1669 1)⟩,⟨Z2589,Z5657,Z2589,Z2589⟩,⟨Z3534,(R (R Z6841 u28 28) u68 68),Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3778,Z7026,(R u1 Z41 1)⟩,⟨(R Z969 u91 91),Z4446,(R Z969 u91 91),(R Z969 u91 91)⟩,⟨(R (R Z1869 u68 68) u104 104),(R (R Z5199 u90 90) u107 107),(R (R Z1869 u68 68) u104 104),(R (R Z1869 u68 68) u104 104)⟩,⟨(R u56 Z2826 56),Z6030,(R u56 Z2826 56),(R u56 Z2826 56)⟩⟩,⟨⟨(R u71 Z319 71),(R Z3999 u12 12),Z7272,(R u71 Z319 71)⟩,⟨(R u71 Z1158 71),Z4668,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u57 Z2086 57),(R Z5340 u90 90),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z3119,Z6530,Z3119,Z3119⟩⟩,⟨⟨(R Z540 u91 91),(R (R Z4139 u20 20) u84 84),Z7510,(R Z540 u91 91)⟩,⟨Z1485,(R (R (R Z4917 u20 20) u84 84) u117 117),Z1485,Z1485⟩,⟨(R Z2425 u63 63),(R (R Z5460 u91 91) u117 117),(R Z2425 u63 63),(R Z2425 u63 63)⟩,⟨Z3384,(R (R Z6769 u28 28) u68 68),Z3384,Z3384⟩⟩,⟨⟨(R u7 Z722 7),(R Z4272 u90 90),(R Z7729 u44 44),(R u7 Z722 7)⟩,⟨Z1714,(R (R Z5104 u20 20) u84 84),Z1714,Z1714⟩,⟨Z2629,Z5696,Z2629,Z2629⟩,⟨Z3589,(R Z6867 u68 68),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3830,(R Z7075 u80 80),(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z1072 u117 117),(R Z4515 u106 106),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨Z1924,(R Z5237 u106 106),Z1924,Z1924⟩,⟨(R u57 Z2936 57),Z6190,(R u57 Z2936 57),(R u57 Z2936 57)⟩⟩,⟨⟨(R u7 Z336 7),(R Z4026 u12 12),Z7332,(R u7 Z336 7)⟩,⟨(R Z1229 u84 84),(R (R (R (R Z4752 u12 12) u20 20) u84 84) u90 90),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨Z2204,(R (R Z5363 u90 90) u106 106),Z2204,Z2204⟩,⟨(R u127 Z3243 127),Z6670,(R u127 Z3243 127),(R u127 Z3243 127)⟩⟩,⟨⟨Z609,(R (R Z4168 u20 20) u84 84),Z7581,Z609⟩,⟨Z1554,Z4995,Z1554,Z1554⟩,⟨(R (R Z2502 u80 80) u104 104),(R (R Z5490 u91 91) u117 117),(R (R Z2502 u80 80) u104 104),(R (R Z2502 u80 80) u104 104)⟩,⟨Z3443,(R (R Z6792 u68 68) u80 80),Z3443,Z3443⟩⟩,⟨⟨(R Z781 u12 12),(R Z4307 u90 90),(R (R Z7763 u28 28) u44 44),(R Z781 u12 12)⟩,⟨Z1751,(R (R Z5125 u20 20) u84 84),Z1751,Z1751⟩,⟨Z2659,(R Z5748 u117 117),Z2659,Z2659⟩,⟨Z3620,Z6892,Z3620,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3707,(R Z6939 u80 80),(R u1 Z13 1)⟩,⟨Z864,(R Z4343 u91 91),(R Z7851 u44 44),Z864⟩,⟨Z1790,(R (R (R Z5150 u20 20) u84 84) u106 106),Z1790,Z1790⟩,⟨(R Z2713 u120 120),(R (R Z5803 u107 107) u117 117),(R Z2713 u120 120),(R Z2713 u120 120)⟩⟩,⟨⟨Z268,Z3877,Z7150,Z268⟩,⟨Z1106,(R Z4572 u106 106),Z1106,Z1106⟩,⟨(R u40 (R u7 Z1981 7) 40),(R Z5272 u106 106),(R u40 (R u7 Z1981 7) 40),(R u40 (R u7 Z1981 7) 40)⟩,⟨(R u62 (R u57 Z2970 57) 62),(R Z6362 u28 28),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4082 u106 106),(R Z7404 u80 80),(R u65 Z422 65)⟩,⟨(R (R Z1314 u28 28) u30 30),(R (R Z4788 u12 12) u90 90),(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨(R (R Z2319 u46 46) u61 61),(R (R Z5399 u90 90) u117 117),(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3317,(R Z6732 u68 68),Z3317,Z3317⟩⟩,⟨⟨Z653,(R Z4215 u106 106),Z7622,Z653⟩,⟨Z1641,(R (R (R Z5069 u20 20) u84 84) u117 117),Z1641,Z1641⟩,⟨Z2560,(R Z5619 u107 107),Z2560,Z2560⟩,⟨Z3500,(R Z6821 u68 68),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3750,(R Z6995 u28 28),(R u65 Z29 65)⟩,⟨Z917,Z4402,Z917,Z917⟩,⟨Z1828,(R (R Z5173 u20 20) u84 84),Z1828,Z1828⟩,⟨(R u62 Z2781 62),(R Z5978 u68 68),(R u62 Z2781 62),(R u62 Z2781 62)⟩⟩,⟨⟨Z298,(R Z3976 u12 12),Z7220,Z298⟩,⟨Z1128,Z4622,Z1128,Z1128⟩,⟨(R Z2024 u104 104),(R Z5308 u117 117),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R (R Z3092 u44 44) u64 64),Z6446,(R (R Z3092 u44 44) u64 64),(R (R Z3092 u44 44) u64 64)⟩⟩,⟨⟨(R Z487 u90 90),(R (R Z4122 u20 20) u84 84),(R Z7468 u80 80),(R Z487 u90 90)⟩,⟨Z1447,(R (R Z4899 u12 12) u117 117),Z1447,Z1447⟩,⟨(R u126 Z2384 126),(R Z5441 u91 91),(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3352,(R Z6751 u68 68),Z3352,Z3352⟩⟩,⟨⟨(R Z701 u80 80),(R (R Z4256 u90 90) u91 91),(R Z7694 u28 28),(R Z701 u80 80)⟩,⟨(R u65 Z1689 65),(R (R (R Z5090 u20 20) u84 84) u91 91),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2599,(R (R Z5663 u106 106) u107 107),Z2599,Z2599⟩,⟨Z3548,(R (R Z6846 u28 28) u68 68),Z3548,Z3548⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3786,Z7047,(R u1 Z45 1)⟩,⟨Z1032,(R Z4476 u106 106),Z1032,Z1032⟩,⟨Z1883,(R Z5203 u90 90),Z1883,Z1883⟩,⟨(R u127 Z2869 127),Z6073,(R u127 Z2869 127),(R u127 Z2869 127)⟩⟩,⟨⟨(R u71 Z324 71),(R Z4007 u12 12),(R Z7294 u80 80),(R u71 Z324 71)⟩,⟨(R u71 Z1167 71),Z4688,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u57 Z2097 57),(R Z5346 u90 90),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u126 Z3200 126),(R Z6558 u28 28),(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨(R (R Z545 u91 91) u107 107),(R (R Z4147 u20 20) u84 84),(R Z7524 u28 28),(R (R Z545 u91 91) u107 107)⟩,⟨(R Z1496 u125 125),(R Z4927 u106 106),(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨Z2431,(R (R Z5466 u91 91) u106 106),Z2431,Z2431⟩,⟨Z3390,(R Z6773 u68 68),Z3390,Z3390⟩⟩,⟨⟨(R u71 Z745 71),(R (R Z4278 u90 90) u107 107),(R Z7739 u28 28),(R u71 Z745 71)⟩,⟨Z1724,(R (R Z5110 u20 20) u84 84),Z1724,Z1724⟩,⟨Z2640,(R (R Z5713 u106 106) u117 117),Z2640,Z2640⟩,⟨Z3595,(R Z6873 u68 68),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),Z3839,(R Z7085 u28 28),(R Z163 u12 12)⟩,⟨Z1076,Z4524,Z1076,Z1076⟩,⟨(R u40 Z1940 40),(R Z5243 u117 117),(R u40 Z1940 40),(R u40 Z1940 40)⟩,⟨(R u57 Z2945 57),Z6226,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u7 Z340 7),(R Z4043 u12 12),Z7337,(R u7 Z340 7)⟩,⟨(R (R Z1233 u84 84) u120 120),(R (R (R Z4756 u12 12) u20 20) u84 84),(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨(R Z2212 u44 44),(R (R Z5369 u90 90) u117 117),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u127 Z3247 127),(R Z6713 u68 68),(R u127 Z3247 127),(R u127 Z3247 127)⟩⟩,⟨⟨Z621,(R (R (R Z4175 u20 20) u84 84) u117 117),(R Z7590 u28 28),Z621⟩,⟨(R Z1577 u63 63),(R (R Z5025 u107 107) u117 117),(R Z1577 u63 63),(R Z1577 u63 63)⟩,⟨(R (R Z2506 u80 80) u104 104),Z5521,(R (R Z2506 u80 80) u104 104),(R (R Z2506 u80 80) u104 104)⟩,⟨Z3449,(R Z6798 u68 68),Z3449,Z3449⟩⟩,⟨⟨(R u1 Z814 1),(R Z4318 u91 91),Z7776,(R u1 Z814 1)⟩,⟨(R Z1760 u106 106),(R (R Z5130 u20 20) u84 84),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨Z2663,(R (R Z5759 u106 106) u107 107),Z2663,Z2663⟩,⟨Z3635,(R Z6897 u44 44),Z3635,Z3635⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3713,(R Z6961 u28 28),(R u1 Z17 1)⟩,⟨Z882,(R (R Z4356 u91 91) u117 117),Z882,Z882⟩,⟨Z1797,(R (R (R Z5155 u20 20) u84 84) u106 106),Z1797,Z1797⟩,⟨(R (R Z2718 u84 84) u120 120),(R Z5824 u117 117),(R (R Z2718 u84 84) u120 120),(R (R Z2718 u84 84) u120 120)⟩⟩,⟨⟨Z284,(R Z3895 u12 12),Z7156,Z284⟩,⟨Z1113,(R Z4583 u106 106),Z1113,Z1113⟩,⟨(R u7 Z1990 7),(R Z5278 u107 107),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6378,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4088 u107 107),(R Z7427 u80 80),(R u65 Z430 65)⟩,⟨Z1361,(R (R (R Z4804 u12 12) u91 91) u107 107),Z1361,Z1361⟩,⟨Z2330,(R Z5406 u90 90),Z2330,Z2330⟩,⟨Z3322,(R (R Z6738 u28 28) u68 68),Z3322,Z3322⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),Z4223,(R Z7646 u28 28),(R (R Z675 u30 30) u46 46)⟩,⟨(R Z1655 u80 80),(R (R (R Z5075 u20 20) u84 84) u90 90),(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨Z2570,(R Z5628 u117 117),Z2570,Z2570⟩,⟨Z3506,(R (R Z6829 u28 28) u68 68),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3756,Z7003,(R u65 Z33 65)⟩,⟨(R Z941 u20 20),Z4416,(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R u40 Z1837 40),(R (R (R Z5179 u20 20) u84 84) u117 117),(R u40 Z1837 40),(R u40 Z1837 40)⟩,⟨(R u62 Z2789 62),(R Z6001 u68 68),(R u62 Z2789 62),(R u62 Z2789 62)⟩⟩,⟨⟨(R u7 Z306 7),(R Z3984 u12 12),Z7242,(R u7 Z306 7)⟩,⟨(R u7 Z1137 7),(R Z4635 u117 117),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u56 (R u40 Z2038 40) 56),(R (R (R Z5317 u90 90) u91 91) u106 106),(R u56 (R u40 Z2038 40) 56),(R u56 (R u40 Z2038 40) 56)⟩,⟨Z3102,(R Z6493 u28 28),Z3102,Z3102⟩⟩,⟨⟨(R (R Z491 u90 90) u106 106),(R (R (R Z4127 u20 20) u84 84) u90 90),(R Z7476 u80 80),(R (R Z491 u90 90) u106 106)⟩,⟨(R (R Z1470 u30 30) u61 61),(R (R Z4907 u20 20) u84 84),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R Z2396 u106 106),(R Z5446 u91 91),(R Z2396 u106 106),(R Z2396 u106 106)⟩,⟨Z3359,(R Z6755 u68 68),Z3359,Z3359⟩⟩,⟨⟨Z705,(R Z4262 u90 90),Z7710,Z705⟩,⟨(R u65 Z1698 65),(R (R (R Z5094 u20 20) u84 84) u91 91),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2610,(R Z5670 u106 106),Z2610,Z2610⟩,⟨Z3566,(R Z6850 u68 68),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3805,(R Z7058 u28 28),(R u65 Z69 65)⟩,⟨Z1044,Z4489,Z1044,Z1044⟩,⟨Z1897,(R Z5210 u91 91),Z1897,Z1897⟩,⟨(R u56 (R u40 Z2884 40) 56),Z6094,(R u56 (R u40 Z2884 40) 56),(R u56 (R u40 Z2884 40) 56)⟩⟩,⟨⟨(R u71 Z328 71),(R (R Z4012 u12 12) u106 106),(R Z7300 u80 80),(R u71 Z328 71)⟩,⟨(R u71 Z1174 71),(R Z4714 u117 117),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u121 Z2126 121),(R Z5352 u90 90),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u126 Z3204 126),Z6594,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨Z588,(R (R (R Z4152 u20 20) u84 84) u106 106),Z7544,Z588⟩,⟨(R u126 Z1530 126),Z4935,(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨(R u127 Z2443 127),(R (R Z5473 u91 91) u107 107),(R u127 Z2443 127),(R u127 Z2443 127)⟩,⟨Z3417,(R (R (R Z6783 u28 28) u68 68) u80 80),Z3417,Z3417⟩⟩,⟨⟨(R u71 Z751 71),(R Z4283 u90 90),(R Z7745 u28 28),(R u71 Z751 71)⟩,⟨Z1732,(R (R Z5116 u20 20) u84 84),Z1732,Z1732⟩,⟨Z2646,Z5726,Z2646,Z2646⟩,⟨Z3610,Z6884,Z3610,Z3610⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z3859,Z7100,(R u7 (R u1 Z195 1) 7)⟩,⟨Z1082,(R Z4540 u117 117),Z1082,Z1082⟩,⟨Z1957,(R Z5249 u107 107),Z1957,Z1957⟩,⟨(R u121 Z2949 121),Z6269,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u40 (R u7 Z344 7) 40),Z4054,Z7347,(R u40 (R u7 Z344 7) 40)⟩,⟨(R u57 Z1242 57),(R (R (R Z4760 u12 12) u20 20) u84 84),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2287,(R (R Z5375 u90 90) u106 106),Z2287,Z2287⟩,⟨(R u127 Z3257 127),(R Z6717 u68 68),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z629,(R (R Z4184 u20 20) u84 84),(R Z7595 u28 28),Z629⟩,⟨(R u127 Z1589 127),(R (R (R Z5057 u20 20) u84 84) u90 90),(R u127 Z1589 127),(R u127 Z1589 127)⟩,⟨(R u57 Z2515 57),(R Z5557 u107 107),(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3455,(R Z6807 u68 68),Z3455,Z3455⟩⟩,⟨⟨(R u1 Z825 1),(R Z4323 u91 91),Z7797,(R u1 Z825 1)⟩,⟨(R Z1764 u106 106),(R (R (R Z5134 u20 20) u84 84) u117 117),(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨(R u56 Z2667 56),(R Z5769 u106 106),(R u56 Z2667 56),(R u56 Z2667 56)⟩,⟨Z3647,Z6901,Z3647,Z3647⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3719,Z6975,(R u65 Z21 65)⟩,⟨Z897,Z4379,Z897,Z897⟩,⟨(R Z1816 u107 107),(R (R (R (R Z5161 u20 20) u84 84) u107 107) u117 117),(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨(R Z2740 u61 61),Z5855,(R Z2740 u61 61),(R Z2740 u61 61)⟩⟩,⟨⟨Z289,Z3919,(R Z7178 u28 28),Z289⟩,⟨Z1118,(R Z4594 u107 107),Z1118,Z1118⟩,⟨(R u7 Z1996 7),Z5285,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u57 Z3022 57),Z6406,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z450,Z4100,(R (R Z7446 u28 28) u80 80),Z450⟩,⟨Z1367,(R Z4841 u12 12),Z1367,Z1367⟩,⟨Z2339,(R (R Z5422 u91 91) u107 107),Z2339,Z2339⟩,⟨Z3327,(R Z6742 u68 68),Z3327,Z3327⟩⟩,⟨⟨Z684,Z4228,Z7667,Z684⟩,⟨Z1659,(R (R (R (R Z5079 u20 20) u84 84) u90 90) u107 107),Z1659,Z1659⟩,⟨Z2582,Z5638,Z2582,Z2582⟩,⟨Z3522,(R Z6833 u68 68),Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3763,Z7016,(R u1 Z37 1)⟩,⟨(R (R Z964 u84 84) u91 91),(R Z4431 u106 106),(R (R Z964 u84 84) u91 91),(R (R Z964 u84 84) u91 91)⟩,⟨Z1858,(R (R (R Z5188 u20 20) u84 84) u117 117),Z1858,Z1858⟩,⟨(R u126 Z2816 126),(R (R Z6014 u44 44) u68 68),(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u7 Z315 7),(R Z3994 u12 12),(R (R Z7253 u28 28) u44 44),(R u7 Z315 7)⟩,⟨(R u7 Z1145 7),(R Z4659 u117 117),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u56 (R u40 Z2047 40) 56),(R (R Z5321 u90 90) u91 91),(R u56 (R u40 Z2047 40) 56),(R u56 (R u40 Z2047 40) 56)⟩,⟨Z3114,Z6509,Z3114,Z3114⟩⟩,⟨⟨(R Z514 u12 12),(R (R (R Z4132 u20 20) u84 84) u91 91),Z7494,(R Z514 u12 12)⟩,⟨Z1476,(R (R Z4913 u20 20) u84 84),Z1476,Z1476⟩,⟨Z2405,(R Z5452 u91 91),Z2405,Z2405⟩,⟨Z3376,(R (R Z6760 u44 44) u68 68),Z3376,Z3376⟩⟩,⟨⟨(R u7 Z714 7),(R Z4267 u90 90),Z7720,(R u7 Z714 7)⟩,⟨(R u65 Z1704 65),(R (R (R (R Z5098 u20 20) u84 84) u91 91) u117 117),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2616,Z5688,Z2616,Z2616⟩,⟨Z3572,(R Z6861 u68 68),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3824,Z7067,(R u7 (R u1 Z89 1) 7)⟩,⟨Z1051,Z4505,Z1051,Z1051⟩,⟨Z1919,(R Z5215 u91 91),Z1919,Z1919⟩,⟨(R u56 (R u40 Z2894 40) 56),Z6126,(R u56 (R u40 Z2894 40) 56),(R u56 (R u40 Z2894 40) 56)⟩⟩,⟨⟨(R u71 Z332 71),(R Z4019 u12 12),Z7320,(R u71 Z332 71)⟩,⟨(R u56 Z1197 56),(R Z4740 u12 12),(R u56 Z1197 56),(R u56 Z1197 56)⟩,⟨(R (R Z2157 u44 44) u46 46),(R Z5356 u90 90),(R (R Z2157 u44 44) u46 46),(R (R Z2157 u44 44) u46 46)⟩,⟨(R u126 Z3208 126),Z6646,(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R (R Z597 u68 68) u80 80),(R (R Z4160 u20 20) u84 84),(R Z7562 u44 44),(R (R Z597 u68 68) u80 80)⟩,⟨(R u126 Z1542 126),(R (R Z4962 u91 91) u117 117),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R (R (R Z2477 u44 44) u46 46) u64 64),(R (R Z5479 u91 91) u107 107),(R (R (R Z2477 u44 44) u46 46) u64 64),(R (R (R Z2477 u44 44) u46 46) u64 64)⟩,⟨Z3427,(R (R Z6787 u68 68) u80 80),Z3427,Z3427⟩⟩,⟨⟨Z774,(R Z4292 u90 90),(R Z7752 u28 28),Z774⟩,⟨Z1739,(R (R Z5120 u20 20) u84 84),Z1739,Z1739⟩,⟨Z2652,Z5736,Z2652,Z2652⟩,⟨Z3615,Z6888,Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z3863,Z7121,(R u71 (R u65 Z221 65) 71)⟩,⟨Z1092,(R (R Z4555 u106 106) u107 107),Z1092,Z1092⟩,⟨Z1969,(R Z5258 u106 106),Z1969,Z1969⟩,⟨(R u121 Z2955 121),(R (R Z6310 u28 28) u80 80),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4060 u90 90),(R (R Z7358 u28 28) u44 44),(R u1 Z389 1)⟩,⟨(R u121 Z1279 121),(R (R (R (R Z4764 u12 12) u20 20) u84 84) u117 117),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R (R Z2291 u106 106) u107 107),(R (R Z5382 u90 90) u107 107),(R (R Z2291 u106 106) u107 107),(R (R Z2291 u106 106) u107 107)⟩,⟨(R u127 (R Z3261 u125 125) 127),(R (R Z6721 u28 28) u68 68),(R u127 (R Z3261 u125 125) 127),(R u127 (R Z3261 u125 125) 127)⟩⟩,⟨⟨Z637,(R Z4194 u91 91),Z7605,Z637⟩,⟨Z1606,(R (R Z5061 u20 20) u84 84),Z1606,Z1606⟩,⟨(R u57 Z2524 57),Z5602,(R u57 Z2524 57),(R u57 Z2524 57)⟩,⟨Z3470,(R Z6811 u68 68),Z3470,Z3470⟩⟩,⟨⟨(R u65 Z845 65),(R (R Z4330 u91 91) u106 106),(R Z7804 u44 44),(R u65 Z845 65)⟩,⟨Z1768,(R (R Z5140 u20 20) u84 84),Z1768,Z1768⟩,⟨(R u56 Z2672 56),(R (R Z5775 u106 106) u117 117),(R u56 Z2672 56),(R u56 Z2672 56)⟩,⟨Z3663,Z6920,Z3663,Z3663⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3690,(R Z6934 u80 80),(R u1 Z6 1)⟩,⟨(R u65 Z854 65),(R (R Z4336 u91 91) u107 107),(R Z7828 u44 44),(R u65 Z854 65)⟩,⟨Z1777,(R (R Z5146 u20 20) u84 84),Z1777,Z1777⟩,⟨Z2695,(R Z5794 u107 107),Z2695,Z2695⟩⟩,⟨⟨Z262,Z3874,Z7139,Z262⟩,⟨Z1103,(R Z4564 u106 106),Z1103,Z1103⟩,⟨Z1975,(R (R Z5268 u106 106) u107 107),Z1975,Z1975⟩,⟨(R u121 Z2963 121),(R Z6342 u80 80),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u65 Z415 65),Z4076,Z7377,(R u65 Z415 65)⟩,⟨(R (R Z1310 u28 28) u30 30),(R (R Z4775 u12 12) u107 107),(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨Z2310,(R Z5391 u90 90),Z2310,Z2310⟩,⟨(R u126 Z3302 126),(R Z6728 u68 68),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨Z649,Z4211,(R Z7619 u44 44),Z649⟩,⟨Z1633,(R (R Z5066 u20 20) u84 84),Z1633,Z1633⟩,⟨(R u121 Z2547 121),(R Z5611 u106 106),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3489,(R Z6818 u68 68),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3738,Z6990,(R u65 Z26 65)⟩,⟨(R (R Z914 u84 84) u90 90),Z4391,(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z1822,(R (R (R Z5168 u20 20) u84 84) u117 117),Z1822,Z1822⟩,⟨(R u62 (R u56 Z2774 56) 62),(R Z5962 u68 68),(R u62 (R u56 Z2774 56) 62),(R u62 (R u56 Z2774 56) 62)⟩⟩,⟨⟨Z294,Z3967,Z7208,Z294⟩,⟨Z1125,(R (R Z4608 u107 107) u117 117),Z1125,Z1125⟩,⟨(R u71 Z2021 71),(R Z5299 u117 117),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u121 Z3046 121),Z6425,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R Z464 u12 12),Z4114,(R Z7455 u80 80),(R Z464 u12 12)⟩,⟨(R (R (R Z1444 u84 84) u90 90) u91 91),(R (R Z4870 u12 12) u107 107),(R (R (R Z1444 u84 84) u90 90) u91 91),(R (R (R Z1444 u84 84) u90 90) u91 91)⟩,⟨(R Z2347 u125 125),(R Z5436 u91 91),(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3339,(R Z6748 u68 68),Z3339,Z3339⟩⟩,⟨⟨Z696,Z4248,(R Z7683 u44 44),Z696⟩,⟨(R u1 Z1672 1),(R (R (R (R Z5084 u20 20) u84 84) u90 90) u117 117),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2590,Z5658,Z2590,Z2590⟩,⟨Z3545,(R (R Z6842 u28 28) u68 68),Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3780,(R Z7032 u44 44),(R u1 Z42 1)⟩,⟨Z1023,Z4447,Z1023,Z1023⟩,⟨(R (R Z1870 u68 68) u104 104),(R Z5200 u90 90),(R (R Z1870 u68 68) u104 104),(R (R Z1870 u68 68) u104 104)⟩,⟨(R u56 Z2832 56),Z6046,(R u56 Z2832 56),(R u56 Z2832 56)⟩⟩,⟨⟨(R u71 Z320 71),(R Z4000 u12 12),(R Z7274 u44 44),(R u71 Z320 71)⟩,⟨(R u71 Z1161 71),Z4676,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u57 Z2089 57),(R (R Z5342 u90 90) u106 106),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3120,(R Z6538 u28 28),Z3120,Z3120⟩⟩,⟨⟨(R Z541 u107 107),(R (R Z4142 u20 20) u84 84),(R Z7512 u28 28),(R Z541 u107 107)⟩,⟨Z1487,(R (R Z4919 u20 20) u84 84),Z1487,Z1487⟩,⟨(R Z2426 u63 63),(R Z5462 u91 91),(R Z2426 u63 63),(R Z2426 u63 63)⟩,⟨Z3385,(R Z6770 u68 68),Z3385,Z3385⟩⟩,⟨⟨(R u7 Z723 7),(R (R Z4274 u90 90) u106 106),(R Z7734 u28 28),(R u7 Z723 7)⟩,⟨Z1717,(R (R (R Z5105 u20 20) u84 84) u106 106),Z1717,Z1717⟩,⟨Z2632,Z5700,Z2632,Z2632⟩,⟨Z3591,(R Z6868 u68 68),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3833,(R Z7076 u80 80),(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z1073 u117 117),(R Z4516 u106 106),(R Z1073 u117 117),(R Z1073 u117 117)⟩,⟨(R u40 Z1925 40),(R Z5238 u107 107),(R u40 Z1925 40),(R u40 Z1925 40)⟩,⟨(R u57 Z2939 57),(R Z6194 u28 28),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u7 Z337 7),(R Z4030 u12 12),(R Z7333 u28 28),(R u7 Z337 7)⟩,⟨(R (R Z1230 u84 84) u120 120),(R (R (R (R Z4753 u12 12) u20 20) u84 84) u91 91),(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,⟨Z2207,(R (R Z5364 u90 90) u107 107),Z2207,Z2207⟩,⟨(R u127 Z3244 127),(R Z6698 u44 44),(R u127 Z3244 127),(R u127 Z3244 127)⟩⟩,⟨⟨Z611,(R (R Z4170 u20 20) u84 84),Z7582,Z611⟩,⟨Z1555,Z5005,Z1555,Z1555⟩,⟨(R Z2503 u80 80),(R Z5492 u91 91),(R Z2503 u80 80),(R Z2503 u80 80)⟩,⟨Z3445,(R Z6794 u68 68),Z3445,Z3445⟩⟩,⟨⟨(R Z783 u12 12),(R Z4308 u90 90),(R (R Z7764 u28 28) u44 44),(R Z783 u12 12)⟩,⟨Z1754,(R (R Z5127 u20 20) u84 84),Z1754,Z1754⟩,⟨Z2660,(R (R Z5754 u106 106) u107 107),Z2660,Z2660⟩,⟨Z3627,Z6893,Z3627,Z3627⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3708,(R Z6940 u80 80),(R u1 Z14 1)⟩,⟨Z869,(R Z4350 u91 91),Z869,Z869⟩,⟨Z1791,(R (R (R Z5151 u20 20) u84 84) u106 106),Z1791,Z1791⟩,⟨(R (R Z2714 u84 84) u120 120),(R Z5805 u107 107),(R (R Z2714 u84 84) u120 120),(R (R Z2714 u84 84) u120 120)⟩⟩,⟨⟨Z269,Z3878,Z7152,Z269⟩,⟨Z1108,(R (R Z4575 u106 106) u117 117),Z1108,Z1108⟩,⟨(R u40 (R u7 Z1984 7) 40),(R (R Z5273 u106 106) u117 117),(R u40 (R u7 Z1984 7) 40),(R u40 (R u7 Z1984 7) 40)⟩,⟨(R u62 (R u57 Z2971 57) 62),Z6370,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4083 u106 106),(R (R Z7413 u28 28) u80 80),(R u65 Z424 65)⟩,⟨Z1353,(R (R (R Z4789 u12 12) u90 90) u106 106),Z1353,Z1353⟩,⟨(R (R Z2320 u46 46) u61 61),(R Z5401 u90 90),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3318,(R (R Z6733 u68 68) u80 80),Z3318,Z3318⟩⟩,⟨⟨Z654,(R Z4216 u106 106),Z7636,Z654⟩,⟨Z1643,(R (R Z5071 u20 20) u84 84),Z1643,Z1643⟩,⟨Z2563,(R (R Z5621 u107 107) u117 117),Z2563,Z2563⟩,⟨Z3501,(R Z6822 u68 68),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3752,(R (R Z6997 u28 28) u44 44),(R u65 Z30 65)⟩,⟨Z935,(R Z4406 u117 117),Z935,Z935⟩,⟨(R u40 Z1830 40),(R (R (R Z5174 u20 20) u84 84) u117 117),(R u40 Z1830 40),(R u40 Z1830 40)⟩,⟨(R u62 (R u56 Z2783 56) 62),(R Z5986 u68 68),(R u62 (R u56 Z2783 56) 62),(R u62 (R u56 Z2783 56) 62)⟩⟩,⟨⟨(R u7 Z302 7),(R (R (R Z3978 u12 12) u20 20) u84 84),Z7221,(R u7 Z302 7)⟩,⟨Z1129,Z4623,Z1129,Z1129⟩,⟨(R u40 Z2032 40),(R (R Z5313 u90 90) u91 91),(R u40 Z2032 40),(R u40 Z2032 40)⟩,⟨(R (R Z3093 u28 28) u64 64),Z6450,(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩⟩,⟨⟨(R Z488 u106 106),(R (R Z4123 u20 20) u84 84),(R (R Z7470 u44 44) u80 80),(R Z488 u106 106)⟩,⟨Z1461,(R (R Z4904 u20 20) u84 84),Z1461,Z1461⟩,⟨(R u126 Z2388 126),(R Z5443 u91 91),(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3353,(R Z6752 u68 68),Z3353,Z3353⟩⟩,⟨⟨(R Z702 u80 80),(R Z4258 u90 90),Z7698,(R Z702 u80 80)⟩,⟨(R u65 Z1692 65),(R (R (R Z5091 u20 20) u84 84) u91 91),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2602,(R Z5664 u106 106),Z2602,Z2602⟩,⟨Z3550,(R (R Z6847 u28 28) u68 68),Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3789,(R Z7053 u80 80),(R u65 Z66 65)⟩,⟨Z1034,(R Z4478 u107 107),Z1034,Z1034⟩,⟨Z1885,(R (R Z5204 u90 90) u117 117),Z1885,Z1885⟩,⟨(R (R Z2874 u117 117) u120 120),Z6074,(R (R Z2874 u117 117) u120 120),(R (R Z2874 u117 117) u120 120)⟩⟩,⟨⟨(R u71 Z325 71),(R Z4008 u12 12),(R Z7295 u80 80),(R u71 Z325 71)⟩,⟨(R u71 Z1169 71),Z4701,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u57 Z2099 57),(R Z5347 u90 90),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u126 Z3201 126),(R Z6562 u28 28),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨Z575,(R (R Z4148 u20 20) u84 84),(R Z7525 u28 28),Z575⟩,⟨(R Z1497 u125 125),(R Z4928 u107 107),(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨(R u127 Z2435 127),(R (R Z5467 u91 91) u106 106),(R u127 Z2435 127),(R u127 Z2435 127)⟩,⟨Z3412,(R (R Z6779 u68 68) u80 80),Z3412,Z3412⟩⟩,⟨⟨(R u71 Z746 71),(R (R Z4279 u90 90) u107 107),(R Z7740 u28 28),(R u71 Z746 71)⟩,⟨Z1726,(R (R (R Z5111 u20 20) u84 84) u117 117),Z1726,Z1726⟩,⟨Z2642,(R Z5715 u106 106),Z2642,Z2642⟩,⟨Z3596,(R (R Z6879 u44 44) u68 68),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3840,Z7088,(R Z164 u20 20)⟩,⟨Z1077,Z4531,Z1077,Z1077⟩,⟨(R Z1949 u46 46),Z5245,(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R u57 Z2946 57),Z6238,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u40 (R u7 Z341 7) 40),(R (R Z4050 u20 20) u84 84),Z7340,(R u40 (R u7 Z341 7) 40)⟩,⟨(R (R Z1234 u84 84) u120 120),(R (R (R Z4757 u12 12) u20 20) u84 84),(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,⟨(R Z2213 u44 44),(R Z5371 u90 90),(R Z2213 u44 44),(R Z2213 u44 44)⟩,⟨(R u127 Z3254 127),(R Z6714 u68 68),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z623,(R (R (R Z4176 u20 20) u84 84) u117 117),(R Z7591 u28 28),Z623⟩,⟨(R Z1578 u63 63),Z5040,(R Z1578 u63 63),(R Z1578 u63 63)⟩,⟨Z2507,(R Z5532 u106 106),Z2507,Z2507⟩,⟨Z3451,(R Z6799 u68 68),Z3451,Z3451⟩⟩,⟨⟨(R u1 Z817 1),(R Z4319 u91 91),(R Z7783 u44 44),(R u1 Z817 1)⟩,⟨Z1761,(R (R Z5131 u20 20) u84 84),Z1761,Z1761⟩,⟨Z2664,(R Z5761 u106 106),Z2664,Z2664⟩,⟨Z3642,Z6898,Z3642,Z3642⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3715,Z6964,(R u1 Z18 1)⟩,⟨Z884,(R Z4362 u91 91),Z884,Z884⟩,⟨(R Z1813 u107 107),(R (R (R Z5157 u20 20) u84 84) u107 107),(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨Z2729,Z5830,Z2729,Z2729⟩⟩,⟨⟨Z285,Z3899,(R Z7159 u44 44),Z285⟩,⟨Z1114,(R Z4584 u106 106),Z1114,Z1114⟩,⟨(R u7 Z1992 7),(R Z5279 u107 107),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z3018,(R Z6386 u44 44),Z3018,Z3018⟩⟩,⟨⟨(R u65 Z431 65),Z4091,(R Z7428 u80 80),(R u65 Z431 65)⟩,⟨(R Z1363 u28 28),(R (R Z4805 u12 12) u91 91),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2332,(R Z5410 u90 90),Z2332,Z2332⟩,⟨Z3323,(R Z6739 u68 68),Z3323,Z3323⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),Z4224,Z7654,(R (R Z676 u30 30) u46 46)⟩,⟨(R Z1656 u80 80),(R (R (R Z5076 u20 20) u84 84) u90 90),(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨Z2576,Z5630,Z2576,Z2576⟩,⟨Z3517,(R Z6830 u68 68),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3757,Z7009,(R u65 Z34 65)⟩,⟨(R Z942 u20 20),Z4423,(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1846,(R (R Z5181 u20 20) u84 84),Z1846,Z1846⟩,⟨(R u62 Z2790 62),(R Z6002 u68 68),(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨(R u7 Z308 7),(R (R Z3986 u12 12) u90 90),(R Z7248 u28 28),(R u7 Z308 7)⟩,⟨(R u7 Z1139 7),(R Z4636 u117 117),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u40 Z2041 40),(R (R (R Z5318 u90 90) u91 91) u107 107),(R u40 Z2041 40),(R u40 Z2041 40)⟩,⟨Z3105,(R Z6494 u28 28),Z3105,Z3105⟩⟩,⟨⟨(R (R Z492 u90 90) u106 106),(R (R (R Z4128 u20 20) u84 84) u90 90),(R Z7478 u80 80),(R (R Z492 u90 90) u106 106)⟩,⟨(R (R Z1471 u30 30) u61 61),(R (R Z4908 u20 20) u84 84),(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨Z2401,(R Z5447 u91 91),Z2401,Z2401⟩,⟨Z3372,(R Z6756 u68 68),Z3372,Z3372⟩⟩,⟨⟨(R u7 Z707 7),(R Z4263 u90 90),Z7712,(R u7 Z707 7)⟩,⟨(R u65 Z1700 65),(R (R (R Z5095 u20 20) u84 84) u91 91),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2611,(R Z5672 u107 107),Z2611,Z2611⟩,⟨Z3568,(R Z6856 u68 68),Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3806,Z7059,(R u65 Z70 65)⟩,⟨Z1046,Z4491,Z1046,Z1046⟩,⟨Z1898,(R Z5211 u91 91),Z1898,Z1898⟩,⟨(R u56 Z2885 56),Z6098,(R u56 Z2885 56),(R u56 Z2885 56)⟩⟩,⟨⟨(R u71 Z329 71),(R (R Z4014 u12 12) u107 107),(R Z7301 u80 80),(R u71 Z329 71)⟩,⟨(R u71 Z1175 71),(R Z4715 u117 117),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u121 Z2128 121),(R (R Z5353 u90 90) u106 106),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u126 Z3205 126),Z6602,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R (R Z593 u68 68) u80 80),(R (R (R Z4154 u20 20) u84 84) u107 107),Z7546,(R (R Z593 u68 68) u80 80)⟩,⟨(R u126 Z1535 126),(R Z4950 u90 90),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R Z2449 u107 107),(R (R Z5474 u91 91) u107 107),(R Z2449 u107 107),(R Z2449 u107 107)⟩,⟨Z3422,(R (R Z6784 u68 68) u80 80),Z3422,Z3422⟩⟩,⟨⟨(R Z754 u80 80),(R Z4284 u90 90),(R Z7748 u28 28),(R Z754 u80 80)⟩,⟨Z1734,(R (R (R Z5117 u20 20) u84 84) u106 106),Z1734,Z1734⟩,⟨Z2647,Z5730,Z2647,Z2647⟩,⟨Z3611,Z6885,Z3611,Z3611⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z3860,Z7101,(R u7 (R u1 Z205 1) 7)⟩,⟨Z1083,Z4545,Z1083,Z1083⟩,⟨Z1959,Z5250,Z1959,Z1959⟩,⟨(R u121 Z2951 121),Z6286,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u71 Z363 71),Z4056,(R Z7354 u28 28),(R u71 Z363 71)⟩,⟨(R u57 Z1248 57),(R (R (R Z4761 u12 12) u20 20) u84 84),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2288,(R (R Z5376 u90 90) u106 106),Z2288,Z2288⟩,⟨(R u127 (R Z3258 u125 125) 127),(R Z6718 u68 68),(R u127 (R Z3258 u125 125) 127),(R u127 (R Z3258 u125 125) 127)⟩⟩,⟨⟨Z631,(R Z4190 u90 90),(R Z7596 u28 28),Z631⟩,⟨(R u127 Z1594 127),(R (R (R Z5058 u20 20) u84 84) u91 91),(R u127 Z1594 127),(R u127 Z1594 127)⟩,⟨(R u57 Z2518 57),(R Z5582 u117 117),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3456,(R (R Z6808 u28 28) u68 68),Z3456,Z3456⟩⟩,⟨⟨(R u1 Z827 1),(R Z4325 u91 91),(R Z7799 u44 44),(R u1 Z827 1)⟩,⟨Z1765,(R (R Z5136 u20 20) u84 84),Z1765,Z1765⟩,⟨Z2668,(R (R Z5770 u106 106) u117 117),Z2668,Z2668⟩,⟨Z3649,Z6910,Z3649,Z3649⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3722,Z6976,(R u65 Z22 65)⟩,⟨Z909,(R Z4383 u106 106),Z909,Z909⟩,⟨(R Z1817 u107 107),(R (R (R Z5163 u20 20) u84 84) u107 107),(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R Z2741 u61 61),(R Z5858 u117 117),(R Z2741 u61 61),(R Z2741 u61 61)⟩⟩,⟨⟨Z290,Z3931,Z7181,Z290⟩,⟨Z1119,(R Z4595 u107 107),Z1119,Z1119⟩,⟨(R u7 Z1997 7),(R Z5288 u117 117),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u57 Z3032 57),(R Z6409 u28 28),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z459,Z4102,(R (R Z7447 u28 28) u80 80),Z459⟩,⟨Z1439,(R (R Z4849 u12 12) u106 106),Z1439,Z1439⟩,⟨(R Z2342 u125 125),(R (R Z5427 u91 91) u117 117),(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨Z3328,(R (R Z6744 u44 44) u68 68),Z3328,Z3328⟩⟩,⟨⟨Z685,Z4231,Z7671,Z685⟩,⟨(R u1 Z1663 1),(R (R (R Z5080 u20 20) u84 84) u90 90),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2585,(R Z5639 u117 117),Z2585,Z2585⟩,⟨Z3524,(R Z6837 u68 68),Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3764,(R Z7018 u44 44),(R u1 Z38 1)⟩,⟨(R Z966 u84 84),(R Z4432 u106 106),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R (R Z1866 u68 68) u104 104),(R Z5196 u90 90),(R (R Z1866 u68 68) u104 104),(R (R Z1866 u68 68) u104 104)⟩,⟨(R u126 Z2818 126),(R Z6022 u68 68),(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R u7 Z316 7),(R Z3995 u12 12),(R Z7254 u28 28),(R u7 Z316 7)⟩,⟨(R u7 Z1146 7),Z4665,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u56 (R u40 Z2049 40) 56),(R (R (R Z5323 u90 90) u91 91) u117 117),(R u56 (R u40 Z2049 40) 56),(R u56 (R u40 Z2049 40) 56)⟩,⟨Z3115,Z6510,Z3115,Z3115⟩⟩,⟨⟨(R Z515 u12 12),(R (R Z4134 u20 20) u84 84),Z7495,(R Z515 u12 12)⟩,⟨Z1479,(R (R Z4914 u20 20) u84 84),Z1479,Z1479⟩,⟨Z2406,(R (R Z5454 u91 91) u106 106),Z2406,Z2406⟩,⟨Z3378,(R Z6762 u68 68),Z3378,Z3378⟩⟩,⟨⟨(R u7 Z716 7),(R Z4268 u90 90),Z7721,(R u7 Z716 7)⟩,⟨Z1706,(R (R (R Z5100 u20 20) u84 84) u91 91),Z1706,Z1706⟩,⟨Z2619,Z5691,Z2619,Z2619⟩,⟨Z3574,(R Z6863 u68 68),Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3826,(R Z7070 u80 80),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1054,Z4506,Z1054,Z1054⟩,⟨(R Z1920 u117 117),(R (R Z5218 u91 91) u117 117),(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R u56 (R u40 Z2897 40) 56),Z6142,(R u56 (R u40 Z2897 40) 56),(R u56 (R u40 Z2897 40) 56)⟩⟩,⟨⟨(R u71 Z333 71),(R Z4020 u12 12),(R Z7322 u28 28),(R u71 Z333 71)⟩,⟨(R Z1203 u20 20),(R (R Z4741 u12 12) u106 106),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R (R Z2159 u44 44) u46 46),(R Z5357 u90 90),(R (R Z2159 u44 44) u46 46),(R (R Z2159 u44 44) u46 46)⟩,⟨(R u126 Z3209 126),Z6650,(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R (R Z598 u68 68) u80 80),(R (R Z4162 u20 20) u84 84),(R Z7568 u28 28),(R (R Z598 u68 68) u80 80)⟩,⟨(R u126 Z1546 126),(R Z4964 u91 91),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨Z2481,(R Z5481 u91 91),Z2481,Z2481⟩,⟨Z3428,(R (R (R Z6789 u44 44) u68 68) u80 80),Z3428,Z3428⟩⟩,⟨⟨Z778,(R (R Z4300 u90 90) u117 117),(R (R Z7755 u28 28) u44 44),Z778⟩,⟨Z1741,(R (R Z5121 u20 20) u84 84),Z1741,Z1741⟩,⟨Z2656,(R Z5739 u117 117),Z2656,Z2656⟩,⟨Z3616,Z6889,Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z3864,Z7122,(R u71 (R u65 Z231 65) 71)⟩,⟨(R Z1098 u30 30),(R (R Z4556 u106 106) u107 107),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨(R Z1971 u104 104),Z5261,(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R u121 Z2956 121),(R Z6321 u80 80),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4062 u91 91),(R Z7359 u28 28),(R u1 Z392 1)⟩,⟨(R u121 Z1280 121),(R (R (R Z4766 u12 12) u20 20) u84 84),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R (R Z2292 u106 106) u107 107),(R (R Z5383 u90 90) u107 107),(R (R Z2292 u106 106) u107 107),(R (R Z2292 u106 106) u107 107)⟩,⟨(R u127 (R Z3263 u125 125) 127),(R Z6722 u68 68),(R u127 (R Z3263 u125 125) 127),(R u127 (R Z3263 u125 125) 127)⟩⟩,⟨⟨Z641,(R Z4196 u91 91),Z7606,Z641⟩,⟨Z1614,(R (R Z5062 u20 20) u84 84),Z1614,Z1614⟩,⟨(R u57 Z2525 57),(R Z5604 u117 117),(R u57 Z2525 57),(R u57 Z2525 57)⟩,⟨Z3471,(R Z6812 u68 68),Z3471,Z3471⟩⟩,⟨⟨(R u65 Z847 65),(R (R Z4331 u91 91) u106 106),Z7806,(R u65 Z847 65)⟩,⟨Z1770,(R (R Z5141 u20 20) u84 84),Z1770,Z1770⟩,⟨(R u56 Z2677 56),(R Z5777 u106 106),(R u56 Z2677 56),(R u56 Z2677 56)⟩,⟨Z3665,(R Z6922 u28 28),Z3665,Z3665⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3691,(R (R Z6936 u28 28) u80 80),(R u1 Z7 1)⟩,⟨(R u65 Z856 65),(R Z4338 u91 91),Z7832,(R u65 Z856 65)⟩,⟨Z1787,(R (R (R (R Z5148 u20 20) u84 84) u106 106) u107 107),Z1787,Z1787⟩,⟨Z2700,(R (R Z5798 u107 107) u117 117),Z2700,Z2700⟩⟩,⟨⟨Z265,Z3875,Z7145,Z265⟩,⟨Z1104,(R Z4567 u106 106),Z1104,Z1104⟩,⟨(R Z1976 u104 104),(R Z5269 u106 106),(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨(R (R u121 Z2964 121) u125 125),Z6350,(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨(R u65 Z418 65),Z4078,(R Z7379 u44 44),(R u65 Z418 65)⟩,⟨(R (R Z1311 u28 28) u30 30),(R Z4776 u12 12),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨(R (R Z2316 u46 46) u61 61),(R (R Z5393 u90 90) u117 117),(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨(R u126 Z3303 126),(R Z6729 u68 68),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨Z651,Z4212,Z7620,Z651⟩,⟨Z1634,(R (R Z5067 u20 20) u84 84),Z1634,Z1634⟩,⟨(R u121 Z2548 121),(R (R Z5613 u106 106) u117 117),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3495,(R (R Z6819 u28 28) u68 68),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3739,(R Z6993 u28 28),(R u65 Z27 65)⟩,⟨(R Z915 u90 90),Z4396,(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R u40 Z1824 40),(R (R Z5170 u20 20) u84 84),(R u40 Z1824 40),(R u40 Z1824 40)⟩,⟨(R u62 Z2777 62),(R Z5974 u68 68),(R u62 Z2777 62),(R u62 Z2777 62)⟩⟩,⟨⟨Z295,(R Z3974 u12 12),Z7209,Z295⟩,⟨Z1126,(R Z4614 u107 107),Z1126,Z1126⟩,⟨(R u71 Z2022 71),Z5301,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u127 (R u121 Z3055 121) 127),Z6426,(R u127 (R u121 Z3055 121) 127),(R u127 (R u121 Z3055 121) 127)⟩⟩,⟨⟨Z467,Z4115,(R Z7461 u80 80),Z467⟩,⟨(R (R Z1445 u84 84) u91 91),(R Z4877 u12 12),(R (R Z1445 u84 84) u91 91),(R (R Z1445 u84 84) u91 91)⟩,⟨(R u126 Z2377 126),(R Z5437 u91 91),(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3341,(R (R Z6749 u68 68) u80 80),Z3341,Z3341⟩⟩,⟨⟨(R Z699 u80 80),(R (R Z4254 u90 90) u91 91),(R Z7691 u28 28),(R Z699 u80 80)⟩,⟨(R u1 Z1675 1),(R (R (R Z5086 u20 20) u84 84) u90 90),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨Z2596,(R Z5659 u117 117),Z2596,Z2596⟩,⟨Z3546,(R (R (R Z6844 u28 28) u44 44) u68 68),Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3782,Z7037,(R u1 Z43 1)⟩,⟨Z1025,(R Z4455 u117 117),Z1025,Z1025⟩,⟨Z1871,(R Z5201 u90 90),Z1871,Z1871⟩,⟨(R Z2851 u63 63),Z6058,(R Z2851 u63 63),(R Z2851 u63 63)⟩⟩,⟨⟨(R u71 Z321 71),(R Z4002 u12 12),Z7276,(R u71 Z321 71)⟩,⟨(R u71 Z1163 71),(R Z4679 u117 117),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u57 Z2091 57),(R Z5344 u90 90),(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨Z3123,(R Z6542 u28 28),Z3123,Z3123⟩⟩,⟨⟨(R (R Z543 u91 91) u107 107),(R (R Z4144 u20 20) u84 84),Z7515,(R (R Z543 u91 91) u107 107)⟩,⟨Z1490,(R Z4921 u90 90),Z1490,Z1490⟩,⟨(R Z2427 u63 63),(R (R (R Z5464 u91 91) u106 106) u107 107),(R Z2427 u63 63),(R Z2427 u63 63)⟩,⟨Z3386,(R Z6771 u68 68),Z3386,Z3386⟩⟩,⟨⟨(R u7 Z725 7),(R (R Z4275 u90 90) u106 106),(R Z7735 u28 28),(R u7 Z725 7)⟩,⟨Z1720,(R (R (R Z5106 u20 20) u84 84) u107 107),Z1720,Z1720⟩,⟨Z2634,(R Z5703 u117 117),Z2634,Z2634⟩,⟨Z3593,(R Z6871 u68 68),Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3835,(R Z7081 u80 80),(R u71 (R u65 Z127 65) 71)⟩,⟨(R Z1074 u117 117),(R Z4520 u107 107),(R Z1074 u117 117),(R Z1074 u117 117)⟩,⟨(R u40 Z1928 40),Z5239,(R u40 Z1928 40),(R u40 Z1928 40)⟩,⟨(R u57 Z2940 57),Z6206,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u40 (R u7 Z338 7) 40),(R (R Z4036 u12 12) u117 117),Z7334,(R u40 (R u7 Z338 7) 40)⟩,⟨(R (R Z1231 u84 84) u120 120),(R (R (R Z4754 u12 12) u20 20) u84 84),(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨Z2209,(R Z5365 u90 90),Z2209,Z2209⟩,⟨(R u127 Z3245 127),Z6702,(R u127 Z3245 127),(R u127 Z3245 127)⟩⟩,⟨⟨Z615,(R (R Z4171 u20 20) u84 84),(R Z7588 u28 28),Z615⟩,⟨Z1558,(R Z5008 u117 117),Z1558,Z1558⟩,⟨(R (R Z2504 u80 80) u104 104),(R Z5497 u91 91),(R (R Z2504 u80 80) u104 104),(R (R Z2504 u80 80) u104 104)⟩,⟨Z3446,(R Z6795 u68 68),Z3446,Z3446⟩⟩,⟨⟨(R Z784 u12 12),(R Z4314 u91 91),(R Z7768 u28 28),(R Z784 u12 12)⟩,⟨Z1757,(R (R (R Z5128 u20 20) u84 84) u106 106),Z1757,Z1757⟩,⟨Z2661,(R (R Z5755 u106 106) u107 107),Z2661,Z2661⟩,⟨Z3632,Z6894,Z3632,Z3632⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3710,Z6952,(R u1 Z15 1)⟩,⟨Z873,(R Z4352 u91 91),Z873,Z873⟩,⟨Z1792,(R (R (R Z5152 u20 20) u84 84) u106 106),Z1792,Z1792⟩,⟨(R (R Z2715 u84 84) u120 120),(R (R Z5807 u107 107) u117 117),(R (R Z2715 u84 84) u120 120),(R (R Z2715 u84 84) u120 120)⟩⟩,⟨⟨Z270,Z3879,(R Z7154 u44 44),Z270⟩,⟨Z1110,(R (R Z4576 u106 106) u117 117),Z1110,Z1110⟩,⟨(R u40 (R u7 Z1986 7) 40),(R Z5275 u106 106),(R u40 (R u7 Z1986 7) 40),(R u40 (R u7 Z1986 7) 40)⟩,⟨(R u62 (R u57 Z2972 57) 62),Z6374,(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4086 u107 107),(R Z7416 u80 80),(R u65 Z427 65)⟩,⟨Z1355,(R (R Z4797 u12 12) u90 90),Z1355,Z1355⟩,⟨Z2323,(R Z5403 u90 90),Z2323,Z2323⟩,⟨Z3319,(R Z6735 u68 68),Z3319,Z3319⟩⟩,⟨⟨Z657,(R Z4218 u107 107),Z7637,Z657⟩,⟨Z1650,(R (R (R (R Z5073 u20 20) u84 84) u90 90) u91 91),Z1650,Z1650⟩,⟨Z2566,(R Z5623 u107 107),Z2566,Z2566⟩,⟨Z3503,(R Z6823 u68 68),Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3753,(R Z6999 u28 28),(R u65 Z31 65)⟩,⟨(R Z938 u20 20),(R Z4408 u117 117),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R u40 Z1831 40),(R (R Z5176 u20 20) u84 84),(R u40 Z1831 40),(R u40 Z1831 40)⟩,⟨(R u62 (R u56 Z2786 56) 62),(R (R Z5990 u28 28) u68 68),(R u62 (R u56 Z2786 56) 62),(R u62 (R u56 Z2786 56) 62)⟩⟩,⟨⟨(R u7 Z304 7),(R (R (R Z3979 u12 12) u20 20) u84 84),Z7232,(R u7 Z304 7)⟩,⟨(R u7 Z1132 7),Z4624,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u40 Z2035 40),(R (R Z5315 u90 90) u91 91),(R u40 Z2035 40),(R u40 Z2035 40)⟩,⟨(R (R (R Z3094 u28 28) u44 44) u64 64),Z6469,(R (R (R Z3094 u28 28) u44 44) u64 64),(R (R (R Z3094 u28 28) u44 44) u64 64)⟩⟩,⟨⟨(R (R Z489 u90 90) u106 106),(R (R Z4124 u20 20) u84 84),(R Z7472 u80 80),(R (R Z489 u90 90) u106 106)⟩,⟨Z1464,(R (R (R Z4905 u20 20) u84 84) u90 90),Z1464,Z1464⟩,⟨(R u126 Z2390 126),(R (R Z5444 u91 91) u106 106),(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3355,(R Z6753 u68 68),Z3355,Z3355⟩⟩,⟨⟨Z703,(R Z4259 u90 90),Z7699,Z703⟩,⟨(R u65 Z1694 65),(R (R (R (R Z5092 u20 20) u84 84) u91 91) u106 106),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2607,(R Z5665 u106 106),Z2607,Z2607⟩,⟨Z3563,(R Z6848 u68 68),Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3801,Z7055,(R u65 Z67 65)⟩,⟨Z1038,(R Z4480 u107 107),Z1038,Z1038⟩,⟨Z1893,(R Z5206 u90 90),Z1893,Z1893⟩,⟨(R u56 (R u40 Z2881 40) 56),Z6077,(R u56 (R u40 Z2881 40) 56),(R u56 (R u40 Z2881 40) 56)⟩⟩,⟨⟨(R u71 Z326 71),(R (R Z4010 u12 12) u106 106),(R (R Z7297 u28 28) u80 80),(R u71 Z326 71)⟩,⟨(R u71 Z1171 71),Z4702,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u57 Z2100 57),(R (R Z5348 u90 90) u117 117),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u126 Z3202 126),Z6577,(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨Z576,(R (R (R Z4150 u20 20) u84 84) u106 106),Z7533,Z576⟩,⟨(R Z1498 u125 125),Z4932,(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨(R u127 Z2437 127),(R (R (R Z5469 u91 91) u106 106) u117 117),(R u127 Z2437 127),(R u127 Z2437 127)⟩,⟨Z3413,(R (R Z6780 u68 68) u80 80),Z3413,Z3413⟩⟩,⟨⟨(R u71 Z748 71),(R Z4281 u90 90),(R Z7741 u28 28),(R u71 Z748 71)⟩,⟨Z1729,(R (R Z5113 u20 20) u84 84),Z1729,Z1729⟩,⟨Z2644,(R (R Z5721 u107 107) u117 117),Z2644,Z2644⟩,⟨Z3608,(R Z6882 u68 68),Z3608,Z3608⟩⟩⟩,⟨⟨⟨(R (R Z166 u12 12) u20 20),Z3854,Z7089,(R (R Z166 u12 12) u20 20)⟩,⟨Z1079,(R Z4537 u117 117),Z1079,Z1079⟩,⟨Z1955,Z5247,Z1955,Z1955⟩,⟨(R u57 Z2947 57),Z6245,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u7 Z342 7),(R (R Z4051 u20 20) u84 84),Z7342,(R u7 Z342 7)⟩,⟨Z1235,(R (R (R (R Z4758 u12 12) u20 20) u84 84) u106 106),Z1235,Z1235⟩,⟨Z2285,(R (R (R Z5373 u90 90) u106 106) u107 107),Z2285,Z2285⟩,⟨(R u127 Z3255 127),(R Z6715 u68 68),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨Z625,(R (R Z4182 u20 20) u84 84),(R (R Z7593 u28 28) u44 44),Z625⟩,⟨(R u127 Z1583 127),(R Z5043 u117 117),(R u127 Z1583 127),(R u127 Z1583 127)⟩,⟨(R u57 Z2509 57),(R Z5538 u117 117),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3452,(R Z6804 u68 68),Z3452,Z3452⟩⟩,⟨⟨(R u1 Z821 1),(R Z4320 u91 91),Z7784,(R u1 Z821 1)⟩,⟨(R Z1762 u106 106),(R (R Z5132 u20 20) u84 84),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2665,(R Z5762 u106 106),Z2665,Z2665⟩,⟨Z3644,Z6899,Z3644,Z3644⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3716,Z6965,(R u65 Z19 65)⟩,⟨(R Z885 u20 20),(R Z4364 u91 91),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z1814,(R (R (R Z5158 u20 20) u84 84) u107 107),Z1814,Z1814⟩,⟨Z2735,(R Z5833 u117 117),Z2735,Z2735⟩⟩,⟨⟨Z287,(R (R Z3903 u20 20) u84 84),Z7161,Z287⟩,⟨Z1115,(R Z4591 u107 107),Z1115,Z1115⟩,⟨(R u7 Z1993 7),(R (R Z5281 u107 107) u117 117),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u57 Z3020 57),Z6394,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z436,Z4094,(R Z7437 u80 80),Z436⟩,⟨(R Z1364 u28 28),(R (R Z4806 u12 12) u91 91),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2334,(R (R Z5413 u90 90) u117 117),Z2334,Z2334⟩,⟨Z3325,(R Z6740 u68 68),Z3325,Z3325⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),Z4226,Z7661,(R (R Z677 u30 30) u46 46)⟩,⟨(R Z1657 u80 80),(R (R (R Z5077 u20 20) u84 84) u90 90),(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨Z2579,(R Z5634 u117 117),Z2579,Z2579⟩,⟨Z3519,(R Z6831 u68 68),Z3519,Z3519⟩⟩⟩,⟨⟨⟨Z35,Z3760,Z7010,Z35⟩,⟨Z943,Z4427,Z943,Z943⟩,⟨Z1847,(R (R (R Z5183 u20 20) u84 84) u117 117),Z1847,Z1847⟩,⟨(R u62 Z2792 62),(R Z6005 u68 68),(R u62 Z2792 62),(R u62 Z2792 62)⟩⟩,⟨⟨(R u7 Z310 7),(R (R Z3988 u12 12) u90 90),(R Z7250 u28 28),(R u7 Z310 7)⟩,⟨(R u7 Z1141 7),Z4644,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u56 (R u40 Z2042 40) 56),(R (R Z5319 u90 90) u91 91),(R u56 (R u40 Z2042 40) 56),(R u56 (R u40 Z2042 40) 56)⟩,⟨Z3106,Z6502,Z3106,Z3106⟩⟩,⟨⟨Z493,(R (R (R Z4130 u20 20) u84 84) u91 91),(R (R Z7484 u44 44) u80 80),Z493⟩,⟨(R (R Z1472 u30 30) u61 61),(R (R Z4909 u20 20) u84 84),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨Z2402,(R Z5448 u91 91),Z2402,Z2402⟩,⟨Z3373,(R Z6757 u68 68),Z3373,Z3373⟩⟩,⟨⟨(R u7 Z710 7),(R Z4264 u90 90),(R Z7714 u44 44),(R u7 Z710 7)⟩,⟨(R u65 Z1701 65),(R (R (R Z5096 u20 20) u84 84) u91 91),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2612,(R Z5683 u117 117),Z2612,Z2612⟩,⟨Z3569,(R Z6857 u68 68),Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3821,Z7061,(R u65 Z71 65)⟩,⟨Z1047,Z4496,Z1047,Z1047⟩,⟨Z1899,(R (R Z5213 u91 91) u107 107),Z1899,Z1899⟩,⟨(R u56 (R u40 Z2888 40) 56),Z6114,(R u56 (R u40 Z2888 40) 56),(R u56 (R u40 Z2888 40) 56)⟩⟩,⟨⟨(R u71 Z330 71),(R (R Z4016 u12 12) u107 107),Z7313,(R u71 Z330 71)⟩,⟨Z1182,(R Z4716 u117 117),Z1182,Z1182⟩,⟨(R (R Z2131 u106 106) u107 107),(R (R Z5354 u90 90) u107 107),(R (R Z2131 u106 106) u107 107),(R (R Z2131 u106 106) u107 107)⟩,⟨(R u126 Z3206 126),Z6622,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R (R Z594 u68 68) u80 80),(R (R (R Z4156 u20 20) u84 84) u107 107),Z7550,(R (R Z594 u68 68) u80 80)⟩,⟨(R u126 Z1536 126),(R Z4952 u91 91),(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨Z2454,(R (R Z5475 u91 91) u107 107),Z2454,Z2454⟩,⟨Z3424,(R (R Z6785 u68 68) u80 80),Z3424,Z3424⟩⟩,⟨⟨Z761,(R Z4288 u90 90),(R (R Z7750 u28 28) u44 44),Z761⟩,⟨Z1735,(R (R (R Z5118 u20 20) u84 84) u107 107),Z1735,Z1735⟩,⟨Z2649,Z5732,Z2649,Z2649⟩,⟨Z3613,(R Z6886 u80 80),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z3861,Z7111,(R u7 (R u1 Z206 1) 7)⟩,⟨Z1086,Z4548,Z1086,Z1086⟩,⟨Z1960,(R Z5254 u117 117),Z1960,Z1960⟩,⟨(R u121 Z2952 121),(R Z6294 u80 80),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R (R (R Z386 u68 68) u80 80) u104 104),(R Z4058 u90 90),(R Z7355 u28 28),(R (R (R Z386 u68 68) u80 80) u104 104)⟩,⟨(R u57 Z1250 57),(R (R (R Z4762 u12 12) u20 20) u84 84),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R (R Z2289 u106 106) u107 107),(R (R (R Z5378 u90 90) u106 106) u117 117),(R (R Z2289 u106 106) u107 107),(R (R Z2289 u106 106) u107 107)⟩,⟨(R u127 (R Z3259 u125 125) 127),(R Z6719 u68 68),(R u127 (R Z3259 u125 125) 127),(R u127 (R Z3259 u125 125) 127)⟩⟩,⟨⟨Z632,(R Z4191 u90 90),Z7598,Z632⟩,⟨(R u127 Z1595 127),(R (R Z5059 u20 20) u84 84),(R u127 Z1595 127),(R u127 Z1595 127)⟩,⟨(R u57 Z2521 57),(R Z5588 u106 106),(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3458,(R Z6809 u68 68),Z3458,Z3458⟩⟩,⟨⟨(R u65 Z840 65),(R Z4326 u91 91),Z7800,(R u65 Z840 65)⟩,⟨Z1766,(R (R (R Z5138 u20 20) u84 84) u106 106),Z1766,Z1766⟩,⟨Z2669,(R Z5772 u106 106),Z2669,Z2669⟩,⟨Z3651,Z6911,Z3651,Z3651⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3733,Z6980,(R u65 Z23 65)⟩,⟨(R (R Z911 u84 84) u90 90),(R Z4384 u106 106),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1818,(R (R Z5165 u20 20) u84 84),Z1818,Z1818⟩,⟨(R Z2743 u61 61),(R Z5954 u68 68),(R Z2743 u61 61),(R Z2743 u61 61)⟩⟩,⟨⟨Z291,(R Z3939 u107 107),Z7182,Z291⟩,⟨Z1121,(R Z4596 u107 107),Z1121,Z1121⟩,⟨(R u71 Z2016 71),Z5290,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u57 Z3033 57),(R Z6410 u28 28),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z460,Z4104,(R (R (R Z7449 u28 28) u44 44) u80 80),Z460⟩,⟨(R (R (R Z1441 u84 84) u90 90) u91 91),(R Z4853 u12 12),(R (R (R Z1441 u84 84) u90 90) u91 91),(R (R (R Z1441 u84 84) u90 90) u91 91)⟩,⟨(R Z2344 u125 125),(R Z5429 u91 91),(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨Z3333,(R Z6745 u68 68),Z3333,Z3333⟩⟩,⟨⟨Z686,Z4232,Z7675,Z686⟩,⟨(R u1 Z1666 1),(R (R (R Z5081 u20 20) u84 84) u90 90),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2586,(R Z5648 u117 117),Z2586,Z2586⟩,⟨Z3525,(R (R Z6839 u28 28) u68 68),Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3775,Z7020,(R u1 Z39 1)⟩,⟨(R (R Z967 u84 84) u91 91),(R Z4434 u107 107),(R (R Z967 u84 84) u91 91),(R (R Z967 u84 84) u91 91)⟩,⟨(R (R Z1867 u68 68) u104 104),(R Z5197 u90 90),(R (R Z1867 u68 68) u104 104),(R (R Z1867 u68 68) u104 104)⟩,⟨(R (R Z2821 u117 117) u120 120),(R Z6026 u68 68),(R (R Z2821 u117 117) u120 120),(R (R Z2821 u117 117) u120 120)⟩⟩,⟨⟨(R u7 Z317 7),(R Z3996 u12 12),Z7259,(R u7 Z317 7)⟩,⟨(R u7 Z1148 7),Z4666,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u40 Z2052 40),(R (R Z5325 u90 90) u91 91),(R u40 Z2052 40),(R u40 Z2052 40)⟩,⟨Z3117,(R Z6518 u44 44),Z3117,Z3117⟩⟩,⟨⟨(R Z518 u12 12),(R (R Z4136 u20 20) u84 84),Z7505,(R Z518 u12 12)⟩,⟨Z1481,(R (R Z4915 u20 20) u84 84),Z1481,Z1481⟩,⟨Z2408,(R Z5456 u91 91),Z2408,Z2408⟩,⟨Z3380,(R (R Z6764 u68 68) u80 80),Z3380,Z3380⟩⟩,⟨⟨(R u7 Z719 7),(R Z4270 u90 90),Z7722,(R u7 Z719 7)⟩,⟨Z1712,(R (R Z5102 u20 20) u84 84),Z1712,Z1712⟩,⟨Z2620,Z5693,Z2620,Z2620⟩,⟨Z3575,(R (R Z6865 u44 44) u68 68),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3827,(R (R Z7072 u28 28) u80 80),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1060,Z4507,Z1060,Z1060⟩,⟨(R Z1921 u117 117),(R Z5220 u91 91),(R Z1921 u117 117),(R Z1921 u117 117)⟩,⟨(R (R u56 Z2900 56) u64 64),Z6145,(R (R u56 Z2900 56) u64 64),(R (R u56 Z2900 56) u64 64)⟩⟩,⟨⟨Z334,(R Z4023 u12 12),Z7325,Z334⟩,⟨Z1210,(R (R Z4742 u12 12) u107 107),Z1210,Z1210⟩,⟨(R Z2161 u46 46),(R (R Z5359 u90 90) u117 117),(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨(R u126 (R Z3210 u125 125) 126),Z6665,(R u126 (R Z3210 u125 125) 126),(R u126 (R Z3210 u125 125) 126)⟩⟩,⟨⟨Z599,(R (R Z4164 u20 20) u84 84),Z7572,Z599⟩,⟨(R Z1547 u90 90),(R Z4970 u107 107),(R Z1547 u90 90),(R Z1547 u90 90)⟩,⟨Z2486,(R (R Z5484 u91 91) u117 117),Z2486,Z2486⟩,⟨Z3430,(R (R Z6790 u68 68) u80 80),Z3430,Z3430⟩⟩,⟨⟨(R Z779 u12 12),(R Z4305 u90 90),(R Z7756 u28 28),(R Z779 u12 12)⟩,⟨Z1744,(R (R Z5122 u20 20) u84 84),Z1744,Z1744⟩,⟨Z2657,Z5741,Z2657,Z2657⟩,⟨Z3618,Z6890,Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z3866,(R Z7130 u28 28),(R u71 (R u65 Z232 65) 71)⟩,⟨(R Z1100 u30 30),(R Z4559 u106 106),(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨(R Z1972 u104 104),Z5262,(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R u121 Z2957 121),(R Z6322 u80 80),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u1 Z395 1),(R Z4063 u91 91),Z7364,(R u1 Z395 1)⟩,⟨(R (R Z1282 u90 90) u91 91),(R (R Z4768 u12 12) u90 90),(R (R Z1282 u90 90) u91 91),(R (R Z1282 u90 90) u91 91)⟩,⟨(R Z2293 u107 107),(R (R (R Z5386 u90 90) u107 107) u117 117),(R Z2293 u107 107),(R Z2293 u107 107)⟩,⟨(R u127 (R u126 Z3291 126) 127),(R Z6723 u68 68),(R u127 (R u126 Z3291 126) 127),(R u127 (R u126 Z3291 126) 127)⟩⟩,⟨⟨Z644,Z4199,Z7612,Z644⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z5063 u20 20) u84 84) u106 106),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R u121 Z2535 121),Z5606,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3472,(R Z6815 u68 68),Z3472,Z3472⟩⟩,⟨⟨(R u65 Z849 65),(R (R Z4332 u91 91) u106 106),(R Z7813 u44 44),(R u65 Z849 65)⟩,⟨Z1771,(R (R Z5142 u20 20) u84 84),Z1771,Z1771⟩,⟨(R u56 Z2678 56),(R (R Z5784 u106 106) u117 117),(R u56 Z2678 56),(R u56 Z2678 56)⟩,⟨Z3670,Z6923,Z3670,Z3670⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33389 ok33389)
