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
private def s32329 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3506539) (lf 8560181070686570725444) (lf 57349)) (node (lf 87046201075363972919787536) (lf 1116998268757737496) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 7047028807) (lf 1116994970223018042) (lf 7047028807) (lf 7047028807)) (node (lf 139654017433774) (lf 999900281473581064) (lf 139654017433774) (lf 139654017433774))) (node (node (lf 9740205143286557491204) (lf 864776894657298443) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 837765199679471754) (lf 9150422815860589019164) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 14966972615) (lf 1035951066711900256) (lf 14966972615) (lf 14966972615)) (node (lf 9445854497302812360920) (lf 1044936278015803404) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 3288604689) (lf 136347495333899) (lf 3288604689) (lf 3288604689)) (node (lf 3557187603) (lf 123157785346106) (lf 3557187603) (lf 3557187603)) (node (lf 17114587295) (lf 101165808181280) (lf 17114587295) (lf 17114587295)) (node (lf 3244303) (lf 7305649325995941199894) (lf 3244303) (lf 3244303))) (node (node (lf 87421711769747) (lf 1117019160485757030) (lf 87421711769747) (lf 87421711769747)) (node (lf 141300197630113) (lf 1035922479140732972) (lf 141300197630113) (lf 141300197630113)) (node (lf 131407143526599) (lf 828739306377019400) (lf 131407143526599) (lf 131407143526599)) (node (lf 3309887) (lf 118759605174308) (lf 3309887) (lf 3309887)))) (node (node (node (lf 1335429) (lf 3506553) (lf 1335429) (lf 1335429)) (node (lf 2885984291) (lf 125351037157400) (lf 2885984291) (lf 2885984291)) (node (lf 128107668906121) (lf 918844280784126024) (lf 128107668906121) (lf 128107668906121)) (node (lf 974899) (lf 999917873659625480) (lf 974899) (lf 974899))) (node (node (lf 1663115) (lf 1138740) (lf 1663115) (lf 1663115)) (node (lf 95119232770189) (lf 85769021194268) (lf 95119232770189) (lf 95119232770189)) (node (lf 46734814781461) (lf 1103473177297993736) (lf 46734814781461) (lf 46734814781461)) (node (lf 1941725) (lf 6493992585651732906004) (lf 1941725) (lf 1941725))) (node (node (lf 5570224147) (lf 1144016568994218042) (lf 5570224147) (lf 5570224147)) (node (lf 16577257623) (lf 112163608428616) (lf 16577257623) (lf 16577257623)) (node (lf 1859683) (lf 101166210834470) (lf 1859683) (lf 1859683)) (node (lf 3162395) (lf 1071957876451164182) (lf 3162395) (lf 3162395))) (node (node (lf 1279039888305635340) (lf 85767678558232) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 15235342531) (lf 1116987273641639980) (lf 15235342531) (lf 15235342531)) (node (lf 7047274569) (lf 7305577260705321746440) (lf 7047274569) (lf 7047274569)) (node (lf 3227975) (lf 999917875672891430) (lf 3227975) (lf 3227975)))) (node (node (node (lf 4630585349) (lf 3506559) (lf 4630585349) (lf 4630585349)) (node (lf 55528894275619) (lf 10469670940) (lf 55528894275619) (lf 55528894275619)) (node (lf 5167996941) (lf 1117004865827684428) (lf 5167996941) (lf 5167996941)) (node (lf 1859763) (lf 972858892767887372) (lf 1859763) (lf 1859763))) (node (node (lf 7527046280383705464964) (lf 15301640199) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 3288719403) (lf 1116978477548781596) (lf 3288719403) (lf 3288719403)) (node (lf 16644833497) (lf 1103472078054785036) (lf 16644833497) (lf 16644833497)) (node (lf 17249067257) (lf 891813891221798932) (lf 17249067257) (lf 17249067257))) (node (node (lf 46732801155093) (lf 109960223342664) (lf 46732801155093) (lf 46732801155093)) (node (lf 103916399583387) (lf 704596) (lf 103916399583387) (lf 103916399583387)) (node (lf 107598678076773038304280644) (lf 1103512762401538096) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3309861) (lf 972865490777276442) (lf 3309861) (lf 3309861))) (node (node (lf 6936696433977169445004) (lf 15301640216) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 125907840344261) (lf 918844280247222324) (lf 125907840344261) (lf 125907840344261)) (node (lf 109412288176133265261609034) (lf 972862191034384392) (lf 109412288176133265261609034) (lf 109412288176133265261609034)) (node (lf 3473749) (lf 1071957878195994672) (lf 3473749) (lf 3473749)))) (node (node (node (lf 13221798021) (lf 105557411430411) (lf 13221798021) (lf 13221798021)) (node (lf 1324114368627269638) (lf 837755296490618908) (lf 1324114368627269638) (lf 1324114368627269638)) (node (lf 8707854107422429315212) (lf 1117018059967332436) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 17114800375) (lf 8559982881516640485388) (lf 17114800375) (lf 17114800375))) (node (node (lf 1695883) (lf 864785690750451723) (lf 1695883) (lf 1695883)) (node (lf 1071953480082866342) (lf 12482723892) (lf 1071953480082866342) (lf 1071953480082866342)) (node (lf 1843421) (lf 1103490770289606676) (lf 1843421) (lf 1843421)) (node (lf 3482023) (lf 1071975468502990868) (lf 3482023) (lf 3482023))) (node (node (lf 10256777031044749778950) (lf 7114244107) (lf 10256777031044749778950) (lf 10256777031044749778950)) (node (lf 69823350956079) (lf 136354475212896) (lf 69823350956079) (lf 69823350956079)) (node (lf 61029942616135) (lf 1103509465343000646) (lf 61029942616135) (lf 61029942616135)) (node (lf 3244337) (lf 1044936279357980704) (lf 3244337) (lf 3244337))) (node (node (lf 6375858207) (lf 126450682724376) (lf 6375858207) (lf 6375858207)) (node (lf 98530627489893313900199942) (lf 125351037157428) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 15906676909) (lf 972868788104249352) (lf 15906676909) (lf 15906676909)) (node (lf 3539297) (lf 1071964475802632260) (lf 3539297) (lf 3539297))))) (node (node (node (node (lf 548869) (lf 3408241) (lf 8560289157077627813956) (lf 548869)) (node (lf 123708011454623) (lf 1008916274136809496) (lf 123708011454623) (lf 123708011454623)) (node (lf 4899512329) (lf 1026922976736215098) (lf 4899512329) (lf 4899512329)) (node (lf 909417) (lf 891787497708175368) (lf 909417) (lf 909417))) (node (node (lf 900799099506311300) (lf 85770967367708) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 24741897609229) (lf 8486367050803601473564) (lf 24741897609229) (lf 24741897609229)) (node (lf 647241) (lf 1144039658134257764) (lf 647241) (lf 647241)) (node (lf 1040507) (lf 6493929535256949604372) (lf 1040507) (lf 1040507))) (node (node (lf 10805715085) (lf 918836583665713163) (lf 10805715085) (lf 10805715085)) (node (lf 12550824099) (lf 136351925076026) (lf 12550824099) (lf 12550824099)) (node (lf 193520556818464) (lf 1103478676735262756) (lf 193520556818464) (lf 193520556818464)) (node (lf 3178773) (lf 972870988067061782) (lf 3178773) (lf 3178773))) (node (node (lf 10537361555) (lf 139647305891946) (lf 10537361555) (lf 10537361555)) (node (lf 1153027620096835744) (lf 837764094328520748) (lf 1153027620096835744) (lf 1153027620096835744)) (node (lf 135805726941351) (lf 7453115184498247565320) (lf 135805726941351) (lf 135805726941351)) (node (lf 3440961) (lf 828759099599880230) (lf 3440961) (lf 3440961)))) (node (node (node (lf 1597575) (lf 3375485) (lf 1597575) (lf 1597575)) (node (lf 6644097059) (lf 1144037459110920216) (lf 6644097059) (lf 6644097059)) (node (lf 1044953874296258696) (lf 1117002666804428872) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 811091) (lf 5534689831825006821388) (lf 811091) (lf 811091))) (node (node (lf 80999653353768227677749252) (lf 12885426187) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 130304007577765) (lf 1026906483659030556) (lf 130304007577765) (lf 130304007577765)) (node (lf 1531287650685190164) (lf 1103489669972656136) (lf 1531287650685190164) (lf 1531287650685190164)) (node (lf 2089087) (lf 828753600833699860) (lf 2089087) (lf 2089087))) (node (node (lf 14161191059) (lf 105558753935371) (lf 14161191059) (lf 14161191059)) (node (lf 1107986675349635222) (lf 125357748158536) (lf 1107986675349635222) (lf 1107986675349635222)) (node (lf 7181492323) (lf 1103509463195516966) (lf 7181492323) (lf 7181492323)) (node (lf 3326235) (lf 7305793441184017317910) (lf 3326235) (lf 3326235))) (node (node (lf 88521223397517) (lf 85769020735512) (lf 88521223397517) (lf 88521223397517)) (node (lf 46734412128323) (lf 1116987273641803820) (lf 46734412128323) (lf 46734412128323)) (node (lf 13282196222757368004680) (lf 8559955857719852957704) (lf 13282196222757368004680) (lf 13282196222757368004680)) (node (lf 3162443) (lf 972874287944171562) (lf 3162443) (lf 3162443)))) (node (node (node (lf 2483200005) (lf 94567060045835) (lf 2483200005) (lf 2483200005)) (node (lf 125905692565667) (lf 10469851164) (lf 125905692565667) (lf 125905692565667)) (node (lf 7315496973) (lf 9371972922318135263308) (lf 7315496973) (lf 7315496973)) (node (lf 958565) (lf 5903633720499123699724) (lf 958565) (lf 958565))) (node (node (lf 647185) (lf 15435874315) (lf 647185) (lf 647185)) (node (lf 3154468903) (lf 102266124582956) (lf 3154468903) (lf 3154468903)) (node (lf 14967087315) (lf 1044912087619141644) (lf 14967087315) (lf 14967087315)) (node (lf 17249018049) (lf 118757188419604) (lf 17249018049) (lf 17249018049))) (node (node (lf 83418980840614172431630340) (lf 1008918473160097803) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 103366643761306) (lf 868436) (lf 103366643761306) (lf 103366643761306)) (node (lf 128108474425541) (lf 16443441336) (lf 128108474425541) (lf 128108474425541)) (node (lf 3260711) (lf 7453250302382673575962) (lf 3260711) (lf 3260711))) (node (node (lf 8117414155484147122316) (lf 17046683672) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 1026932878649893058) (lf 112155958018100) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 1941613) (lf 7231844327605877866504) (lf 1941613) (lf 1941613)) (node (lf 3424599) (lf 972885283463266352) (lf 3424599) (lf 3424599)))) (node (node (node (lf 188423) (lf 5637341195) (lf 188423) (lf 188423)) (node (lf 1035923583015338118) (lf 85767544537116) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 647239) (lf 139646433312852) (lf 647239) (lf 647239)) (node (lf 2089207) (lf 972867688861040652) (lf 2089207) (lf 2089207))) (node (node (lf 1433759) (lf 1008900883859898412) (lf 1433759) (lf 1433759)) (node (lf 11215908654132681342992) (lf 688180) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 15101304989) (lf 1103512760522489876) (lf 15101304989) (lf 15101304989)) (node (lf 3211529) (lf 7305604289999667413014) (lf 3211529) (lf 3211529))) (node (node (lf 18143619768341) (lf 139646433148939) (lf 18143619768341) (lf 18143619768341)) (node (lf 11732696719070832476190) (lf 136354743648356) (lf 11732696719070832476190) (lf 11732696719070832476190)) (node (lf 61029808136231) (lf 134705074339934) (lf 61029808136231) (lf 61029808136231)) (node (lf 3424565) (lf 8560181050895361425440) (lf 3424565) (lf 3424565))) (node (node (lf 10671579287) (lf 918836583665713176) (lf 10671579287) (lf 10671579287)) (node (lf 127007083520195) (lf 1026943867054456884) (lf 127007083520195) (lf 127007083520195)) (node (lf 7449960551) (lf 7305676339897124077576) (lf 7449960551) (lf 7449960551)) (node (lf 3424613) (lf 1071965575314260038) (lf 3424613) (lf 3424613))))) (node (node (node (node (lf 548875) (lf 3391859) (lf 1044953874094161990) (lf 548875)) (node (lf 123708011454609) (lf 1008918473160097816) (lf 123708011454609) (lf 123708011454609)) (node (lf 128106595147973) (lf 8412724209487914467392) (lf 128106595147973) (lf 128106595147973)) (node (lf 892977) (lf 7453367386077380771848) (lf 892977) (lf 892977))) (node (node (lf 1138699) (lf 85769020735499) (lf 1138699) (lf 1138699)) (node (lf 59926403915789) (lf 918820091528314908) (lf 59926403915789) (lf 59926403915789)) (node (lf 630801) (lf 134701986570288) (lf 630801) (lf 630801)) (node (lf 208915397509228) (lf 8559964871516177481748) (lf 208915397509228) (lf 208915397509228))) (node (node (lf 11879587985) (lf 102263641784378) (lf 11879587985) (lf 11879587985)) (node (lf 11363716796102272647188) (lf 12885590080) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 141302345490593) (lf 1103490771363348516) (lf 141302345490593) (lf 141302345490593)) (node (lf 3211543) (lf 7305703369191469744150) (lf 3211543) (lf 3211543))) (node (node (lf 6862900449933387776138) (lf 10469212184) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 6644342851) (lf 900814490588217388) (lf 6644342851) (lf 6644342851)) (node (lf 8781695141208057757862) (lf 5682263782215928414216) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3547567) (lf 909828290939273254) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1335443) (lf 3473789) (lf 1335443) (lf 1335443)) (node (lf 15235063971) (lf 126450951569432) (lf 15235063971) (lf 15235063971)) (node (lf 99740291179273090748661770) (lf 1035937872572366920) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 2023669) (lf 6124985642184786214924) (lf 2023669) (lf 2023669))) (node (node (lf 112710479126669) (lf 13690830859) (lf 112710479126669) (lf 112710479126669)) (node (lf 130303739076749) (lf 8412724189696705167388) (lf 130303739076749) (lf 130303739076749)) (node (lf 65427317907527) (lf 118756383612936) (lf 65427317907527) (lf 65427317907527)) (node (lf 14093884496544902398014) (lf 7305676346494193844244) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 12013756563) (lf 1026926274868150283) (lf 12013756563) (lf 12013756563)) (node (lf 16644571321) (lf 13690896460) (lf 16644571321) (lf 16644571321)) (node (lf 15369789603) (lf 134702523875376) (lf 15369789603) (lf 15369789603)) (node (lf 3490077) (lf 8560181045397803286550) (lf 3490077) (lf 3490077))) (node (node (lf 103914386186381) (lf 426008) (lf 103914386186381) (lf 103914386186381)) (node (lf 55531042054213) (lf 102260353220660) (lf 55531042054213) (lf 55531042054213)) (node (lf 136904835899593) (lf 6493929528659879837704) (lf 136904835899593) (lf 136904835899593)) (node (lf 3490125) (lf 972886382572257322) (lf 3490125) (lf 3490125)))) (node (node (node (lf 10000343173) (lf 1105944) (lf 10000343173) (lf 10000343173)) (node (lf 1026915284114751620) (lf 6862963500321660567580) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 112713566560397) (lf 9372062994310682837068) (lf 112713566560397) (lf 112713566560397)) (node (lf 2007269) (lf 828744804203675660) (lf 2007269) (lf 2007269))) (node (node (lf 81605370723245044590002182) (lf 1138794) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 7449468967) (lf 11543412780) (lf 7449468967) (lf 7449468967)) (node (lf 14967005339) (lf 720657312494387220) (lf 14967005339) (lf 14967005339)) (node (lf 3195139) (lf 972885281584218132) (lf 3195139) (lf 3195139))) (node (node (lf 10000416900) (lf 125351037141003) (lf 10000416900) (lf 10000416900)) (node (lf 12685107373) (lf 15301640278) (lf 12685107373) (lf 12685107373)) (node (lf 128108474179749) (lf 134706147819630) (lf 128108474179749) (lf 128108474179749)) (node (lf 3244331) (lf 8781415878990712094752) (lf 3244331) (lf 3244331))) (node (node (lf 2214846487) (lf 900814488306286616) (lf 2214846487) (lf 2214846487)) (node (lf 1026932878448541828) (lf 1117004865827602484) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 7315742765) (lf 8560009900915381501960) (lf 7315742765) (lf 7315742765)) (node (lf 3277151) (lf 1044953872617766960) (lf 3277151) (lf 3277151)))) (node (node (node (lf 1237127) (lf 126452897726488) (lf 1237127) (lf 1237127)) (node (lf 90067113590792198824411146) (lf 1035913683047710748) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 6375989323) (lf 125351439925334) (lf 6375989323) (lf 6375989323)) (node (lf 1693419988264583272) (lf 7453250294686092181516) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 1187857) (lf 102263641554996) (lf 1187857) (lf 1187857)) (node (lf 105564995961004) (lf 15435874356) (lf 105564995961004) (lf 105564995961004)) (node (lf 12913153249393488019486) (lf 134702523662358) (lf 12913153249393488019486) (lf 12913153249393488019486)) (node (lf 3326217) (lf 828750302432985110) (lf 3326217) (lf 3326217))) (node (node (lf 1261025489527685140) (lf 1117015860944044043) (lf 1261025489527685140) (lf 1261025489527685140)) (node (lf 175926223028256) (lf 139653412798566) (lf 175926223028256) (lf 175926223028256)) (node (lf 128108608643271) (lf 1103509466953613406) (lf 128108608643271) (lf 128108608643271)) (node (lf 3359035) (lf 7305676355290286866468) (lf 3359035) (lf 3359035))) (node (node (lf 35736342732825) (lf 102261695397912) (lf 35736342732825) (lf 35736342732825)) (node (lf 8486430125394151096454) (lf 139646433312820) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 7449927727) (lf 828759097586614280) (lf 7449927727) (lf 7449927727)) (node (lf 3408231) (lf 127557845844072) (lf 3408231) (lf 3408231))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3408249) (lf 1044957173837004894) (lf 77978150488493595035746308)) (node (lf 1008911880453079184) (lf 7114227736) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 128106595147913) (lf 8486529200181396406336) (lf 128106595147913) (lf 128106595147913)) (node (lf 958563) (lf 8191246156226359771144) (lf 958563) (lf 958563))) (node (node (lf 614411) (lf 1144000075715018763) (lf 614411) (lf 614411)) (node (lf 11068532859376786243596) (lf 9150503880653881835548) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 1728595) (lf 666607519896076296) (lf 1728595) (lf 1728595)) (node (lf 2105533) (lf 7305631310497920057364) (lf 2105533) (lf 2105533))) (node (node (lf 1812111379) (lf 102263910383674) (lf 1812111379) (lf 1812111379)) (node (lf 12416508055) (lf 126456722931776) (lf 12416508055) (lf 12416508055)) (node (lf 1013431976714764448) (lf 1103475378334548006) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 3326231) (lf 891813891356016662) (lf 3326231) (lf 3326231))) (node (node (lf 15944730714125) (lf 864776894657298456) (lf 15944730714125) (lf 15944730714125)) (node (lf 14161584323) (lf 94565114216492) (lf 14161584323) (lf 14161584323)) (node (lf 1908841) (lf 6493920521460625080328) (lf 1908841) (lf 1908841)) (node (lf 3293509) (lf 1071957877524906022) (lf 3293509) (lf 3293509)))) (node (node (node (lf 1089541) (lf 3383707) (lf 1089541) (lf 1089541)) (node (lf 12013887651) (lf 102265050841116) (lf 12013887651) (lf 12013887651)) (node (lf 13758980291) (lf 1026932871938080844) (lf 13758980291) (lf 13758980291)) (node (lf 2023651) (lf 666609714825691148) (lf 2023651) (lf 2023651))) (node (node (lf 112711552835717) (lf 1106006) (lf 112711552835717) (lf 112711552835717)) (node (lf 8707709976289488486540) (lf 9371954881531346681884) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 12618104422856248672278) (lf 1103512759717183496) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 140754603131118) (lf 8560081965106489327636) (lf 140754603131118) (lf 140754603131118))) (node (node (lf 29139004465171) (lf 109956800512011) (lf 29139004465171) (lf 29139004465171)) (node (lf 11585104751532957909034) (lf 126457528238156) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 1876069) (lf 1103492971191943216) (lf 1876069) (lf 1876069)) (node (lf 3244321) (lf 1044953870872936470) (lf 3244321) (lf 3244321))) (node (node (lf 121506840682645) (lf 13690830872) (lf 121506840682645) (lf 121506840682645)) (node (lf 97926681115941660810297348) (lf 918839882200645684) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 136355080093896) (lf 972859992011096072) (lf 136355080093896) (lf 136355080093896)) (node (lf 3342673) (lf 909828291610361904) (lf 3342673) (lf 3342673)))) (node (node (node (lf 11074117765) (lf 9060122648) (lf 11074117765) (lf 11074117765)) (node (lf 1368103) (lf 774704903586414620) (lf 1368103) (lf 1368103)) (node (lf 1062970472097464516) (lf 123152416637012) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 8121147479) (lf 8559964867118130970636) (lf 8121147479) (lf 8121147479))) (node (node (lf 1433745) (lf 17046757502) (lf 1433745) (lf 1433745)) (node (lf 16040468655) (lf 126455380754476) (lf 16040468655) (lf 16040468655)) (node (lf 122060556353690) (lf 792714906532446228) (lf 122060556353690) (lf 122060556353690)) (node (lf 3293443) (lf 8560181044298291658772) (lf 3293443) (lf 3293443))) (node (node (lf 47830836387863) (lf 139647037456468) (lf 47830836387863) (lf 47830836387863)) (node (lf 12684992669) (lf 17046683734) (lf 12684992669) (lf 12684992669)) (node (lf 9003056068993060733092) (lf 1103509465208782916) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3457325) (lf 101165807681568) (lf 3457325) (lf 3457325))) (node (node (lf 4228112411) (lf 102258474123288) (lf 4228112411) (lf 4228112411)) (node (lf 47834058006599) (lf 126450682986548) (lf 47834058006599) (lf 47834058006599)) (node (lf 7315693645) (lf 7231862342004387381256) (lf 7315693645) (lf 7315693645)) (node (lf 3408225) (lf 891820490707484740) (lf 3408225) (lf 3408225)))) (node (node (node (lf 40133852274697) (lf 774704900767711243) (lf 40133852274697) (lf 40133852274697)) (node (lf 6862972516324592599178) (lf 7527109337371195686940) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 7449862223) (lf 1144050653250650198) (lf 7449862223) (lf 7449862223)) (node (lf 136905775456473) (lf 7305703363693911605260) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 139277) (lf 5637570571) (lf 139277) (lf 139277)) (node (lf 105564995944592) (lf 105565599039546) (lf 105564995944592) (lf 105564995944592)) (node (lf 17114603743) (lf 1103509462121775126) (lf 17114603743) (lf 17114603743)) (node (lf 3260685) (lf 8560009908611962896406) (lf 3260685) (lf 3260685))) (node (node (lf 85231410240267290920763402) (lf 1117018060974129252) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 106115557105825) (lf 864785690750517292) (lf 106115557105825) (lf 106115557105825)) (node (lf 131407277777063) (lf 6051162634893771505672) (lf 131407277777063) (lf 131407277777063)) (node (lf 3506491) (lf 7305703376888051138596) (lf 3506491) (lf 3506491))) (node (node (lf 53330676293657) (lf 105558888153112) (lf 53330676293657) (lf 53330676293657)) (node (lf 1646665) (lf 918836584336949306) (lf 1646665) (lf 1646665)) (node (lf 140203773452463) (lf 101164197068808) (lf 140203773452463) (lf 140203773452463)) (node (lf 3359083) (lf 1071984267011932264) (lf 3359083) (lf 3359083)))))) (node (node (node (node (node (lf 90117) (lf 3539307) (lf 972888583340376132) (lf 90117)) (node (lf 87046201075363972785569808) (lf 1144019866924613656) (lf 87046201075363972785569808) (lf 87046201075363972785569808)) (node (lf 4899528713) (lf 1144016568389894202) (lf 4899528713) (lf 4899528713)) (node (lf 1144045712428351662) (lf 1044936277747367944) (lf 1144045712428351662) (lf 1144045712428351662))) (node (node (lf 9740205143287027277830) (lf 918820090991050763) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 1417261) (lf 864776895999770652) (lf 1417261) (lf 1417261)) (node (lf 16040714439) (lf 9371981940512506298464) (lf 16040714439) (lf 16040714439)) (node (lf 9445854497302812360888) (lf 1044912086343729164) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 270353) (lf 139647037456436) (lf 270353) (lf 270353)) (node (lf 1532083) (lf 125356808634426) (lf 1532083) (lf 1532083)) (node (lf 1144037465621381278) (lf 134704671227936) (lf 1144037465621381278) (lf 1144037465621381278)) (node (lf 3260687) (lf 828753600967917590) (lf 3260687) (lf 3260687))) (node (node (lf 102815008792731) (lf 136347495776267) (lf 102815008792731) (lf 102815008792731)) (node (lf 869298094524989600) (lf 94565113954348) (lf 869298094524989600) (lf 869298094524989600)) (node (lf 131407143526567) (lf 630578718783406088) (lf 131407143526567) (lf 131407143526567)) (node (lf 3350935) (lf 972886382169604132) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1597573) (lf 3539321) (lf 1597573) (lf 1597573)) (node (lf 6644080675) (lf 1026943867054456856) (lf 6644080675) (lf 6644080675)) (node (lf 1044953874296258756) (lf 1026930672914825288) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 1007715) (lf 1044953869933412360) (lf 1007715) (lf 1007715))) (node (node (lf 1155085) (lf 12482723851) (lf 1155085) (lf 1155085)) (node (lf 130303739125901) (lf 1116978477548601372) (lf 130303739125901) (lf 130303739125901)) (node (lf 1531287650685304900) (lf 1103478674856214536) (lf 1531287650685304900) (lf 1531287650685304900)) (node (lf 1941693) (lf 828752501322055700) (lf 1941693) (lf 1941693))) (node (node (lf 10134659219) (lf 1144016568389681163) (lf 10134659219) (lf 10134659219)) (node (lf 101167016493206) (lf 13422461000) (lf 101167016493206) (lf 101167016493206)) (node (lf 6913040483) (lf 1103489671985922086) (lf 6913040483) (lf 6913040483)) (node (lf 3195163) (lf 891795194289569814) (lf 3195163) (lf 3195163))) (node (node (lf 1279038238836817932) (lf 1008892084880637976) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 15235375299) (lf 8412724198492798189612) (lf 15235375299) (lf 15235375299)) (node (lf 8121032805) (lf 7453151213295266594824) (lf 8121032805) (lf 8121032805)) (node (lf 3260743) (lf 1044953871946678310) (lf 3260743) (lf 3260743)))) (node (node (node (lf 1409392645) (lf 3539327) (lf 1409392645) (lf 1409392645)) (node (lf 55528894341157) (lf 10469687324) (lf 55528894341157) (lf 55528894341157)) (node (lf 42336231399437) (lf 8412724216084984234060) (lf 42336231399437) (lf 42336231399437)) (node (lf 1728691) (lf 8191020978444014092300) (lf 1728691) (lf 1728691))) (node (node (lf 7527046286980976582794) (lf 15301927012) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 3288719399) (lf 1144000075715657756) (lf 3288719399) (lf 3288719399)) (node (lf 16644776136) (lf 1103478675124649996) (lf 16644776136) (lf 16644776136)) (node (lf 17249067233) (lf 118759605043220) (lf 17249067233) (lf 17249067233))) (node (node (lf 46732801187861) (lf 1117002667811340360) (lf 46732801187861) (lf 46732801187861)) (node (lf 102816351084699) (lf 15033172052) (lf 102816351084699) (lf 102816351084699)) (node (lf 107598678076773038304280612) (lf 134703329247300) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3162407) (lf 828753601236353050) (lf 3162407) (lf 3162407))) (node (node (lf 8117288054694580748428) (lf 15435874328) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 112713432342661) (lf 1026930672914726964) (lf 112713432342661) (lf 112713432342661)) (node (lf 109412288176133265261609002) (lf 6051252706886319079432) (lf 109412288176133265261609002) (lf 109412288176133265261609002)) (node (lf 3490133) (lf 891809487940730928) (lf 3490133) (lf 3490133)))) (node (node (node (lf 7231862348606289805445) (lf 112159246352408) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 11745419427) (lf 864776894657495068) (lf 11745419427) (lf 11745419427)) (node (lf 1062970472097415308) (lf 126450951569492) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 16712130791) (lf 828750301761896460) (lf 16712130791) (lf 16712130791))) (node (node (lf 1302663) (lf 94563637493771) (lf 1302663) (lf 1302663)) (node (lf 1450033) (lf 12885426228) (lf 1450033) (lf 1450033)) (node (lf 1810637) (lf 134704671129620) (lf 1810637) (lf 1810637)) (node (lf 3514795) (lf 5903651740395191353366) (lf 3514795) (lf 3514795))) (node (node (lf 10256777031044682629126) (lf 136348502523990) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 69823350956063) (lf 139653010145376) (lf 69823350956063) (lf 69823350956063)) (node (lf 61029942616103) (lf 1103512763877933126) (lf 61029942616103) (lf 61029942616103)) (node (lf 3309873) (lf 1071957877122252832) (lf 3309873) (lf 3309873))) (node (node (lf 10805829787) (lf 7113965592) (lf 10805829787) (lf 10805829787)) (node (lf 98531217785703672605851654) (lf 126450683002932) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 15906480301) (lf 8560036922513145774088) (lf 15906480301) (lf 15906480301)) (node (lf 3309923) (lf 118760544862278) (lf 3309923) (lf 3309923))))) (node (node (node (node (lf 155655) (lf 3457393) (lf 8781695121958818873412) (lf 155655)) (node (lf 106113677893777) (lf 1026930672914726936) (lf 106113677893777) (lf 106113677893777)) (node (lf 57729259970569) (lf 9150611983537613340730) (lf 57729259970569) (lf 57729259970569)) (node (lf 7449944113) (lf 118756383113224) (lf 7449944113) (lf 7449944113))) (node (node (lf 109960357789828) (lf 85771235803164) (lf 109960357789828) (lf 109960357789828)) (node (lf 26941055082509) (lf 9150449837458353291292) (lf 26941055082509) (lf 26941055082509)) (node (lf 794703) (lf 1117019159479009382) (lf 794703) (lf 794703)) (node (lf 1007723) (lf 828744804740546580) (lf 1007723) (lf 1007723))) (node (node (lf 11879456909) (lf 918836587893719098) (lf 11879456909) (lf 11879456909)) (node (lf 12550824083) (lf 139650460008506) (lf 12550824083) (lf 12550824083)) (node (lf 123710025212121) (lf 792723702625468452) (lf 123710025212121) (lf 123710025212121)) (node (lf 3227925) (lf 8560054944608236683286) (lf 3227925) (lf 3227925))) (node (node (lf 12550643867) (lf 1144050653250650119) (lf 12550643867) (lf 12550643867)) (node (lf 1153027619828400288) (lf 837764094462738476) (lf 1153027619828400288) (lf 1153027619828400288)) (node (lf 131407143297191) (lf 972854494452875272) (lf 131407143297191) (lf 131407143297191)) (node (lf 3473729) (lf 101166210334758) (lf 3473729) (lf 3473729)))) (node (node (node (lf 1204363) (lf 3391869) (lf 1204363) (lf 1204363)) (node (lf 11208532131) (lf 1035953265466703896) (lf 11208532131) (lf 11208532131)) (node (lf 1044953874296242312) (lf 8412724213885960978504) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 811059) (lf 5682263784414951669772) (lf 811059) (lf 811059))) (node (node (lf 81000833945388945089052676) (lf 13422878792) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 103915728511117) (lf 1035913683047989276) (lf 103915728511117) (lf 103915728511117)) (node (lf 52232641470535) (lf 1103490769484300296) (lf 52232641470535) (lf 52232641470535)) (node (lf 69826438225983) (lf 7305658332095684329492) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 10403111059) (lf 105562176667712) (lf 10403111059) (lf 10403111059)) (node (lf 135252279607446) (lf 13422641224) (lf 135252279607446) (lf 135252279607446)) (node (lf 106993846205060452603936802) (lf 1103512761730449446) (lf 106993846205060452603936802) (lf 106993846205060452603936802)) (node (lf 3375389) (lf 7453367393773962166294) (lf 3375389) (lf 3375389))) (node (node (lf 103914654638235) (lf 1116978477548142616) (lf 103914654638235) (lf 103914654638235)) (node (lf 55530505150531) (lf 9372062976718496792620) (lf 55530505150531) (lf 55530505150531)) (node (lf 136904835916005) (lf 8781316786604770230280) (lf 136904835916005) (lf 136904835916005)) (node (lf 3195211) (lf 8560081977201117233194) (lf 3195211) (lf 3195211)))) (node (node (node (lf 4630683653) (lf 9060401163) (lf 4630683653) (lf 4630683653)) (node (lf 125905692565637) (lf 136349911810076) (lf 125905692565637) (lf 125905692565637)) (node (lf 12249124496039062568972) (lf 1035940071595622476) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 958549) (lf 6051207673089068548108) (lf 958549) (lf 958549))) (node (node (lf 385055) (lf 15436177510) (lf 385055) (lf 385055)) (node (lf 4228243499) (lf 105564659515436) (lf 4228243499) (lf 4228243499)) (node (lf 14967087259) (lf 1103512759985618956) (lf 14967087259) (lf 14967087259)) (node (lf 17248821441) (lf 1044916484390240276) (lf 17248821441) (lf 17248821441))) (node (node (lf 85771907383428) (lf 112157300195339) (lf 85771907383428) (lf 85771907383428)) (node (lf 846779546229620890) (lf 16643981396) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 128108474425509) (lf 14497022075) (lf 128108474425509) (lf 128108474425509)) (node (lf 3309863) (lf 1044936278955327514) (lf 3309863) (lf 3309863))) (node (node (lf 8117414157133615890572) (lf 94561490010136) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 918844288368394372) (lf 1026932871938015284) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 893035) (lf 7305631303900850290696) (lf 893035) (lf 893035)) (node (lf 3490135) (lf 972886382974910512) (lf 3490135) (lf 3490135)))) (node (node (node (lf 319495) (lf 9060401176) (lf 319495) (lf 319495)) (node (lf 1400875) (lf 85767678754844) (lf 1400875) (lf 1400875)) (node (lf 778319) (lf 1144050653250650196) (lf 778319) (lf 778319)) (node (lf 2023655) (lf 8560027917512914272268) (lf 2023655) (lf 2023655))) (node (node (lf 1695903) (lf 94567328989228) (lf 1695903) (lf 1695903)) (node (lf 106114751783085) (lf 704564) (lf 106114751783085) (lf 106114751783085)) (node (lf 14832738461) (lf 1103469879702585366) (lf 14832738461) (lf 14832738461)) (node (lf 3227913) (lf 8559982887014198624278) (lf 3227913) (lf 3227913))) (node (node (lf 13745439023113) (lf 1026943867054456843) (lf 13745439023113) (lf 13745439023113)) (node (lf 1581121) (lf 139653278580836) (lf 1581121) (lf 1581121)) (node (lf 65427854647335) (lf 134705745428584) (lf 65427854647335) (lf 65427854647335)) (node (lf 3473717) (lf 1044953871544025120) (lf 3473717) (lf 3473717))) (node (node (lf 14966579355) (lf 102260219002904) (lf 14966579355) (lf 14966579355)) (node (lf 127007486189767) (lf 1035953265466703924) (lf 127007486189767) (lf 127007486189767)) (node (lf 8523735147) (lf 972870987127537672) (lf 8523735147) (lf 8523735147)) (node (lf 3457381) (lf 999910180299456586) (lf 3457381) (lf 3457381))))) (node (node (node (node (lf 286739) (lf 3473779) (lf 8560289158177139441734) (lf 286739)) (node (lf 864779649745649808) (lf 123151745450008) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 110514274869385) (lf 8486511185782886891584) (lf 110514274869385) (lf 110514274869385)) (node (lf 860209) (lf 972885280778911752) (lf 860209) (lf 860209))) (node (node (lf 106507) (lf 1116978477548142599) (lf 106507) (lf 106507)) (node (lf 11068532859376786292772) (lf 918820091662532636) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 794697) (lf 1103458883646619656) (lf 794697) (lf 794697)) (node (lf 2105589) (lf 7305604288900155785236) (lf 2105589) (lf 2105589))) (node (node (lf 792721505079361672) (lf 102260353220619) (lf 792721505079361672) (lf 792721505079361672)) (node (lf 1387172460461588500) (lf 12885606464) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 123709890961569) (lf 134704671260708) (lf 123709890961569) (lf 123709890961569)) (node (lf 3227927) (lf 8560081966206000955414) (lf 3227927) (lf 3227927))) (node (node (lf 1286173) (lf 774704900767711256) (lf 1286173) (lf 1286173)) (node (lf 5033746499) (lf 918828887621337132) (lf 5033746499) (lf 5033746499)) (node (lf 9076843046387410583718) (lf 5903624711100845686792) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3178821) (lf 118759605190694) (lf 3178821) (lf 3178821)))) (node (node (node (lf 1597587) (lf 3506557) (lf 1597587) (lf 1597587)) (node (lf 11476983971) (lf 139646433312792) (lf 11476983971) (lf 11476983971)) (node (lf 12175328513094792527882) (lf 9371981927318366765128) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 2007267) (lf 6272559594774731063308) (lf 2007267) (lf 2007267))) (node (node (lf 112711552868493) (lf 1106004) (lf 112711552868493) (lf 112711552868493)) (node (lf 6936768500368374268044) (lf 8486511165991677591580) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 52232641372183) (lf 1044909888193232904) (lf 52232641372183) (lf 52232641372183)) (node (lf 14093884496544365527102) (lf 972870987932844052) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 14161240211) (lf 105560230330379) (lf 14161240211) (lf 14161240211)) (node (lf 1531963) (lf 13690912844) (lf 1531963) (lf 1531963)) (node (lf 15504007363) (lf 134701986070576) (lf 15504007363) (lf 15504007363)) (node (lf 3522845) (lf 972888580253368342) (lf 3522845) (lf 3522845))) (node (node (lf 121506572230797) (lf 12482723864) (lf 121506572230797) (lf 121506572230797)) (node (lf 55531042086981) (lf 1035930175722176564) (lf 55531042086981) (lf 55531042086981)) (node (lf 1117020816129425608) (lf 828744803935240200) (lf 1117020816129425608) (lf 1117020816129425608)) (node (lf 3178833) (lf 1044953872215113770) (lf 3178833) (lf 3178833)))) (node (node (node (lf 11074084997) (lf 196619) (lf 11074084997) (lf 11074084997)) (node (lf 125355399856260) (lf 7379472334386467536924) (lf 125355399856260) (lf 125355399856260)) (node (lf 121509793849485) (lf 125351037157460) (lf 121509793849485) (lf 121509793849485)) (node (lf 2023543) (lf 7231799293808627335180) (lf 2023543) (lf 2023543))) (node (node (lf 1187979) (lf 16643981319) (lf 1187979) (lf 1187979)) (node (lf 7449600047) (lf 11543429164) (lf 7449600047) (lf 7449600047)) (node (lf 14966939803) (lf 1103472078591655956) (lf 14966939803) (lf 14966939803)) (node (lf 3227907) (lf 8560172037099036901396) (lf 3227907) (lf 3227907))) (node (node (lf 85771907383428) (lf 7114227723) (lf 85771907383428) (lf 85771907383428)) (node (lf 12685107357) (lf 15435874390) (lf 12685107357) (lf 12685107357)) (node (lf 130307497435301) (lf 134705744511038) (lf 130307497435301) (lf 130307497435301)) (node (lf 3309867) (lf 828759099197227040) (lf 3309867) (lf 3309867))) (node (node (lf 4228128799) (lf 94563637493784) (lf 4228128799) (lf 4228128799)) (node (lf 1026932878649892996) (lf 1144026463994478644) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 893029) (lf 6272631650169745866760) (lf 893029) (lf 893029)) (node (lf 3318163) (lf 1071975470382039088) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1368199) (lf 136348502523928) (lf 1368199) (lf 1368199)) (node (lf 90068884478223274941366282) (lf 85769020932124) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 7449731147) (lf 1117018059967332438) (lf 7449731147) (lf 7449731147)) (node (lf 206716307161204) (lf 972870987395973132) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 1140957193) (lf 102258474123275) (lf 1140957193) (lf 1140957193)) (node (lf 97318457409680) (lf 868404) (lf 97318457409680) (lf 97318457409680)) (node (lf 12913288357932668928030) (lf 101165137092630) (lf 12913288357932668928030) (lf 12913288357932668928030)) (node (lf 3178765) (lf 720658407912374294) (lf 3178765) (lf 3178765))) (node (node (lf 1261025489527685128) (lf 1144037459110920203) (lf 1261025489527685128) (lf 1261025489527685128)) (node (lf 175926222913568) (lf 16643981418) (lf 175926222913568) (lf 175926222913568)) (node (lf 128108608643239) (lf 1103512766159634536) (lf 128108608643239) (lf 128108608643239)) (node (lf 3391803) (lf 972870989006585892) (lf 3391803) (lf 3391803))) (node (node (lf 53328528777241) (lf 1116994970222805016) (lf 53328528777241) (lf 53328528777241)) (node (lf 1035937878814244998) (lf 1144050653250650164) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 8523735087) (lf 7305703361494888349704) (lf 8523735087) (lf 8523735087)) (node (lf 3424615) (lf 130856380727406) (lf 3424615) (lf 3424615))))) (node (node (node (node (lf 1106053) (lf 3424633) (lf 1071978771601277022) (lf 1106053)) (node (lf 1008911880453062800) (lf 136347495596056) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 128107668906181) (lf 9371972915721065496640) (lf 128107668906181) (lf 128107668906181)) (node (lf 1007735) (lf 8560181037701221892104) (lf 1007735) (lf 1007735))) (node (node (lf 1155211) (lf 11543085067) (lf 1155211) (lf 1155211)) (node (lf 97318390292645) (lf 85767679016988) (lf 97318390292645) (lf 97318390292645)) (node (lf 5839167571) (lf 1103464381204840456) (lf 5839167571) (lf 5839167571)) (node (lf 2007277) (lf 972865490374623252) (lf 2007277) (lf 2007277))) (node (node (lf 5570207763) (lf 1116994970222804999) (lf 5570207763) (lf 5570207763)) (node (lf 16577405095) (lf 12885770304) (lf 16577405095) (lf 16577405095)) (node (lf 1153045214564941984) (lf 1103478676869480486) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 3408153) (lf 118759605059606) (lf 3408153) (lf 3408153))) (node (node (lf 18143888187405) (lf 900805692213133336) (lf 18143888187405) (lf 18143888187405)) (node (lf 15235326147) (lf 1116987273641623596) (lf 15235326147) (lf 15235326147)) (node (lf 7047274597) (lf 828743704423596040) (lf 7047274597) (lf 7047274597)) (node (lf 3342661) (lf 972885282792177702) (lf 3342661) (lf 3342661)))) (node (node (node (lf 872488965) (lf 3408255) (lf 872488965) (lf 872488965)) (node (lf 15235113123) (lf 105563585773596) (lf 15235113123) (lf 15235113123)) (node (lf 927853687049044106) (lf 112157300260940) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 2023635) (lf 7231790286609372577804) (lf 2023635) (lf 2023635))) (node (node (lf 112711552966797) (lf 1138774) (lf 112711552966797) (lf 112711552966797)) (node (lf 8707709974640019669132) (lf 8486529180390187106332) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 136904298930377) (lf 666609718516678668) (lf 136904298930377) (lf 136904298930377)) (node (lf 140754603131102) (lf 8781442893991406600212) (lf 140754603131102) (lf 140754603131102))) (node (node (lf 46732801122323) (lf 109960223178824) (lf 46732801122323) (lf 46732801122323)) (node (lf 11585104751532957909018) (lf 13691076684) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 55531981545509) (lf 134704671359024) (lf 55531981545509) (lf 55531981545509)) (node (lf 3277089) (lf 1071975468637208598) (lf 3277089) (lf 3277089))) (node (node (lf 103914654638221) (lf 688152) (lf 103914654638221) (lf 103914654638221)) (node (lf 112713432342723) (lf 1026926274868150324) (lf 112713432342723) (lf 112713432342723)) (node (lf 136355080077512) (lf 8559964864919107715080) (lf 136355080077512) (lf 136355080077512)) (node (lf 3375445) (lf 118759605272624) (lf 3375445) (lf 3375445)))) (node (node (node (lf 13221601413) (lf 102263641554968) (lf 13221601413) (lf 13221601413)) (node (lf 1324083581831888902) (lf 8486276978811053899804) (lf 1324083581831888902) (lf 1324083581831888902)) (node (lf 990904631520952460) (lf 1117015860944044116) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 8523800679) (lf 6272586616372495335436) (lf 8523800679) (lf 8523800679))) (node (node (lf 1695889) (lf 17046683659) (lf 1695889) (lf 1695889)) (node (lf 11745452199) (lf 11543593004) (lf 11745452199) (lf 11745452199)) (node (lf 122060556288154) (lf 134702523645972) (lf 122060556288154) (lf 122060556288154)) (node (lf 3318163) (lf 972888580119150612) (lf 3318163) (lf 3318163))) (node (node (lf 10256524826167014998022) (lf 139646433132555) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 864795044787617948) (lf 125359358771296) (lf 864795044787617948) (lf 864795044787617948)) (node (lf 9003074083391570215076) (lf 1103512763743715396) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3522861) (lf 882806692772347936) (lf 3522861) (lf 3522861))) (node (node (lf 6375596059) (lf 109955995041816) (lf 6375596059) (lf 6375596059)) (node (lf 56630687899719) (lf 7114227764) (lf 56630687899719) (lf 56630687899719)) (node (lf 7315693613) (lf 8560027915313891016712) (lf 7315693613) (lf 7315693613)) (node (lf 3440993) (lf 118760410644548) (lf 3440993) (lf 3440993)))) (node (node (node (lf 9739988966106397196292) (lf 85770967089180) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 783720904639398026) (lf 837755298235498524) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 13893198023) (lf 8486529217773582450784) (lf 13893198023) (lf 13893198023)) (node (lf 141303956185273) (lf 972874285930905612) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 2214731785) (lf 9060401204) (lf 2214731785) (lf 2214731785)) (node (lf 1466419) (lf 109963645616186) (lf 1466419) (lf 1466419)) (node (lf 15101321375) (lf 909811794976522266) (lf 15101321375) (lf 15101321375)) (node (lf 3326221) (lf 6272631657866327261206) (lf 3326221) (lf 3326221))) (node (node (lf 10404098780955983101962) (lf 1117018059967332363) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 106115288670369) (lf 918828887084269612) (lf 106115288670369) (lf 106115288670369)) (node (lf 135805324288199) (lf 6124949611188743929864) (lf 135805324288199) (lf 135805324288199)) (node (lf 3522875) (lf 972874287541518372) (lf 3522875) (lf 3522875))) (node (node (lf 87045020344130017658339344) (lf 1008911876090232856) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 4899528773) (lf 918836585679126586) (lf 4899528773) (lf 4899528773)) (node (lf 139654017630414) (lf 882806691161735176) (lf 139654017630414) (lf 139654017630414)) (node (lf 3391851) (lf 1044942872669356094) (lf 3391851) (lf 3391851)))))) (node (node (node (node (node (lf 155653) (lf 3285391) (lf 1044953873959944260) (lf 155653)) (node (lf 106113677910173) (lf 918844280247222296) (lf 106113677910173) (lf 106113677910173)) (node (lf 57729259986953) (lf 1116994970223034426) (lf 57729259986953) (lf 57729259986953)) (node (lf 909421) (lf 1071957875511640072) (lf 909421) (lf 909421))) (node (node (lf 79174032212100) (lf 85770967351324) (lf 79174032212100) (lf 79174032212100)) (node (lf 26941055131685) (lf 864776896133988380) (lf 26941055131685) (lf 26941055131685)) (node (lf 16040845519) (lf 9371981942711529554020) (lf 16040845519) (lf 16040845519)) (node (lf 9445854497302812229816) (lf 1044953870201847820) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 401425) (lf 139646432870411) (lf 401425) (lf 401425)) (node (lf 1466531) (lf 126456320278586) (lf 1466531) (lf 1466531)) (node (lf 1843297) (lf 1103509462792863776) (lf 1843297) (lf 1843297)) (node (lf 3293455) (lf 7305658333195195957270) (lf 3293455) (lf 3293455))) (node (node (lf 10671595675) (lf 136348770959466) (lf 10671595675) (lf 10671595675)) (node (lf 1153027620096901296) (lf 1116987273641361452) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 127008828350631) (lf 7231754255613330292744) (lf 127008828350631) (lf 127008828350631)) (node (lf 3375425) (lf 1044953871812460580) (lf 3375425) (lf 3375425)))) (node (node (node (lf 1204359) (lf 3187075) (lf 1204359) (lf 1204359)) (node (lf 2886000675) (lf 1035951066443415576) (lf 2886000675) (lf 2886000675)) (node (lf 972888033719779464) (lf 1144024264971288648) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 1007699) (lf 1071975467697684488) (lf 1007699) (lf 1007699))) (node (node (lf 42333143932933) (lf 12483387450) (lf 42333143932933) (lf 42333143932933)) (node (lf 103915728511141) (lf 1144000075715477532) (lf 103915728511141) (lf 103915728511141)) (node (lf 1531287650685304852) (lf 134702523547656) (lf 1531287650685304852) (lf 1531287650685304852)) (node (lf 1810621) (lf 7305649324896429572116) (lf 1810621) (lf 1810621))) (node (node (lf 10403094675) (lf 900825483422728203) (lf 10403094675) (lf 10403094675)) (node (lf 135252279705766) (lf 13422477384) (lf 135252279705766) (lf 135252279705766)) (node (lf 7181475939) (lf 1103490771497566246) (lf 7181475939) (lf 7181475939)) (node (lf 3244315) (lf 118757322637334) (lf 3244315) (lf 3244315))) (node (node (lf 1279039888305586188) (lf 1026906483658555416) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 8338874188302428700867) (lf 1008900881645305900) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 7047258185) (lf 972858892499451912) (lf 7047258185) (lf 7047258185)) (node (lf 3293511) (lf 828759099868315690) (lf 3293511) (lf 3293511)))) (node (node (node (lf 2483134469) (lf 9059893259) (lf 2483134469) (lf 2483134469)) (node (lf 10773132750418740527108) (lf 123155772080156) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 7315497029) (lf 1026932872340865100) (lf 7315497029) (lf 7315497029)) (node (lf 1108019663920054450) (lf 8559955859918876213260) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 7527046286980775231620) (lf 15301640203) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 4228259887) (lf 9372062967922403770396) (lf 4228259887) (lf 4228259887)) (node (lf 136354476007624) (lf 1103490769752735756) (lf 136354476007624) (lf 136354476007624)) (node (lf 17249067201) (lf 1044936278552674324) (lf 17249067201) (lf 17249067201))) (node (node (lf 83417800140907063963435012) (lf 112159246434380) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 103366643826858) (lf 15301640276) (lf 103366643826858) (lf 103366643826858)) (node (lf 107598678058756990325784612) (lf 134703463465030) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (node (lf 3211559) (lf 6494019610548032061466) (lf 3211559) (lf 3211559))) (node (node (lf 8117414157133615939732) (lf 868376) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 125907571875973) (lf 1117002666804314164) (lf 125907571875973) (lf 125907571875973)) (node (lf 109412288176133265261412394) (lf 6125039683181291503624) (lf 109412288176133265261412394) (lf 109412288176133265261412394)) (node (lf 3539285) (lf 118759067467824) (lf 3539285) (lf 3539285)))) (node (node (node (lf 1105927) (lf 112155286503435) (lf 1105927) (lf 1105927)) (node (lf 15503515811) (lf 900805692213329948) (lf 15503515811) (lf 15503515811)) (node (lf 1695823) (lf 1144040757645852756) (lf 1695823) (lf 1695823)) (node (lf 2040055) (lf 972865489837752332) (lf 2040055) (lf 2040055))) (node (node (lf 1433735) (lf 94567060389932) (lf 1433735) (lf 1433735)) (node (lf 4362477615) (lf 13422362676) (lf 4362477615) (lf 4362477615)) (node (lf 1810589) (lf 118757188919316) (lf 1810589) (lf 1810589)) (node (lf 3383707) (lf 6125012669280108625942) (lf 3383707) (lf 3383707))) (node (node (lf 10671546515) (lf 136347495612427) (lf 10671546515) (lf 10671546515)) (node (lf 11732417495893935505438) (lf 126459138850916) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 57731273252903) (lf 1103509465611436106) (lf 57731273252903) (lf 57731273252903)) (node (lf 3375413) (lf 1044923081460006944) (lf 3375413) (lf 3375413))) (node (node (lf 10805829783) (lf 136347495333912) (lf 10805829783) (lf 10805829783)) (node (lf 98531217821735768226848774) (lf 136347495612468) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 130307430383788) (lf 6494019600652427411464) (lf 130307430383788) (lf 130307430383788)) (node (lf 3375461) (lf 999907981276201030) (lf 3375461) (lf 3375461))))) (node (node (node (node (lf 155659) (lf 3482023) (lf 972888583474593862) (lf 155659)) (node (lf 123705863938193) (lf 112155823800344) (lf 123705863938193) (lf 123705863938193)) (node (lf 7047028745) (lf 1144016568390074426) (lf 7047028745) (lf 7047028745)) (node (lf 909361) (lf 1044909887320473608) (lf 909361) (lf 909361))) (node (node (lf 109960827576454) (lf 1008892084880637959) (lf 109960827576454) (lf 109960827576454)) (node (lf 59926672416805) (lf 9371810766343270563868) (lf 59926672416805) (lf 59926672416805)) (node (lf 630857) (lf 9372063008604333998182) (lf 630857) (lf 630857)) (node (lf 1007675) (lf 7305586274501646270484) (lf 1007675) (lf 1007675))) (node (node (lf 10805715081) (lf 102263641767994) (lf 10805715081) (lf 10805715081)) (node (lf 1387172460461703204) (lf 109964048269376) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 141302345490649) (lf 134702523777060) (lf 141302345490649) (lf 141302345490649)) (node (lf 3326229) (lf 8781415873493153955862) (lf 3326229) (lf 3326229))) (node (node (lf 12550660251) (lf 1144050653854679160) (lf 12550660251) (lf 12550660251)) (node (lf 4765294659) (lf 837764095804915756) (lf 4765294659) (lf 4765294659)) (node (lf 9076870068535266394310) (lf 8559919828922833928200) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3506497) (lf 882806693175001126) (lf 3506497) (lf 3506497)))) (node (node (node (lf 1335435) (lf 3416479) (lf 1335435) (lf 1335435)) (node (lf 11476967587) (lf 125351439925272) (lf 11476967587) (lf 11476967587)) (node (lf 1663051) (lf 1026930673317609544) (lf 1663051) (lf 1663051)) (node (lf 679987) (lf 5903624713299868942348) (lf 679987) (lf 679987))) (node (node (lf 81000834017446539126980612) (lf 13422362635) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 130304007577741) (lf 85769021210652) (lf 130304007577741) (lf 130304007577741)) (node (lf 52232641470487) (lf 1103492968507588616) (lf 52232641470487) (lf 52232641470487)) (node (lf 14093884496544902529118) (lf 6494019607249497178132) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 12013723795) (lf 105558888153099) (lf 12013723795) (lf 12013723795)) (node (lf 135251876954262) (lf 136352864600136) (lf 135251876954262) (lf 135251876954262)) (node (lf 15504023779) (lf 1103478677137915946) (lf 15504023779) (lf 15504023779)) (node (lf 3440925) (lf 972886381230080022) (lf 3440925) (lf 3440925))) (node (node (lf 121506840682651) (lf 1144000075715018776) (lf 121506840682651) (lf 121506840682651)) (node (lf 46734412161093) (lf 918836583665713204) (lf 46734412161093) (lf 46734412161093)) (node (lf 128108608659657) (lf 6051207670890045292552) (lf 128108608659657) (lf 128108608659657)) (node (lf 3244363) (lf 1044936280029069354) (lf 3244363) (lf 3244363)))) (node (node (node (lf 4630814725) (lf 85770966892568) (lf 4630814725) (lf 4630814725)) (node (lf 94569074278532) (lf 139648446742556) (lf 94569074278532) (lf 94569074278532)) (node (lf 121509793849541) (lf 1117004865827848268) (lf 121509793849541) (lf 121509793849541)) (node (lf 958517) (lf 6272568601973985820684) (lf 958517) (lf 958517))) (node (node (lf 647199) (lf 1106026) (lf 647199) (lf 647199)) (node (lf 7449468971) (lf 109962706092076) (lf 7449468971) (lf 7449468971)) (node (lf 14832787611) (lf 1103464382010146836) (lf 14832787611) (lf 14832787611)) (node (lf 3162371) (lf 7305793440084505690132) (lf 3162371) (lf 3162371))) (node (node (lf 85771907383428) (lf 1144026463994478603) (lf 85771907383428) (lf 85771907383428)) (node (lf 102816283967642) (lf 17046683732) (lf 102816283967642) (lf 102816283967642)) (node (lf 130307766132933) (lf 134705745166440) (lf 130307766132933) (lf 130307766132933)) (node (lf 3326247) (lf 828752502127362080) (lf 3326247) (lf 3326247))) (node (node (lf 1302559) (lf 837764092583575576) (lf 1302559) (lf 1302559)) (node (lf 8412634141899923931268) (lf 1035940071326974004) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7315742821) (lf 972865489569316872) (lf 7315742821) (lf 7315742821)) (node (lf 3162463) (lf 8560181059691454447664) (lf 3162463) (lf 3162463)))) (node (node (node (lf 581639) (lf 123154362794008) (lf 581639) (lf 581639)) (node (lf 58827831877675) (lf 1008892084880834588) (lf 58827831877675) (lf 58827831877675)) (node (lf 909391) (lf 123152416637014) (lf 909391) (lf 909391)) (node (lf 2039929) (lf 828753600296828940) (lf 2039929) (lf 2039929))) (node (node (lf 1695919) (lf 1116987273641295879) (lf 1695919) (lf 1695919)) (node (lf 106114751766673) (lf 15033172020) (lf 106114751766673) (lf 106114751766673)) (node (lf 1826911) (lf 1103472078725873686) (lf 1826911) (lf 1826911)) (node (lf 3260681) (lf 6125039690877872898070) (lf 3260681) (lf 3260681))) (node (node (lf 18143619768329) (lf 123152416636939) (lf 18143619768329) (lf 18143619768329)) (node (lf 35738356162593) (lf 15435907174) (lf 35738356162593) (lf 35738356162593)) (node (lf 108203214782563847118798886) (lf 127557845344360) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3506485) (lf 1071975469308297248) (lf 3506485) (lf 3506485))) (node (node (lf 14966579351) (lf 102260353220632) (lf 14966579351) (lf 14966579351)) (node (lf 127007486173379) (lf 1117018059967332404) (lf 127007486173379) (lf 127007486173379)) (node (lf 7449960495) (lf 8560054936911655288840) (lf 7449960495) (lf 7449960495)) (node (lf 3506533) (lf 1044946176573243466) (lf 3506533) (lf 3506533))))) (node (node (node (node (lf 548883) (lf 3252619) (lf 8781695123058330501190) (lf 548883)) (node (lf 1008894837821505680) (lf 125351037141016) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 128107668906183) (lf 9150593972437638709312) (lf 128107668906183) (lf 128107668906183)) (node (lf 1657385143260479536) (lf 8560172030501967134728) (lf 1657385143260479536) (lf 1657385143260479536))) (node (node (lf 221195) (lf 1116978477548142603) (lf 221195) (lf 221195)) (node (lf 11068532859376786292748) (lf 8412634117704157593628) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 598033) (lf 666607519493423112) (lf 598033) (lf 598033)) (node (lf 2105581) (lf 972862191839690772) (lf 2105581) (lf 2105581))) (node (node (lf 1204243) (lf 1008908580172857402) (lf 1204243) (lf 1204243)) (node (lf 12416606375) (lf 123158187999296) (lf 12416606375) (lf 12416606375)) (node (lf 141302345441441) (lf 1103509463061299236) (lf 141302345441441) (lf 141302345441441)) (node (lf 3277079) (lf 101165136592918) (lf 3277079) (lf 3277079))) (node (node (lf 18143888236565) (lf 85765396856856) (lf 18143888236565) (lf 18143888236565)) (node (lf 13356277955) (lf 8412634126500250615852) (lf 13356277955) (lf 13356277955)) (node (lf 9076870068535266164902) (lf 6051198663690790535176) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3195205) (lf 999900283486847014) (lf 3195205) (lf 3195205)))) (node (node (node (lf 1597603) (lf 3539325) (lf 1597603) (lf 1597603)) (node (lf 12013854883) (lf 94568469331996) (lf 12013854883) (lf 12013854883)) (node (lf 113813212455107) (lf 1144024264971468872) (lf 113813212455107) (lf 113813212455107)) (node (lf 2007251) (lf 6493920523659648335884) (lf 2007251) (lf 2007251))) (node (node (lf 95118293049477) (lf 688139) (lf 95118293049477) (lf 95118293049477)) (node (lf 8707709976289488486564) (lf 1008892085552283676) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 65426780905495) (lf 1103509461182251016) (lf 65426780905495) (lf 65426780905495)) (node (lf 140204310388959) (lf 828759098391920660) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 7748434236364146507923) (lf 1116998268757737483) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 34638576115755) (lf 123158993305676) (lf 34638576115755) (lf 34638576115755)) (node (lf 15504007331) (lf 1103489672657010736) (lf 15504007331) (lf 15504007331)) (node (lf 3178785) (lf 8560199059796312801302) (lf 3178785) (lf 3178785))) (node (node (lf 88521223348365) (lf 12885426200) (lf 88521223348365) (lf 88521223348365)) (node (lf 97926090784102505085681668) (lf 102261695397940) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 136355080093924) (lf 7231799291609604079624) (lf 136355080093924) (lf 136355080093924)) (node (lf 3211601) (lf 882806693846089776) (lf 3211601) (lf 3211601)))) (node (node (node (lf 13221568645) (lf 1138712) (lf 13221568645) (lf 13221568645)) (node (lf 1026915284114751620) (lf 7527046286976412385308) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 121509793800333) (lf 126450683002964) (lf 121509793800333) (lf 121509793800333)) (node (lf 8523817079) (lf 7305586270103599759372) (lf 8523817079) (lf 8523817079))) (node (node (lf 1187975) (lf 16644104312) (lf 1187975) (lf 1187975)) (node (lf 11879702699) (lf 123156845821996) (lf 11879702699) (lf 11879702699)) (node (lf 14161633435) (lf 1103473178103300116) (lf 14161633435) (lf 14161633435)) (node (lf 3252619) (lf 972886381095862292) (lf 3252619) (lf 3252619))) (node (node (lf 10470203524) (lf 136348502523988) (lf 10470203524) (lf 10470203524)) (node (lf 12953559213) (lf 868438) (lf 12953559213) (lf 12953559213)) (node (lf 9003074085041039229124) (lf 1103490773510832196) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3375405) (lf 972874287273082912) (lf 3375405) (lf 3375405))) (node (node (lf 6375612447) (lf 1008900880973791256) (lf 6375612447) (lf 6375612447)) (node (lf 1630279) (lf 5772050484) (lf 1630279) (lf 1630279)) (node (lf 893005) (lf 6493992579054663139336) (lf 893005) (lf 893005)) (node (lf 3342687) (lf 122058139484222) (lf 3342687) (lf 3342687)))) (node (node (node (lf 1630343) (lf 139647037456408) (lf 1630343) (lf 1630343)) (node (lf 102816082665643) (lf 1116978477548339228) (lf 102816082665643) (lf 102816082665643)) (node (lf 6375989319) (lf 1144039658134208598) (lf 6375989319) (lf 6375989319)) (node (lf 206716307144808) (lf 8560054939110678544396) (lf 206716307144808) (lf 206716307144808))) (node (node (lf 2214731789) (lf 105557411659787) (lf 2214731789) (lf 2214731789)) (node (lf 864788446912544912) (lf 16643981364) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 105785658228184424395685918) (lf 1103490770423824406) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 3195149) (lf 7305631311597431685142) (lf 3195149) (lf 3195149))) (node (node (lf 1261025489527668744) (lf 125353386131556) (lf 1261025489527668744) (lf 1261025489527668744)) (node (lf 106115557171377) (lf 17046683754) (lf 106115557171377) (lf 106115557171377)) (node (lf 135805726957799) (lf 5460866824533992112136) (lf 135805726957799) (lf 135805726957799)) (node (lf 3440955) (lf 8560054952304818077732) (lf 3440955) (lf 3440955))) (node (node (lf 53330676293661) (lf 1144016568389681176) (lf 53330676293661) (lf 53330676293661)) (node (lf 1035941177416278150) (lf 9150449853951027707962) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 69826438324327) (lf 972874285662470152) (lf 69826438324327) (lf 69826438324327)) (node (lf 3457383) (lf 1044957171689521246) (lf 3457383) (lf 3457383))))) (node (node (node (node (lf 1138821) (lf 3449251) (lf 1071984269159415912) (lf 1138821)) (node (lf 1335331) (lf 139646433132568) (lf 1335331) (lf 1335331)) (node (lf 119310502109321) (lf 1035933474525855808) (lf 119310502109321) (lf 119310502109321)) (node (lf 974947) (lf 972888579313844232) (lf 974947) (lf 974947))) (node (node (lf 1269899) (lf 1105972) (lf 1269899) (lf 1269899)) (node (lf 97318390292621) (lf 1026906483659014172) (lf 97318390292621) (lf 97318390292621)) (node (lf 1728707) (lf 1103469878763061256) (lf 1728707) (lf 1728707)) (node (lf 2007261) (lf 8560009907512451268628) (lf 2007261) (lf 2007261))) (node (node (lf 1812127763) (lf 1116994971229945914) (lf 1812127763) (lf 1812127763)) (node (lf 16577405079) (lf 136352327729216) (lf 16577405079) (lf 16577405079)) (node (lf 1153045214564909216) (lf 101166210785318) (lf 1153045214564909216) (lf 1153045214564909216)) (node (lf 3424537) (lf 999900282413105174) (lf 3424537) (lf 3424537))) (node (node (lf 10477894764999764770828) (lf 918820090991050776) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 13624729795) (lf 1144008871808499756) (lf 13624729795) (lf 13624729795)) (node (lf 66527500755045) (lf 666607515802435592) (lf 66527500755045) (lf 66527500755045)) (node (lf 3162439) (lf 972886382303821862) (lf 3162439) (lf 3162439)))) (node (node (node (lf 1409359877) (lf 3441023) (lf 1409359877) (lf 1409359877)) (node (lf 8338730055520019054755) (lf 109961632350236) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1679437) (lf 1144026463994544204) (lf 1679437) (lf 1679437)) (node (lf 2023603) (lf 7305577262904345001996) (lf 2023603) (lf 2023603))) (node (node (lf 6346382602072256233604) (lf 15033491552) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 8707709976289488437388) (lf 1026906484061798428) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 136354476007624) (lf 1103463281961631756) (lf 136354476007624) (lf 136354476007624)) (node (lf 140754603065566) (lf 101165002375188) (lf 140754603065566) (lf 140754603065566))) (node (node (lf 29139004497941) (lf 1026930675263766600) (lf 29139004497941) (lf 29139004497941)) (node (lf 11585104751532957843482) (lf 136353133035596) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 57731139018789) (lf 118759067967536) (lf 57731139018789) (lf 57731139018789)) (node (lf 3195173) (lf 6125039693076896153626) (lf 3195173) (lf 3195173))) (node (node (lf 121506840682637) (lf 704536) (lf 121506840682637) (lf 121506840682637)) (node (lf 125907571876035) (lf 1116998268757737524) (lf 125907571876035) (lf 125907571876035)) (node (lf 61030076604459) (lf 6493947543058389352456) (lf 61030076604459) (lf 61030076604459)) (node (lf 3391829) (lf 999900284157935664) (lf 3391829) (lf 3391829)))) (node (node (node (lf 11074183301) (lf 102258473893899) (lf 11074183301) (lf 11074183301)) (node (lf 10847144907794593103878) (lf 774704904928591900) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 1062962225558880396) (lf 1035953265466703956) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 8523800663) (lf 693631312589963276) (lf 8523800663) (lf 8523800663))) (node (node (lf 1302667) (lf 94561490010123) (lf 1302667) (lf 1302667)) (node (lf 16040452267) (lf 136350985551916) (lf 16040452267) (lf 16040452267)) (node (lf 120960373571738) (lf 101165002874900) (lf 120960373571738) (lf 120960373571738)) (node (lf 3326211) (lf 999917874464931860) (lf 3326211) (lf 3326211))) (node (node (lf 84023517438318590189256710) (lf 123154362794070) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 35738356244527) (lf 126458870415456) (lf 35738356244527) (lf 35738356244527)) (node (lf 9003074085041038983332) (lf 134704671539270) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3178801) (lf 891813892027105312) (lf 3178801) (lf 3178801))) (node (node (lf 4228112407) (lf 123151745187864) (lf 4228112407) (lf 4228112407)) (node (lf 56630687883331) (lf 136347495596084) (lf 56630687883331) (lf 56630687883331)) (node (lf 7315497005) (lf 828753600028393480) (lf 7315497005) (lf 7315497005)) (node (lf 3490145) (lf 999906881764573252) (lf 3490145) (lf 3490145)))) (node (node (node (lf 79791760533807327459983364) (lf 85765396856843) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 837765199746654346) (lf 837755298369716252) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 14966972619) (lf 1026943867457142880) (lf 14966972619) (lf 14966972619)) (node (lf 141303956054201) (lf 8560081960708442816524) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 3288473609) (lf 5771788299) (lf 3288473609) (lf 3288473609)) (node (lf 3959857203) (lf 112162668904506) (lf 3959857203) (lf 3959857203)) (node (lf 140202833862863) (lf 1103472079396962336) (lf 140202833862863) (lf 140202833862863)) (node (lf 3162383) (lf 6493992586751244533782) (lf 3162383) (lf 3162383))) (node (node (lf 10404224882845128286218) (lf 1144039658738401380) (lf 10404224882845128286218) (lf 10404224882845128286218)) (node (lf 141300197695665) (lf 94563637559340) (lf 141300197695665) (lf 141300197695665)) (node (lf 135805324288167) (lf 6272523563778688778248) (lf 135805324288167) (lf 135805324288167)) (node (lf 3244351) (lf 8560081973902582349860) (lf 3244351) (lf 3244351))) (node (node (lf 87046200935750735069642768) (lf 1026926274868150296) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 57729259987013) (lf 102260353433658) (lf 57729259987013) (lf 57729259987013)) (node (lf 139654017630382) (lf 891813890416492552) (lf 139654017630382) (lf 139654017630382)) (node (lf 3441003) (lf 1044943972181000254) (lf 3441003) (lf 3441003)))))) (node (node (node (node (node (lf 286725) (lf 3375473) (lf 1071975471724216388) (lf 286725)) (node (lf 123705863954589) (lf 109956800512024) (lf 123705863954589) (lf 123705863954589)) (node (lf 7047028805) (lf 1144016568389910586) (lf 7047028805) (lf 7047028805)) (node (lf 7449976881) (lf 882780298319216648) (lf 7449976881) (lf 7449976881))) (node (node (lf 900799099506311300) (lf 85767544340491) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 26941055131661) (lf 8412580074508629049372) (lf 26941055131661) (lf 26941055131661)) (node (lf 647245) (lf 1117018059967381604) (lf 647245) (lf 647245)) (node (lf 9187586568371679461560) (lf 5903633724897170210836) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 9731940489) (lf 864793387331960843) (lf 9731940489) (lf 9731940489)) (node (lf 1466515) (lf 12483117114) (lf 1466515) (lf 1466515)) (node (lf 6510338081) (lf 1103473179177041956) (lf 6510338081) (lf 6510338081)) (node (lf 3326223) (lf 6494019608349008805910) (lf 3326223) (lf 3326223))) (node (node (lf 102814874558611) (lf 139646433312779) (lf 102814874558611) (lf 102814874558611)) (node (lf 1153027620096901280) (lf 1144008871808237612) (lf 1153027620096901280) (lf 1153027620096901280)) (node (lf 135805726941383) (lf 7305541231908302716936) (lf 135805726941383) (lf 135805726941383)) (node (lf 3408193) (lf 828755801064947750) (lf 3408193) (lf 3408193)))) (node (node (node (lf 1335431) (lf 3219847) (lf 1335431) (lf 1335431)) (node (lf 3422871587) (lf 1117015860944044056) (lf 3422871587) (lf 3422871587)) (node (lf 1044945627757707400) (lf 1026930672914841672) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 1007667) (lf 8560289124092278980616) (lf 1007667) (lf 1007667))) (node (node (lf 42334217805837) (lf 12886007872) (lf 42334217805837) (lf 42334217805837)) (node (lf 97318390243469) (lf 1008892084881113116) (lf 97318390243469) (lf 97318390243469)) (node (lf 12544308434414017740820) (lf 101164197568520) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 1153055660864929980) (lf 8560027921910960783380) (lf 1153055660864929980) (lf 1153055660864929980))) (node (node (lf 12013707411) (lf 918839882200645643) (lf 12013707411) (lf 12013707411)) (node (lf 135252279705750) (lf 123158724870216) (lf 135252279705750) (lf 135252279705750)) (node (lf 6778806339) (lf 1103492970520854566) (lf 6778806339) (lf 6778806339)) (node (lf 3277083) (lf 1044917583901868054) (lf 3277083) (lf 3277083))) (node (node (lf 88521223397525) (lf 1035913683047514136) (lf 88521223397525) (lf 88521223397525)) (node (lf 1613893) (lf 1026915280154820652) (lf 1613893) (lf 1613893)) (node (lf 8121032777) (lf 8191020976244990836744) (lf 8121032777) (lf 8121032777)) (node (lf 3342663) (lf 7305703380186586021930) (lf 3342663) (lf 3342663)))) (node (node (node (lf 4630618117) (lf 1105931) (lf 4630618117) (lf 4630618117)) (node (lf 10773348923200854310916) (lf 125354795368476) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 5167947789) (lf 9150611993433217990732) (lf 5167947789) (lf 5167947789)) (node (lf 991349) (lf 8781316788803793485836) (lf 991349) (lf 991349))) (node (node (lf 253969) (lf 15436144742) (lf 253969) (lf 253969)) (node (lf 7449485359) (lf 11543150636) (lf 7449485359) (lf 7449485359)) (node (lf 136354476007624) (lf 1103509461450686476) (lf 136354476007624) (lf 136354476007624)) (node (lf 17249018081) (lf 1071957876316946452) (lf 17249018081) (lf 17249018081))) (node (node (lf 83418980732527781374738436) (lf 112155958018059) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 103366643826842) (lf 15435874388) (lf 103366643826842) (lf 103366643826842)) (node (lf 107598678076773038304034852) (lf 14497022069) (lf 107598678076773038304034852) (lf 107598678076773038304034852)) (node (lf 3227943) (lf 765696603209416730) (lf 3227943) (lf 3227943))) (node (node (lf 8117414157133615939724) (lf 16643981336) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 125907840311429) (lf 112155823800372) (lf 125907840311429) (lf 125907840311429)) (node (lf 109412288167125515646877738) (lf 828750301493461000) (lf 109412288167125515646877738) (lf 109412288167125515646877738)) (node (lf 3359063) (lf 1044931877553029168) (lf 3359063) (lf 3359063)))) (node (node (node (lf 73735) (lf 9060384792) (lf 73735) (lf 73735)) (node (lf 15503581351) (lf 918820090991247388) (lf 15503581351) (lf 15503581351)) (node (lf 647243) (lf 136347495776340) (lf 647243) (lf 647243)) (node (lf 17114783975) (lf 7305649320498383061004) (lf 17114783975) (lf 17114783975))) (node (node (lf 1695879) (lf 1008900880973791243) (lf 1695879) (lf 1695879)) (node (lf 4362477613) (lf 13690830900) (lf 4362477613) (lf 4362477613)) (node (lf 15101305037) (lf 1103509461987557396) (lf 15101305037) (lf 15101305037)) (node (lf 3178761) (lf 6493947550754970746902) (lf 3178761) (lf 3178761))) (node (node (lf 86871553228934) (lf 139647037456470) (lf 86871553228934) (lf 86871553228934)) (node (lf 11732696719620923834398) (lf 15301689444) (lf 11732696719620923834398) (lf 11732696719620923834398)) (node (lf 56631493189671) (lf 1103512764146368586) (lf 56631493189671) (lf 56631493189671)) (node (lf 3391797) (lf 972886381901168672) (lf 3391797) (lf 3391797))) (node (node (lf 14966595743) (lf 139646432870424) (lf 14966595743) (lf 14966595743)) (node (lf 98531217821735768159698950) (lf 139646433148980) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1957999) (lf 7231889363602151653384) (lf 1957999) (lf 1957999)) (node (lf 3391845) (lf 1044943977549987910) (lf 3391845) (lf 3391845))))) (node (node (node (node (lf 286731) (lf 3359091) (lf 999917877820375110) (lf 286731)) (node (lf 123708011454621) (lf 112155958018072) (lf 123708011454621) (lf 123708011454621)) (node (lf 119310502125765) (lf 9372062984415078187066) (lf 119310502125765) (lf 119310502125765)) (node (lf 893033) (lf 7305793433487435923464) (lf 893033) (lf 893033))) (node (node (lf 109960827576452) (lf 1008892084880637963) (lf 109960827576452) (lf 109960827576452)) (node (lf 59926672416781) (lf 8412616103305648078876) (lf 59926672416781) (lf 59926672416781)) (node (lf 794701) (lf 1144050653250650218) (lf 794701) (lf 794701)) (node (lf 1007725) (lf 972859992816402452) (lf 1007725) (lf 1007725))) (node (node (lf 11879456905) (lf 102260219002891) (lf 11879456905) (lf 11879456905)) (node (lf 1387172460461703188) (lf 112163071557696) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 123710025179297) (lf 1103489671851704356) (lf 123710025179297) (lf 123710025179297)) (node (lf 3162391) (lf 828759098526138390) (lf 3162391) (lf 3162391))) (node (node (lf 12550627475) (lf 1144050653250650123) (lf 12550627475) (lf 12550627475)) (node (lf 5033730115) (lf 8412616112101741101100) (lf 5033730115) (lf 5033730115)) (node (lf 9076870068535266394278) (lf 5534689829625983565832) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3522881) (lf 891813892429758502) (lf 3522881) (lf 3522881)))) (node (node (node (lf 1597579) (lf 3441021) (lf 1597579) (lf 1597579)) (node (lf 12013838499) (lf 1144039658134208536) (lf 12013838499) (lf 12013838499)) (node (lf 12175202411205714526218) (lf 9150611991234194735176) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 111830139851395718072385586) (lf 6051198665889813790732) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 95118293082253) (lf 13690830855) (lf 95118293082253) (lf 95118293082253)) (node (lf 103915460010125) (lf 1116978477548617756) (lf 103915460010125) (lf 103915460010125)) (node (lf 47834326425623) (lf 134704671031304) (lf 47834326425623) (lf 47834326425623)) (node (lf 14093884496544902529086) (lf 828755799856988180) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 14161207443) (lf 1008911876090232843) (lf 14161207443) (lf 14161207443)) (node (lf 16711688377) (lf 139651399532616) (lf 16711688377) (lf 16711688377)) (node (lf 15369789635) (lf 1103509463463952426) (lf 15369789635) (lf 15369789635)) (node (lf 3473693) (lf 8191246163922941165590) (lf 3473693) (lf 3473693))) (node (node (lf 86322065875085) (lf 11543085080) (lf 86322065875085) (lf 86322065875085)) (node (lf 55530505183301) (lf 102260219002932) (lf 55530505183301) (lf 55530505183301)) (node (lf 136904835915977) (lf 6124994647185017716744) (lf 136904835915977) (lf 136904835915977)) (node (lf 3342667) (lf 972885283060613162) (lf 3342667) (lf 3342667)))) (node (node (node (lf 9463472261) (lf 85763786211339) (lf 9463472261) (lf 9463472261)) (node (lf 125355869642914) (lf 774704901304713244) (lf 125355869642914) (lf 125355869642914)) (node (lf 130305886871749) (lf 1144026463994724428) (lf 130305886871749) (lf 130305886871749)) (node (lf 2040053) (lf 6493929530858903093260) (lf 2040053) (lf 2040053))) (node (node (lf 647215) (lf 868363) (lf 647215) (lf 647215)) (node (lf 4228243495) (lf 112161729380396) (lf 4228243495) (lf 4228243495)) (node (lf 14967005387) (lf 1103469879568367636) (lf 14967005387) (lf 14967005387)) (node (lf 3187075) (lf 7453367392674450538516) (lf 3187075) (lf 3187075))) (node (node (lf 10470203538) (lf 9060401236) (lf 10470203538) (lf 10470203538)) (node (lf 12953559227) (lf 15033172054) (lf 12953559227) (lf 12953559227)) (node (lf 130307766132901) (lf 130854232694894) (lf 130307766132901) (lf 130307766132901)) (node (lf 3195179) (lf 828753601639006240) (lf 3195179) (lf 3195179))) (node (node (lf 2214846491) (lf 864785690750451736) (lf 2214846491) (lf 2214846491)) (node (lf 1026930679425286276) (lf 112157300195380) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 7315742797) (lf 8191075019440519381000) (lf 7315742797) (lf 7315742797)) (node (lf 3244383) (lf 8560199074089963962416) (lf 3244383) (lf 3244383)))) (node (node (node (lf 1122439) (lf 125353386082328) (lf 1122439) (lf 1122439)) (node (lf 32438747488291) (lf 1026906483658752028) (lf 32438747488291) (lf 32438747488291)) (node (lf 5302214727) (lf 1144037459110920278) (lf 5302214727) (lf 5302214727)) (node (lf 1693419988264583272) (lf 7305676342096147333132) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 7600842271574581133446) (lf 1144008871808172043) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 864788446912544912) (lf 15301640244) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 69825498701911) (lf 1103478675795738646) (lf 69825498701911) (lf 69825498701911)) (node (lf 3293449) (lf 6272613643467817746454) (lf 3293449) (lf 3293449))) (node (node (lf 18143619751945) (lf 1117015860944044039) (lf 18143619751945) (lf 18143619751945)) (node (lf 175926223028272) (lf 136354877866086) (lf 175926223028272) (lf 175926223028272)) (node (lf 131407277777123) (lf 134706148081774) (lf 131407277777123) (lf 131407277777123)) (node (lf 3522869) (lf 828753601907441700) (lf 3522869) (lf 3522869))) (node (node (lf 1318945) (lf 1026922976333217816) (lf 1318945) (lf 1318945)) (node (lf 927851487757353094) (lf 1144039658134208564) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 8523735143) (lf 8781415865796572561416) (lf 8523735143) (lf 8523735143)) (node (lf 3359079) (lf 122060287705182) (lf 3359079) (lf 3359079))))) (node (node (node (node (lf 548899) (lf 3375481) (lf 1044953874362597450) (lf 548899)) (node (lf 1008911880453079196) (lf 126450682986520) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 119310502125705) (lf 9371954901322555981888) (lf 119310502125705) (lf 119310502125705)) (node (lf 974965) (lf 972886380290555912) (lf 974965) (lf 974965))) (node (node (lf 352267) (lf 1144000076319801372) (lf 352267) (lf 352267)) (node (lf 11068532857727317475340) (lf 918820093004709916) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 12396644405983100600336) (lf 1103463281693196296) (lf 12396644405983100600336) (lf 12396644405983100600336)) (node (lf 2105565) (lf 828750302298767380) (lf 2105565) (lf 2105565))) (node (node (lf 1543675923) (lf 102261695397899) (lf 1543675923) (lf 1543675923)) (node (lf 12416606359) (lf 125357211287616) (lf 12416606359) (lf 12416606359)) (node (lf 1153045214564942040) (lf 1103512761596231716) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3293463) (lf 882806692101259286) (lf 3293463) (lf 3293463))) (node (node (lf 18143888236557) (lf 837755296490422296) (lf 18143888236557) (lf 18143888236557)) (node (lf 13624713411) (lf 918828889097732140) (lf 13624713411) (lf 13624713411)) (node (lf 9076870067985174806694) (lf 6124985639985762959368) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3227973) (lf 1044936279760633894) (lf 3227973) (lf 3227973)))) (node (node (node (lf 7158066364012550996100) (lf 3359103) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 15235080355) (lf 10469408796) (lf 15235080355) (lf 15235080355)) (node (lf 13893214411) (lf 112155958083660) (lf 13893214411) (lf 13893214411)) (node (lf 2007219) (lf 828743704692031500) (lf 2007219) (lf 2007219))) (node (node (lf 112710479093893) (lf 1138772) (lf 112710479093893) (lf 112710479093893)) (node (lf 8707655931444491223180) (lf 9150593952646429409308) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 12618104422856248672326) (lf 1044909888595886088) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 1153061708850118878) (lf 972874286467776532) (lf 1153061708850118878) (lf 1153061708850118878))) (node (node (lf 1220629) (lf 1144019866924613643) (lf 1220629) (lf 1220629)) (node (lf 34638576050203) (lf 125358016593996) (lf 34638576050203) (lf 34638576050203)) (node (lf 1035953273856082082) (lf 1103490772168654896) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3211553) (lf 999917874599149590) (lf 3211553) (lf 3211553))) (node (node (lf 103914654638229) (lf 13422362648) (lf 103914654638229) (lf 103914654638229)) (node (lf 97926681079912863791333380) (lf 1144016568389681204) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 128108541542600) (lf 7305586267904576503816) (lf 128108541542600) (lf 128108541542600)) (node (lf 3244369) (lf 891813893100847152) (lf 3244369) (lf 3244369)))) (node (node (node (lf 10000375941) (lf 94560952975371) (lf 10000375941) (lf 10000375941)) (node (lf 125355869642884) (lf 774704903452196892) (lf 125355869642884) (lf 125355869642884)) (node (lf 130305886822541) (lf 136347495612500) (lf 130305886822541) (lf 130305886822541)) (node (lf 8121147495) (lf 7453160222693544607756) (lf 8121147495) (lf 8121147495))) (node (node (lf 1302673) (lf 16643981323) (lf 1302673) (lf 1302673)) (node (lf 11879702695) (lf 125355869110316) (lf 11879702695) (lf 11879702695)) (node (lf 122060556353738) (lf 1103478675661520916) (lf 122060556353738) (lf 122060556353738)) (node (lf 3260675) (lf 8191246162823429537812) (lf 3260675) (lf 3260675))) (node (node (lf 1237015) (lf 136347495596043) (lf 1237015) (lf 1237015)) (node (lf 12953559197) (lf 16643981398) (lf 12953559197) (lf 12953559197)) (node (lf 9003074085041039229092) (lf 134704671522884) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3440941) (lf 8560081971703559094304) (lf 3440941) (lf 3440941))) (node (node (lf 2080595991) (lf 94565113888792) (lf 2080595991) (lf 2080595991)) (node (lf 47833655337027) (lf 125351037141044) (lf 47833655337027) (lf 47833655337027)) (node (lf 892973) (lf 828752500516749320) (lf 892973) (lf 892973)) (node (lf 3375457) (lf 127555697705022) (lf 3375457) (lf 3375457)))) (node (node (node (lf 1122313) (lf 10469212171) (lf 1122313) (lf 1122313)) (node (lf 102815948431523) (lf 1144000075715215388) (lf 102815948431523) (lf 102815948431523)) (node (lf 7449731143) (lf 1144040757645852758) (lf 7449731143) (lf 7449731143)) (node (lf 141303956300009) (lf 828759097855049740) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 3288473613) (lf 9060384820) (lf 3288473613) (lf 3288473613)) (node (lf 105564995960976) (lf 17046683700) (lf 105564995960976) (lf 105564995960976)) (node (lf 15101321423) (lf 134704671146006) (lf 15101321423) (lf 15101321423)) (node (lf 3244301) (lf 972865490508840982) (lf 3244301) (lf 3244301))) (node (node (lf 1269787) (lf 125351439925259) (lf 1269787) (lf 1269787)) (node (lf 106115557171361) (lf 139654620758136) (lf 106115557171361) (lf 106115557171361)) (node (lf 131407277777095) (lf 5682227753418909384712) (lf 131407277777095) (lf 131407277777095)) (node (lf 3473723) (lf 828759099465662500) (lf 3473723) (lf 3473723))) (node (node (lf 35736342700049) (lf 105558753935384) (lf 35736342700049) (lf 35736342700049)) (node (lf 1035941177349128326) (lf 918836584202731578) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 140203773452495) (lf 8560081958509419560968) (lf 140203773452495) (lf 140203773452495)) (node (lf 3342697) (lf 1071978769453793374) (lf 3342697) (lf 3342697))))) (node (node (node (node (lf 1204357) (lf 3473785) (lf 1204357) (lf 1204357)) (node (lf 2617548835) (lf 123151745466392) (lf 2617548835) (lf 2617548835)) (node (lf 128106595131529) (lf 9372062987713613070400) (lf 128106595131529) (lf 128106595131529)) (node (lf 974931) (lf 8560199052099731406856) (lf 974931) (lf 974931))) (node (node (lf 1400971) (lf 425995) (lf 1400971) (lf 1400971)) (node (lf 130304007577771) (lf 1035913683047972892) (lf 130304007577771) (lf 130304007577771)) (node (lf 1728659) (lf 1103472077786349576) (lf 1728659) (lf 1728659)) (node (lf 2007229) (lf 6272631656766815633428) (lf 2007229) (lf 2007229))) (node (node (lf 3422740499) (lf 1116994970222805003) (lf 3422740499) (lf 3422740499)) (node (lf 12013854871) (lf 139650862661696) (lf 12013854871) (lf 12013854871)) (node (lf 1153045214430691488) (lf 134702523793446) (lf 1153045214430691488) (lf 1153045214430691488)) (node (lf 3490073) (lf 1044936278686892054) (lf 3490073) (lf 3490073))) (node (node (lf 1279039888305635348) (lf 85767544340504) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 14161600707) (lf 94565114232876) (lf 14161600707) (lf 14161600707)) (node (lf 8121032807) (lf 7231790284410349322248) (lf 8121032807) (lf 8121032807)) (node (lf 3211591) (lf 8560181054193896308774) (lf 3211591) (lf 3211591)))) (node (node (node (lf 2483101701) (lf 3473791) (lf 2483101701) (lf 2483101701)) (node (lf 1351717) (lf 112160655638556) (lf 1351717) (lf 1351717)) (node (lf 5167996997) (lf 112157300277324) (lf 5167996997) (lf 5167996997)) (node (lf 1859795) (lf 7453151215494289850380) (lf 1859795) (lf 1859795))) (node (node (lf 7526974222789667537028) (lf 15033171979) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 1433647) (lf 1035913683316555804) (lf 1433647) (lf 1433647)) (node (lf 15034163400) (lf 666609718919331852) (lf 15034163400) (lf 15034163400)) (node (lf 140204243271902) (lf 882806691967041556) (lf 140204243271902) (lf 140204243271902))) (node (node (lf 46731190542357) (lf 1026930672914726923) (lf 46731190542357) (lf 46731190542357)) (node (lf 11585104749883086422042) (lf 139651667968076) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 59930162274341) (lf 1103509463866605616) (lf 59930162274341) (lf 59930162274341)) (node (lf 3227941) (lf 6272613645666841002010) (lf 3227941) (lf 3227941))) (node (node (lf 103914386137229) (lf 15033171992) (lf 103914386137229) (lf 103914386137229)) (node (lf 125907840311491) (lf 1144019866924613684) (lf 125907840311491) (lf 125907840311491)) (node (lf 58830516477995) (lf 7305604282303086018568) (lf 58830516477995) (lf 58830516477995)) (node (lf 3424597) (lf 1044936280431722544) (lf 3424597) (lf 3424597)))) (node (node (node (lf 13221666949) (lf 105562176487448) (lf 13221666949) (lf 13221666949)) (node (lf 1324114368157466630) (lf 9150359765465805717532) (lf 1324114368157466630) (lf 1324114368157466630)) (node (lf 1062970472097464460) (lf 125351439925332) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 7986798679) (lf 972862191302819852) (lf 7986798679) (lf 7986798679))) (node (node (lf 1433739) (lf 837764092583575563) (lf 1433739) (lf 1433739)) (node (lf 16040452263) (lf 139649520484396) (lf 16040452263) (lf 16040452263)) (node (lf 122059885199514) (lf 1103489670777962516) (lf 122059885199514) (lf 122059885199514)) (node (lf 3350935) (lf 1044953870738718740) (lf 3350935) (lf 3350935))) (node (node (lf 10256777027746147745798) (lf 125353386082390) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 69823350956091) (lf 15033253984) (lf 69823350956091) (lf 69823350956091)) (node (lf 1892455) (lf 118760544362566) (lf 1892455) (lf 1892455)) (node (lf 3211569) (lf 999900283084193824) (lf 3211569) (lf 3211569))) (node (node (lf 6375596055) (lf 125351036878872) (lf 6375596055) (lf 6375596055)) (node (lf 56630687948871) (lf 139646433132596) (lf 56630687948871) (lf 56630687948871)) (node (lf 15906676941) (lf 7305658325498614562824) (lf 15906676941) (lf 15906676941)) (node (lf 3514795) (lf 1044942878038360132) (lf 3514795) (lf 3514795)))) (node (node (node (lf 9740205138888510980100) (lf 837755296490422283) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 837764100167843978) (lf 837755299711893532) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 16040714443) (lf 9371972933313251541088) (lf 16040714443) (lf 16040714443)) (node (lf 136904835801273) (lf 118759604977676) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 139273) (lf 136348502523956) (lf 139273) (lf 139273)) (node (lf 3557187619) (lf 12482936890) (lf 3557187619) (lf 3557187619)) (node (lf 17114587343) (lf 134702523744288) (lf 17114587343) (lf 17114587343)) (node (lf 3211535) (lf 828752501456273430) (lf 3211535) (lf 3211535))) (node (node (lf 10404224882845061103626) (lf 1144039658134208523) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 141300197695649) (lf 94563771777068) (lf 141300197695649) (lf 141300197695649)) (node (lf 128108608413863) (lf 6493884492663606050824) (lf 128108608413863) (lf 128108608413863)) (node (lf 3277119) (lf 891813892295540772) (lf 3277119) (lf 3277119))) (node (node (lf 87046201075363972919820304) (lf 1035933474257109016) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 40136939708425) (lf 102261695610938) (lf 40136939708425) (lf 40136939708425)) (node (lf 131407076245678) (lf 118759604944904) (lf 131407076245678) (lf 131407076245678)) (node (lf 3457387) (lf 972886384317087812) (lf 3457387) (lf 3457387)))))))
set_option maxRecDepth 524288 in
private def p32329 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x59a8c1c2d905ed437e03380d100ce437a8c0c36d03f545fe5658ac906be2b7a8bec09721c5455e08a9156a2f71e7437346db80ce026436d916688670e4c21950b9859242e23d5c8270f5545e604f82d501dd1bf603380d10dfa2094373807f000e095a3d0c11104291c0606886fd0e02209440a86e70f4201f400483e0a2ef042c8bac07305ae03ba8b9c409092d44260ec8095221145c606d80ed05e545be24282df0c0145b601d80aca1c34384068516b81b60bda8b3c46700ce0e4c8b3516980ce459e20183e2a2c7458c068516585ba18028b1c7010dd601fa383c70701a14586033816d02b9457e06b915d81d20bca219c5bd0865456e37587b68dab019c36a515981a21c0c402877f06c9455e25990e2a24f05b489351558dfa03421b4c33706d1095e12b825ca2a703a43004811905a2044317514f80ce453a8a8c6eb0ec1453e01f807aa29b05b407d82c30e95452e0338041081601f28a4c1cd01ae03a4355836721970dac17b474b80ce43ac3e9874b04b6004c00390caa1d7019c377871721d543868708260a28f20143bf514581d20bda868c01901a2434436847538fa61d4a8a1c123228301c40f68166a27f04fc09e8baea27301c409191388f2f20543cb513d845a0ae289dc071227307940b347a78f061e9a89bc12302a11d0e3a180d0a26b01641509133845a093237fc6ff01a1434e19b80d121a605e2898c37b066144be03380f3015201f4896c6eb0ded09c619b8270a24b03a4892512b812e09c2888c647222144a61af836e8ee720b43b9512780ce03ec0e881fb02b61c4c39c512581ae0bda891c06f00a242aa839c06f00a241ca890c10b222d447e08882f6a23b1ee43c186faa23701740a8511982160a9c1774bdb822229ce16b82f693c7206c3c449a99352278c5ed813f14e526a64d4813d02822a824d4ca19028626a288bc2a705e519c633891158d222064416882a8dc71b8c3e1511394fe050c5ff51118caa19c240dc81d10351c1638280d0a21f1f2c3ef88408f7b20b43de47858c9a0bf418747718f0a1dc2886c20f07111ac632e84ef0d61442e17e830ca16b042485a5109823a438a36fc1070dbd441e115824ca123193417e9090a0e3014c8384747902a1d1a882c7390dd7205437550fd80d643f2881c06902b5438e03480d121c6058a848c30d21220cea880c8390ee143fe326830d214a19c287ec03d00f51bd641386f4a1f71b9435850f9a0421f92862c5430c5e43143f250ef812e01ac11290ef04e61d1487bc8270e9d43868708746a1bb01ac87747438dfa209437946df8136013c05e46db8f4e034436f87068d9f1d0c3a586cf0db61b9c3d290dca1eb1c0406846d581a21bf438086cf0daa1b9c3d090dda1ba01fa879c0d107c61c04878c8150f4143be112825ca1db0e4c25983e6a1d701ec002815a8ebf209c3af50e980a20212873d0df01a11c4e40a8712a1cb17ac4e450e38e26438640a8700a1bf1c0c831815a8ec71b6c3b150dd80120f8a86dc059049942d604d81b521691c3e412870ea1b301ec85bc0d1216e1b9a393c8050e4d430e86180d0a18f431c3a150d783ae056a86ac8250e851c8e41387228f3b20943ce50d38e46434641386fea19f1cd40fe50c3a1861c12866c10701091c5638a88050e91432e0ad807b21931c3c863c8250dcd431641c880ea187096c860c6db0e9542fe0278084a17b20ec3fdc82d0ff5095e3a580d10db61c12127c24f0042095a85dc41d011542e6112825a8ebb0ba4068875d216f209437e50b580ae02f2045c06f0115202e30a86e18dc2202a859c6550d5e42c6811866ea15f01d41ca83f2a15b008c01a824c906f1abc372c8370dca20a64148690a15704340425091a1221dc211bc235046e1912842c35709d64212371c6e3104142a60f98508a14f02c423150a590321d9e4168766a147192c24d84a4a143197c1ed84b6a13f03b4281509d8cca193c364832f0d09426e84a8508846308c401b509983f214223c2c6e50f091f6e284864b09361f6c3df84a4a12f07e41b850958f7a20b43ec50938d121ac2848c8390ec9415e18787698d22415c3b446738c8e19ca847c72d0f7f20743df508d8cc21ae238fc6e30e3d422e107851e8f8f20e43e35089868e0d24184827aa10f20743b44537806200cc29b5085841602c40e350338c6640ca841c3570d4d420616d827aa0ff206c40e87daa0fb1b04341507b8c96126c2515079803e00cc1e55077845e08b41a5507580de41ce0878084a0e301bc210808aa0df100470b506d86a20d2a835c6c520d30d54353506781b603ac10a43ef80ea0fba832c7a320c7201438a506187e2417e2b8857b0c89417607080e7006d416e2e986490a8e416634887e920af20744174231845e08c4322505580ea11ec1f750538cfe131a828c4e708bd413e3318686a09b00cc0a9504b821a41260378084810f0434037841d010d1f3641287cca08f048c0a6421b89ce118a10bc21b01ae085a822c64f0cc21a12821c06f021e0222820c06f083e022281fc111207b0dec17b503b85b2180a81cc69106de20ac4168786a06f13ac1ac86a6a06b18d4819c357206313ac353502f85ba09f2816c23304f140ae32386710a8640a640c87e7905a1f9a813c293204b1a443ac880d1061408e40b9021907220da80fc6470cb219ca337c6470cdd) (ReplayFast.packedGroup 6 0x12cc418906502c548be021806901ea48bc0ad870f0de548be0cd80a8a45b0b141b68364a45719441295229808203f4205807ea2b30b141b69158a44f13a40e5522580820ffc1f19223a2f601f2910c04f017d487e0f4812b032148762f184608a3b036c06c86008a33147434b8518a437043c820c055208148660ee9102a42f04940f181a70321485607c8047088e02b2909c1910266135a908c05308420222907c6e700fd483602b8150a4171454353482d80de20b2904c03f00fd3cce2c085870c893b6e76d816b1e6545168a28212863b0c5c18e83a187420e7c32250d3812e0b2c8695207a18e0972902c39b0795480e1c083790d4d480610f91b5229d47fe20b8088a3fb10441f851fb88d61ea21bac3750d4d47e601d8409088e01f48fbd12d015547d600f9048a3e70b64179518b80e2462a8f8c2cd21e947be19b81d902f147b61c683e0a3d7059c01983eea3d307f405586f50e6d479e1cd83cea3cb12041fb51e389020fd28f0d10503f9477e1ca91dd89020fba8edc03102a1476617e8338a3af07f439c871302b5475622380aaa3a745cc37b51d1806a094a8d3c551234d473e38a825ca39b0ac415786a6a397440441451c9872a0fba8e2c7a90e0e1b9c3d391c4a38f19fc26151c580fe00241f051c38966058a867c7a9219d41de83b824ca383064c0a951bf872a0fda8dec55f07ed46ee03f90c7217146e6375807ea36f120c1ca83f0a36b1b9c8d9d0d504b546c60299048a35f430412d51ad8aca46ae1c683e2856f120c07742b3856e1a8c15951a98ba61f7a8d3c39508220f3a8b9c74704b540ce1e085df206615528b6c551079d449e1b59126a2d31c3c86b5161872a0f3a8aac6910f1e0dc21cdc39b073219128a6c0590562115c060512f83b61ea2884c07b2192435a822c6c1208943ee37286aca1df014482450ed8246059a874c41507e943860b690d6a17f19fc2dc432b80ae44da191c3230c7a0caa3a1c0930e8542ce0358256a12301ac87050618d1243ea41cc07520c11b6e23786da8d9f01b43674271812e09c241ac0ff22e510ce04c843290670b3c884483188e243b2417c093225d056e0e8815a905b043c85f482783a24582412c1d1229920762349168902b024c8b64813859243ba406c68d2121201602e824c8fff1a24859407f80ce01fa03dc06700f50206033808080fb019c03e408380ce020a2e2c68b0b89171e34585c68b871a2c2e145c18d1617022a2c6490a8905e604a817884b701ac12d40ad812602b2139c09704e505ee04a817a82ff02540bf43e380da0f8a054c093015110c604c843087c301b41f043e780da0f9a1f2c06d07c905f604a817c84bf01ac12f425d80d60972130c06b04c1058e034816282bb01a40ae415f80d2057a0b0c06902c110be04c842e8157024c05543118c9a0c42187c64d061d0c4e32683128953192c25444a78c96129a252c64b09490c36326830c8d5b1a2435643398d1a0ce219fc68d067d0cf6346833c86771a3419d46758c8e19d2251c64b09451abe34486ae8d671a2435945478c92151a2a0c6490a81150e32485428ff301c487447f3903a1fca3e4c81d0f911c7640e871c8fd320743f447df905a204a369c8150da51cfe40a873e8e17205438547a9904a4552366c8250d991e4641287a88f1f1e443c7477b8f221dea3b7c7910edd1d6e3c8875a8e671e4439947dd8fbe1f723e5c7df0f951f0e3ef87c28f631f7c3d847318fbe1cc23fbc80d0ffd1fd640687f48fd720343f546dd90721b723f7c8390ff11f5641c87ee8f071e0c3fb47d38f061f523dcc7830f711e6e3c1879a8a571f4c29547418fa61d023e8c8050fa11cee402873a8da3209c3684795904e1e5239ec8270e791a4641a8690905720cc348481390561a42407c8310d211f8e41786908c5f204c31746dd901e18ba295c7e30a55006636e80188db31b6400c46d78dae0062369c6d300311b4636880188d9b1b3400c51a5866e07641658364a17301ac85c50d7823a01a486b475f839e1d7a885c64d22151ac634486b0a103027c840507d8c9e41f2827c64f209d031604d80c48183026c06045578ca2155a21dc0a1087509a603982688503027c1404279813e09e213dc09f04f509f604f827ca05b027c816427f813e09fa340c64f0d010fc603a83f0811b01bc04640bf813602fa05ec09b0179030e04d80c282cf01c40b345558ca215522aec6510ab9156632885588ab719442ad408980de0222341c64f0d051a1e32786868d0b193c3424191813a06421f9c07507e50fd603a83f4a0ab0e7482a504380a6410a043c055010d468e36186a6a1fb177c353475f812a04640ca81788eb320343ac41c381fa43f20e0c1c30d4a07023a7c75f0e9d46862f18458a33f06d402b8154a33b079c2878214a337143c10b43f780ea0fda8ccc50f0f03079c281438b8fa61e021c1c38b0d320e0a8cbc1dd0e951ebe3c187aea32b1bcc390c8250e41464e04980f705160114054415b822e05a40ad51918576042c17b518f83ce145a8c6c11105ae0bca8c5c1e501dd40be115825284a308ac128477f80a641d2381c09f205d03460688703100a1dfc1b341ff8a0e07fa8a9c0eb22a5462638180d0a19b013c03790cca30f014c8254085804e008404247438e8602b2855c07102ce007c855408f80aa023a8c2c0ef0056)) (q (ReplayFast.packedGroup 6 0x22e445584af085210942d885af0b320e9c46188c70ba6148c2a087ed266e22ca912c38d24494ef63b5830ca77701bc4538dcca76f039c07193b6a77301bc71053b78cc2140a9d9ce8b2766366c038806f276b05a46d953b380e23a2c0378dc69d174ecc0b6816f1d154ece74b8ef182d63bc238ac25d0e2a058a9d8c025003605429d7c32f04313d7e0b68f5ea75b038c06a92a184320d5c10a48a7917a07e445347d7a5421f5a9d5c5ef0d594ea61b793a78f1e210a952c35925494e9635393a389d60f2a9d0c0e501aa0bda47bc34f0711221644288f6a73f1394353539d82824e349cdd31b0f094e66039807106060cb29cbc5e10ab94e5603a8073272714b42c953918036009c129538f80e601c4191538d8282428a989c69f26254e2e210808ca7131bb43d1840307c2002403e522d83a648b29c3c2c321654e16367825ca70718fc321823ca7030a0413d937f86064df61a88346a6df07a40b3519581f2076c0cc91d5232a4dba9bdc4e503954de6168825ca373125c8dc87b6a6d7013c9b550bb80aa42ea9bbc7970f594dd624183f0a6e715fc977537181d6036c10c536f823206640bd536d8cd21ae2818c353206105560d78154a6d7041c044536988fe0e8c21d5367901e1fdc2e05365869e4a9a54ed36526ce26940a08a9ca6cf04f40a18a14a6cb277c537813f17ad23de426886702862162442c8f710f6050444248f7827e04f447b518580e246129b1c07304d200b40775361869e1a9a9afc6670d6d4d7632b866ea0d31b2c834535b80a2022a9acc5250a814d5e30f8621263d4d56274851aa6a719a498b510d8d461a5488653518b8242f685e86aca69f0ec493f533f8a5a4cfa943c5d30bd6149494385c0a69b17a429485c0a6970d642f180bb05714d261de83c5006d031602d80c4a68f0b8c30a53258c9a4c929a2c66326871b243415207a40e01fa9a0c13f21454cfe2d68554a67b028404e84e509b5394e220843f1ca54cee16487a8a58b4b142845339a0421aba99bc7c309454cd604d802b003a02740a881c8a66713ac22f53318ece1e12997c30f265b1dbc4118672a657026c04f82b90566178498553298a861dae3f5876aa6430d5c04d809d26414c9e843910aa5134a2434853258ed2442a991c5250a854c86274820f038d4c7e252931d861e4c6e3b787c4a6330074016824ca62f1b1435d531586aa026c00e809f005a41ac989d22b05754c463fb87769017202c407530f901e1fac2a0530d8fee170a919c46f24654c2e00e802d04a54c2692d85c2a60f1a343ef48eb8b96175c47543398d1a0ce2295c52b0db14c1617e90568dc71b8c252530381be034c179526ba4d61f8a980d28309454bfe323866f10321f9c3ef86230a854bf60cc8e64a5f70b6c1198268a297452c97cd0c922054bde16b92eea5eb016c06052f3968a2cc41d78b22852319343b387df05220c4a19cc5d104da20a48808338847308e411d8644a5e3025c1608704a5df08ac13451fd872a47f2976c11105df0dec17752eb859e078487a52e9843e0912973c05702160a7406052e58cb61aba971c4e7089e1a9a970c11125bf079c07752dd88123afa96dc48307e94b6616a82f2a5af3ebc16a8fc8a5ab08b413c4fc386f63f0a969c11d03ae01a437f90f521c61b443a383dd04b94a7e2e9929ea5a314948155029a05219ba967c06123cd4b36220843f1c754b2e1739038a4471854370881e9e77488c1f04edb9db64b2c0b58f3b0b7a3c22965ceb30b7a3b82832c469080641941f252c98076110405552c7a25a02a2962c7dd10554b0e08b811d1c554b061ca805b08ae03042f083d0a57f1b4437452bd80c24aee2a88252a573018401b52b784420a2489552b58a664ace33586448e9f0b04174874f225509ce1608221050a09ca958c4770ac20f8a957c0ed01b609a40108088a51711ec94552ad84d60d1217cc2ad02160302178c2f901b20bc2955d0870f114aa61c381b90d4d4a9e1818344a54b13ac05d81caa5472bd42d18aee8f771eec950d0210d594a7e29185428fab1f543f250c58a46431294ec4ef0d62142494dc7dd10814a6636486a682ab04940c8414f82aa007c0a752978bd61aba94ac6650d014a4e2e98828a5231fdc93b528f8c96203a946c4850c054a2e1ce83f0a5131ccc0d152878a821fa43fe43d38c9a203a1e4c3c900460f4a942c05b08a20e5c1e552838f8620aa940c5cd248d49fe3de87e70a8218a4251527d89361ef425152778b9649da19ec35f067949ee2e888290fde171293cc80f0fee171a3bac775210e1e12936d26d094949de2f585c4a4eb083c1c3527389ca062c26c52718a6200da937c6090d5949b63e188210ce549ae3df84a4a4d3195433952678a6214bc01b526589460e9c231526386a21a9a930c20d040e03ba92fc2e7052949760a181a2a4b71fdc4075259a2021caa92bc6910c3619ca19fc82905fa440419f525585fa0cfa929c22d04f5491e04c8097248d494624285fea49f206c3fe524da22a19ca925c095012607d40d0524983de0e1a923c5250b8d491603587a521e2430487a800f04b9490e04d810901dd490600f824ca47f13ac842835701de026c0e3523d89c6137291dc395081e0fba317c56d0fea18ba91cc05b017d48de02e8252a46b1bd43cf523387261014918c3e320cb45ec03f483180d2) (ReplayFast.packedGroup 6 0x77c8cf846b1b0e011c07c8447207e37cc161874305060a1c472c27b1bd10abe49588e507f201c403783fb1b3e36d46e481df0966482c7468401233e0abc70a8d8501f225740228dd90a9e16ea0fbcd9504ae01d403781f7128b37f41fec3fb1bf507de6ca807500de07dc9d88da083ef047c27681ef04ae24ac1fe81f69257009400d84e902963b320fbc11f04ae365415284b303ed0a96038806f07f636d20fbc2571b2a3e74472811f1b2e0a943538ecd0d861b2c33e847503aa259c4b185a7128a086c495884b01ca0354037806510d607c40fb888927ba3da40d787ff05ea32544198dbc928b12344a248e580de009400d8151192d0ff634a86a10a350abe03780250036193c33f86c71b5238544a7814d07620eb4274895f21fa2512152c07100de0abc1528d8f1b763a9433f93be855f01bc1fe93b11b3d0a9625980e500de009c47282af1b5636a46c68ea5054a364c1a98df704f236726d5c6a50d3e1a8c00d80270cfe09348348330855f006c01382af0499239625986a307f236ac351806f1b52376c2ae8d9311ca23ec121895e9b2f3654039806f2762365a6cac4091b29482e746920aa78b05b47ecd1e100f536ae33f93d09b470a2c0564d958806095c7ce83f9081a01d47ec91c72001142e296855484af0fe4014801b0796009400d815104ad13d69e2837c892b0fe4829437da7420dd61be837484af047c9ec847521ba3e741fc807100de100c2008d8f1b5212cc28582570a0a414a12bc06f09ea15446ca849504ad13d604980991aea11446d1425780de01cc6cb821f04ae01c46c781df00ca43d438387470fa613d412e86a901ce0394037855f0bde180c6d5450ba7b2100c86e840100de36a47ce867f0a154f6686e8f9d276201d40378da1081a3b649e0c67f27330fe4261532d8ede0c4a86ed0dd003601bc012840302a2366a86ec07527623b02852c66f214a0c3a7ced3b100ea3e742018ed49f3b01bc6d24ed7844a42ca6c9c0250036364a2a3c5db04860c4c3b585469d63087c12d4eab85924372152c2a510093a96012801b02a53a66896807a9d2701d40388f2c9d1b009400d81b70295379e014801b09ce0f2a6d3cdbf06a206426cecded050e23926c9c35902a536463308680993303940378027050609e464c8d79050a35f264cc2870516374a64ac92b05ce23924bcc029003619441e7495d88d201bc032895d1bce025c16487a90de616ec07380d500de00a400d85df0bc2153c060843b1bb236147088289088202b24aec0e5004e09ec2f085ba8fcb0c0c1a3456b8cd24e6208fd3b1023d159e99687848a8b00a400d83cf0bbe0f2a285c3f90b7512d6310830e86b701d40398f9c86831034808411f892622f408f807500de36842068ed91daa03fc7668ce11dae01c474680731d56124c1fc80d50052006c287850b0a1a3a640e8816d22da4f041e78ea50d4e14e401f821f229e1ba4376873d0e76091c0fe82010506064c1b5835b017a38f40cb82891d260d04758422987f2089e014801b0795047e201806f1b4e0fe408f86cf098a369208fc06f00e6365c0388d8f1b3601949ec8d9303a23694766895d08d210041fd81030cfe047c1ed84af096a089c12b8229013202546d184d31b21095e03780731b2e0b3c6ce422983a2095a113c06f1b4a366c33f8c9900e6365c64a821f045204846ca87e5102e15442a2866f12f1048611482270db9047e0378c9900e6365c0388d8f192a0194425896327be0b3c87a90e321e2005408f812107ce15ac2b393daa7bf01bc6ce53dd8ad20b4487a90f107ce005487153db8cde1b7440b53d98a1e36929ebc66b0b2d4f5629285cd0a854f4e2968556a7a316ec2dc852d0ab54f1607280d50b76178417953bf86ae0cc29dbc2cf0e9516563b383128b23165431c8590a767038c06a82189e7b074479e53919e2e05b47ad516d8052006c8b652318aa24e4284dc70f2205404e03a80711dea05ac74c4f698bc602ec2314f67872610ba779c8191b9f1d9c1864dc5a78637f2367c8511ece1b3c33f93c501c60354012801b043205449d9495d80ea01bc6d484011b411b3e367885112ba37140b5816d1ece01d403784bf084e0e9c45e88b30936426c253495d9b8a2144367816b02da3da403a806f12762574213894f074e142484a84a8914f005c00392308d9f371407f8f6901c64f1406a8851043201d40398071114e3be477a8eed08d215943678261059e3bca6e2c0e3278a035410c806f2026373c9db806f1ba201d46e580731b8a159403893cf118d404e9e293be9ed34f14428807500e601c480993b71ed24f3e2c9864106594f3603a807100de36ec2008db69ed3038c06a821900ea22e446388a707b63da49e5c07500de37442008dca9ed310347b4507d8cc241f29e4c04100fa4f1e1db87950dd1428624d90a09d9b01d49e3840308123b329e3c07500de36841fd8d9ea76701c403793b2a78b01c47b393430cfe01cc19153c3880610247ec5235a46a02aa9e0c029003615341e753bb8bc241aa9a1c665065e4d0a809c07500de389c809840d1c31389e20184011c4d4cde2f086a69ecf42749dd80e301aa086403a807110a2229c77b93371ecd4efe4538850a777427407180d504324f049df80e301aa08649dd53c1a77e01d403884031e5a05b47b353bf892621b299bc07500de))) (q (q (ReplayFast.packedGroup 6 0x15342dd45458cfe11a407180d500e601bc353844d06ee084c3e9835906a606ac6bd8d791afe32646bb8049043e0414161884925a5143620183f9238e4f2a244c74504b50f6603c81c3023e0f649c7437f86fe4eca226c37506610f6602183f9238e0fe44bc84030a8a00a405183d900360f2c2268489087a03e4049840108d2039407180d500e601bc03280272796378c28a850f25c6389c1bb81df0426064c1ac8353015609e4379933b1bd912261fc84c70cfe19f49e593ad0d4d0f661fc85450052006c1e580e301aa0f6482884eb098e085433f93ca87b300a400d83cb0a8a117a1bec10303a211a408b884a86b744ac3a992f08387070c08f816b10a1089e0cd81951cbd070e03c81c3044e0f644354227838601bc08f82271b9a21140e8811700ca0d6c08190e686b701cc0378de1059e382a113c1c3271e01e408f83f900de0fec2348e1306fa0d6c11381dd1c15089e08b806f00ca439c04980991b163874228822686b701bc072810506b50df6039806f1bc20394161835ba07e37d217ac7dd0f19070e037807903860fec70941c380de047c0b48dcd195e4e3c1fc80e301aa00a400d81c3042a08649d6837f274a0fe42a242578c76190c19641c387f2047c9c7806f02d237346578de703860dfc1bb8c9483870fe46f3807900de047c0b48dcd01c6035410981c30a8a01e40378469195e01cc6f0811f022e4e3c353837d0a2237d471082c3020a077c25982f4838711a4039806f1bc2039401381bb03560d641a98d8b1b8209e4049804301f237ac164822525a505760ef84b302b901e603a825700f24f0c12b807500f2070c2068fe68387047c038807500f23c6412b816b0036009c07f81c30dce453c95d8f7e838701e412b811f00e201d478c816b022e070c1ad850d0a1e3f940ef909a86b701d47f18079838601d442680791f9601e4472811f04ae01d407e8e9302d612241ad82c3246248047c1448980ea0d0203cc3f911ca25e408f82570386213403a807119ea48c4428816b00f23c447808f231b0e39546c98489035204647744d8780e201d4039816b1e0a00f406a806501260a2c6c38193027a46749748f2f0e7e11ac9754d87843e0b0c8e98d86891301c403a80731e0a0b0c1fc897900ca364c0d48d8f1dd21c9c04a81d9091246226c9c0e301aa006c1098215017a02fc289845720d1363e0388075032606a477481d902f5361e14580a899eb213467a816b19ea01d4039840d1f3e3f347fe82c301fe465a67ac07500e2103479848e584ae01d4495825700ea4f04472495d85ce0dca495c409081a4002472c4091ffd21361bd93a08fa7038c06a93b30426144c28a82ef83761a9a0e1c11f04ae070c09b901310a1080e2e986908387047c12b803d07f201d4039807101f605bc17787d3109a07447828f110812103424981c31e523cc437486ed0e7a1cec101807100ea01cc7828029003645b41e78f010a72087c1738246909b095c08f816f01f600f42498fd88fa70bbc12b80fb023e00f403a8071092621343e98f18909b0fe408f825705de1024206884d11ca01d40388029003633d47948f2d1e6219fc9d184f491cb045c89393a0909b0bbc12b811f02de2132442c4e308bd212e03290e68fa707449e2450d892622f21e6c6f501510bbe08f81931109095e03a806f023e37f41778e17079a372c12b850500de01d40388db703a2045c0b4815d0e261ce438c87d31956035400d810303fa25740c9819b1b0e02fc05e84e10bc61a9c2868e1908d613c224ac19b01ea02aa1e6c07500de385c0388db7022e12549d9806f00ea01c46db8e0903ba01cc6ef837b1be60b0c1e681050912438c41980931b7e06a46c3449580ea01bc70b80711b6e143c70c81df1b1e045c1e6820f06610f36039807500de377c0388db701c603548ce82131c320dec0ef8df30586041423582f59096438a177c06f00ea385c037807504ae047c0388db71bfa32ac1fc8029003624ac0b481591b96144c28a850f1c32363c6c986a705de178c2f083cd0b761252177c46b00e601d40378ddf01ca035417788e505860b3c6f98fc305e923966ca807300ea01bc6ef80e500ca009c87a8747217223926cac0e500ea01bc013809711c90bbe07280d500ea01bc08282ef1be5363e03780750a1e386423585150a2601cc6ef8cab07f2039407180d500ca00a400d80270cfe12542a283cb0d4e10f41bb8213032606ec1a983591b0e09e4049804301f202ac6f4933b0de524ae037807504ae01c46db892b0a1e38640ef846b1b1d364e1bb83309b1f21140378075023e01c46db811700e6377c6fe80e500ca40fc6f982c3020a439a495c06f00ea095c2828dfd023e372c081895d1255218e2468862925701bc03a8cab07f2130c495867f0d8e139c24a8c958a8a1a9a4afc04b23292576037807500e236dc0e8806523ae01d4037819b1b0e038c06a807500de009400d8193032a369c05e4945833647a2495c86707f201d403780290036218c1e583ad1c1d095e0378075023e37f4037807500e236dc1fc80e301aa385c26286cf04ae4ebc6e5425782d2141c436411f9b2a095c03a806f128a095c6ca811f092b01d403782af1c1e101c70d42af880207de1fd8e14823f3e7424a8d9504ae3e7408f80e500ea01c40378065004e365c0fb90dd055e383c6e58db71b42) (ReplayFast.packedGroup 6 0x4b4e34585290cae4f6a35fc6690d7d4b1e346864d26094a7e3e187eca5330e8c1cb8554847708ec1168556a513167c9ae527b87824cfa93cc67324db20643b387bd1e01496e31684a4a48f4c6c2524ef39de619d2918c5a30c29488640d8674a417168c74951f9903219d225ac7df0fc6206484384b50cdd47a60fa81a4a3af148c2cd85d3261d475679784a48a1716ac28551d3a506129a7e5c5cb1f9546e632d93aa983b17bc60e5197a5ba366a631c5ef18c546567a985071f7945b60a18141135916562ca8818928b128c1fd84b686830d044a24999828605044cc50c989364322895c02304a5449e31886a6804f009c07282808d7b1b1435e51198c9e4a6288ac0e9043141fe83f867498cb17a463251078286428a86ec4bb0a2d43260a190c8a1a70f042ad50c98cb249b2858c06108c542363fb883f0d5d42061e3824b0ab541be315830e9f3b1a247ce5065a10e0c3a829c6470c962f72816c5ef25c9404e0f180ee9ffb0f1c2314fd9847e0c4a4d1c1410286268a7e6c56510893f2e3459278901b0d7c4064fc38d121f7c40c91109f3f186c3ef4f9da4ee172c92d4f8385aa0bda7bfc8190cdd27f60f989fc9ed3050c7a0c4a91e5f4c6c1894ee98c923ba24cac1f913293cb611982db05011af635e86bb0cce35da794c5970b693c8e33086ba9e0b04940a94ee98d1617347744f01894a3bc6316830e867f1a3419f4ee98a4a49e2766c64b02864a22752c6890caa4932643c5d3190d3a4e88a86749d1b17bc72fc4ef108925d62e585d312e9395632c924c976b1a343458bb49c4f340c2838d6897e31a243458bf09c3f03fc8dc4e1983b2434a1ecc0f507b1382634d93129beb03fc9c44df380d64baa6f6c0ff20c920c60ef883086d30b2c1b446db81fe1b6a6d1c0451b4537a60b78ef09bcf076c0bf4de381f247526efc0f923f109c61658270886711bc219482f807620ba3e9c4670fa50dfe085837e892b010c24a4ddb89d63da26ecc2d9207d372e095936e9b83172c9a64dbf8b364a7a0adc06902b5205607988149b7b0d3c1a34db18d8a4db2227c573089d36463608d909b5f1b048464dad85b640b26d5c56919e925ae0c584d90c860d2a49fc095012e495249cc48505ba03ba477c4812475239e0d1814312a50a5614a889e8b8b18f41a24295852a233a14bc20f26a90a562e48297052a1a5404c80971272491c2e29277269a179c46488ef26be239c24784f912d5239e34a935f0bc2123c27c88e691df23bc2f0897e92731724345864d24b522c625d893f076624e214ac68b0c9a026404b927b0126025c812860d05290a5e32686950b92026404b82970bbe252c345925b0b8a49dc9a685e7116225326d3d02505290a5e14b864d0d2a17244bb868b24b6026404b85c524ee4d342f3897f1163232433386b8852f0a5c44d85e311610a5e2e480970126090c14b875b8eae421c3ad864d061a189c3484d9d86060c926cbc68b24f53656018801f04a51c06380800300223cea6c9c5d30a81363e453825e9b1b19042c94d8b82da4eda6c3c0fd19e9360e864807c9af7014c8834d7788fe0b742ff4cf5914e4e1265bc6c30d7532ce7f68ff90b7a3eb264cc5cb0baa174c6224c958bae2e62113c22725fa3d0261ac65f0cb2197464648638b4a218a619c403125530c66188c330bd230d2618c5ef0bd630c24bcc66b0a5a16321a0c34120dd25161a08e2291cb2f0c6118143151d0d06201834090db2ca4431c5a716d1217e1d983b1164117f601d85fc909b087c167825a9097041c91048498a6a00da422c65521621ab23e9c38f087e10ba39fc57726e91c7e11990808bfb03cc963807a8bf704349c545b3809a101c29e83b68a8b28d45238243146d1436050807106420c7c11b8645074600da27ac5fb01da17f2227c6390c6618fc11b83d785ae09a21bfc29d055f016c05e42a5842a41a410941c3821e4e2a0b9c02307dd01e62ec854080cb15a49bc401980f20064032840300e201bc6dc406580324e3c03c83f900ca100c82993cc823f13ac0e5411b8dee1cfc123406580320a94038806f279a01e40e18065246236b2032c071003201bc15283f9271e01e40e189791bce4f3433f811f09ea36c4082840108d201cc6d780650092087c42888d5108e22e416183db07ae19649c3825d0cde1d1440b88210da21f1c38f811b02e6075425c42a5880601e20e1c4030549006603c84030032070c9c78079055e4e621bec1a9017d0abe037867f055d00a635690230ce5006608f802902d2218c1fc811f005205a4249886d1bce211408181d100f210042018979271e0394039806f087a0f641bf8d8d1bc6114422b8e1f06fa37dc00c8375009244646ed437d82d20b0c1be401980f20e4c0378403080232dc65980731bc6047c0b481d10206124c1ec8d8d108a11a408b938f01ca01946fb83752232217c6ed821f00321b5c3d79063086248642e5903887b3010c4a2437f83864f049c74229843e4e1a014c079080211a420183f903864e3c1ec82290052414c9e5402981c60354014801b276608549d6837f07960dec4bc807300de13ac3538457089e177c6bd8d8d1afe360c6c4867f0b66041416181dd0132157c848422987b201e4200840307f225e40e1938f023e01bc6f3850d0a2a08a42a28d8d1b26115c10787d28a8b25e433f92310a8a)) (q (ReplayFast.packedGroup 6 0x538600c88aaa9bf0b7c13450238caa408a014c6550051532ea65942aa9bb02ec99954db8c860c9219fc64d067d382e7058f24a9b305bc6f84e0b82d6382a380c06d0e01535e02f8150a9ab1994a6654d389d24b92a68d10b15f1533e09381290c891f6e0a087daa99b0c1c19254cb83ce071290ec4eb2439532627284d6a98f08640e04915922a13bc488502d86be40b2a62c49f09b1530e1af8ae0a98317543384c778cae31daa5fc2d90d714ca61219328a97b1204214538588524e148244dcf8486373aa5bc26b296d52ee14585fca9733eec3068ff2a96f10b42e34bc58b4a2f12a5ac68b267152ce335858ea963196433854af8d121a2c63454ad84862b42a55c65d221e1ab2a54d3a70d5d529e33186c7097616bc34054a58d8e12ec28f53798b3617a49bc5473a8e6407aa51c6471ca921262998848a21f443c25c54739032205c41087bd0f8e1f74a3954a189da4b12a4fc669292d4b462e692d0a93b062c9e0549b86a6062c1a35499a23a125a9bcc5db0c921f7c414937910121fbc30a82850b854c4e98985c286b70b041ad53398c92482a403d339100d525e18193ff1b3952563f48dbe990717ac641549384862b7aa48c1770389496e0a087e320ae1efc92d548f82824cb2a46c7df29171e1c4ae47d78cba17ac3eb8508a11b42342e1c5250b854fbe2f585c2974f172c5d353bd8d164fba991c243277a4c8a986c80f0a4a4c32955d2ab061d3c8e3608daf090a3c8aa44c4ff086e136a8edc02123b50ade03a82b6a90f129c94f9358988b04340464b95972a3112a42c3a107ed520e3249378a903071490681c69e8305047a0531d82824c72a3fc55500c20932a3ec5b1097d51ee2d88d90a04719cc81186aea8f31b843c554778bce36baa3ac2e7162151ce85184b928e305a42844ea58c8e3a92a37c5eb283d51b6173880aa8d707e49624c2189263082a34c4ef2371519e02d81c8a8cb0eb49805463a6921552a1bd43709b951861738614a8bf0e9c980545d878a15629e6c1412799320e2f48c82a8b72b541738b14a8b3036c28154578d121a2c647545588fa10eaa28c18b28a1514e1d6907a8feb207c3fa856ca8a30c0ca1a544f845a50a2a26c52d0ab1512e27686baa89313b435b4bcf83f20dca5c9c4ed262d2e0e5c185dd0b9e2e625c1cc3b0ba22e4a5bdcb7b179e2e0aa23c1c5039204240605445804200d41e554438c3e4c02959c6510a5a4aca92bd2570ede0c343138621249932562e58c949ffb13ac2ef80b71ff9510604d80a108bd50fe1848344a87b02741a3543b82ce0c8a5e0c48f09262f02a1cc5290bd2170aa1bc47d0a0550d61a98346a867169c5724e938c8e3a4a5e7c5dd179d50c61a38349013e0c22a17c09d013e0d22185c353061200dc0c3834686130c241858036a85b08640e3542786920d1c04f863d284d415e3269056a7674ecc98b542b838a07240848218a4af208c92b542985aa09eaa13c6c521120d2416e86b8a84b0e5c21d542389de19742f586ac9753172c5d446878b561a1a35ec5cb0d7950861058388a7534ea435753f986064fe2a0fd22322213f6609b8fd8a83b164c2c7941b89060fba93dc5df24f5506632885df2061505e181940b86a6502aa0ac5eb0b8218743574ef384863bcc97f54138fbe50463c38372a81f07d4a0381a4a81b1b7c2134ba98bae2ea2a05c347068a060c0c3871f27f14f6e9ed9364a65f13bc854506585160c4a5cbc1f325891af62ea85d7172d17161a786bd0d8a17125d3c5d70ba62e9a815d0650c36189c9974dcfa22240ac40c862b1b9d16562ca8674a81307cc0cf54078c9a1cb439990870d22189c187540584862b52a01c66b0a6a1912a00c24315b94ffe38f8344a0cb191c83253fd8c8e4932338c6470ce141969d287e30c424192779c6211de54ca69948312a7f7193c18186650c894fe60b3832ca7ef090c5a253f586060d32814c5cd20524d629e5c2e327954fce1218acaa14f13ac85353f18c961f7a9f7d05926b14fb60a084a4a677050499d53e98ede4fa29f5c5d907664c0293fc3b324fd4fa6310830ca7cf050493c53e5821202f24f3c13f13cd4f8e31886330b194c7698e84a8a7c309ac9b253df89de1ab2923c49b248d49c62ae8557078e49c23b5c76b062525163e587c30cba126c2778944a7bb03a410953018c964c029ecc64b27b220aa4cdc14113354f6e38f8d9ca7b31f0c9c653cda63a4e329e5c1ef06e527760fa81f113b94f1632a8689274925ae272835312d54cb69968690972b17345ca4b7b8ba2173c5bd53c1869e1f92622cc450bb617645cb4c45974e17746224b958ba2173c5ca53bf828649e29aec1f522a916762ce935ca4f34d5c93c53b38c7a36f29d6c76d0ede1f0c3488625094d4eae33486ba9de33bc425353a58c9a49323edc4ef0fb54e8e18192b4a73313bc9625389873a11ec21d53858846015421445c58b8a1aea9bcc68b0a4a17349b7d0590a854d9e34585250b9a4d9a847d08f21454d360fa81f114454cee2ca867293fb27f4543531b86aa4462989c7fd0fd24d62982c6c11e45250600c8940a5fb4f442ae52f18c8e193447f52eb85aa0a0217ac2f506e549560bb9254a417174c90552e98066008c0a85265a4ca19d2972c64f0d8e1a9a971c509094a07bc09b92a4a5bb04dc0bb81c8a4cb13ac40c87bd24c9) (q (ReplayFast.packedGroup 6 0xb648b5903a92ab0e5ca2a425580c209524a7c6950a152486132824c923b199434149158b4624462e9890d8c924bfc30e861b26dd0e8e31f84d909ba0e8ca2a4903820a11ac3ae48ff8a4a1fac3fb95150a8523ee2f5838905c6507a478c0611d1d236641d926e917b1b1c25d868091734b142769304912f1924986487b8586361a43ac5cb0baa2cea439c353068e18dc1a4809f2062178c84442ef837a0bba36bc38f009a1b5a437c06722c5219e2bf91fc90b700f408c819501f621660bd94ff00f916ce21f85b28d9f11bc1c983e08ad704640e7817a8a77077c8e1414b8a761e1a00dc01b11710486923878481c703f403f401b8242038c06a887509da1b3c0a582190982006c2b58858803701c40378025003621ba0a5c87509da048436286cf029622f403980710ad60cb431b885910b623fc478901f103220843ee90a910f60d5c272889690b715ac42c885b123a407c40c87bd271a243242dc56b10b24e744aa886b028222ca42cc85910e6219c42d48978d4e172434692f10fbd21d6090885110ea048498284c090eb4d4c07180d500e201bc012801b043221be0a88db890d719642b3486785fa1a343268659203e20643b387bd2216219c11f849b1caa41ec40885c90a7e0e9c290855b10dd194e3cb83b682430484329866d0981194e45c88bd0ca623fc48184ef0d9d194ea9688bd0d9e13bc46c44af88d2439a090c0e701c6140c45e93b1024201c40378f1b2a5e3fba090d3b101ce038c28188bd00ea01cc03888750d12225c323865524d2205c810865309de1ac49dc900f1f423cdc76e82cf095e3f3408b81dd02d6440c09091ce8ca7225c43a926910321ef432a93b101ce038c28180d500e201bc47d894f10d636e40a082150ace12940c984990ca5225e43a93b101ce038c281807100de225c4b1886b1b72038c06a93ae912f22f403884ef0d9e4ee479b8edd02d621ca43ad3b11206259c07180d500e201bc43a8db904320cbc48a898c91134e9ca7648718c7a526a329c88924e624422e2cf1d1ebe380229dc7730675052e07380e30cd2140c0a588bd130214ec335866d00ea01cc038806f004a006c0a884c11f423cdc710900f1dba05ac7e688708a77194c4b38959093651cc43a414b8cd2052a256c5c509ad0cee17e833a829722e40a584ad117a13bc4c0889d0c8e194c31c901f10321d9c3de889712421a3417e910b102208fc4ac907b1caa0e9c29d85c90ab625f244bc981117a407c40c87bd09de13b444e863b24e6225ca9890a312b154c60a189588297227445e89810cd2052c277952f122b407c40c87bd271a25620a5c981113a19a44b384ed117a194c31d867310321d9ca97814b24e624543c28141129d052e45e80e301aa01c4012801b029622227e6c5691f99260645e898111fe23ec367866109de240a4c0c6691301441607d81fb220a01f2a96c8bd2a5a039c071850312aa009400d887302a213040a08edc930322f4332898d2a5a039c071850312aa258c03a80732a623e84807898110761ef49c688729303194c35685690cd62602a98c665098154be43a84ef10d5052e0a5821503e604f4743552d931a13bc4b15059a0b201e26e8c16b02d2374236ec68d05fa1b7295fd2bf00fd1b8e371866eaa2b170c11f826b05694f3e03a807300e219ac9e754f98b16537a86ec4e721b937d62348df486d307641b454a58d8a545290ec0bb2439522627394a4a6b3138ca4445c38b9a170a14bc6cb052d42062f190809b4717349ac40f781ee368aa62c4e5298950b62f094f8a5531a24a16514985a64522873c06921cd45661ab92a888bb074c8ac445b88ba1a8422d4f3b8812010403e482782da37d42019063104e00540028f3aa823014c1185065a0ca0a46347828f05225042832c7df0fc61e1c843906506e554ae17682eb01dd54a62e487e2aa4f017c83c814ca84f0e241769426aa4b41e4a6b552380a20222a90c6670bf21ae2a8fc1430f09547602f83caa983167ca60551b886e135aa8cc3852a2f0b64970510d8d861ae416c910caa2b0d3c1c352aba55653b2a89c1f50a1154462e585d518993c6e7618dff02d63c6aa87c2bd05760bac140550d80aa022a7b9c09d01363dca9d4c35f2751542e04d80a108c1542604e80a109b9531e04e809b01a60374a6355078c7618f409a5505820e0302a81c55d0aae14bc1e555018c8218e419354ff8e461ba2a7ec5890c89489e1ab820f244d53ee3358592a9f314c41248556847708ec14053b581b2445263bc1cb038e049488d4c35986a31da149c26d05253a2e7458dc7276a366aa7bc2fd29e553d65748ae5075a2b9aa16c68d0d1630327d4c69903953dce06980dd28593a3e0508e8e9cd339a47d48e7b05123dea734ce69050a0a2c7394e699cd20a1c7b954f386be0ceaa62c189298953c616a827ca8ff140c26d524180c215526f1c0471bc53f0e116827e845f1904117947e9def00c49204e8f872e00da6e6c6471f8536e66dc8e9b1b4a05b47474db99b9a36e40b78ef69b9b05a40b58dcca0a7193482954ef89020fc2a76c35f06e153ae21c8458a0bb139424f818920ba5326a2a84dca0bb1394a6484d90876062482e4ec9830a1362705ce0b1d9153a633594e30c895346a688ae2a9cf00f403e4329865253960978644a9c70c14a7152d38c8e4b4aa71c307006d) (ReplayFast.packedGroup 6 0x432e8658200a70f372c7154f1d857e0b0416182c71c6638c478e8e46a35f0fec71d805507f2022a820c21f058611a4036810501b6121423f8e431c7e02648d78e2d03aa141c9c387a90aca1ecc722959507f6410471d559588d2125c82092cca35f11a4acb91af0726567c1f185651c893ac61618eb0ab03565c71a8105007e01fc373879d08ca55d4723848508fe390c71f80990d9e12cc7148dcb1c5638e40ec9580aaeb183471a503d821a35d4acb803f2b35280e119822b056611a403682831c8a40f4716810314060d5415d86950d42072c1198e33012e08d410e80311c720d141c395950596064437f95751c55280e119822b14060aca8d7d1af0f4917ee2fd8e40ab4f447cad2c37b1c6d568e3068e46ab430e3471d559f8d9e567c71490ab83ca42aaacfc4b31c82390c210850f097d567681e9584ab3703fc03f503d9c6e566416c810d207956663048e46ab2f100c1fd8d751c82021c71d559583ba564e18c8e28ab230c6471b558f8826023a76bc0971dad563608282d12adf100c6d548258ac6481cab745818abe0b0c9038cbd0dfa11a4236846b1c7a391c72195871c5a38e44128e2903da160482a52078006003c903530d8132119c37e458187d221542c0855f00ea4c3486a86e700fe00e40b3958b825e53a2ac4c6131c89561e03a85771c8a2154a1595858c2638d277ed2fb1c65392e208873e99830fec2018e12949f2d341af8afe943b343c2238cc093a7274c14482851c9d274e72582871df9272e4f38a1c9327264c4e58a570282293a4e5c13d027e2df24c9c9d31326050c4e54ec989ca3b229c8d3911bf5560e223843f1c7d5606162886eaaff10fc293557d82da0582656cca92a6632b2abcc4832af155ee328902eaaf353e42c5803507ed55de08b90e6aaeb43dc138557389823522ab8c06107a1054e02b8152aa67016c32883972a6555be16886fcaadb193c1988cdaaad726c44dd8143132155a624183f6aa2f4bec97b82baa2db193c1988ca4953f016ca8b4a77872e0f3a538c01507c1269e4d38a9f028229c24f3d16d13ce29daab3d567162b2c540fc81f314752c5658a81f11489559e4df89b503ea264206ec0dd01dd4fce57193f3162d0bd60fc82f50a1107de20181f6aacb043c0464255879e00d412a5563804200d41e7513780be44daab0c60112f151fe34594a293131a24345898892331a343458918a6cf029c0a181a4a597050c82b4e9583e220ac398819e844f089c74a52ab827a40aa110c1050441037607080dd01420274a3f4f738d2e1a647b95037a146192c9414f5985120a1c7504ebd8c924d9a6eac5e3206d35fe31e86410b1924ae2eb92ca91773d640b68f14916f05ac75e48a585fa4aaa450c599080a24aa42ac09d013e4fd445288a110aa22ec9ce88b69afb177ca204d799afa37546bc82851afd375614382891ba9363631e8d8caabf38bc29e8e3aaabb027c04e93f4aab7065c0fe5559a1e20f8aaabc09f013a374a6f2c09f013a0d441a44dd3869e0d226becd7d1ba60a2c6f2555585ee0aca938c5df24e1554e2ef8554804f0aec15e802722f14a1e231845f074e10b4943543186a250c413b943ea86300dc0c79430aaa30aec08580beaa9f0d0c322554d8d16172c9fe54a986be52a4a76554b860204e418755438ca2550a918c5d324615526aa48cb4aa77100c204953b1ac155262018d60aa8f03fc9125545a2ea163a0afc11702bd097e10f825ea3a301848e883cea80b50145ad5543854e093aaa0c62b06194fde568865127ed54fe328864f0b7554f608282e89de7176c779553b9ab20184a8b5539843e54de161825caa6b1e743c9553388a20f42a98c6f5015554be2e98523261d54b607f8f3aa77b17349de551980aa4582a8bc65122c15456551814114e95416335832ca9ff4a5c87c93d4a94b4d4ca158db0a5334a6421d53b383ce078c9d94f239e464c146d7834f0d8a5464a5254db8d1a40e2836c27720d9526e2f08556a8e7043410a542b890a545a6dbc0671b6d507e17f830e9b6f01a40368db6a78f019c07e82c123114ee635086a3038d4dde11592369b9f19542ed8dcea21f126c32e86b109de443a293c38f08624ddc1db404f809e54121d5c28b002e00243a286f50e7a03dc12385d30a4e0eac98753b18bbe15729d7c12502521362986c2cf04c14bfe31d94da9b5711dc6d552f186f6460a937c041071e110c9e3924781e601fa8e7c1d302061c1a8e1c4f50bfe121435d516385ba0a02372c68b0b96458c3fb85c1282a18643725163907e203c30b86aea2a3168c9de4e959c823a540cb8e9aa01f403c5b4859b16dd42265b4940115e9403e2d1859f16c9046e022828b023603da7e6c03f00f93e8601d80a89ebf04740bd4f3786ae071a13cc23904f13c76119857904d13b768a882e89cb70e4c23783e29cab00ec03e4b8f8bae174c5c74e21a2f24d923a7c097012a396a110c221050a1d3a6c3c1691c6d1d7604b82c1050a1d7260bc79b0df52ace0298253049a2a362f0855495132acc4d381f915112a16363851e94e714b42d585569407043c53949f9a85607940e249ad80a205424d0c10d0431263623d839d07ed260692283e312fb004400b90b292cf259c0fc81f51341259e4fc81f31509258e4b18c17140607cc546496392c62ae40f88a2892c707e40fa89ac92b3))))) (q (q (q (ReplayFast.packedGroup 6 0x16ce16c85fe86cf0b3c0388e2903ba38dc6ec93a11c5a0dac0b683670efa451c38995b323110da68608eaa823b16cc08e83691c7a03ac20490d71c810476138811d08d6390c67a87011ae933d608e84671c7e0da471e8e410dfb105c82a411d823a16ce6ba83691c7a4424720411d99ea38b4138811d012a000c0068e2b03d238a471c816d1b06486208ec2710b66047471881cd104a1bf267ac2710b66047471881cd0bf6078c6ba8e2b1c72025416786fc84e303fc08182708b67157c1b48e3d0b6635d467a90e1882e390267ac3691c7a03ac1fa45b38abe0da471e81cd01d633d42d983f125160e5471f8e3b013201044374cf5823a20ce7188825859e38e22d9c55f1c820da471e81cd081e38ec020886f013216ca1b4c11d1c6201ac0e680eb01d211a44198e2903d207b40f28e391c56390c71682cf012a141c08191890f52451c3d990e11aea100c24b90eb1c8220947238cf50abe15943018e450d52106c71d95831aee0da2412d0e11aea100c08e8e3100d620cc71481e51c5a040c23481e91c5602540e68e39059e43d437590f1104a15a403e800907c543ae08e8e31106638a471c82cf03ca38b408190e11aea100c2348cf50ad2391c4198e29023a38c40f680eb01d2157c2b286031c8a4c142dc50e1a1d643828a4c3fb23d943ae23488331c5207a47158095039a0474718806b03ca38b40818e39059e43d487890f71c8120ce234811d1c6201ac0e68e41106638b408190eb0966390c0f58e391c564b0c167809521ea439c878816d1aea438487bc3f90842107472291ad1c7543ae71c88331c5a11a408188271aea390408e8e3101ae0b3c009856527163912419c469023a38c42fd81e303ce35d47158e431c7203fc2598832a1c3035c04650d7a47638ea6c5c23905011c0608e8e31039a07b40f38e291c72362c71645b3931a38fa23cc10101fa09c671685fb1ae9058607e914e823b564408e80d721d639140b09598846b15fc134411d82c2391c7148d75104a16cc08e41619c5203a411a826902c253e42bc8e3d08f235d40b68e2d1c6e078c0f38e2b2586390c71c82710a7511e672280852b0908d606b8021209208d42d98e28846b08ac1198e33046a035c71681e31c560d3471c8e37066e4bc47198e2f1c6a0acc1428ac884e31c4438c90f70f4e11e410e822b046638bc719827105060a149768e3488f309a4a7c855f0af238f47228475080a0f9208ece2d1c72079c72181e31c561c040b08e4721ae11e41698717023a0e2c07e91488e0338b471c81e31c5608d41198e33069a0cdc4d945b39aea05b43808e470b664382380cd7502da11b495c803f0e0238ba95cc16d01f6073495c807b001a4be295cc82500ce073407d84f121b1442607580d702e7105c0b98088a1d702342108e40a1d30bcc71a416181d209a42bc8e4529f238f42af81cd01ae39048748d75080a43ac72184752b2238a4259816107c943ae0f681e71c5216cc71650e99c8a412485d8053289a557c4e050e1a1c23912412ce4121d605b47148e37257203ac23688251c8a05b47148e370cfe442471e80fb039a019c71c82d303d238ac04a90f521e243a426183f9083656841f15109882a130a874c55f0ad243a471e48259c6e11b44128e312212564a412c56305a2073495e8e2903ca38b407d840d10494af616881cd02da38b40f181e71c56390c71c809504c242443a480fd228e45268a48e34a21305b4875ce2d21d638da1f2c4b307c90da61b48e32a1d703a481f9574a1c303ac07485790bfd363e0088e3307ce157c97d47018b6639146ba80fb01d208ac9b992ef1c7a157c2bc8e4708ee489495e8e3a8b67363c7238d7501f6073407587011c5e00fc884807b1c561b9c37481eb0e1e1e54721957d220612cc00a8e3d1c82162c91d898d1c7616cc71f47019b1e391c6ba80fb1c72515471e84050e02020c72186e703d61c3c8708e2a9b1f56746ba80fb1b1e38ac0f58e391c8603ec0e690eb07164522a2ac0e90b164bba380c0fb039a035c0748405096611d438082c5059638d471992bb85360bca6c7c4f11aea11b408ec11d012a073486f44f185a638e2227c0ff10dd108e20285651b1d021608782d704d2412471485fb1c5a56c472280230072014c02a955f1c76391420385fb1c5a043c0468423082e38f4234838d010a1e7c3d187950fa20edc21e958328aa390c28384b309e1108e72284230b165662190c44f08d20b5c07f8403064256e401c803f008238bc71d822b25750c860368cbd0dce1bac3ce83e30abe4bec1348e33046a0c843228e392b3e07840ec8e4309a238aaadcc4032b3556de088918a8863119c1c78430ab6b0e4c1f155b3801a440aacec60b1c6917ee2fd959d1c8909761c785b280270774034871521ea438c3a3801304b91c56006800f0e29539609694e4ab63074c71c55ad8c123912863d0c700fd3f36ad880f1021e35d40888e2d2b5a38c406c8fcd1c7a56cc1344fcd822238b40878d7502da074403380f108063f34375959f1c7156ce01a80db07ed56c623384692b5f38fc4c68e3cab5b05b4164920082c31e8c8318160ab5701bc08780eeab53074c16287a8ab3f025c16590f4ab0f11a4233846b08da38f471f8e431c8e561c4c652b9863238c2958c39b257102161f192b10abe15947238e31010a537aacac1c31c81) (ReplayFast.packedGroup 6 0x38a40ef84b309e20454138871521c5004e0098e3882ff05fc71a80651c52077c0648e3d096613c408a82d904e2438c1b2c1791c5600c404b83651c650c8672090f7011505fe23c80651c52077c0648e3d096605e471584f1006205fc2b48e470642025c71982dd06cb063c140432180ca38a427881df0192455c71e417fa48a25f41f3417982f20f5c72380651c52075c04a80c91c7a13c408a80250056047416c827102fe03bcad581111aea38b40b684ae82ff0f5c72380651c52075c04a80c91c7a01a4278846508fe12143838e3f1c861e9c1c984b3235e0f820bcce351c7205fc23c803106ca46940bc92c31c6505fe1eb8e47064238c40328e2903ae13c408a82dd1c7238cc19b874902fd1c8e8b38e3e87af032471e8477064238c42b480651c52075c04a84f104e24242190c03106421c8c23c83d71c691c8e1b2872305b60b5c7198e39234a38d2391c32110650d9606484691c790c86138855f21c239142bc80c91c7a391c23b806502ee541c71481d7012a01a427881150e0e438c3d384b31c8639041b28e3503860c1c1938d750cfe459c2618e3f08360c821b2ce3921c239142bc8e47019238f423b91a51c6646f40bcc0c91c7a0194714809503ae045427890e31c8212cc72180690e0a0e2c37f872308ba0d940bc8e2d06d6064c8cd51a5819238f40328e29012a075c08a84f121c639042598e4300d21c141c586ff0e4647bc19b91a5032611741b5919b1c59438603280c902ee166487085830066007c012802b197a46b28dec3331e594386a838d7f0b1a18fc09a483982da38b2064c0330192120c7238e4110720fcc20a95ac9073032472084831c8e0fac71b8609238e3912064c03307de46f483186ed21c235d40648e31107238d4720840f082a4df471d486790ce391241cc03110720b5c9c340c9a1c235d48de90630dda1c5c86083f909e2096ca7c8e35019220e2a7cc3f909e24e82a2ad1471c894e86003807e84b7038c003c00704b546f671c80651c5204540ee910321c235d4720816d082a38b472295872b0a20e60328e2900d213c4019883905ae0b547188e391c66077404b91bd04e243d241cc0651c5213c408a8033004a00ac08e8cbd01de56ac07881111aea38b40b681d12206439c831809500061bb4715807d026204cc1fc840d107239129c3c46d1c8e162c13451bd8e8e46f4755537da45239123a4c7250e8e089412d40658e92019472382df1c624df485cc2dd217238ca9bec74900ca391c0958e2b1c720b74719833726fa04549c3874480cb1d243068e3505aa0b5c7198e3127421d14032855f1d5501969d087450e92183471a82d71c620b54719822528aa019471e54558e9203b401983f6a74304ac71587490c1a38d471c82d51c660cdc9be8115270f1c8c0bf537d825638ac0ec8e38a6e738fc2af898c8e9338e43a48727025638ac096803126e6076408a833702fd4bc621d84e309b11d2609692f1025638ac0ec809509e25644718806b04e246242328749006217fc2af937ca5e309c49785373a5da38ca978ce4725e204ac715809509e20764ac88e3100d64dcc38387af0e0a430401993870ad2158c71e8e45131a0fcc71f84110fa638ea9c3d5911c6204b4095803126fb4bb47558e32a6e711dc23995aea5e3157c723812b1c560764ac88e31025a13c401892ed1c6611b476b52ed85024df413d52c386660a02419c03104d113c641984f11c8d46be20191af1ae9473e183812b243120c64188e2890670afc0188833050238cc1658e38906700ac15f8025106600cc00f8031197a0c248e792bd84d24ae62c194fca39f0afc0188133239d48669be871f0699473e9c093f4a35b127ca74514f806a55a41f98e472b5a451e20a8e40a21316d48078e44a1d70b6407782f7090a4d4a79dc1dd0dd601a4138959f1c661b9c3ce8157001a00543d482cf058a38c471a8f3b1aea4bec2af858b103a38f279dc23325f615e40424efd83ba01a4138816d21ae3cec37386eb0f3a1c3c881800d002a42fc72395791c7a11a440e959f0abe3bf279dc271197a3cec71d839b00fa0fe4201840d1c7a39142bf83f2a1af0774034827100060024002803f220638bc38c871325ee1e9c2af881d1c7a162c72390bf88da0b4c87a4fcd9c7237660ee8e2903b24e1a286c11d02cd0c8671d8e3d071a11a403680a107f209c408e847d1bb2391c85f8e2d064201bc087917522f238c47198e390ad2074caac959e8643028423e8dd91c8e42fc7168e3d1c760fe408e8cbd1aea109c190855f0ad238c497b82d722ea38bc03192fb04d238cc0188fcd099e14347144321871a11a40368271244a0f8c0b687a71c520c846e58e311c560b4471c8095239d42fe08e85fb0222109428795a50431376623e8e3d1c760fe408e82d92b56109c6ec95a71c59376608e847d05b256ac6ba846904e232f46ec855f244a05b471480712282007c019812f0ade53a26ecc04108d209c46bb8e331c72025c0e982cb10dd360e2bb898c99eb120c08e82d910aa56aa3bec55f0aca391421090be859b0b3436ac1e11c710b36201827108ee01b416680970f521b9c67a86d50ad238c497b877c8dab025c166847704e2100c36a4cf584e2100c2af86d48efb482471747018abe1c0471882d705ee0bcc1aa95170bc216d41978e368e03157c2b48e47090a)) (q (ReplayFast.packedGroup 6 0x1e7c3d580e1000a391408e81590866391a0bfc0e1023a02848ba8e311c7a11a4138802507ae35d403382471c8e0b64077817f1c66459435483671c7105fe23483d71aea09c40338e391f9a567c3a38eaa81c338f407682f708ca00941eb8d7501c238c4ad28e2d01f6091c723848508fe05fc7218e3f21e202646f98e38848f0b441eb8d7504e255ba0bfc3d71aea11fc39140e181da0f5c6ba95a702fd00be2de8812804b00947c180051c8a00948c18e4701c238c42b48e3d0abe00bc9458e3f07ae35d47198247215e38ea123c5bd08e6010420495830a4e14e42db402581c238c42af80051c8a00948f982f31c8e03b42b48e3d23fa38ec01785b91b5e0f5c6ba8409186100be0029454804b0014722802f004a451c71e4025805e00140708e310abe39142b487011c8e390c01282472211009623483f904e20a0c0028e4507ae35d4009811d0a7203447178551053638ec719838d012e38e46f990f1004a0f82017c00501c238c4175855f1c8a16e40178e3d0ad21c047238247a60a13d2068c21f007e566c12387410ddd00be2af80e11c620474945802f090203442418e4681a3390c71f8467013209c41b583d71aea019c1688e390d56078406842cd8bd22dd2017c07501de00bc1f840e18abe001472292fb1c6604740708e470a1a38f41eb8d75059a1c0472140e185ae4d8c070807321d613d2002c3d71aea2154002855f084638c416d92f704e238bc01f850d1c7a15842028e4700fe11fc24286e71c7e390c3ce86cf1c6e12ccac9450d85ae0f5c1b28d748847001442a811d0ac615947238e3d056f0b6415b4005800a108c46344af84be00fc8634423800a16649e743f78f4e1bc4acd4237846e09a2002d59910aa0f5c6ba811d05b203bc1388465090611fc71e8e3f22ce1e948608005246600fc71792f707ee38c2002c85507ae35d423f8e3f090638f48b387a70de21e9486084851c861194206827105b20fdc7188589000a564403e8e291c6e40fc41c400587ae35d40098cbd000a010401f8e3b1c5e08ac958831f10610fde1eb84231ae90f5e1eb855f0c5e14341fb8e3487af0f5c72285bf0b0238f41eb8e450e0e38c42b2958507ef160471e84af1c8e0f5c72288550bf638b4037811d05b20fdc0778e3f04e211a420084850726390c1f1850721e21edc24b92cd0e2b015482447078b0238f42578e4707ae391408e82df29be18bc501861321d118be1eb8e450b7f043cac24581895e391c67a8e350a1b0f5cac444f185aa4aea258c66b0b1912bead683d7895e391c1eb8e3d08321cfc011808a87af565471a8f1d04e217ec71680651c52074403484691c8210842588d872a1a38ec1fd88ad21ea43c41eb83e70efa38c2258ce41084226dc720842107f6543471d44afab2a55d2255c4190afe4abc1fa43f788fe0b64ad543e788d20fec8d543d788d2023485d808b01b238ec01083fb071a09a42af83e2866b38f471883d71c5e0cd4ad143d7858601b4138846501b61834723847f090a38fc7218099235e1b544c087050f52159486086e71c8a39049d092111ae90cd616182e308fe38fc2428e43235e02641388465208235d401f958110de075471642739c8e11fc71f84851c8646bc1c98099043a01b41388465197632fc12c822b046638bc71982c1050a1b5438290f506b6184c3a990f104e60f841f185bf096212ac31783351c710d961b284831c8e56b41b4d14f04690d96130811d26c50c8608e848106420b5c13093628643120471a83f7006a537cad142db823a45d4130c11102ff38b471b831906360c547148efd1c7105e616186eb0e8e096a0b1c2c308f2157c98685811c7d0096259802482b30b7c2bc936281930e5472540858bc60bca032c0130a1900960b38e288027032471e81791c56004c23a846f07ce390a009c013004a38b2009c0c91c7a565c2fd8d7500ca38a42788069010a004c13883650e924712012c01306ca09c404280251c62032471e80651c5201a4278801f03a2209c87a8d7521e20c82009c085004a38c40648e3d00ca38a4278816302b2391c2b4801282c702140128e31019238f40328e29022a031c23c8e3505b20b540b18e471c661c5c2b4836882b302140328e2909e2045416e8e391c6607748be408584e2019471487491c72032471e80651c5239040128e3100d213c4042836521ea1bac3a3817f0aca0f6c722884d27420564717417f89e200948488e3082b341c46ba408582fe390c0bc8e2b095e009471880651c5201a427890f50e8e021485c8e46810b032471e84f10ad20982012c17f1c86009416d8e3305be391c04b84f105ae38d423c80651c5201a471c81dd0e0e1ebc0bc8e2b019238f426984331c7d00960328e2909e20454138802506ca1d24871402582fe390c0bc8e2b019238f40328e2909e200c404281590e2a391c0128d7509a638fc1eb86da8e2b05e47158133026200c465e92bc810b09c40328e2909e2045438a8d750bf638b40e8836521cd00960bc8e2b02660194019801f004a00ac0188cbd04d253a42b980852ae91c560328e2904e213c408a871521be1d260ee8e388e2b05fc72181791c5612be04c83e789a638fa1ebc55f04d105fe71c80c91c7a04540328e290a761c643d3871302fe38c40ef84b300d213c413890e32b3e363a0bfc0c91c7a05fc723856900ca) (ReplayFast.packedGroup 6 0x14b49c9916f0b19322e132823c986319741af9129274e424a60bd2230cdd2ca6274908a950704dca4843218c960c82371c13f0dc5181e303836e942f178c9314a038ca24cda4f0c5ab268522ee2e5946e8e7b050c0cf446187920f3c02d9050875717ac2f78c8a860332342f48c8e848b22ec6fc41399ec63c840b68e0480d7138c2ef8439077e1182022c21f00d60a2c02280930e8a0eac37a873d0da2464c07b82450602175409c90568beb14a42fa856c93a719243258c22934f14d41404981836e0ddc10b497d80be0f3a3bec77d13a63932478c11104312346a6b85588ed71dac6df48cb9e9e3c0c0b68ddc915b192c9354825904a4c5a1c2c6c5069e0e1244bc047076a305c05545438c9a203c34887eb0ede55042a148678c9a523a42fc64d24b5216e067858e909b17ac85e484786be1ac241cc49b0cb21b8a419c1d103f920c60b7885a8d6f04f40a08a8289fb199c27e85f70d6d209e1e093b0904b1b141c3838528561ae23d7c4411c211ca67298f2a8e471c8c3948b368f4b017c97483ce8efb028c4e98efb05163c1a3a5c0f9007648d48b3474987420fba3a0c0d927b91cfe0188035288a49c41e74729a5e61c8c1d68b288e47217c979470788d23862382c9a70e0a04fc0a189e08e0b285c09e8bd88e03042406146f989c6118a36ac6cb26c11b3e2f585c28c5f199c35d4623838e015c0e245fb80ba01640e445bf84da05e22c4c7e30c4615022c0c3b3290d14ee1d083f28a4f13ec764450d80a6022a278d2670ab111e627091a288e7173444b44338c9a40e2211d3c126ca04ac97d832c80f30ecc03c43d78a5a16b4a2e436986b207121b3c5d528c90d9638f9504866b186c7494321827e49aa16dc13f028229b2164c0a108fa4b7a032c0651cfa39ac1428e7484e71a54351838484e318ec321832684c31b2c1ab9274848f33042048e16846b1994119cdcb064d0896039802482ff050c9cd84a882f3172ca1c41598bc2156a08ec5e7268d038624d83b3094503562f194dc819f190431c8324819b11ac0f087a880f7053c745407186ae0e22028c05123fd002623580f9088205ec39487270f5e1be42178009015501960328fab05123df2032c28b050e3dd2009c6971f51003e08191fa800f042c14e92d8800b003c71c800500e238c40328e2907ae35d40098e2d02da001c06780cb01e20b4c86b8e4700f61b9c79d909a80e320940034013800a0444007ce35000e0b1471c4007800e03340328e29000a03c41eb8d75001e38c400981111c5a05b43a54013800e00141eb95870225003e2348e3d07ae35d4235846d1c86391c2c58320800f38e40038e31023a038471d8013012e38cc11980991c7e001406a88f11c5e0254715800d0006019471480db07ae003c0898e4100e21b9c387923b1c7a14ec2698e4280e30f5c6ba800501e2036c03f903d00e1038608e800d0006019471481dd000a03c41eb8d7501c238d40888e2d081205b497c807c81c3047404b8e3301c21e74ac48233000a036497d823502b103861eb8d750dce48a472280e125f504760328e2903ba001407883d71aea019c3d486e7023a058c71d41599c7a157c1f3411d80ca38a40ee83d71aea019c00280f10f521b9c06d80d501a6004c65e800f022638dc18a831b004a38bc01f903d10de01c671e840d10cd009611592b0801f00141eb82611ae9001e0328e291c72077400280f107ae35d49db80651c5238e40ee800501e2036c1eb8d751c8205b471681111c6a009471d923b1c7a100c0038003001e46d407140258082058c204886f0dce003c8d940059f9a05640388e3d000a009471882c307ae35d423c811d1c760104204886f240e02649b9411d82fe38cc04f815900e238f403a8005004a38c416183d71aea11e4033811d072a05e487a80991c7e11ec07782dd1c8e08942af920707f24152112c0711c7a026471f847b004a38c48fe88c90ac639120bcc0711c7a05e41f780711c7a001424195a282ff05640388e3d000a009471882c307ae35d423c8067012e3b5c87a855f0dd6058c71d839502f24dd4ad1417987ae35d400280251c620fe40bc416380821024acd41599c8205642358e4282b301c471e88ef1c760f5c6ba80cd00e238f400280251c62119c2048e3f02c62632038c3d5000a009471882c307ae35d423c811d2b1a0cd420184691c8e0564719809f05ba03bc0388e290e92211c003c06721ea21bc3a3800682b338e40128e31044a025c23483d71aea0014161847900ce37648614025800a009416f95a2804b001417180252b0a3912012c005004a03862bc95a2804b009471e800505c60474aba826904e64d8a012c57f06d100161eb8d751c6a001472280e1004a38c416b857f06c900961388e3501c201d4012811d02fe45e40ac8465090211ec2418e2f1c8638fc723821f01320b4436a90b282ff09c471a80e100ea00940028e4507ae35d4033811d1c66025c1648eab0e8e4304123817f01de119424087050daa390a0bfce330142232c0bf8e3e848f38cc04b827107ae35d403382d91c8e38e47e690be82ff15dc72385bd11a105662788e3481c3038471e8025023a05fc71f81591c66027c8bc91751c6201c471483d71aea1d2441286da82b338f401283d71aea05fc71f91670f4a43040ac8eab1c61056671e802507ae35d40bf8e3f22ce))) (q (q (ReplayFast.packedGroup 6 0x37321c5c6450637127c24e803684a318fc42442319ca61ca42238e56804b014c82480d925de009411582310af2160c559423184a212ac118425180a6412406c92ef045643ac129423180a6412406c92ef004a08ac2c28ab2826b178c10d402580a655ec115806f10aa412406c92ef0cd639840128251083e08c442a805320920364977831b026a19acabd806f04563984209877f004a045407890cd230e107440292b902664e04792838b1c923a1c77a8ee31dde01b423481991c310e2e3098e4f07a23c447738e891e0e066c3834135883a107c118877f026a184c7e24251a99e14b4129413580de014c11588551cc2412406c92ef0cd655ec0128135299e14b49bb413580de014c115957b083e08c442a904901b24bbc3358e61073635ec012841d219a1dfc8c3813504a204cc9c0425180d22154abd94e925724acc4d3825106660a0c1c580930e2e48bc22e86091d751c5e7b6860d1ea90e2e0028e6502b61c5c73d838b245904d6029904901b24bbc6bd957b0cd601bc11588551cc20e6c012841d082604d42338469201935ee029904901b24bbc335841f10aa01bc1158e61083a1dfc8668157064e40bc2a98d7b05721a641aa8ffe9cc30c1c8a34e599532528c5494805845625e412943d180d201b478843cd8c2618247e9431b80a619acabd822b00de0c7c012812f22910b2e56e82e7163908c6029822b04a60c6c16f822b00a601bc1de85530462027c8189108846308ac18d94df0abe1dfc7b583f9082608c44028f3108d20f4404e809b05963a4479a8f131e163bac72c95b5020a010c1438199079a1e7a165c0530456537c2af904b06323eb47418f571f9e3f1c08182cb1cc13a0e08282c11fda398604d8091013a11a403695b50f3e43c43d590f51cfa110474181d91cc10f461de831b0456537c2c1877f1ed6104c4028f3100a655ec03793492b16537c2c1855f08d201b41fc8f351e263c2c80880992b6a04141608eeb21e243d40ec8f268637014c11583d106353dae7b583970456014c1e8826901da094c1e0843a9ed70e5c029806f04563a3c050957b29c643da798cf3106323f9a18dc31b04d12016402841d230e3daa808c3bd013a4d2409994e8900b08c420e841307f2014cabd806f100a4bec1e885831dbe056c38c87a72022157c04f901707ca0e5ca7484cf203120163bf8d7b083a2014977866b0462014c8178553225e412280bc469202d44be141810705721a641aa868106623a049178ec487a319ac209805312f244bc2c682510bc614cc1e8480580a60c6e06c9048846310748a7802b006604a4029957b045601bc8248ff101b248dc40292ef06361784118514f80a6453c8245017ab6a405a8a7c053045601bc0699146a2934acc1295147a692094a897d12f205d44fe0298252a05f014c817512f92f2104c99f4231a7a614b41184f3da31e147a22ac45524713bb602c82529dcb1a243468c0e9bf337e40e781d71dd937e679e8ee4916f22dc6fc51138c9a050c996510980e600dc134849f256543dea6f849f257143ae2d68978a1d311fc21d41358142538c79691cf031e127c09a4939813e24e2873c095225d21ee201887a888b111421f85c082f34a249278178a1c7450419650e1a9262bda7accf59000938ce35c942b0d750eee1dd8e328757025c16090f486030eac18050df8d8a01c286ec63d0c82163a86bc5e308c5430e2ea8828a17f19a465bc4f9196d42f63a48596829705dc0a550b98c924ef225ac647096942ce2d693d293c70d7c4f150938fb207e4849509b8a5a0562849d44b0a11052e0a5837093c70dc44f19110954b09a497d82d70565279e2e58af29397279c4e58aa5027a2f7a848d3310f0d08c6a6782309f5701848d349d9a27e3eac4ec508d8212084a4f2c9e52a2a04fc09e8bdc93cb286c4d5814313c9212609a8848a1170d7c344882920c2440431094f2a0ff1a34749505d9e3e3bfc29e8f16978b168c5e24ef9827a0c8431690569d3b3a746e88ef8a083192c3268ae8a07b07c445250398b9630ea818c641060e518a7ffc68106613f360bf8a489f573eac53d8141132d3eae0a1813d13d53ea68898af2945b174c2e58a2c9f430a041594f7d859e0b2c7c3480d847e20327bac19529d93d9e320863d0c8608e479691630b1d38ae0e78e2a9e77175ca304f2b8bb249fa2fac65b0be9108e18384229063073c41843e588ea0f92790c65d27bd07de20081f69e3b0d5ca104efd8b964fba149c5d105253bee04b93c69daf03f40414e39806238e273ec46f1ecd10c621f84308a7718cc29d4e7588d24522735c09b22ed39560798e549c9b00ec9234e4b88fe45922b5c1950ad530d63368c349c8f1b1c86e44fd8d8613f23a7c0930e9d3916037941086530c1c1944e4386aa543a720c5cd211938fe32692569c7b172ca0a4e3b8c964eb222ec10108b938e600f905c9c6f17449914e358d164de2719c4e329d530d632a8c349c6317349894e2f860a500a716d05508bd0df6084837c846301741184e2b81ea556a714c2871f41330616e9252848f33041238ffe8a7718e4320853a9c2f139c2ef83c108b1384683f90a89bb3195ca604dbd85ca17c430a4d8f8bc640c26c3c6430c764c5c2688dbc9aeb14e42da4cf58d8a0d3ca134cbf845a458a65ec60d06e532ee21591bf0851323e2d79344991b) (ReplayFast.packedGroup 6 0x3232262c0490a5a19ac2cc84c5047e42b4a0e8265049a01842aa917d2865131633684c5009219ac3288599289a274419889d5072a0e6c18a939293ab01242cc944d074e14b42ab85c90cd645dca0e880501da036c38f831500b60bcc9b292b3255212648b749d18b32513429685570bbe41e433595252a1a27544bc9393068214748a982670e3e0bcc97a81671cd23c6c4e849d58b32513429685570bbe41e433595252a1a0e548bb941d100a03b406d80eb0e3e016c17981671cd23c6c567848f13a945f62e48e3ea2f3099c30051778a5a19aca0e83ef04ce55828b2cea522c945be7528e6926022e728b2caf7169a29340bf8b0aa2af480c28d44fb89f6146a8a7ce492839089e6e58226a29321542cc8c271e6a15525f8c4130e524e4a462cbf11189451e4c6845a944b2a240f881f5144944be51e93bf16454476286950d0ab944260a188aca05f138435346238d1a40ba0c2c20506ae13940c2862301823cda87bc9a3168543ce1ab937aa1d7035ca2c423d8a6a099444e8703047942f63358325064e099c0b29184804b0094213506ba4fa20ea37cc3c30df141661ca941aa0330c0c6ce82332431236615a8eed05712316a518be68093168c02444f989f203ba460d353090a36c2435c48505b203ba42dc66b05b2216a408c567293a2c0a2fcd451160513de27b82968a571f946e5832c87230994a7d42238bf217dc077413b89de191c46c4049a03219b49518b5116060bf434688c51182167c80f886b10321d9c8858b450092407c40c87bd0cb2191c24d813b20f655344088391044614aa80cd4512031412e16280cca063352c9d248d991b2183c3ef48378d1220da644c6890d163222817c68b1811089e0918226805313bc0145019968a19b495193bf148d29de06a8ddb00c229da47fc5cd11fd405e1ac9013817613ac0e350118d96083c038500d847209fa7ffc30303da07ac90c832c9fa719249874fcfa3861ae27e3c0db01d6084a71bc20b040a00640c58dd29c670bf471b4d898d8a38ca3d7c7af087e111c6c44fc5a54a4f2c775496b86b225aa7d1d191056927e66e589f89e4718fc32190bc985b0a2c566473d978a1cf46169557065e3c8a4cdc9db13352f165e28b229f07174c77c493989360c8227cc2110a3d12b627c84ac8187042c0614019803224e2436c01910d90e2e00c838a8637006418d425180320942619c019186538ce00c8e329edb00648184f2380323c8a412c019104913c600c84f085930064164473f80321cfa7b5c01925613d5e00c94309ea70064a744f358032499a06ec01901b9388600c8e209e630064a524f2f803250fa795c0192a553c4600c942a9d1f00647474c2f8032538a184c019061130ae00c9270984f00649a44bc3803245e25c7c01925c12a3e00c924293a7006493048e5803248fa077c01901dd00de00c80368e7b2c8c5868f11185e2f1436089d30e7a174c51e8b2703ea233496284ed27551cf67888c2f185a274c4668c2b151e2f0c47281f5184e1cb43f1873d171e3c9e0bb937e984f1efc8518c269e4b3cbc9c649db828604fc4ed4f11a8a230b2617cbc509f24c12614c3b314092f164e98c2f1852174c5968659119a4e945e28670985323349058c28985f30bc5e193e7141504860a181208bbb1774a514c2d964630b457d4f0ba7b22f0a77ac5e320d50dbe1b7826b05c64d2a718c8cd1d25187e980861f27f937d62f1931a9b0b458c35c4c2d95ca2c949ce89b692eb172c616496b8bc602ec15d49439e5647e24a0c6570ce124f62e9833e8c17182c1b7493b80f24a7c07048d592ba51e479d48cd8d162caa256d3170c761384256430b80320c2a463c01912d649cc13b831a916704447c1489d84ca52ca428d4e502cd1ebe3d78d848033214400c832f271d214646a889d10a24f9c45948c38b963a4a2b3c1410acd22ae8318df48ccf05b40b48c9687c3195caa640e789764272072c26d1c6101d62f48f3a80e7435437380e280df11a41f0401b8936129a00cc0191156006c77a806f09762352037c06f0032230c4638ef511aa16bc455406f9186006403a807300de23342c885e701ca199c9ca897501ce10a449d8941127a19642d192d11f46388c60b80fd095d039e46680e51b2201bc03a80190852250a072c0e500ea01cc2c880e70c01233646388c39e16538478888c30b322334324807500de1a2c21283a72a5d3c4677a80191e1622ac2d888d49e17538403a806f08513c1e33288bc9deb4e3c33683309ddf175471f4eeb86b202ec2f182bc9dcf0d642f094d29dc7176429190589d7707540fe4e8989863c6a3fac5230fe91506291859b0a813a1e02f94669d0719248eb4e7ba43e04ac0f493f8868719141a1827898670d3ca17882483ef30cc0fb8e1a9ccb4bec6ce4e619eee19fc7bd4e5787b64052729c3c12aa538ee71d830f0c4e18b48e94e4f8266511a724c5310456155a6bdc4411029047e08f84eb0d46118a628d40515d92ace42586df09ce46824d3c699038921b604e9012909321242d1886c9093218c5964805879e0f2c2ef93d28f2b3d843098f528e5300942864717888e011c1fd838d07ce54d41db46e58bd61b92383c351068916162de843089571c443ca83b688ef17ac62840ad88ce110424b911d015911761c6845c859b17bc166445d80da11dc87943d18b96)) (q (ReplayFast.packedGroup 6 0x37345a6429b8536513a80ec3ef048d38968ae82149c3b00f401d8004914337ac71285bd1c3907de45081f69b8b38142048fe087fb0ff46e243cd879a40743068fd0a48f16ac9a252458bc60a92921c26d17350ff69e183fca09b017c826897ca47f1394501508d9e7a42327bad4f71eea1e122c4c66f1032206c3f38588a46f174c63e5235875a2332919d36b1bb948be1d38134a45b036497652298cda16e290dd36b24360af2911c5cb0fbd48762ef93d1276148462e98b66a417172c4ed52078842105420d8df11f6e551c7da51ff8aa2376a8fed2a523f73bac459896aa3f338e40c59480a3e70aec97582bca3df2a7474b49999c063c7c0b58ec48d6f266435b89f6a3af17447494a659bb63a3c06a49db8d163a4a4cdc9db133629924fec741151d277624d92d2932b27744ca49a5934a4d344fe8c10a2a319248a844fb89c213ea42dc2d710b51b7632686dc918f4cf44634f678c6e3d9a714c0f31c511cfe016873ea37f0fe48df41ff820607fa615c59f18552ca63658b28913b14d444e45418ba615028e9c68b15e538e60198e388b3f14bc2cf41b98372053a832c64d20c9473e3459308846b0cbc11a45898c92162286cc06721b1471e03392be8b0317642c051518b9a4542239c68b08e51d2e220874a8e7f008439f425b8586096a8e2c1012b51003e0ea800e8013076c00451bf881a54ea6d5c2d11b5507fe0ea81fe8daf026436b4f578d1a4c92797cde51ead2a1ea178f2e94db25aca5b921c934b2a1c4d281f9156126564ca8a6c971741ec5c54fc99f92183480351bd99923a4a79cd1630b2128361d883af14192b0e05b8062946705ac79c46e38c4a1a2ca578ac30dc628ca8dad2a91d2546ce1739128a35f13047f84cc980921a3430d86250d1629fc5ff86e313e132de346868b196e332453f80a717f53cde10784e9244e049479b4e4f8d421914a678e4e830b035c0c251ada8ea2b428a9c68922a546ae0c38036a34f1a343458b06a34b317c9df8abca3232634a06518f947e173c52444fb841213ea8bec0d904293ec602e80369143228420084071c1d3926724824c8c3f3dac30f4faf829e00125c8c5cb0bae2e427b5c625094539ce4958ac6996f1a343458b8c94133f1c28c49d586b2280a468c6590cae2f8a2cfc3bf2aa50c7e97d8a08847b02cc22f40498092167a117c66921c64d4a024c31f0cd232dc024852d047a0c7c33486510cda21542cc84c111a227547d785551ce60cc4117942d1f624acc2628f6a9f6308f411f804910aa16647b694330c1e38fa117c24d045e4642739c5990a5a21547d785550cd219449a98e73285a0d544128fb11eda0e2a7d8c651240a0c548bb4e739dee09341178e729f5f19a434a85e10d763bdc856824d185e39ce13290e293ab14b4334865110aa166493d955322ee0efc13289d491a30124296855f063e19a42cc802300b2092c03080530aaa1a5435186b92a4217dc92992a70856012429c83ef11a23ebc73987171f6140e62ea9038a2df016402e81ca847b167c02486510a5a21548b783d7063e1664a2683bd1ea630bc9e986a30d2a526c33486bb0cd221542cc838b09a21f9411e51778a5a4e4c1ca941ca2df01242cc93d30bbe5134a2294330d2a14b4a4d831f2a4209ec2cc80490a5a526c9e986a3254e23442ef944d0cda130ca928eb3234a05042d38b22a2cb19a47e786b905be0cb2841c4e90d96420a8a7c31b09ad44762f090689897172c2ea8c4a91a3169c5668b2b04da2bea462d11b11a10c7e18f859fa2de1a2c2e5859f29462d4a18fc31f118a459218fc66b22ca012418f933f00c2194442a83bd185e14b42cc911d285a0e2a88ed33f00c214b4328824d1c92447444e44c5825e0c9a18fd165009214b426286510cda2154a1991a5063e0cc4365914f0b921a8435185e1234e42b477b820f18ee520402c851b09a23d4a8a7c4c50cda0c7c19886cb22ca012429685990aaa01848a79445049a0d542708a02a29f459402485990a5a1554030866b0ca22154744c3bf185e453c1c5431fa86601242968599063e45dc2aa431fa34a459428680490a5a19ac26286510cda16647448399072e0e54974839b27260c7c7458f1b09c2143c26b514f8a5a19ac8a74e8990aa0184617866b0b323d4c8d6917d044a04bc744517d8cd650728b2c0490a5a19ac26286510cda21542cc93d3289a526c2e483a722fa0cc48c783d7077a30bc8d589d104122144a82871f26ca45928d6c12929ad46ae10789d0a2fb01242cc944d27a614b4335865110aa45f48cdc3d7077a30bc8cd838a93a34f4c3508695289a147c4e8851aa2ef17248bb51a78b4e4aac51e51a58b4e26da8cdc66b23230994192518f809216649e9917d8b9250cc8bbc5a7278a2cba262c4c5186a167c5b88b5d16a61a2409d516f8b3e2db28a9c68b16e9323606c9238941309a416b82b4898b0124328852d098a215450483c5077a30bc2cc8c8d0cd6163c88ec66b22a62144a824c8d809219442628a09078a215429683bd185e19ac132838a94131664024852d0aaa1564462c23f0b9238fc75288c4804b00942ac44c58092166429684c50bc2155433586510cda12f488e8c8d077e4ba41ca839b27260d0418a831f1e362816502848f141132362cc8049098a14b4a4d824b285a19ac328885513ab30bc1c549d191de) (q (ReplayFast.packedGroup 6 0x172c61f40c38422030c29685ad2166526c2e4870125a1030e061823b0d8a36c446085b30bfe493c16e838926ca0d54989423b81860124062903913ce32dc9df93e7133a268a062c3350475030e3288375217e084406180c500920a0499b85ad0cd6103c4e8918d2725030e06280c30422012435e84cd29e23c8c2d691710b6636c48da44cd869e50bc9b282d50d9645c48af84e109f1031632880c506eb178447440c5818a1b2c35e837526a6143c1c4834f25a10dd635e804905021c048da4281986a1af411d40c5a17e0124062932525523a4c81c89e7231e050c65b40c5842201240a78281266e16b40628fd11f0a3b7c742828b13250a0661a86bd009208ee7498dcd0dc5084610883750d8a4d4c11d86510cda0a0426685e105da4bf4046944520f254942788e4305de450479c8a0489e323049e081831c41133611d8375042236c416c866d05020124179820b0216043c33a88190d7a19b42638db10c8e43cc974941b19621f7a140c6c505010dd602484f125523a4c1ba823b099a40e44f393e7140932de81c926d13cd13c6a4e823a899b1784328908286eb08ec35e8d5e850313a41078cb6847713c42f08355047614b40ac821105da48e415d82eb0cd61944a228281099a0dd480c48e986aa40ba278c211047613c435e8db10bce1c04171804919924aba278ce310477084433688e90bc20d5417584f10b720aeca8b949b0476190431c93c11cf60cb2791c14f1f663e147428edf0512264a65bc4c30a3d32363348fce91d31af410888e90186012433685b9196e3a4a474c2110cda4d94a1494450a624c22108c651042214b4646835711d2178415a82bd02b202d41ccc66b288a0f2c1cc839527463cb48b1859691d3084435e8c8d0cda191c79186c51b624d4c46092b1202201c478e84ed098e51440f7820500322a3c0778e6912324b144744f238d7a32346afc04928a246d2646c2110a5a19446af85e106aa0ad415e815900b651141e58c8d07324e8a718c7010d7a01248da4d5f84221c049894c8b860a322a13ec66b0e3e09f4381900d01da3c8a380c66b06064d949e0871f1cf65412108c66d042217841aa82bd09e316e497e805b2a05108ea6691410645018e0318036842338c4336821109862ca2108c66d1abe48a40a782110bc21a8436580490ca216e4984863f0c7240342618edf258639a44c942118d461784365942f07121c0410885b92612023431c8063084613c2914cd5f245215726afd011288a194493085e106aa0ad46af8c8ca4c3549ca2280490cda03149be854d24c209fc9bc5261a15e1af425684c32a1a0d04930537d809219b4a2286511abe09fc06295270b724de603284c313263b7a266c303099a4f02412c66910494dd620d851ea6e70f141de830aa6df2d7c2478b3aa69b172c9a65363976a19c29abc6bd234e19c29a6c5d517f54d260a1926da6ae49b433753478c4a3a4a99ec1430969482e9058af2a66f16b4a265331821e0af2718c0490d7a384c71850678d8a0e2483393b3151d4c962f086511abf138436a4c4f8c8e1f7c6e6868b189d32c64668cb10806357a991c6a505793e8e35e861f22b930962518b831b9a30927b5cf6b0fbd098e97d82631f4532367218c8d0501309661e848d18494c6e97d8344a6271af496845bf938a26bc4e185bf13654c365278b10a61316e42ac502f8d9640ba97cc4e109b1275e2e589d6a5eb21446e5914101d610ec26d52f383ee4bb6213873ca5d7135406a52118b964842970cf3507154b7e04f809b01a6037caaa52d38cd203a47e752d1809246f280ed01d0e794b36866877f05714b0e380851ea57f13049c24a55891e26e2529ca5514b2514c5294ad5959e123c56a52bd877e487295dc5fb288d49c657f8b0324e22bf26c2c5d5188508e611c8d84a5631b14a9042518c820942957c647101509b613684729dc70ecc771499d891e2672620cba1014e3102955ca3f091e29125d1c5d317454a7e2eb946c990f172c643528ba92a1f8a944c021017932eea5e8cbaa4ff19a419391410d753d9638186b89e73131c6dc4ecf8a023b226dac1691b6928168028a049d9700fcadc4e9f9eb23a7a748c0491d253056291856c9747175c5d1419f83e2067a500cc15140207e455b4a0194023054545422184421852513cf2d1e711ebe0538da68a4f149c07742319d9e1ebc0b5823088ef11dc626477d8efa05ac6bc49ab944e26aa6ddce911b7636a2614ce0d1eca05bc7654a07940e30a450552439e7a084c28f4c67a6e24662632cc6724863002631cc650bd6318a93ec0d901b6180a634c023006a02841c54c6598ca31a287dc68921f549d6aa882b4a4e3168c4a14c1583e607c460a4c478baa174c6234a27944e07d4500526b8d8e1a122d3c5a71d253c56324936e93ff28944ff4e9da86e136221ace031ec205b478f43a5886a0e92711cd8b056522de45b8f1494673b7c5198e229d233a740b7816d1d213b3eac192cd1d9d499e01983ce9c27124c2468b349ba3384c20384091c4536ee6e88dbaa4c32cb46e68b2ea00b124c2468a108acb40146ee417984da05e22b1d2610ac615947f452619f1e15847cc500588063e3a709d005081a384a12ac55104a9496e7b78e6d05123e1a92bcfb71f6a0ffc6f844cd899a19124ebc5d713ad15ee2bd8748a49f03640748214a2bb) (ReplayFast.packedGroup 6 0x323698086291fa5322e1aa882498eb196c32e8b5298bf1a24924939898b72c441d88b0c98b30c94977832701d2059a62acaf304862b6a002c0051eb20a2c7564c4f93720ecc4dd4c4b8d124e625e5cbcb135d30fe018830524fd30ee87689f88b6736c446092d31f9e16cc8be83829437286c62d81f3154514de428853702cd08d61818235278130e6a6a943a986b372c74e4c258d1a1a2c4f8480786be201a5ffc6491dc52fc632485d317992f8e2ed8be2900f201c79d4be9a0d63c825f1c2431e292f3632f85ef1799150687c8540979b13bc87d4bcb848626c25ccc64921890f0e2f58af2826b02e41e18134816f13ac05b90b0972b02ec1ac84eb254a2ad40e345978b2e10542c74ad589fe546a2fbc4ff0bee4d7a55ac12529ad2aaea6b84629553106c6ed4a978246520254ac0352255245611f891495071e14541833a9527093c0384a7d8c92174c3f14a5d81720f3a512ca5d26922e622c4c64923510cd651280af0b122a5419a8bca944b17542c480af144a01245498a7d0cb219c434591a49527123c5f44a7d815e16245548be1277e314a512ca7d00921754a588a2494fb162405790bf1911289602485d51b9a162405790bf18e928361d984a68b131624024866d141a289454b868b0b9a3962512ca25096a050c5984a258b9a30ec8648c3e941b2bcc34585cd29462f22503c143062614fc7784589809217642c483b316921a2c74849db8092276c57945898c8e162430e861b261d276634487e293a3283450344b5896a186c31390a491f70504792487b8a6a322a27dc6cb09f504ee32e813a8e030c1c85e46e38d96455a30fc5cb11f5107e20f8bf08a4f0dac51244bd88d221ea140c19313b104761828f6c80e30a0403880491b6219d440f86e1015e326408e407185021b140578049097a23049a98db106ae01c478e820500324a9c29392b101de32643714527850202bc02484bd06ae1b1478e93531b6201c41028019118219b42da885501de0b7c29382b505661a8405a81a9219a36c43628f1d118201c410280ef05be404471c822f0c8630bc70984dd073a0e5c97645278bca1b1471c80c30c6e08ba25ec281015e149c64c84bd133a187c338861d0e024dba4cec8c126a636c433483550d8a37949b2830327823ffc13a84d11e56419c8e182bd0d36246695c852a8e0336c42f388c126a60d543628647255e473c171826b07120acc0f3924f151d187e34692708a4f02bc29384bd0c3e3bcc56a461f972a2434628848f15cd149e05784bd16b613de2478b36897b42fc140c049097a0a0459f8b4d16ea0ecc8a844bd850202bc5b5447989ca47e21cdd32109ee149a140c0af05010e669f38c5e866b4efc61c42818caa1a2464c867084c717ac22241878bde2f32062c5bb1a99030e1ab939e815f0314296818702b20e9c06185e1216601243288263015e0d6430f9039050102bea22866b23e6016c1cc83cb24ea0ad41ca80af05ee460c1338596863f0d6491f4263818a14b40c381590bc242cc1d3949b0cd6030c024865106060d4495992050736486c24c805b05760af413a82f701b6098c23c867510321ef433683ef097a128c65890391d25098e24c83a70cea20643de84a3207245720c3c66d01860cc402480c5063e42cc0c386a3293e4cdc1d38262863f012433680c306621af42618d4b1d25061e0628187266e01241d3867510321ef47d141878092061a131c6bd0501061e35e818704c50a0619a89d084c719d440c87bd268e309211dce8f229d0316062828106b21784061866d047619a418f815904c619041988324863f19b4061870100920314140835912320c7c4ce49d189e23a4a4cec331235d0a0614080c48e0342fc11d452b860614aa11dc0c5018619b438085e106b208ec0ac82630662033a18fc5e105060fe429c841b083e0cc47c08dff01a23e4c131c263063d08ee4ce83a72552012433a88190f7a08ec7494701809226749548700933b514406240ad81f202b248cc0c30d87012433684c30d851c0635e8e928dc7246474946c38b720cc47f844f98cd20d4473292a6866b191c10888190cde186ca2142118f7a3daa062c049018a084481c83350d1630ec85f848f18b113c6346868b17fd0846062821100921b0c27884f90cb24d8c74993490d1a1a2c53f46c38cd20d4495382751f9e1b0c27886e328fe2bcc9a48ab5091e2a5a371c9db0dc513e683f84f88c3f19d440c87bd20f6187c2ea870091d3172c2ea8c3e818b012427880c48e032f249df8a928dc72bcc9a48aac8dbb126c36e44f994fa4d245d844f1a072279c62593490cae1754aa68a9686eb053c34589a919c9084602482110d7a0cd43458af316aa4aac8648b48842342fc10843358ce2196432b8be315564cf462a42118d7a012406241879d26186c33788190ce2313c91a94ae8187084406181870a5a4cdc2d683d72166526c35083bd0cd614b41ab8651266a30bc7278c2725ea09941964187866a0dd41758187099b1b146464187899a0cd40618357042250bc9b293c1030609dc97d818726e6056431c93f886eb0cd42f080c306ae194415e83750d8a0bbc1c443758422030c19a85e106ae0ad499582bd016a0dd4266c049255221d4749437584ee0c2c9b9852f02b10cd606182818092514433a88190d7a191c7cf9356847740e4625907b1bb2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3c406d809300023c0c03481df0f523cda000cf9508d603c40008f4f021a377403384191fb3439c4b7cdcb1e8514663098f9901923e5a20cc03b1d3e03c490740ad9bba00ec2358e9f0882387a000c0931f2a11ac74f80d903de3f640078067000237740878f8908323e44056828305160a1c7b792531f0d10660338ddd20aa263420b84190a323e5c827804912dd3f6674f80f101b63cde3d98eeb892e111c7c6923b1f253a7e74f8f929c87390c7c84e9f81b63a7c7758f97080e3cda775ce9f07f2419c74f80db1f323bac79bd23b1f193bae2048ddd021e18347c44e9f87f215947c783fb2a1a3e32744ccbf0dfd397e07b90711edd395e2a891d09c87065c2698f429c8333047c34e3b919605bc8a18ea89c3b37747a78dd99caa362e4658ce782de339a6bec8cb19cf43b47544cbf839e0744615cf431427372c781499f942607d44cf4aab8c924a4a4ffcce70d4d266e05d928691e319a48719304841b16ac10648e58ca237623abd35911c90a4e14993270ead1e0636485b1206519de27a8ff88b3f072413592548a4f3bac65f934a886f168472b430b82de4802106c5df0cca193c285927b0a5a0f1c7444189933605665208ae9027a26ea092d0e5201501ae29389fe804f19446ea8027254a0d64809812500d625ac125818880d7009c95283592026049404e80bb00d63bac16a8359004e404c0ac865103164bac6c54159804e4a941ac9013024a0274328863b0c7242041068c2b02b219dc1e083bf1ea616e2106c027254a0d648098125013a02ec035c06b1c3906261248a64804f009c01a803300462992013c0bb0bc24ccc0c48ffd09d6510421b820d040e0d642f08651273e1444a6288c71c3a009a0c4c30b017613ac1ac8d7d0b3e1e047fe8e3b285a397c18d81891d9e07244788219024e48b49a54781877e376a2cfce3b0b3e13ac6be8781155538ee18591ff23f52aae1858e1d23f51e0618593710f025312185c30b23fe13ac7758e3b254a0d648098125017613ac2f08aaa9c77178432892028617390405d85e1285a167c72f8e3b003e0c2c7214e418142035271dc59f06b2397c71d92a5024a404a71dc2050176167c72f8f37049650b427586511dea0c6c0c48e9c99771894313931e86df19348aa84330d2207bc171876f254a3f64775414b829604dc3c287650ece44043c3836f23b1052e27580bb06b24a940e481ef029520360f78a8286770d7c05d880d0f0e1d9c3b9878525ba0cea406d4ed225207bc17190131dd605dc406483f8c9638ea110d297107e1b8472085d3044253fa41ec64d0d16473c315905689ef2d6c5a884ef09ee291c4e090a90fb21ef49a08b4489ef2d6c5a884f71d3e2da45a8883d1036407a27bcb5b09ee2d6c65d8b509d3f508c5b34cbb9d0a2dac2778b6728462d1441d884109361ef43ee92e28feb49ec94c477d897632ec723459d8cae1fd42ce40058efa001474f50f9812e47c2879c4850a352e166af8b84a1a7093c8448d14a19319b495e80aea18b496492e50bd86ae19443628dd88d0f198c34350b98d224fa433846838cc61a0a3edc1f90fb51ac684b93a70d6142c60a09093214b1d9c3de90a49c630cbc71848899112211a852c30f0c5a4fb2813c303263614aa805c5cb239d40269569026924319ac296859f2aa60f1ca0e892110093dd62018d749e4b3c9458b4f218f1e1dbc3bd8f749c3b092c124803699bb1a244e58cdc9aeb387403e4c3189de30c2609c0fb01052fa6223821f87f61bdc3cb90f1071a0f9c1db855f1ae9011610f80452a6d26b64d681ca951331440fc93f2935b071c09289ac8a4f2a2429381f318250aee34c869505e244945e182ba94db07e445c47c9a0123fec355900a8a83174c94544b78b9a192485c9483101e0e9c11f87f714d912ae2a091b886cf126c1b3415b8936196c2778f2117d252ac41d883d10821ef43e487dd214612dc284804b02b60f7425550a189de126c79094ab107621043de87dd28e2428a83fc5df21a541e682a90af08b141ae326932ca0cf15dc96d502f89ea3d8a806c21f059e45ca538c467087e20d223ac70f0f3a12cc23a8a7102b93c269b8927d222a180a759c967143d0aa615482f09bd73acc6f5816b1e113f4656982e716252826076916a87eb478c50483f49f6702340868a849d5b072c75681c89f4f23c4074911e9f47007c9334c5b98b62c5a6e6c6491b993e7e866933101193e16332926a9edb47247f1425f84be03cca9887449bf7375c29e8dfa93431a6434b80130392078c4d04f6b8cd2108c9a94e9d89ca3a727accf8f08ea3e5279cc9cb0bde1c124c2c09f19662612341c5ab0d053c961738ad69e472b6c3f14f15935e0b9c4da4ef184ee21ea771c2bb11660af26d7d4df1b5d397ea168037049630aa1f6c5b126850e961f683a48c0b1a24a5886051cbd37d62718df49d5b078c4784e858c9e3a12262c4c50c892e565ca8dda9d0b1b046ea4e65a65e4a6ca344d6d9ada19c272cc6650d8e1a0a3e3c829253e1f1c2f394492141385e93d8e170bbe0f048c8821a8b671b1471885b29c9f14a48e74e3186ae20925ddc4ed26a10a261448fa68a7714ec857855493bf2eec0fc89de954f07c45534233860608cc1a34dd989d643f256dc5d70b962b6a6e6c64b0c9a2f5a6afcb9b0286297a664c689191932de8519095265d) (ReplayFast.packedGroup 6 0x3e62007c00f1bb9011e82f83f2802f39b422380470322007400f80531ede0d747cb853d02260d0c7c480f702361bdc00b865286870e141a143d5882e3e4a1c2c447008e03c47a783d5071a1c5c1db85630f263c443ce8f951cea12cc1c1d13b1e050d76000808d08423e4a083c46d08d63e647888f9481e300040788ddd020e3c0c0b490ef1d510646000904882a7111c44b41079b9603c46ee8001020e054c7c9417d8002054e8fa90bb1f1a3d0c754819522823e5408983f9082e3d64081850703fe04c68668e6c82270004046410781e2377400087f881e301dc0f7849502de3aa4078814f25fe3b22078c07703de362a02ed12d242900061ae80010c8603c40838f4309b21a8435284e3022639b40cb81991e9e3aa40888f890262017402f8f6f057a3e341458447159d04c600080f1020e3d0c0898e6d03323aa409391c0822700040838f4301e2064c0848f4f032a3aa40938152820f03c40c9800101ae04c4181819081e30d747ca80011d3e03c40838e6d0126044c7a7810d022237747c4806700760e0c0968f03070a3d7c7a1817d01523e2c82586f2870b003c392412d825a44ea1c1c35d1f2a07847c5411382263e2a150c2a11f2507fe22394991bc5044e1ae8f9503aa141c0f7800101e2035c08981fd03fe0db47c4810f119604b40b3411386ba3e540ea850708d61cd43e684f30d521aac28e8f98820f0d747ca846b01e2041c08581091bba3e247a7806702263e2c1b682c503fe3f6439a411386ba3e540848f4f0a0e041c0788f03119620cc39c86eb02250d76000863d08450d0e7c984171f1d0a8620e935a82fb0004320863d0c86036468f8283050e0d0c7c341139bba3a7c60940d3a3ca15dc21540ad88ce3e42000cf93015a3e3c1c18e6d0002034c7c6806d08d2111c7c5810d1e9e043c7c48093238a1bcc3098e5f1f2d034e85d8001870639b40568f8f00023a7c06d80d901a637740898f4f171e3e240be82a107ca0e141ae8f8c870b08fc06980db01b23d3c5c78f890542166401d8e9f071a0e1437b90f10f2e39d41f383b70c1a197c60a87d51b7d0e1606980db01b22e3c7c4850f007603c440a80ab05060a1c0c98f87042e4b541c2919887cb3e247b78575225a03da1aec41b0aa21cf48cc417d887a0e0c73684471f1a000422089551f21044e7368ddd00763a7c0f783e50226125437b87250e721eb41718e5502fa1b9a0fdcf4309a63e420bec09308d201b40788d1d0a3211042248f9109a63d0c0cb81cf03f605f43d4835d29b5146607880ab1cfa390a1c1c0011d3e041c08581091bba3e2424a8ed70dce000405681070212125428c8f8d1e9e042c7c48f8f08d201b474f86131f2e106c7c5836d238a0e0c492451982163e240838ddd1f1e11a407880db01b248942af860d0bfe3e6224acf4f1c7637721cec6131f1102b668f80db000202b47cb839d1f1218247cc8495290a1ad481d44958b0e0c921cec0011a3e036c15080ad882a15ec8f14001815a0002150c6131f2d02b67ca848f01ae036406d85071e9e2a3c73681111f1202b4141828b050e3dbc7c38cc1083102b606b80d901b6141c7a78a8f1cda04346ee8e9f102a1bdc007c6eb1c9900067ca80011f1e0a84736800f1e9e04341ce80ad1f210e760868ddd007611ac74f8e1f01b610f42238494858f44e4781400f812601b42358e9f01e2036c163800f0f66125c21e8441088e12547c842c7873a377408782c6873b0e742358e9f01e20f943db8497087a11042238f911f1a0e5c87443e580ee07bc74f80d70a310e767cc860d1f12043c088806d07ca0e7228cc6eb1bb10f963068f8902223d3c0ea810f1bba11ac2f885f307ca1f3c27943e59d3e035c87886eb07ca39546738f02873b3d3c0498e9f01ae003c3738e1c854300047c78f9502163e241ce82a1083318347cc42a19f2a3e440848f4f03aa042c7c481071bba036c06c82a11f0e0b0420c86da85433e440838ddd01b214642ba82a124a515d66ee8ecb1edd146606d80d90dce1e748b384198abe17fa1cec1091e9e07540858f8900da11ac74f80f11a3e0e7424b86130c1a10f47cb8f990aea3e1c1d5851921e210622bad36921d235dc2ba8c688a33036c1c68495a84a3e3220cc10b1f1218347cc846b02123d3c0ea81071bba20742af8d7724fa3e1c3548efb0fa213ca1cec1091e9e041c6ee806d08d63a7c07887b312de042c163cd831f1100067ca80010a323e441638e6d021610647c442c79f2a000428c8f911d3e0b1c37b86eb08323e24088810f1e9e377472a8d7d02de3aa2163cf95000214647c8839d01a63bac6ee810f021a3e247a782c705823e647c390e9087a03dc24a84e31ede3aa49d7822d1f613bae28c8f9101963a7c07884191f1204447a78eeb1d5205bc0cd91e11ca93bae2358e9f01e2036c6be86f10f723baa6bec0771d3e035c79b8e548a3311ac74f80d70a321edc3da86eb0dea360c7c4810b0222043c7368f4f1bba110424a8d7d1ca93cde87688ca9b070b147c545199d3e03c424b8441087e39b47c6810b1f120b1c28c40019f2a00047368107021604246ee8f891b06183430984191f323e5c7c880c914e23e326c1cddd00ce3d3c2358e9f01e21ecc4b7cd8321ce25bc4654d8380ce1edc3d986eb001e000c03e44198c1a184c7cc8d831f2d00067ca846b1d3e)) (q (ReplayFast.packedGroup 6 0x3c73681b51e9e06bc7a181cf002e14140048193020607f439d81bf00ae026c1fc840d1f2e54747d58047202600ac01b400f802e13a40c985050146003c7c680511bba046c7a780df07f2049c2b28695072a38b4a8e40df81e6002472a80df0dda3e5439d8eba824f13a428f935511de159208dc0510326069c7a182c701ea377407980090de61b9c9648e551f220fe482a856481eb00248b44051801e0a847c6400f80a203cc07a800f1bb901460c980170a0a00047c9811b00a2548c7c783f908d207fa08dc1930012377c6ee40f19caa03cc8fb40819bba00240404017802e3e4a06fc1030012395437486ed0dea1cec9648e2b03f5020e081800901061eda065c4d30fa63e42063cddd0012020e3758082802f00040658017029e002406f8f8d00ee3d3c06083f90326377c73681af1e8602540e780c681bf3d3c07880df226e3c0a06fc0c1083a377408183f90012037c0e881930e4e3d7c55a8f4281e3030420e805f1e9e040c1fc8001029a3c1408a812902463d0c6fc80f10e4e05ec0cb8e6d2472114491e40f19bba002406fc6ed0105032e06083f9001200040658f8d00be10742078ddd1f1e037c8ce814d208e3e5408a8f03096622ac0ae40df9bba00240c981b5034e39b47a18e550dce1c84a6b9137022a3c0c0eb817a8197032c8918ddc8197053c0048193036a377c73640c7820600240008ddd00ce0104a9691050dce1bb41b5873b03fa122c3d482bf05ca0bdc7c440c1897e3e4a023c129024e0e5468f804680571bb407d8067012a00240008f6f0e7e05840648f891f320bcc23682bf2311005e8778ddc801f448c7a740098012003c8668ddc801f003c01580f11e9e000400b82150a263e4a00bc00901e23d3c0f280171e05003e015800901e23d3c0008d1f018206246ee81ad000200ac0788f4f0236030410980df018e032c365836b1a3e00240c4800f1f1e0a0c15291cd055a3e2476e85748183002486680f101823d3a06fc11b005600240788f4f0002347c10481891bba037c0d6d0b527ca3aa400f816b02ce3c0a06fcd1f000203c47a780090056046c10481891bba03fc365836b001e3e3c234806d239a0a947b782a3055a037a0c4c84b248a1b7a08dc009219a03c47a7800100560854060c1e51e0600246ee801782d6005a015c00901e23d3c00081b51d5200ac6ee816b1e0607940608219037a046c096c1e5298a059a08dc1e5228204bc7b58c3481bf3e243ae8f86818300240788f4f005637747c980ff03523d0c0dd81bd001e3e3c234806d0002347c28785151f2a1a9c0ed80df1f1a016c8a6845705f203042ba8f8905461bac1d58f8681bf00240788f4f03523d0c0da8ea9005637747c9850f1f2a076c282816b1e06079401e800f0aca046404a8f8f071a03fc234886f1c3e471c15f843f114e2a3c7c880cd88fe00ee2f88f9880574334004400f8012433400480f11e9e003c00bd19f1d51003e6ee80f11e9e05ac7818f9303ca44ec019800f082a3e5c00b95690225005e0788f4f1bba05ac78181e51f2604b400784151f2e347c97f8f330225003e6e592ff20aa47ac24084de80130c8c0078f8d01e23d3c68f80df1bba03347c98009098607940b38033003e19e41948549079d002601d80df1bba00242b280f11e9e39b40f281670056041c0008f97002e3e4405481138c123e6206fc0f11e9e07940b3801f032103361fc800901e23d3c736803b03ca059c0158107001e3e340008f9308363e5c02480171f2202a42b1859118722dba00bc441002d00260788f4f22723aa47368dcb1e8606640f28167022a003c7c680090157103c7c94009a3be41547ca80091f2102a616c847f231500ee7c98001001e3e3438a8ddd01e23d3c68f80cd1e0600ec1fc840d0aca3e5c1ca812d07e64bfc82f403b8156064c7368001001e3e3438a8ddd00763e240548f6f232644b4acd40a98156064c7368001001e3e3438a8ddd00763e2407c80611c9a1ba437a8e2901be02a2066c0ab032639b4000800f1f1a1c546ee803b1f1203e40788f4f02d63aa402f81b7019a3e5c206959b0dd21bd48c98e2901523dbc06fcf87050644ca066c0cd1f12032420c40cd883637747368f8f0aca03344be85b7072e157c3a58f90819b3e2473685510a9a3dbc15e8c2c815700040078f8d0e2a37747c48e6d0c1a184c7cc8f9701923e3c2b28f93083602ac781816b1d52549c826843d0aa20f92055c41b226e062475440178076566c37486f501f202ac70f81930a0a0852007c001001e0fe4204808d1bb9003e7368447074e03c47a78017001e033406f8113223d03360788f4f020e3774033844701f2024c68f8f8b019a0a0c90a86fb0dea1ee441a85051f4e0e041bc811b0f4207340f286ff1e063df40b5829f1d5206e4353411b81e23d3c1bc8381050648543798f8b020e347c08d8f7d05a60a7c7cc86a722b23c440d68ea91f2a257c7a1411b9f1603e404987a903ba076461540cd81e23d3c7c581071bba019c07c80930002046c0c98de30de61e44066411b81e23d3c7c581071bba019c22380f90126000408d87b50f661eac066c2f3057e0b5416c87a9019a3e1c7cc81d91f2a16140fd411b906a141471241139f16027404f80a12aae3d0c7c3845b066e242a007c0171bba3e24736800f088e1bdc40a80f70c1a0a0c1438f6f1c82) (ReplayFast.packedGroup 6 0x119c21f814707f2105c20a8ddd1f2e54b49e486e70a7a1c843c88f6f0196184c7a18f89053604640e7875f21b2471c1378f86802b003c75480551e9e0054736804f8336002a00ac04f00aa3d3c0508f950a0e11ac00a8f8f020610f47c9808120aa125c20b80831bb9028600a8f8f00aa3d3c7c9800f1d52415426983f90151005602a8f4f009e10f40078ea9002a3e340048d1d1a4202847a180950232073c0ca80ab015a000415f8f8b1efa0b147c4829d251209ea056c00f1d5201547a780a11e8606540e78119012a013c229843d002a3e340048d1d1a42376c0e2835301563e2c1698f7d0e063e62055c3fb08d20e34036810300961ea487a90d10e121e4c8788145076e0f9c12085408143134c02780151f1a0fec23480551e9e040c21e800f1d5200247ca80a103aa141c0fe8497032a1edc7a190f100ae39d2027c0551e9e00547c680090206013c232847b08fa11fc7c78f9501423e640ea850703fa064c4258ddd2a5a489437387cd0bde13ca054c4171e8620c46ee404f81563774027884b0152015400784d309ca0da2055c0151f1a02a402a8f4f001e3aa4004952d0dce1c8409440a980aa3d3c081800900023e540ea8507014207f40c980aa814300547c68f9300121ce4375952d1bba028437e8f8e81431cd40408009002a3e3439c86eb2a5a37748788f9500aa3d3c7c9800f1cea015c23a808982fa3c0a040c0151f1a0fe41fd90551f1d015600a8f8d1f260284004800100aa377407f806901023e3c23d898d20aa10547cb80891e0602a407781cd229502a6000800901423e4c02a80811f1e11ec4c69055082a022478180151f1a3774a9686eb01d2377407f806700023e2c0ee80a9020e2f0cacf8f8681530e747cb40898e0244ea040c009002a3e3402a8ddd2a5a1b9c3ce86eb01fe019c1f380811e06010c0f28f43012a02fc23480a1000243d415f80cd01dd02062348069001200547c680551bba54b4373870f0dd603fc033800102ba3e5426982c91e860afc04a81d721e901a60078ea9022a045c1c140558262003c75480551e86066400540559f26010c78184d31f2a077c0078ea9022e01a404980151f1a012c004800101f201542358f8f08f6415443683f9082e0afc85b808080ab0fec234815d09661c643d391ec802b3e4c0078ea900120054736811b1f1e002c07c819b03323d3c7a180871bba15946ba86e700863c0c23a84d31f29010e095913a802b00547c9928508363e5c23f8112802b1144a12400b8012005402a8061011237740058f890bfa0a0c093400b811200540a9828300160fe42b2839522e20fba005c0891bba005402a8061001e3aa405681191e86027408b8f030016045407c8043001200040788e5508821bac7c88e8f09a608b47ca8f8708d6037c7a780a91f323e2c0f090f88113005402a80610111015600a80f300aa02260008089083a3e4a079c10101e6054e6ee800f1d5202b408b8f0302323d0c08a80150146002441783f90aca0e541f983ef227619ac8b88e7b06b24dea056c0ad1f25049e14391331f0d03ce14180a30002040496c925a815b03e40078ea9008600240938ddd015a3e4474c92c8815b049c6ee801501f2003c75480430146002408d8f8f0aca3dd4078882f0dce10f4141870f0e42054c7a780f31f2a0574781913b1b9604bc97c80ac81e7003c00480f90146046c7c78f7509a603ca0a9c00f1d52037c7ca812989a615ac7a14127a176005605180091f1a00541fc83fb1f1e415422d8017200900567c68de30dee1c2c0048ddf1bba003c75480431a423e4c00a84a1024e05140948f8f029b105c0a3c017097d04a66f186f70f2e43c43798447012601b41c68e7507ce0edc366865f0482166c2e982ff1731049e0078ea9022e046461540159bc61bdc38580f90086054c00a814681e703cc7a1411b881e4152080cddd1ede0024a5d8f8881bf003c754819b0a0e037a079c00f1d52066408c86e70e4205ec05fc1d91f1502b60f2800f0002059c9508215003e1394a2340ab817e008c21d40858202460202bc4b31425014622b83c8802f005c1ca80ab07de03ac02b80511f2d015e00b8fab072a02ac82a8f9100ae506c7cc90af07de13f424080ed0002347c3068f89015a02141e480af0b5611da042c4e7010a38b2056c39500b64b041e584e70dc60bda02bc43d08820f2c02d8e6c80a3215400086130c123e2415b8f98802f14140048f8d1f26014402b8ddd00563e4482a84151f2e184c00b8f8880af03ac000817280a33e4c7c68505000201442878f9508d6015c6ee84170119015e004952d00561bc47c887b9106a10f49c440519f263e3428280091e9e01446ee802b1f22415425d84151f2e01244e34051801e105c82a80511e06372c0be40519f1a3e4421f84670132040c282800f1d520024000806903a20f64736809b1566064c41990cf0e6e0afc3d580ef0862120c2f68f98805754b48ad8a70802f13ec892400f829e005c28280090326003c7368057036a06bc7a78f43039e00ac7c6810303fa1ce4375952d03223772015c00f1cda06d47a781af1e86073c0c980170a0a002408181fd0e721bac01582a11bba1594609402b800200acac78ddc8057003c73681b51e9e06bc7a181cf002e14140048193020607f439c86eb0056304a023c43d08a202b424b402b872a))) (q (q (ReplayFast.packedGroup 6 0x23ec5a1412798822aba08dc1a913f9046635b8a62822f41940d2411389ea4052072c5eb01c9041e348878f06e607bc542410189ce285a07ad16526da470c6e582dd27e903ce0a1883e81e349042ab40df8a5e156a066d0e116d5032e5e589c0819313ac2f1899a818f17ac11040c189de1f5a05fc64d172d02c632e84ef09361a243259399206e20ac87d906103a6040c3e5846d05a655dc25c40ad93ca3eba055c4071b3d02a69b589ac8143194488e408f82862ac2044c9e70b96174c1cc8a2c810f012433a408389d60d6405d859f12d501a602480688103139c972407d8a1a3e7a037c5cb101501a6811911110461e3c3034067882242ba02bc2e715c50156034805500ce244402b4069a7e601a4173805500ae2b4c32c806e80d301a402a805700ce2bac7798ad280d30bc403e806907f2015c03380550ba6196460b846d05e20cc47df85b50842106c20a855f1be23ed47db803f071a0fdc1f1406980ce0bc42dd806880fb0cc47dd406faa9a315202acf2500ce0bc402a85b500d30cc47df40559e4a015c033867510461e3c02a93f306e60bc42af83311f7e3eec2dd841b082a10847da8fb71be21c5c2348e77240e05bc0b68eb506563c3a02acf25049e0152033c04900af0b2c127908900ab0bc41988f76808f172c2eb8ba4801f13ac3628357217a003c88c80c3206a542c56a8ecf008e082c10780ef256216d4807804f898235aa023c6c5001e376c1ab838909d60d5c3629127214e00ae36294bf05e5003e2f1802b28a2190c24f800f22be45c4981822f0c76362416b8e6b008e1d5a007c6c506ae0e24015863b093e190c1ab84eb0416081499a822f0d8a1ae4111800e808f047c0aa84d508b500ae015908501624d4c269845a80773bfc6eb816d1e9900ae2758ad51d9e542407786c52a42514401d90bd0056403c2e491a71d25010e5b38b0315ae05e45b2403b89d65424718402b8bc642f48078add16e62da457a94511c662c2200bc6c50d7100560ec959e801f1b1416f91c2801717bc2f58b6c8013036416c954480033e4c007800b1bba000400a8f910012103c0408f8c801f030400b800080173e4c0a680019f26003c0158f4f00160054000913b008604bc8ce84de801f00ac7a7800b03ca003c7548009032600ec6ee803d1f2644ec0348043025e3d0c023850f1f2a15940ed80ff10b1011e0158f4f000208647b58e9c807700ac7a790ab00173e3c0158f4f00023c0c023803b09663e547c9919d032643340058e6c807700ec00a8f911f1e013c38887ab1cf9013e781800f1d5200240af40479bba00ec2b2800f1d5200f400a8f911f1e002407f807d0dce1e4473e403b9e0610f400a8f9100563d3c220843f1cda3e3402d837d1e8600ec07f8ddd010e3e4a01dc00f1d5200ac7a780091f26021c6ee8565007a01f407a86e68057013c73680470056019c919402b8076141c08180151f2211c40ea8099001e3aa4004805721ea433c3898193032a3d0c02a804f1cda00ac7c6800108aa016c05e8015007613b41ca806f1e06020c7c98f99247618340758f8924260dfc1558a8680df00040278e6d00563e3402d80bd1e5e487a02bc02b1f1a011c02b8f03011e015482c80891f310156023804f1cda3e3c02a936b0ac9015600a8f9107261bac8788103001e3aa4004806f00aa539c6ee408f809e39b40158f8d00b6026c01d8507020607542768015001e3aa400480010e7207f41008193032a0b9405e84551e863e2414e82a7025608ec9c184d680af0afc01d850702060754004800100ae3e240448f9901061c4c39c90ca8107003c754811700563e34023803b0012020a044c2d31f15015e30680571f31020e0ae90591f1d015e0078ea9022e00ac7c6803b0a0e040c0ea80090c260b947cb820101921ce47c7871302b900ae023804f1cda00ec28380151f2200240159232808f00ec28380151f22002402b8f8f008e3e3401583d51bb9015e1fc80571f1a011e0238f9280af00547c883930076141c0818471001210fc01584971bba1edc02a90f100dd011e1fc804f1cda00ec283810303aa0024000841d018e1ce43db804703f9015601d800f00ae12cc0448f9280971e6c38640478326011c91c403b9f263e5402a804b0076013c0548564807700240078ea91f2a020c6ee803d01f601f4373870f00763c0c08b81d1220500ee7ca804f1cda01547c78009001e3aa40418ddd007a03ec03e86e703da32fc04d80151f2211bc1c9879d07c601b404c80010f520afc07784850075020e041804b0002023a027c00f009e3aa2041c0151f2201547c7846f07263e3404180a107c601b404c81031d12157c15f85f124a23e62054d36b1cd902863cf8083802a3e443d587d28097012c1fc80151f2201547c7839308de01b40078ea90012000420e841b1bba3e5c081803d00fa031c373879d0e1e0f8c2b18f8b03a6567c7c3801903d607b47a18f030232440a025cf8d002a3e4402a8009009610846ee8081aa5a1b9c3c887d280973e347c78f9700963d0c0f588550002184c3048f8910d63e62025c0151f22040c0078ea900960e4c237806d013204640ca800b1cda184c30480811f123e647b782d904ba3e2c3c98e190d9a3e1c10e829d04f5020600086130c123e247cc82d9222d015600a8f910132003c754800911de3e34025838f0206) (ReplayFast.packedGroup 6 0xb1e64a93e713ad0afe186920a856f321ca88802717510ac666d86a685572fa490a42a784563bb2152c425203907ee27381fb0bbe051a0f3c1e728e50a860a790cd224626b214fc14f2236375477b429d85620bba03cc0790c52283214dc341215e374214cd0cd23620af2147cd9522350a3627b8b6a82b717bc249848f17e2056a137c5eb1fc1098e3c28b0084bb168c5b74255839643346dd423b881a101c6da8d9e845f267c4fb4221828220fa060c0c115e508662d7934282771a2409d86048413320c640411b823606a47e341ff8a462f8a070c9f101c227d40ff89f281c342fc4f98b0101c227bc4f68659136227ac26093bf132e082410c8027139a175c1989030843327a4108c0af047e3bba104d3bf132e42f424789e881c327cc4d889ed0cb227ac24d867310321ef488380e1132e27a40248ef3139a02ec2f1926483ff07fc32382058d16488a0ffc65500923dfa0acc159027e050451b4125953a0fe41d783b113a22a4409e8bc681e3082407889c1024a1994108820503fd084610889c901e2270409289b90bb226ec6278cc88423049485f81fe841303c44e081251372271c2d18943137504964d880f1138204944e38209026e40ac2e689c4841308444da8125138e03c44e080490cea208c3c789b11de626bc10489151f89082609289c701e208844e04125842226d44d880f1138219243278125137e139c363820913921a2410c8a1713660d7c0a589911e42080a10cc20913921a244d880f1138219244d780cb0bb63d5c3f189b3210e5144ab583128413049485f89be824b082410889b5136203c44e089c90d1208644c8812502e626ba092c211043226444e48689136a03c44e086490ba64d741af89b306061c1c4e2826b0a4a049210cc0f11382174c4e48211136a03c410c94511365086634489b106be3d5c1b780ca841326c407889c10412514474289b3135e032c10c420984221414ab38209045e1a2c4e2422f81e2270432488b88433176c7ab42118422271c07889c1045e26bc06585db136208d410c422f842237d44e3421181e227041088221938a173402489b12ad612d2108c9b101e227044e285cd0422032ca2882199eae26ca108c0f113822714292868b096e16640249343138d08162cc85a5117a0482100c4e913a903c64de80f1138e1964aa689c48227123409040f181e2044c85f89c8822708044dc85df01e2139c0fd8121137a197434486c70ca226ec24d81130b3216ac4e1907907b617bc4d88211135e175c88489912832030c102421181e23b9c0a7956b1daa19fc7604205936a201c4d9411381e207ec2ef8205047e044c2ef850b074e03c40fd89b112423da47738990822726f409085df0d52270c29d83db0b4217bc089420582421aa44de855d14e642bc00584f5086e270a0fdc5b12912209c8c381fa840303c434486c7137a26ec1b381210b6212ec94a40f184020814a3e80f0840b27140ff8211004e08144df89bb0c961a2ca28880f0fee16fc93d821589260482108c9bb0c9608044df8215139208244e2868b0422559c45c4215841226ec32589bf0422559c62589bc84234d0c10040f19376192c10089bd042208140ff8027135e03c44e1821513921b04330947b1b22514485e81210b3226cc4da868d0f8d085610289bf1376192c5e640f18bbe14b493d86630b5629cc285917701e23922108c1ff132226fc4dd89bd0402084410a812128f616c41e089c9104e002c27a84ef0856406c02990eb2091085624989be8423177c539850b047e0e9c7b489b08413172c4e242058baa175c4dc8027135d08064e38201137202bc11f85d5138e38fc4d84201840227244e389bb137e08241028120841349a441089451379081610289bc840326c44e389bb277e264401390bd066213041004205938e19644df89bb098207fc93d89c3009219bc40c87bd21463a344e4956b217a009c198820185e23c547dd41ff94aa26fa009c6951dc6004a0fec1f91111046e0f1811a810b074c04241fba94e1df207cc0f92591077e29983a483b714d41c841d989c62b520eac64b0421073e32892e0839b0c5498d41bf8bae497a0dcc06104a906de145828d281d06b609e9408833f175c2d3412195ca26dc0908afb164a4e745914121a8a204820cbc141114904864db8b23164a28f409f8197161a07c40908b2f119a4d0449c87c50f1e1ccca768373033e069457d8177051e06b20cbc19715ca2c8c59289b7273a08d457d4121836e2b940cb8661147a06e46198120837306dc1978196836f42fc58689b7164e065c3608661164642c457241ada6fe2b320cbcae5032e08fc0d6419783362c845958b2d009202bc39e8197165e149432a9269205220643fd8262835b2cb40cd8b21119a06b42ea81af8c8e42e20cdcbc5165a2b940cd8027225d06b60248b2c82432bec59281211645066e5968acd0bae2334748419986a650f48d5834680e700fc0398eb0832f282c4668975164a3c2c6114195a6922d0a0c8c32f1915062683e867682fb3af421f8fd282f7174c6c241798c9a175c415417382e6176c12182e7053219343b48313033652320b9c2430bb61d6a0b0c6512775057e9ff852a82bb1344aa7415585ce2c7a0a9c4091da505367898df702d63ae20a3d36b2a1a118a0a2d3cd0c4e4f62098c49b23a904ae8378d928253)) (q (ReplayFast.packedGroup 6 0x25404981a1217e2bb40a48b428343000c04a809312b606843bc873124ba24120d0c00306dd012e001804b035a492c3959101127e24140ced24b0e661f8498284ed2a25012e0c88019012a024c02588808293431449f40918c92080a025c8f5127e1de43988011a4ba24a2001c0030022026404b927710061dec0c8809501220cf4025887e812300641a4404b8132025c93b88030ef61ccc04a8093067a23cc07881f10339004600c80030322025404980971122245c499833d0ef21cc44738af2800706b40c88351012208340d8800312da0036270829525c9000e34481910132025c93b880310021fdc39987b105fe21dc2e58011001a000c04a80990126025c225928f07a63ba40d181a1091a07c41dc804b02910bfe0c880950126220c43281f1113e067609e819c83631a2417f85cb091e06c444142ff891e252a0d8c099012e492c39787330fee06c2106c09106a2006449989270032173c0d680990126025c93b85eb091e200449787b10d8e13842258a03125a123445889310cba145c2928bba81231a2400c8099012e024449985cb24ee1fdc1e988f4812306b4271819106a2178c97280910c7e1274106896d12c213bc32e82fe841b026404b92770fde172c3448ee91052192c797908112a102461a8820d0cb6232430e8617035a138c2f192e50d12026404b8fcb0121083610684ed035a138c1a885e325ca064417fc099012e0d0c4269276841b06b4271819106a2178c97284d7067e083417f8343912225b40fa924b0e561cc4810878d197a1ab2106c4e306a206b42f192e50d12025c30b861d0cb6232404885eb201502460d68191012222444b6924b041a1ccc1018976867f138c26b81ad06a2178c97282ff12da13bc4b042ff8872138c04c80970b9649dc3f78f2f0bc602e43448463078e373441441ad9306006449a8191112a026404b868b0b9606b441588290e621fbc925927712e242fc4c741ad8c9a24020c8c8d7003206440d642c98cca409a0d9c141168506b6a2881b3035a025404b88a311b60cf41af87730f0e22fc84b885283670bfc4708907012a025c19f41b18b8e186434841ada60a06c40d682ff012a025c0d9874f06863cfc08493b505910d0e04b80951e8e025404b82f11e8a0db4454433f91ea175c19f41b38d8219847b241b1835a134c98241ad85fe1b0433080950132025c0d68f651e9106b617f83430d82193c0d881b303590d0e36086610132024c04b8f651ce10bfea2882ff1d0a009c6e6834305fe009c1ae8095012e25dc48b893d15e50d7604c80971f390d0e04c809712fe3ba44c342ff86b2193c1a182ff012a024c1bc838106ba0dfc72e435d86f20d741c0c095012e25244b98b0116861754344833d0c96472a17fc3590c9e0bfc1a1c6c106850dbe49f89048693241c49f88f485ff0d241b780b501760bfc1bc8095012e123c4a68909067a1dec4218847128d0dfe247894d06be24221bcc095012e249c48385d5067e23d217fc4e5012238e41d182ff093a4fea1b7c4e5069202d405d894912e617541b78379118e0e8c26793fa86f325cc49780950132025c580833d0eee1fdc93b896c86df24bc0488095013233ec26e84db093e127427682ff21162c021a4c0950132025c1a486c103160dbc497896d12e62c0493b931106790dbe05d835d891e025404c8097124e25344a5927710061dec0c5833d12110d260d983590c9e06b614a86a6832306441ac835c832300641ae8353116a064447a88dd11e61a343258093012e06fc2eb9024832302640498097035a05040c888df120e42fc49181bf0eaa1fbc93b8916835b024c04b886110ae217449f87770eb206fa00cc01911ae0d2447c886906de221c09e819103590d2644f834906f20dbc4274379869205040c8837906df0d5c1aec29529a50d261a4872d210e1efc1ae81431e010d764d8934111f90d2604a809324ba068c09f89b0835b08d448741918eea24fa00cc019032208d4364864f035a248c3448349121e23cc04a80931d9a0a54061887e8693175c2ea88df1bea24220d6c6c90c9e06b414a80c3113e02540498097127e1de4398925d111e123c19f85d706dd06b604c8097113e24fc3bb87f712a649dc4ad41918032026404b898f1202260c0c8891f127e4a443bb41918322527444a4191920200644c7868912ae02540498ecd0b96260a00cc095012622fc0c889010032247c49f87790e6206b444a925d12ad06b64808019123e24fc3bb87f7035a25ec9408982835b0d5c362865106850066362834f1b0e25940d68895031621c49398ecf06921ae400c8e3719e906b648080950126255c0a1908f24b9064644f819105060d7443b81ad029e08d404b8281065e3dac6d68eae86fb15e4a6f41ad86ba21dc04a8093127e1de4398925d035a21a21bcc23510fd064614a819086df220c6fa88788323193c362809101860dbc0c8887886df0254049837903460dbc3964379827a050c434436f8f7e421c048830f0c5a12940c888e286d3428c489435d8c9e1b141ab8343852a4e7a12ac255230e28ca1a0c66d00a90cde02485db1de6276a195cea10c263a9a194ccd70c1a33a2131c26315d90c2689e82bc85ff00dc184906c85f33d6c7b0853d1e9907ce57689b1132a07cc53142e593ca3a5a16eca0113550afe7498627057d0b5682b82fd1611) (q (ReplayFast.packedGroup 6 0x19b40cf819a83ab0da410880270bbe14b404388190f7a0e0c11f855b074e0e1457f85d703a90e165c58b888707021c40c8767052603e41b48211004e0c343108627009219c45c8819f2a9a2e32108c293010e20643b38211015e08fc8858bf90cb255345fd421184220a4a1b4c293010e20643b38049070602bc11f910b070a0c34313862106d10e165fb934914f10e0e1c18aff0526021c40c83830ece191c1c293070b961e1409e8a18870b0e0c54d86592a9a2a821c1c5df0a5a0e0c11f855b078e0e9c07c90c90526021c40c87bd00924d242968651094641ec24c888b1ea50e0e149808710321d9c885830d06261884154d54d1f51068e181834f02bd038604388190ece08fc885866d061a0384310933b047e0c34313910b17122ff42ee8bf681f316b429680f9151a0e9c14981a3010e20643b3823f061a18b4313927b0f7a191c3ef84a3207103e6149852d034649ec11f80490d7a03e2149c049241509ce1259081015d06be11f85d71c7d03e60d7861b0c4e43fa058c0f90911000e00180b084b7000c867424d80061172114c0032389075e001844e825f000c481411d800608a208ac0031be503e600186d0813b000c8c4405980061b62012c0030da5005629685390abe0fe42d6801510aa012404e80f9151a155434a86a30d0604547e18025104a016400082cb05523e94755874d0f0616a202cc52d0b5a03e42aa86a3002a21540128825013a2a3434a8683009249ec1fc853904ca1ca485682cb055209347da8df100b239dc9378fb90bee10ea012c09d0a5a16b407c8a8d022a3f0c2aa86950d060054024885524f60474132802507d64e242c590db03ae04ba112ce8b01e1075e351869504e60e1c8af811122e900962d6852d004904be16582a91f6a3e947dc8fc11cee110c2de8c4c823b16b429680f9002a04542aa86950d062a3404e823f009219ac9c9858f07d6180442d827305962dcc57a8add05262c2208ac52d0b5a03e42aa86a3151a19aca4b40f9877a005442a83c5185e19ac328852d0b5a03e40ed809d0aa613148a440f990aa19ac328852d081e027420f83bd078a30bc95980f9044a0c9204ec8550a5a1944335919b266d00562d6852d0ca202740ed8015266e0f5c1de8855184e127c7a940158a5a16b404e94fb0e523f9c0ed8115002a109a04ec5ad013a49ec9c48fed0a5a047420785551fbe1a5421f8683167904762d68ff0822b02742d6866b12f222742d683e90a5a163c93d9389023a103c2098114823b16b47f6927b0a5a2a342aa8fdf0e3e1a5421f8cb30d06313208ac52d0b5a1944827842b078a26147a98c2701f304bca678f1b01e102761c1825b0a5a068c2d681db29f63f9c01280158b5a1ca47018553002a3fb423f87f4802b03fc23485ad00da0fe42af8e5b07261e7c3d190f10f561bd483180f9060604747b3809d1f5a3f5c00a8f4a81f316b429686510cd64acc08a8c2701363a042178d7b014e03e208ac115025e04cca678f1f1e963b140eb816b2205096e2d683830bce14b493d83eb07d2162c00083f90a723fc420784170aaa3f7c70185c9087601047f6838f087e19d41db881f0f321e6c37090c10de2096c30a43838a5a068c2d6927b07f214e43358ff90b1e25e439483eb07d2380c2368ff1081e2a347ef871f08760104659957f1fd9073e3358d9c82ab055456f401182420e0c2dd8011039e16641c288eb13123a4a1c2c5bb039e02bc90e83c70ae64324181866b2a7e09942628036870715fca9f866b06063bdc98c8729044a0ff2008c30300224aca0e7c1210cd64f6c16582f10b760c0c3358d310a5a13142bf8265060616ec6989219292e0274351838327a2073c24683c71679004638f801087073bdc394822524ad0e0633594fb22f216321bfc6830d2a29ca1bcc5db0a850dbe33f83fc80fb19fc7d986a500f90db6197834886d317549fe435da6860cbc2d783498d82198435d8c3f1b5e108a1a1c35329a50cfe0a090a4867b175c0fa948c85170a1c1458f7085ff52040a742e587f2431a14ac16f01e108362608ec2840701244f241cb861244fa0dfc6090c263f020d8c5b520fe16e20d6c4e321f9068e83f80ae83431b1495885f701dd06760fc8b4283070d5c074818311ee07140e3887325ce374a0c8cac10bd62b1204cc3310131057609b80828133053c10b82dd05c9025e3258690812b369c2208d9681271a8c22b93b900332ad40e54003919e000c024801924421ff200cc68b0006191c04c80970b96171c30e924c80230c0c953834d0d321344317400d862a4ffa001c003001a006400180110e5a1efc47a8929220e24b2001c0930006226a049c0110126025c17381bf0eb21e2c1b981f110a5012e3b891288023064443b400d8322006404a80931102004447a400380060034482800d035a064400c90bf10fa23d40ce8aec801b000c0ae8019126e068c006897324961cb44ad87bf0286428c4b4400d8096000c4918351001a06b20aec04b035a193c85f86610d82068458083510fca4a9c18193ab031e057413a86b911e2160c7e741a18346012c00c81a1120e243c92581430e5a1efc1b441a1852a06b4360864f06a206820d1c04b000606b43278191113221fc3608351052a068693181498fca132c9d5404b83221a34025887d0c9a24fc3bd86910322172c448404b8096) (ReplayFast.packedGroup 6 0x193c16b82eb066207620f3c64f01e208e434e86510d3e03bc13991211b2a46c488d8c7702ce079c4f2820a84e71a7432886930c9e3454689900f09820fac87993e284c7002411cc64f0ca2035c06d810f0222042c13182ed047209cc078908919fa327c149c22302de43b466942738d3a194434d807108c609cc06580490d3a1a7c349869b196a34140b7816d13fe44dc67c427380923452131c111021e035c078864f066233fc8b6816f039a43b4ab642558c9e2c22124c64f1495002632886330c62193c8af917105e60754004900e847b193c59e41cfa01e073a11cc65126163cac12742278ca2089c64d8c9d193e4ddc33342278ca2088c6758cfd02d64ddc66742238ca205bc0b68ccd051e33b20e6c1cd19e1084634e869f0d261a6c0b68169196a41cc4ff420b992e05b46674203a236050415841e78c9e33e41018ccc83b318c431b832483ab194432790d2839f193c27a83011ae50736652816d19fd06c68448cd2834332d40909549236e10246ac4195863233aa0c6c35f22a9061609f8cb682fb17bca30412f8bde196c4ec88370b1243ec3f9880903c2305430a82cf025d0586a3b929e82930b9c9d440f98a4a05f2063c65b018d03d64f181ef06be2a0a061c7fd255a1b3a044c359067500ae024808710321d9c3de802b0112030c07a8af30286281c25a40f5a96a00aa061c14901861a2c52440c3a67200ae0b08089005602e602493bf24150226044804916922d1c34585cb128100ae0a48a371482052404388190ece01240448647005603d405c80c30fbd03d63348089060603d4007866d0d320cc4a4f402b829219a4043881710320224015835109f20734295402b8ece191c05c92790fbe03e411f802b0a4206142e58abf039e2ab20c2c5cb1f5103e688580f905510586044814902c22af41f08aba82c30a4c9df8b44816736b412b40898022052432380890e7a0124043881901660a4c0b082051579058685f8493032902ce044873d217e021c40c8049030902260a48089066a08fc64c80871032191c3ef868f0d1638fc57940898292003c04388190ece022405c80b30681022604388190c8e16243ef8089174d02e634686270d162ed47d4830e8113191c0598087103202240b040b38cd255749bf80b3034202cc181937f0bc61afc9b684d10d261a5c95a845f01723cba059c3030e0e09dc9bf955d0166134c35f40b38bc6063411180b30776063c37c8036834306849d58697031a178c11e8222834355742f18fff044602cc44241858ba64d3c2498b4282c3188c3ef415f8bae172c5c6414982925144024920b010e20643de8049058e3a4c31284f127da30920a4d4510292022404388190092191c3ef920b09e20cfc6124149810e20643b38049004e02bc11f82bf01c3279c885934c81a70c0c48c40bd86de07da021c04306d9013e709812080874d4c02193430af236c2021c32f064653548a0402b8cda02bc0d8949a80333654038400f801e4d4c28084ff017a42fc336801906aa01240438db1103e179c01584e30bc63bd498a84c11e56053c67189a911fe2a72015cdb100320d5400793530a0213fc05e90bf0cda1b1419a8a9526163cac1c481e72ae2130480e80d305490066007804f017a01245d391bc801f0d5c07093530a0213fc02780bd0cda1b140078f2b21be082c07781a10cd24db416f85b50a4e38e403890e3230e2a54ab48c2f00c24bca007c6c500323c7405e8a93001e0e9c1ab80e126a60124280804f0342021c5d3881900861f9c6d18c55121900661ab80e11e620d5c05e8a93001e1394334802b0216006484240e189ca4cd2027cd87069e42fc33686c50cd21ae402493650606409c295815f04ee0df402792b88187030c53f85d114a1030e17e80c30ba22922061ca2514b2295c4ee8a5a817b194485f866d0d8a02f40a4835709ca42f418f80c3030a153c02494511c72446c260816701c209544d84149a17e19b4260814f017a08fc85f86510d8a07540b086a503b20124043866902924d4c76f881909da13242a587670c8a098c07882fb1c220c442478a6683b30dd402488c3135106b64d88a67027e2f1a0b0c16103b20dd40d641d98092053c672816103aa02f411f8e930b2a2dea0eac0bd047e19442718ef500920dd40d681d50b2a2df441c8b7e83ab01240ea91d715e507560248594835b01244c991d7135102f685f86510cda012405784e31dea42f42ef814f017a0f0426381ad27a63b7c38289a91326195c2e88d6c835b02f42a480af0cda00440d840bd8ca202bc27186c50bbe4d8433681ad217a3bd485f950b0ab618fc31c852d03b208e40ea86bb0d7208448a085b3089a007c2ff837701b202f41138e691469084605785df0ab614b432086c522c9075685f84c083a74dc48c541cf8cbe1b720d7d39d1621068e578910b1609067e1218378813b415c31688ac810b074c16280850e76027207cc621061a2342008c29301f200440d780ae83370c0c1b240f9839e00460cf80f9124219ac0cd81a30cda0cc400841cf833e03e4149819b010e20643de8049015e08fc71f8b832692514452940118cda00440e7419f8cd614b4139819b1bca1944181838b04923bc20cdc29301f208441b4802703aa1a3404388190ece442c0cd85df0a5a08fc2ad83a70f7a206c32387e30b96325483d8b9e8337))))) (q (q (q (ReplayFast.packedGroup 6 0xa400e86330c62163c2c980730c26193c328884900aa002434e869b1a1242240158a931c96116404fc40f1a7501ce3198631003a00a42c785e70012157c3288cb51a7e34a468a81d501fe54e40158747019a1ffc422846b022900a600e80090ca2193c2da900f196a34fc694860d1ae606841fc80731aee35940148651049e44d41418cc71c9a44b46bd40738c9e194480785b501fe1a7434f86930d3634bc03991bb007a0a3c4ff4073801234fc014c0731a29007600486510d3e193c34d8259005216d480792fb1a7e027c00e8d15056a422456c8ad70c1a167200ec0090ca21a7c34d822b0039027e3288283049e002469f8d15050a34ba014c13502460594091816f00e203ec09a8029013d01c6328864f07f216ecaa440298c9e194402a824f0abe060c2f385791ac2075468a8469005601c401f80cd087a37b40148e1e8307048431986310b1a106c3068d6e813f19440b780fb049e04d409181830af2027a0c1d549084e048204fc09f0abe194431986310c9e16342dd83f90c1a358c0ca8d5a82df04d4091857f0b1618346b940fb826a048c07d8165996a15e43068cb881f704d409180fb1ac215e43068d6281f704d4091855f00121a7c34d816f0af25524090842701f60af468a9533007e038c0b28d6482df04d42af86510c6618c4327858d0b760fe40b781831ab601040cac3e70f4e1bc407141838c1a04d20b7c0090d3e1a6c07d82bd2a66183468b8d67007e038c0b2d17b22cd04d6091855f001234fc651857f0af203fc69b8d41080605946618d31063234cc67782d303ba093436d81351a6905960048d3f02ca342420181210d3a194434f864f0d36028c15e8055211201c4231841b1a75059600486510c9e03ecabd82a7049e34d401c8cc305060aaa091c0090c26328c20681210b3218246a0858b0852048c0884135aa6634e2091c64f0ca24a8c3078009192203c419884c1009240445a58ef90491044600486131a6103ee030957a81ef166c12e40ef9a2a002469f86510d3e193c34d82bd198e01548448a93087a03da04fc0ef1952013464f401d91b2093a004c01d013e0024328864f2aca212465a409f8012044482a869d0d3603ec04f8e2c81f700740048651079203ea088c0092a7e00243278111098635aa088c0090242193c20284c31ab903ee00481210c9e130c6ab840b1ad503be020803f1a1d027e54f8458803b54fc004c009003a027c016809b1c124c0a03bcf57160100662108d48801300242cc82e30d3a18c434f86930c9e1a6c00c8077029e02b41bd8d89056227944e588bb135102b6088914480ef006400480ad00ee04441fc864f066245b48c18d511a9210546a280ff1b562f6c00040ad8c9e0dec0564077838601dc1bd8d4880ef193c1988d4880331a7434f80770032006e86689ac803301dc0778019193e03c467e801b0525006600480770c9e194400c908901e203ec00480770c9e048c2cc813517ba2f945e8893b0a4a2bca09ac64f16962d5c59e8141093616045b941238ca21a7c3278c7318c22fb49ce847918150066077864f00320cc40788651005601c407d8123019a19543288aef10222d12091c6510056033432a859902464fdc6e78567293a2b22091c337158d03ee55492a51a0632bc07d816d19ed006600c80f081df1a7434f954318ed0066077801880ef002403b814f0c9e048c4f28c97021e4e2c6714123829e1a7434d80f102b2325c087877f219a1c54231833480ef01dc078814f0d3a1a7c349869b0246333c158816d06323332091c16b02de065467f407781e201dc0a7864f026a048c2608d0302de338a09ac6310c6e0cb2091c0090d3a1a4c0a7851f082a146c9ba86510c9e1a6c0f69141003200c400f922b0662048c16c8485230a3cac085821b00e227940d841238ca218cc318864f1e5103ee34e869f1b962a5a077cca519fe1a7434f86930d3607340b781e90562048c17f401999fe1a7434f86930d3632940e6816f21da0ac2004c64f003244c40778008815b083cab94019801203bc00c80090092341409a8d530d3a194434f86930d360c640b390ed1a52007c6ca89ff059e41d468a8cb501f60c2a00cc00900560b8c34e86510d3e1a4c34d9125015a01240438d531a0a207c3708019029e27fc54e89cb026a07b46b886ab246100660248d050d3a1a7c00c948103d204d667c821101e100660248d05224a194400c8d950302059480b8d1519f2084406540ef80923532056c0eb01d218c431b80ac801318c431b80ef01d203ac8928009015b0decadb8326803733f434e869f02de088c66981e902ca0bfa004c0ef039e08e400486510c9e2d2c07892a30282403c892869d0c6e1a7c34981d92a0a02b4150814f044e060c12a87850eda1f0c5b48b570a7a006a056c6510c9e2d2c07892a302821a7434f8ccf199a199c671882d20921c544d684c1015a04d466f84470479076634e863503d207b426c41cf8c9e03c434e869f0d261a6c682821119f207a40b29481029e27944ff40ef8c9e08e432881e72112076407782f7040623040e782390d3a1a4c32783eb27c643cc95f42038c9e03c434e86510c6218dc34f86930d360dec6a692a3169605041589139064d079e32780f104721a74328869f0d261a6c13181d905ee079c1bd8d4d1a1a4a8c5a58d950405079e13181e703b3) (ReplayFast.packedGroup 6 0x664057823f010e20643b381a3217e01d4a684199847a13a40c583530bf641da034c02b00d20d4c181824707823ff412485df0ab6037c298819884930c0c8998344848f00443614069a552191c043881b0fc6175c5658adf22fe01a211ec0871032191c1028b5e80eb021c40b9021103e1b840248075205a17bc79d8ac880eb021c40f86e100922b7c03a8b7484772bb44238bc88473178c22f8a5d08b108de3c28a38845b00ac043881922a61622054d30b25bd01fe235835a804b00943a84033a13a048435186a1041e01fc054803284570eb40904223a0220bb417584e9041e0d5c08082ad038e0e6c2688296822f07c409e811683ef31cc0788bed190e051463041b7836e4194a0741b7852247a43968731210e1e3418981b706e5012e02594f6816f0c2415e80b71b2a2992092c5e309ce040205ec5730afa038a055c4bb024242fc05583ad167d02ae07884bb024242fc055862716b20d9c59f40ab815642fc5a640aba17e4c7457b4033817a02ac33f86c70066146c2739355217e0fe4833814f024a16ac8cb8f391b8904961fc9067024902ae363803326aa02aa092c14f232e272c4d4812504dd00ce1fc8033045a07dc8ee92e9045603c2019c3f9228200cc111422d8cfe0fe405e91dd25d20892115cdbb047610342038dc88157053c0ac80aa844f2b1c0a08ad082b30564ab54153848e109409041478bc6051a055c153081a02aa0a9c1531b51088e8ee80bc843f36e4078421da11a147a0aec6a12645034e8858785047e0572014c68b0051002600480d28437002414f421180120a72105c0090989080e00492ce83db002429b41e7801208da0f0c00904f907760048e2283b3002484141d7801221420eac0091de9073e0048a16839b00246c741c380120c720d8c0090e91068600486d4832b00247a941838012468a0b7c00904f105960048dd482c7002417741358012479a091c0091c89047600494ce822b002471741118012498a080c00920d103fe004936081f700241d040ef80121a9a071c0090c8903461408a7b02822982062c3151b19027e6f78f5102da3c32049c041009a370a042d4ad168901fe0049083041e024a039c5a1024101c61d384aa80a70ec4090403d8b623c1a01ccf271d2900a62e5809c803b0024080401b867e1f6200cc7650ece40843c3860b0d5d002600c801b003219443278029003a4f8c8078019001235cc3068d3e803b0074210953e8053007432784170985006e0048d6f0c1a34ea00cc01d0ca21a7c34d801900a6093c915822d2599006600d8019003a002434e86510d3e193c34d8029083a433415e84632112287411e40298032007400486510d3e193c34d8d132112433415e401b8036006400e80090d3a194434f864f0d3614349b580a9057a27940a781b08037311400e40198032007400d810d00121a74328869f0c9e1a6c14c90cd0e2a0cc42318a92803700ac2f3802909da00e402488450036272a01cc039003a1a7434f869b0a1a02a40a38334807300f400d8038807b0074210803d0036053a01ec0090d261a6c34e869f19ae184c4ff40298052006e00e869d0d3e006a014c0290c9e130401e405d9686268c576403d805200ac2f38009007234ec6818d69020a11ac7138b4315da0b6c0a1888d157202148114039829e338a014c69d0d26146a00cc01d0ca200640908029080e10046a195191a8900a600c86510c9e031200cc01d022200646a6401d803a0024328864f0052157c02e8071194634b468d80ff1d564354373803907f2218c2dd8d3e80730024328920900fe342401c803d1b2a054466b407180ba00a400e807100e6002407f869b0d3e194412788d9043a00841418d950abe1a74349861301a2027c1b580e300fe00f40a88cd513fe0ca425e857719c1038e37386ef21aa1d8ca9b82e90582346204fc0d10c9e1a6c004869f0ca2093c46c821d004236542af809f0dce4354a9b833100010346328864f07f216ec8df409f80fe00f40a8956c80e7017434d80090d3e1944038824f11b2087415c864f0052157c00e8ca10c261834a9b8cb519721d342dd85770f4e0fe4071405d80e644d4116922b00c200e4328824f050600a400e864f00ba027c6498ca90c26183490a8447196a32e410f85771955027e2af86130c1a027c6ac8d231ab612f42bb8d54813f157c0b186e70dd21e7437a83e7242a331c6658577198901760048ca3198634d402e816280e700a400e80090ca218cc318864f00e2328c6848d1b01de164c0398d3f0506212443180d10a7a027c69a40ef801201c4684801d1a36328c07f864f0052157c32885bb07f212ba038c64f003a00a42af80090ca21a7c34d811500e23284309860d2a7232d465c874d0b7603ec2bb87a707f20af4071ccab1cb60f9c65640718052193c00e81150abe0024328869f0d3603fc03886130c1a34a469585bb01f615dc1fc82bd1a4a4824373879d22ce0f9c69395331a4501c6014864f022a00fc2af86512a721d1486a86f50dce038c1fc886300e216ec0778163153e356208ac55f003a327c68384bd0c2618346888d150aee345a07dc0290abe194432785bb07f2007400480fb1946342468d80ff095d03ee2cc855f0c1a03ec64f8d071a2e12f42bb8d1081f70414328864f211200ac06687ff108a0b1423581e1023a328401f81d680e7)) (q (ReplayFast.packedGroup 6 0x425484c4083828606da007d0bf001e03c4041809928a2021c05c82a68133076404c80f101060adc42f40998186177c07880830282026405f84e3014102fe0a7821705ba130474d40a18d8a03fa04cc00f054e03c404180c301720ae4050809881070aa4007c0f10c9a030c85f800f01062d0c05f9451004e42f412a827916221a342eb81f9291902fe85f80830186003c2ef84c10582053c169820d1d36085c1bb86c509c603ba041c0f1028200a4057400f81e2003c04185d30289020e85f84c101e219a45a185d301060b040a782d301be339474d80bf1726085a041c5d30186514412a868d258e3d5c5558137047e0c44880808304f1030e0e5848f018503461768c8c818f0d5c27280ee818742fc14740a189c60752039cdd71dfe05ac7514037879241541ca8238802f0ca418f8e0280130d4411a93c1014219ac0398037262e005c268800880e708d4a28830106a250bc03940a1846a4d9413a84cd057e13d4a2882c1029e04042608ee0806f02c49b2827727820d44a1780a104a60a2c099849d006d028611f82230306092c15b82c1057a41aa039c0b100e6138405080af000e4d9413582810bd6003c2e187fd04b20382039c3030306034405782230b9601cc061800f0bd602c49f084728187178484d90b3074e085414b80f3168501ce05780b106d60d4414182e90a520d2c061800f018e0d442cc8073285a4e5c613818f068d031e2f080af0b9617ac326861505c60ad413582d881870ba4294834b0b9617ac19980c301ee1fa43f980c70bea4f5430a82c32a7a40343b040d18306088c32680af057a172c3f187bf01a109663df81a3a146068a068c25904ba034485140b1850202c400780af056e0af418182aa869720243fd8284855714943248351101e1fdc14240b18306088c14e80af057a03841a2864d0fbe20a43f787e3210e20243f8830306a2050c965911301e6552ca0f862b0c4208fc02683a7050a426c9cb826f05560ba415f85991b8215b46de838f01610d162e580ae868309ac41e433b89da136a188c24303050b6617482d9015d0bce11e814304a90b6e61780e285b30afc72742a584922bb462582a485af0b9c80442cf84460682165c65d034509f62478b428447062c9bf41eba99213620ecc68b015d04be83d81a2820304bc2f084e1020104be097812505d2003c003818305b61daa097c00f059e403c0ec90bf04fa0a0c32482e906d60a04344812e83b3001c00782e90a460b3c807800f03424ca40c141c582ee136a085ce051fc20c947f440d18492050c116409f81a203c2003c1590d9613a4107851b026e1b2c913800702163c72003c137244e0984866832f0446083c365835707120bcc09b84e9038a07ac8b881d906220b6416b9227000e2ca46e580f11c42130c165866b013d0b2e1ab8389000e03c419686410b2e027e15f8183013e050416543118cd244320fbcd79062207da19bc26b27e90cd61fc83b686630fe41da412187f60482194c40102410c961ff8120863f100c090431d8812048218cc40d02410c462028120861b101c090430b87b60482044c4eb0111074e9da81d28613019c8a34301895a267217fc5d319910bee0a78cdc84bf00fc12f42ef8c921502105c30704150a2e296866b00910a260a4835f0c2e188419c4285a55a3bf20fbc1f7051239bc1428e7885130a2c14442ed8b4a04820ffcb5315a62d440ff8aea85372bb45808c511ead0a1e14d812083ef3dc473382871ef106de0fa81b6801f003c0fb4099801e02620c8c00f03210b5600782d4824f003c09342dd801e0b72175c00f17090ba60078b6e85bf003c6af42db801e5002169c00f14350b3e0078c468597003c63242c7801e3b92162c00f05950b0600789e4857f003c18042bd801e515a15cc00f17510ade0078c868563003c44942ad801e23b2155c00f13150aa60078c56854f003c60242a5801e2f9214fc00f17e90a760078a4a8533003c54c4297801e2ada149c00f14bd0a460078bbc851f003c5b04281801e2dda13ec00f11a509e60078b9a84e7003c5d5426f801e307a131c00f181d09760078c7884b3003c6354255801e3002126c00f123509260078bf2848f003c545423d801e2a0211bc00f161108b60078ac48397003c59e41c7801e2e820d1c00f16ad06860078adc8333003c53a4183801e2bd209dc00f163903d60078aae81c3003c5a540df801e2a8a069c7e31052421c88080d28173050496340af801e2dca043c00f056d01d62ef83bf01bd012618180e280574dac82181ca8023139c0d0400f801e00ac8a98b750b963a42007c00f00920f445a4400fa4d2206c323800f10ea2762007d26910321a2400793bf13ce4fc2007c011001e009c93488190c8e01d2007c00f1d4a175c09d8ad280d308dc51b400f801e021c40c864700d201d61028a4880d302e404388190c8e08145a44011810e20641168647040a2d9a007c08710321dcc3b38049045a19b411e84e900222bbc0078b1700aa0d6485f8b6b01ea17e2007c22d002208f4024800f06ae1b2c1078b6b0c3e2d9a008c23d010e206c3238011001e088c8a98f22802308f4274801106b2178401380af049601a418181110316231c1a58511226a071a034c01106b208f427485e103064aa401380af047e021c40c87671036191c07087e28023004411e8069015e) (ReplayFast.packedGroup 6 0x20401980e7191e001c00893450b32010c08980e100a6031c2a38a35148a049451f40e18012323c003811300222cc40708125168503860048081029e491c019824f295a3a8a063c03300a605fc17f8b0a802300249238043010200cc5238b6b168a1a240a180c716b62d440789037273a172464c80111605031e00480330102491c5238b450286010c5b586890a0a0a345a88ba7206d023e0478b42800f001c04090f70065010e0218008810300240218009046a0202012c0ff0bde0092040c00906ae00cc32686c90322031c078818f0102123c5fb813b02be317c5fe40818012020410780c7032203c40c78689268616641ab80330c9a1b242478b310276325462f8185191e16c40ff40c781e200cc0638c03028200a460640c7801206441ab86c9018e0384472848f167d031e004868d268616640198187001200cc346864d0d9205043c280c7210e54a2070c00900661b245a280e101710646040820f00662d0c58082fd032228a49e68c6e8323020410780f1001200cc5a1864d0d9205043c280c7210e17244ec418f80121a2401986c90282038404e4187833e123c5ce813b1879061601980b902f308545a1416b80662d14581939d16a1052e2478c2081cf08d4004408180121b241ab83868067052c0048033030a2f1c0b580811362039c576817917a642846478186830b002404080e70307123c576417980120d74040416b801202040738aed0066123c5e4408180120cbc0048081029e427425f800702d63afc01994f482d70024040814f213a12fc00380330792491c57890af15d604ce1858ec08103002484e84bf02960982019c009213a04cc0b584bf00120d5c019808082d7002457581331362039c576813b15e605ac5be8179170217a4850835d170d05e610c800882d700240738aed15d604cc3c08dcd15e605ac102883b284605e20b5c009026651445798e3502d608645d9416b801209b42f5816a82770024364816482670024099813b07da00244d880e715da2f845eb8a6f030a05e61ae8bee8277002409d813313c22bba09dc13b042a0494576413b95d2002484e813b217e12fa09dc64b15ee2bc45758ac70bae1a2424d8bcd115a001c5764133826604ec51b800901ce2bb44d88aeb030a05ae1ae8af682970cbc004413b801204cc534832f00122f544d880e715da323c5ec813b1cca2f7a09dc35d001104ce176813300a62ba2099c009213a12fc0038af31b461fb43e184a915d104be6cd831f1d81049e08e88c480bf017c402410185da2bba07fc1b315d903d607a8319061a0ca470740f581ea38540908e1a81eb0c7418f9000802f005c6fe801706323f9a069c00901a61b2411a8b01258e03862e480c681a730440698b01258e0d7c0bd814b1745034e1a983030c961a24069880f20ae1fdc315828518f9034e2e58c7c81a331f40a1802881872d0c0a0802916bd02fe0148c7c81630474a6b40af8012198c2d5868322ee253a050c00b059a2dc204ccb11033a08ba041c1a7042d01e611f85cb20d50166074909e804b19743dd90a2801f203c3f187eb0f7e01e2004c1830142002404182f3001e0162004c02500120764057864d068a4a0c04c40af81c202bc345808302f21f0c16081a28143020c1a282c1258d0266041827905d6428c0e34095845641ea041d451068a0384069823680b30b1c1a282d4804b00940c1405580a60342012c00f02760d14050802501c201540c1864b015e1a2c348877b0ede081441d8083012a17ac02c4095aa3e098a02cc64b0d161a443b781430626203c3fb8733012a0d7c1b0824d259603ccaa5941f107a18ac02685c1071e1b5c02c87270ea64adc310925d1bce43ea04ac64b106e18849654083815e08b411e819105320d7ca7b86e50d6605dc271842d0675015605780550bd60a0202ac0a1053a038432580af0162081440483450d16015441587c3058a185404a8599004a020c0e540558162015204ac30d025d020e05880a1015e1a2c1a28e17104e08fc8898098804b038405780c3004a0d14050823d0d160a9c49c80f0804b04ec1a280a1017e192c057868b0162081441d8025252e197449581c6804b04ec0578345014202fc2f5864b13b21efc84380c306c60d840c180b1087a1a2c0508345012a05dc012849b024e3b3407a40258d160d14050928f0fee192c1028787004a020c248848712ba02940a181410562096a052c4a7061e18ac222402581421a2c1a282ad05260b7c766906b094e552ca0f883d014a4adc1d48024812b02840588345012a0b7c1a093f4812b1a2c32582e7066e0252061c345014202fc32589d9210e030c123951f0521030e057820510760d7c1659296817f02bc345822d012e1dbc05f82632a3e060a05fc26f0c9602c413982e7014e1ebc1358303069a09240bb8ecc814302840618281017e02ba07bc35f0d121a440c6876f0ef6203205fd05301ee02fc0508345039617ac34484e52186408488087ef01fe0d7c71e88370d6610b431084ed038a53ca07fc2cf046d03de05f82cf068a2c4414f829101a702e407840bf827651440c183450d120b9c219835f046d028682980d3068a02fc0508182817f02bc06980bf02760a040d080df8bd60a22069d451046d02fe007818281431a34069409995da414c1a2819903ea0a92041c85f010603d4001822c810f))) (q (q (ReplayFast.packedGroup 6 0x13bc5768b43144603fc06880d3156101060208a2f18fe067c5a28bef010e4e32020c1d9008200965a18025144501060ec810f05363f941ef83dd00da00ac14f8421083638047ee804128d217bc24788411fee0cd43ee82790f263ef47ea82290a110a7e0ec810f05363f947fa856109ea3fda14dc02b1b9a10544c6840f06163fd47f58fdd0d2a1a5c21f84591892310c3078bcc83b32d4c5f58c7b03b2321451587db18b903ae14f91ee81d303a40758602851b13d43258c631a9d0a1e3088bce80d701ac74b40bb838e093c62882df1eed02de1ac85e3017602da06ac2bd01aa376c1cb897c84df29dc1274249a19a0a84160401b80364262109c24f01960b747bb41af841a06ba104c14f041a05640d7c1911d2d05e602985d3107d043e25f802a818f143472b80c71b35043656c82e7038903ce2f78208808b07e4116402b81e600aca5c82130492072c11a81af059e0114087904326d60aea022c10d1eda05e2015c2130492072c2bb8fe300560a34087810c8057084c12485771fc615e40008235035e1a6434a81cb0b320b142af8fbb021a352c6a3936b005639fc0228f80842709bc1438fef21d6016410f821329710a1e137828716a6039c2778b5c850f09bc27a8ff304de0b3202ac5d300a9087e02c928c82f33f6c18e8dfe82a308ac13e410d863e37fa071c23709c2145a06dcaf31f9a2c1a016c02d0042022a018c64b0c9a050a016c0210062054401680d702ce087a01acba3053500b601a80db07de0434016828703b600b608682db02a6558c010802d00623cd4a2283a7006a04f461780e3093208340138cb102f22b6c98042db821a054cab1854d004200b40188f35288a042411b905109ce145c01a802d0042133c09e82da848708dc18740bd862a02f210dcb3704862b3a02fd2e92a4a086c02f430fa9de145a058c7a50a9202c2150c6970d320a8204cc3090195001e00380988233001c08c400994da0022054c00701510876003821c815702ac004430b923a0022184c0071511074e00381d282c30584004430186860022035c00700d50bde1a4800885e70dfc00442c985920022178c0071fa101f603e800885d7001c9da42e9800e46b2172c0071d5907ee0fd800885bf001ca2d41f3800e07ca0c4c1890011004e00380128237001c08d42dd800e3c5202bc00700ad041e08380088577001c15d42d9800e3c9216ac0071f4d0b4e0038c5a859f001c50442cb800e3c22163c00722490b1634380088583001c4d042bf800e3aca15ec00723f90ae600383f4856f396400442b58d060022158c00713bd0ab60038c3a8557001ca6342a9800e4c32153c00713f10a960039242853f001c4d2429d800e3f1a14cc00711650a5e730800885273b9c0044291800e1d02147c00722fd0a3600391828513001c9f94285800e2c52140c0071ee509e6003895884ef29cc0044275800e258a139c00712cd09be822800884db22f4004426b800e4dc2131d4d50011098600394ca84bb534c004425b8a16002212cd2e5001109560038c1c84a7001c88f424da0fa0022125cd91001109268278008848f12ec004423d8d02002211dc67b001108e63608008846f1b1c00442358cc60022117c007162d08b60038b108447001c5874219800e2ee210bc0071475084e00382f6841f001c109420d800e085a102c00713f507fe0038bbe83eb001c58d41d9800e30620eac5ab0011072e2d78008838f001c17841c5800e2c620dbc5b1001106ce33f8008835f1a1400441a7800e2de20d1c0071595068600389ce833f001c60d419d8cfa00220ccc00715f103f600381af15c500fe07e803f05ca3ac20c8c0072acd063e42f80f0815b001c0564187806629020c2c00718cd05ce0038b128107001c041416ba7e220220aac00715c5050e0198a68827b1994004413b801200c413494d4825f0d642729480805700ac127412588ae058a07dd4d70f4a002433c8549023903ce7c28008814f2bdc0798143014d03ce5ac8af701f62dac2e980f28243001c12780cd02aa0bc46854117800e093c066815505e23dea07dca4d15ee03ec59f802715be175c07940fb95ee1754079c14501e1039e57b80f1169a0504053c02916e902062ec83b301e501e60038bb904762eb2038c31501f5010e82a83ef073e135a01ec5cb169100ce003800915d2053c01e8b43042e0264078813d0066334474b8e9b091e19fc25f8b451662209c03c8b48807b03c400390bf029e2ba43268b1103e204f401e8b4d00861a2445285d515fe501c01c811715a1010e0048007027a2c440f890bf0d8e2cc45a680430d1222945a2817315fe0074568403d8012001c57490bf0d8e199401e88bd294e12ec0408b3109ce522472384ed043a490c184810d168a2d345a3807102a50206003813d162207c432685d5258e501c0d280a7169a2bfc56886890071010e0038009027a2c4485f86c703f62d3481e8aff003a0bc48d68eb51d6e366433f83191d7100ce00385d3162207d43248cd114fa0cf48438ae901e22b443c2803915fd008e13586cf1691001e004832f0102056400480f10086020417d814f000e4d0c019802301c3366c033812e8067002411a803307da05ac2e9809d258e2bfa033c067018f0c7475f4023aa1a02340458ebf01b6008c09083f11d8100462eb809c800f002464782150012) (ReplayFast.packedGroup 6 0x2bbc81e8b03003a326401c4011829e056400b80f10506071c1738cd9030e006c0088a368037175c0f893f12915005e0788001002e08340a78159045a05541418285042e3a6c0d9801b02e64e3409887c5047e0a24399882726ce088a00dc4bf1d35005e1168155217e085c05386890bae3be200ad45f04b5004e734828e801700040a981b301e9001e0db8e5280030004126800703960bda003c001217e043a000c001056e1664015824701e2039c003801f0b6e002c0ac8293038e00540a08b47045a2b4417485ef002500565788155158e17bc1738013a9b22352005c0010056091c0738007003e0adc2db8013002a03ec97483f309ea002c0854015838e0adc01582471b363ad4033810d02660bc2009c001056e00ac12382370402053c07040078d1203c411b82b5000e004c00a8b4515de48449ec4015846e0ad4003802b048e00545748113166209bc06a81c705d252b47bb40158d1208dc15a800700260adc2cc802b048e126c029801527d62b9c0b29451158e2b840728af2802b00ac123805301e20adc2cc8141094e1f043e287eb0ede04aa009d041005603c415b8599048e08dc5a08b5115d605042e98053001e151c599816515a5001e34480f1030e001c5a88aeb1f06290a003c02b02b2053c12382b7018e3a8c0c38689208203c42cc82370936001c2e98053001e24e42538a3f0a8a1f1400e876f00d1001e0ac81870d1203c411b8a47045e2bbc190903d19322e9c00e8b028003082408780f10002004c0e5813d002e372c1938d7f07d6001c00a830b0d3208cc138832304ce0a041f48c2f0036008416385030272171412286ab01cd008618586990d2e45bc09e8021042606fc21a4021816a077200dc2d5010603c40df8998802f00040e5830b0d321a5c00b801b03ca0ab200dc02b0002072c1858017030a1a5c13884d8802f1a6434b813d2902021c183832680270004009869906b20c2c15a81cb042a02ea009c01704c60c8c0098001005644ec25f81cb010e0c2a00bc0130002001c09e857904ca162c2c1830b002e109c10586971d0e535ca40913b1d1e098413884de80270004003801303c607a40c083230af2162c00b8025084d004e000813d002615bc2bc81d70645004e000801b04ca004a00dc13d0646033c0eb401386161a5c0008007003604f4133858b0b06005c213820b002a059ca6b827100263a3c26b90eb090a0372009c2710d2e001c09e806100b6004c172816f0426001403988b7159203341af8288803704f411940078002001c010936b005642ec622935b023e281400d8ebf02a2085459a4021839609241854007800200ac01080150396107410682fb0076174c01f800703e609d4022804d013a0504001404d80ba0272022c173057e09cc553403f8f2a1dfc17c403b829e083407540218002008410a8aed16c62d0c3448055011e02fa010c2f30e5202ba00dc0ff178205040a54001827a006c29c805900d6000454a930b1b2a316488d864302460892000c0592a0201ac022813d021e00ac00d806d084210540008d011eb6371c7a68f5d012614fc078838d1bd201ec7458193023a483473184471bc61bdc87887971cea40dc19840018056043c00d813d008a0164035806d084210542cc95010c9200ec6d98cf31e323c5c77f80210a7e03c403d8e8b0326476c08e920d154a3944000844704be00fc2b4880a8077043c00d804500b201ac07881d1005604f40368103084210546db85992a0219240b68e8b272200ec6538dfd23b6047402680210a7e11a49068283154a360400084470e860b0c168880a80db0c2c82e82f901e205b40b4806d04920a840d7406d9bf6380a035c13d05d601641918269060a0c9a02cc06b00b204ec8a0406b9b9601ac045806d003614e4a628167025e0b1c05d810d2329021e34b8699152e021a045c06b00560614096406d9b9604f400d853900da022c0f281ec811713d4035813703820b348668f63052a3812043c697134d01b603682cd010e0b2c89c8ec6810f3a5c7b180e921d901b600d85d30c92039c2f7806d15da26c40fc8173214208b2036c68918ea01b404e8b4280db17bc28390fa80d7006c0a7820d05f6174c0358e97000e02740f9406b829e01ac10689cb1e7240bc02e800702b609ca022c10f0056006c1d3841b06161a5c34c8045226e0a9c17d8e8300d70834382806a808b09c4087802b083a0114175806d060e0092036c13d064d011609e81e706450096a6b8224804314e41848bca803f023404580d901ae008400f82692875006e00d802501ce31d4022806d051a13bc344946b0c220bd2036c22d214217ac12a4045851a13bc0228c631432172c87d40458006172c0ad8a3080372bb400d80c31451006e012801b005612fc5a181b706161a5427a80f3031201142ae8555019e4bdc0df404595da19341d3907b0f7e183c4ec40258036009450f8aed168603fc0148c6c804b039c078802b097e31d45a98173027a07e402280250bde52a480c8bfc808b31d45a981730bde52a45d884f51ec60106a28820c804b05cc0fc81b70d12217c0a0833f0e3605c447481572a02394a00dc01b1442314c5f08141005231c200dc041005607642768185043e00945178c7f033e2d1400d8bee804b0094a3485ef10763d8c3de82b1008a056c50a4045a71a0112020c04101ce)) (q (ReplayFast.packedGroup 6 0x2b400681d521ae47447d0401f800a083200dc5cb246d004e0198a56801b000400181cb03aa08ec0d98599041a0044004801d022e061c56b800780a60bfa002c0010006072c0ea80051f4608ec0b281b9188a06cc11a80b1000e44ec0094007838e0b7401c40058002000c0d981cb188a054c275905508b606d40008003039606cc6228153000e070c00240078002000c0e5823b036647741f7851704d5001600980f08007001410684e5000a000c135820d000e07bc01b86a306a606ac0dd800d0036007c2588ba70c7e14cc0f5845f1b9a4bc4a508034803f0014175800904d6180200dc0010012001400f820d006e0d4c4c082ab05d6000c351800704d608d400d8031065a180486e403184d608340f781d32476429c35e803101e1006e000803b000a007c106803713020aac00181bb06a6001c127826b03de099491d83ef174e105c00d80628077000411a8071007500de000801f033a00dc077403b8a66007c00282350b260fa425f40378b9200dc001800701e207bc018c00901ce1a246e687df0f0e00c41b88a4f29da217c5704025804a068a01bc0050081006e6e6800d006a4b1427694c4802b08b41749412801b002434481208007001410694510002007c002820d033a0594002800304fa2cc2001c005000e083416a8dcd06b2000c0058183091e2c040bd803b001a08fc0de815c8017002407340038012039c64c86891052408403c809d028228440018a0e800b001c00f8235217e09b42878513188a002c82a8005006e468426d811b002a485c00d80ab046a09b482a84db1b96135c24e941b01e21c8c11887c905da2cda00dc2a9007d005600f823504da143c289800b20aa136c18181b103160a72002c001003e08d4136800b20aa31142898007033a07bc127801500be558c7d1923b072a45840e3913b01da0a74230805b04f6006c0bb800528a2010a002c00501e1010e127804b00860a2402a832a808742fc012c0e701e201245634015803e08d4136800b20aa144c287800709b6078c08d845b002a484c0d585e504b90056136830303620a742f283008017000400f819d000e08d41368c45001601440128fa3227600540cd81e0802b000411a801f04da3114003819d0016014401281c700be03141018043026a016c00a822701e101560d381410341012e11682e9009a2df40258b8880a3000411a826d003e0674622800b00be001c0628203008604d402d83c903b6144c14880111326073c51382530565010e021832906323682021cda9063e3b6201fc03f061a0c74706403f9c0e0c647fd402582ca0f2200dc6a300a2072200ac1f700c9003605c80f70409001e00f800d04d614b40048015000e103c1c04007801a14b400a8007001209ac01f81ef267e156454685c90d421a8c11f90ad230e3bdca2892a901e200ec21d88c522764aec0d48231003608b443382188037009432588670036504a012c2e9187a2fdc6188c36802b007c25f800d800200fc296801f033a08d40f784e904da081c62289d5002a0d4c006828b29f60e7ca0e40158002067411a84e904da275485f8015046a09b485f852d01ce00940788049038e075c093804280932b240cb8ad0808725741738789029a1c7402181411692037c57f4043863205d200ad2a913ce2ba4325882b0f862bac24d907b002a08ac2ef8ae6807f14b400f8235041a0a7485f826d0a1e144c0218380807701dc576401f846a08f411b826b05d60b5412586010799005e01380b6802700240ea81cb002e004c00880e7030e2b5c3448054802700ec00f81d5002e093c0e38009027a190c705832d007e02cc009403f80020d4c006403b8002007c00b81d5049e071c0e58009027a02f4705832d06060a3c0f08e68803f00040ea823b002e00ec12781c7039604f404d811b007e0174561816304a21724005857f0aee095c08a8049032a09fc0ef82e113a6085400f405d8002042411d820d041e139c79e403f82120494157403b839607541e48067002e071c0e581d500b1005e00081cb0476075400b803f053a04f41e4800b0076017202cc3c900b101760c38e0b008a369418e8ed0802f00240b2820d015a00747058187008a3adc073805d06be005c51c405d82aa085c0cc82d302fd011600489cb013e04fc1af8118807f000409e803f008a0c0c05e832c808b072c0ea83c900ce00fc141805d00c201142b8800a80cf072c2bb800a80c302f40004045a7ae4e24022405d879204f414c8f2d065a0c148b180598e463f22022c1cb008a3b6c0898b3a808b157c022404d80122d32022cdeb1142204c6f0403f80020d6401f84e9008a072411d84d10a2d0116000803f06b209740ea823b0152084405a82a310f60c6a01fc1d505aa02dc0e5804e80770c0c0d8403981960a5a018c155045a0a24433402b891e0862012c0f1033203f40b94009a17e00245af85cb003d002600485cb169200945794009a08203c40158025045a2d2434580088057410407891d300120552012c0f1047204f419f81412126008601481f4803f03c45768b4f028a2d0a00dc2e7158d005e85f80330036005c344868d0c4e301c9e68bb6802f00c4019801703e242fc2e9809101ce1ccc0c681a515c2028c0408221245e2bf200dc031003600e485f9152802f42fc6448016803708dc00e8c98802f0b6485f823701ce) (q (ReplayFast.packedGroup 6 0x240008ac715d216640018aef000a072c00340058d522bc4002801906a20b22002c5ef0cb6174c820883680071aa40048016800300240008013000a16641418057038e003400780e700063d5404c80e70d12015c2eb81552082001408384e90021003e02b8155208200142cc800e801b015c0aa9041000a166400680e7001f34f40b0400d83aa2bc42eb815515d21664344816b02f90026009800d0012039c00780150036075400e822d030e2b445a394190cb617bc0a48afe803b003c56d80248037004c0008009001e006c0788ba7003a007c5a2401da95a014c110401b81ce1a2407881b7174e006c42f94ac80372e9c00d4015801e002407380f120820004009801d039606dc042800104361af434480130b32050401085ef17fe0b64405400f801e005400ec03101e2050401a40158012039c0098005004607540138159029e00540e285ef09ea3b8200ac0f1001e008c0138187029e0564000823f00ea004c0ea800901ce1a2400680050052172c19f8787005a005427381fb003a090c6d28ed5064a036a014c023004e00940c3402380261664908802500462d12012c0f1003f0504012400f8012039c0788001002616640e581b724220284007801b003e008e00480e7030e03245a4401f8012039c3448013036e48440c7401b8d12217c5a2400fa082166400480e70d12006c078801f0506008432d800f04462cdc4578b3b04821a24963880b106e43ec41e810506c601fa007c00f251e025c3f1905716ce1fdc3b787bf0c5a0292010cb65001e2ce200fc14100372cc45a280f9169100562e58b5e80030024000400382aa07bc00188d50bde2bc2000c0e70002004c2cc801b05d2410400a8b488037039c34480010c9603c400f801b0d7a219c56380e70d120044495801906a60c0c16b401f82aa068c0a085d720d5006e009800101ce03c400d8ac711f62b4a00dc64b0d1200142cc80110bae24ac173929f09d61f7c35581070fb242644338aec80030004344800a8003004c2cc800115d2002400b8aef05de416c57881cb00a5005e073904100260754578865b0bde279c0db800521f613b410a80e315d9000600080f100261664908854310ce2d12000c013036e07542f080170526061c00280f102b200040a78f411b4a0c9415c8ed4802f004c0db8017004e013a00bc013000a05640c8814f041a3a6a00ac6890bd601ba009c0f10026002400b8141002a00dc5689451045a193457f8a4f05fa0ce45a44015827a00541368013002e050409b801f0036061a00fc13d0065006e013826f057900560098017028208b407f81f90036193400a801f0d1208b45a285d3155606343f78aff0606008c383401f802a004c00b814101fe0564013848f166100560098017028208b407f81f900361a243268c950029006e00b80130282013200cc0e72986055200bc0130012006457680171396050c0f9813f018229aa00bc00900322bb400b822d28a2008200bc009002e0064576801f0052006c0ff40298012005c00f800b00322bb40fc80c0803f2f9c0b9835f28a22ec200cc00b002e004c00f813d04da04040ac815506be2b8400c9416803f04f41368237002e004c09b801f022600a40a18037035a00740224029aa1a3114866811f15cd007e0aa813d04da002c00b801306be007c0018113005600a4570402b846e00dc04f801d0359007e005801706be004c09b8dbb1b96007c015803726fe027a015d43515c100a61a982c8802f0024009802915da005c4e58143027e00bc53540178012004c014801701ce2bb4015822d02e600be8878169253900ae34481f9253a2dfc495864b17a9005e00480e700522bb40158b9505aa005a015c48f00561ac45e440298052002401780e6806f00444c9402f8d12410473981548053002c5758ae915e6197494b801310761ef4014813d04da02545734029846e05940ac402197be2ebc0fe8bd480370f0c850401380262ba400480e70d12004c575849b13ce22b200cc5e1046e138408840138026008411640138032004c01780290032004c01780470036172c636401b8b9204a49ce823f16020d441648277003500a60a28b4e803300a400c801300161a240088ad3146a2b6c49c40298032004c01280290b92175c5cf8301273a057a00cc2370026002c00c84e906b200dc2f181cd0112009c893826d02f200a460440378032004c01b939d028a4d342e48300806f004c47480248033004c00c802916a9006611b801300161a2432e813d04da00d427381cf00323be481e85cb160d00d643a80248033053c0e7814700d228e4452835f03de006461440138016004c01a8ad115fe42448d94035805e2d0c09e826d006a178c0184035805e2d0c0c384e906b20962009c02f168604f40098237003a00ce136803182262cc2009c303027a502c0088012805f002c017800b0d120cfc3c3802c805f193434481f9005e00f43ef402f8fb214242778b40805b0a1c42f402599760272000c07d0001007e18b8000801b08ec000400583660002001c001000606cc0e58c4503aa00141e4806700b2000400181cb188a00140ea83c900ce00340d9900702a615fc7cd855f05c6071c81f92d705064e240179002801b000c0ea81cb0e46001600f90bf000a00340f78011004a000400181b30396001400f84e704760a94016821d0522) (ReplayFast.packedGroup 0 0xb0026)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32329 : (runProg 6 (evenMask 217) (s32329,get4 s32329 0) p32329).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1.H3 := by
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
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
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
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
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
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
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
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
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
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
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
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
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
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1034 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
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
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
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
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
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
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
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
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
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
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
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
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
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
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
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
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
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
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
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
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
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
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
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
  have Z2401 := (m.sepC 46 (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2530 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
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
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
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
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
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
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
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
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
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
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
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
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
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
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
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
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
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
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3907 := (m.poolC true [21] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3979 := (m.poolC true [11, 19] [4] 0 0 (by decide))
  have Z3980 := (m.poolC true [11, 19] [4] 0 1 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4007 := (m.poolC true [11, 37] [4] 0 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4051 := (m.poolC true [13, 19] [4] 0 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4093 := (m.poolC true [13, 47] [2] 0 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4113 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4118 := (m.poolC true [13, 62] [2] 1 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4135 := (m.poolC true [19, 28] [4] 0 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4143 := (m.poolC true [19, 35] [4] 0 0 (by decide))
  have Z4145 := (m.poolC true [19, 37] [2] 0 0 (by decide))
  have Z4147 := (m.poolC true [19, 37] [4] 0 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4152 := (m.poolC true [19, 41] [4] 0 1 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4156 := (m.poolC true [19, 42] [4] 0 1 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4165 := (m.poolC true [19, 49] [2] 0 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4174 := (m.poolC true [19, 52] [2] 1 0 (by decide))
  have Z4175 := (m.poolC true [19, 52] [4] 0 0 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4181 := (m.poolC true [19, 59] [2] 0 0 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4186 := (m.poolC true [19, 62] [2] 1 0 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4245 := (m.poolC true [21, 59] [2] 0 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [2] 1 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4413 := (m.poolC true [28, 59] [2] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4519 := (m.poolC true [37, 42] [4] 0 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4665 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4678 := (m.poolC true [49, 52] [2] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [2] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4729 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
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
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5911 := (m.poolC false [23] [57, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5957 := (m.poolC false [3, 9] [57] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [60] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 27] [60] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6015 := (m.poolC false [3, 43] [60] 0 0 (by decide))
  have Z6021 := (m.poolC false [3, 51] [57] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 51] [60] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 51] [60] 0 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6111 := (m.poolC false [9, 15] [60] 0 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6127 := (m.poolC false [9, 23] [60] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 27] [60] 0 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6155 := (m.poolC false [9, 43] [60] 0 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6195 := (m.poolC false [10, 27] [60] 0 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6269 := (m.poolC false [12, 36] [57] 0 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6311 := (m.poolC false [15, 27] [60] 0 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6359 := (m.poolC false [17, 23] [60] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 20] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6519 := (m.poolC false [23, 43] [60] 0 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6553 := (m.poolC false [27, 43] [57] 0 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6555 := (m.poolC false [27, 43] [60] 0 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6565 := (m.poolC false [27, 54] [57] 0 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6639 := (m.poolC false [34, 43] [60] 0 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6670 := (m.poolC false [36, 54] [57] 1 0 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6695 := (m.poolC false [43, 51] [60] 0 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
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
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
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
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 20] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h20 h28 h30 h40 h44 h46 h56 h64 h76 h84 h90 h91 h95 h104 h106 h107 h109 h117 h120
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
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
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u27 := (R u91 Z1341 91)
  have u45 := (R u109 Z2295 109)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u125 := (R u126 (R u121 (R u109 Z3156 109) 121) 126)
  have good : Claims4 f s32329 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3808,Z7801,(R u1 Z3 1)⟩,⟨Z783,(R Z4836 u76 76),Z783,Z783⟩,⟨(R u40 Z1824 40),(R Z5549 u106 106),(R u40 Z1824 40),(R u40 Z1824 40)⟩,⟨(R (R Z2875 u117 117) u120 120),(R Z6845 u28 28),(R (R Z2875 u117 117) u120 120),(R (R Z2875 u117 117) u120 120)⟩⟩,⟨⟨(R Z165 u20 20),Z4071,(R Z165 u20 20),(R Z165 u20 20)⟩,⟨(R Z1075 u117 117),Z4977,(R Z1075 u117 117),(R Z1075 u117 117)⟩,⟨(R u71 Z2021 71),(R Z5843 u117 117),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z3118,(R Z6999 u28 28),Z3118,Z3118⟩⟩,⟨⟨(R u7 Z342 7),(R Z4307 u90 90),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u57 Z1245 57),(R (R Z5108 u20 20) u84 84),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u109 Z2443 109),(R Z6311 u28 28),(R u109 Z2443 109),(R u109 Z2443 109)⟩,⟨Z3385,Z7208,Z3385,Z3385⟩⟩,⟨⟨Z626,Z4702,Z626,Z626⟩,⟨Z1652,(R Z5203 u90 90),Z1652,Z1652⟩,⟨Z2651,(R Z6721 u28 28),Z2651,Z2651⟩,⟨Z3611,(R (R Z7527 u28 28) u44 44),Z3611,Z3611⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z3863,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u1 Z817 1),(R (R Z4870 u76 76) u107 107),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1864,(R Z5653 u106 106),Z1864,Z1864⟩,⟨(R u57 Z2941 57),(R Z6878 u44 44),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R (R (R Z4128 u20 20) u84 84) u90 90),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1108,(R (R Z5017 u106 106) u117 117),Z1108,Z1108⟩,⟨Z2145,Z5978,Z2145,Z2145⟩,⟨(R u126 Z3207 126),Z7084,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R u1 Z402 1),Z4418,(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R u91 Z1387 91),(R (R Z5127 u20 20) u84 84),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2507,(R Z6411 u28 28),Z2507,Z2507⟩,⟨Z3441,(R Z7256 u28 28),Z3441,Z3441⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R (R Z4742 u76 76) u107 107),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨(R u65 Z1701 65),(R Z5283 u107 107),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u56 Z2672 56),Z6741,(R u56 Z2672 56),(R u56 Z2672 56)⟩,⟨Z3645,(R Z7627 u44 44),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3885,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z873,(R (R (R Z4911 u20 20) u84 84) u106 106),Z873,Z873⟩,⟨(R u40 Z1928 40),(R Z5723 u107 107),(R u40 Z1928 40),(R u40 Z1928 40)⟩,⟨(R u121 Z2962 121),(R Z6897 u44 44),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z296,(R (R Z4165 u20 20) u84 84),Z296,Z296⟩,⟨(R u7 Z1132 7),(R Z5052 u117 117),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R (R (R Z2291 u76 76) u106 106) u107 107),Z6046,(R (R (R Z2291 u76 76) u106 106) u107 107),(R (R (R Z2291 u76 76) u106 106) u107 107)⟩,⟨(R u126 Z3291 126),(R Z7130 u28 28),(R u126 Z3291 126),(R u126 Z3291 126)⟩⟩,⟨⟨Z456,(R Z4498 u117 117),Z456,Z456⟩,⟨Z1481,(R (R (R (R Z5148 u20 20) u84 84) u106 106) u107 107),Z1481,Z1481⟩,⟨Z2581,Z6530,Z2581,Z2581⟩,⟨Z3495,(R Z7303 u44 44),Z3495,Z3495⟩⟩,⟨⟨Z699,(R (R (R Z4762 u20 20) u76 76) u84 84),Z699,Z699⟩,⟨Z1750,(R Z5352 u90 90),Z1750,Z1750⟩,⟨Z2740,(R Z6775 u44 44),Z2740,Z2740⟩,⟨Z3712,(R Z7696 u28 28),Z3712,Z3712⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z3999 u76 76),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R (R Z942 u20 20) u27 27),(R Z4938 u90 90),(R (R Z942 u20 20) u27 27),(R (R Z942 u20 20) u27 27)⟩,⟨Z1975,(R Z5777 u106 106),Z1975,Z1975⟩,⟨(R u121 Z3045 121),Z6930,(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨(R u71 Z326 71),Z4203,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R Z1177 u95 95),(R (R (R Z5074 u20 20) u84 84) u90 90),(R Z1177 u95 95),(R Z1177 u95 95)⟩,⟨(R u126 (R u109 Z2377 109) 126),Z6142,(R u126 (R u109 Z2377 109) 126),(R u126 (R u109 Z2377 109) 126)⟩,⟨Z3335,(R Z7169 u44 44),Z3335,Z3335⟩⟩,⟨⟨(R Z518 u27 27),(R (R Z4607 u107 107) u117 117),(R Z518 u27 27),(R Z518 u27 27)⟩,⟨Z1562,(R (R Z5176 u20 20) u84 84),Z1562,Z1562⟩,⟨Z2619,Z6646,Z2619,Z2619⟩,⟨Z3547,(R Z7451 u28 28),Z3547,Z3547⟩⟩,⟨⟨(R u7 Z725 7),(R (R Z4794 u76 76) u90 90),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1787,(R (R Z5384 u90 90) u107 107),Z1787,Z1787⟩,⟨(R u126 Z2816 126),(R Z6814 u44 44),(R u126 Z2816 126),(R u126 Z2816 126)⟩,⟨Z3764,(R Z7747 u28 28),Z3764,Z3764⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3827,Z7815,(R u1 Z7 1)⟩,⟨Z794,(R Z4842 u76 76),Z794,Z794⟩,⟨(R u40 Z1831 40),(R Z5573 u117 117),(R u40 Z1831 40),(R u40 Z1831 40)⟩,⟨(R u56 (R u40 Z2884 40) 56),(R Z6849 u95 95),(R u56 (R u40 Z2884 40) 56),(R u56 (R u40 Z2884 40) 56)⟩⟩,⟨⟨(R Z190 u84 84),(R Z4086 u107 107),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z1082,Z4986,Z1082,Z1082⟩,⟨(R u56 (R u40 Z2036 40) 56),(R Z5859 u117 117),(R u56 (R u40 Z2036 40) 56),(R u56 (R u40 Z2036 40) 56)⟩,⟨(R u62 (R u57 Z3125 57) 62),Z7042,(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩⟩,⟨⟨(R u71 Z362 71),Z4379,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u121 Z1279 121),(R (R Z5113 u20 20) u84 84),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R (R (R Z2477 u44 44) u46 46) u64 64),Z6358,(R (R (R Z2477 u44 44) u46 46) u64 64),(R (R (R Z2477 u44 44) u46 46) u64 64)⟩,⟨Z3412,(R Z7234 u44 44),Z3412,Z3412⟩⟩,⟨⟨(R u109 Z632 109),(R Z4720 u117 117),(R u109 Z632 109),(R u109 Z632 109)⟩,⟨(R Z1656 u95 95),(R Z5225 u106 106),(R Z1656 u95 95),(R Z1656 u95 95)⟩,⟨Z2657,Z6725,Z2657,Z2657⟩,⟨Z3616,(R Z7578 u28 28),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3873,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u1 Z827 1),(R Z4888 u76 76),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R Z1869 u104 104),(R Z5678 u107 107),(R Z1869 u104 104),(R Z1869 u104 104)⟩,⟨(R u57 Z2945 57),Z6884,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z268,(R (R Z4139 u20 20) u84 84),Z268,Z268⟩,⟨Z1115,(R Z5023 u107 107),Z1115,Z1115⟩,⟨(R (R Z2162 u44 44) u46 46),Z5998,(R (R Z2162 u44 44) u46 46),(R (R Z2162 u44 44) u46 46)⟩,⟨Z3211,(R Z7097 u28 28),Z3211,Z3211⟩⟩,⟨⟨(R u65 Z422 65),(R Z4431 u106 106),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u91 Z1391 91),(R (R Z5132 u20 20) u84 84),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R u57 Z2518 57),Z6442,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3449,Z7265,Z3449,Z3449⟩⟩,⟨⟨Z680,(R (R Z4747 u76 76) u117 117),Z680,Z680⟩,⟨Z1717,(R Z5308 u117 117),Z1717,Z1717⟩,⟨(R Z2690 u20 20),Z6746,(R Z2690 u20 20),(R Z2690 u20 20)⟩,⟨Z3661,(R Z7639 u44 44),Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3907,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z897,(R (R (R Z4917 u20 20) u84 84) u117 117),Z897,Z897⟩,⟨(R u40 Z1940 40),Z5742,(R u40 Z1940 40),(R u40 Z1940 40)⟩,⟨(R u62 (R u57 Z2970 57) 62),Z6902,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R u7 Z306 7),(R (R Z4171 u20 20) u84 84),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u7 Z1141 7),(R (R Z5059 u20 20) u84 84),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u109 Z2322 109),Z6095,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R u126 Z3303 126),(R (R Z7141 u44 44) u95 95),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨Z464,Z4527,Z464,Z464⟩,⟨(R (R Z1497 u95 95) u125 125),(R (R (R (R Z5153 u20 20) u84 84) u106 106) u117 117),(R (R Z1497 u95 95) u125 125),(R (R Z1497 u95 95) u125 125)⟩,⟨Z2589,(R (R Z6554 u28 28) u44 44),Z2589,Z2589⟩,⟨Z3503,Z7337,Z3503,Z3503⟩⟩,⟨⟨Z703,(R (R (R Z4767 u20 20) u76 76) u84 84),Z703,Z703⟩,⟨(R Z1759 u106 106),(R (R Z5364 u90 90) u107 107),(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨Z2772,Z6785,Z2772,Z2772⟩,⟨Z3719,(R Z7708 u44 44),Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z4011 u76 76) u106 106),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z966 u84 84),(R (R Z4942 u90 90) u106 106),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u40 (R u7 Z1984 7) 40),(R (R Z5785 u106 106) u117 117),(R u40 (R u7 Z1984 7) 40),(R u40 (R u7 Z1984 7) 40)⟩,⟨(R u121 (R u91 Z3057 91) 121),(R Z6955 u44 44),(R u121 (R u91 Z3057 91) 121),(R u121 (R u91 Z3057 91) 121)⟩⟩,⟨⟨(R u71 Z330 71),Z4228,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R Z1203 u20 20),(R (R (R (R Z5078 u20 20) u84 84) u90 90) u106 106),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R u126 Z2390 126),Z6166,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3352,Z7181,Z3352,Z3352⟩⟩,⟨⟨Z547,(R Z4619 u107 107),Z547,Z547⟩,⟨(R Z1579 u27 27),(R (R Z5181 u20 20) u84 84),(R Z1579 u27 27),(R Z1579 u27 27)⟩,⟨Z2632,(R Z6690 u44 44),Z2632,Z2632⟩,⟨Z3566,Z7472,Z3566,Z3566⟩⟩,⟨⟨(R u71 Z742 71),(R Z4815 u76 76),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1794,(R Z5397 u90 90),Z1794,Z1794⟩,⟨(R u56 Z2826 56),Z6822,(R u56 Z2826 56),(R u56 Z2826 56)⟩,⟨Z3778,(R Z7753 u28 28),Z3778,Z3778⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3835,(R Z7828 u44 44),(R u1 Z14 1)⟩,⟨Z804,(R Z4852 u76 76),Z804,Z804⟩,⟨Z1847,Z5632,Z1847,Z1847⟩,⟨(R u56 (R u40 Z2894 40) 56),Z6857,(R u56 (R u40 Z2894 40) 56),(R u56 (R u40 Z2894 40) 56)⟩⟩,⟨⟨Z194,(R Z4107 u117 117),Z194,Z194⟩,⟨Z1095,(R Z5002 u106 106),Z1095,Z1095⟩,⟨(R u56 (R u40 Z2046 40) 56),Z5911,(R u56 (R u40 Z2046 40) 56),(R u56 (R u40 Z2046 40) 56)⟩,⟨(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64),Z7051,(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64),(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64)⟩⟩,⟨⟨(R u71 Z368 71),(R Z4386 u107 107),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R Z1312 u28 28),(R (R (R Z5117 u20 20) u84 84) u106 106),(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨Z2490,Z6374,Z2490,Z2490⟩,⟨Z3424,Z7241,Z3424,Z3424⟩⟩,⟨⟨Z646,(R (R (R Z4733 u20 20) u76 76) u84 84),Z646,Z646⟩,⟨(R u1 Z1669 1),(R Z5254 u117 117),(R u1 Z1669 1),(R u1 Z1669 1)⟩,⟨Z2662,Z6732,Z2662,Z2662⟩,⟨Z3620,(R Z7591 u28 28),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3877,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u65 Z847 65),(R (R Z4894 u76 76) u117 117),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1894,(R Z5698 u117 117),Z1894,Z1894⟩,⟨(R u121 Z2949 121),Z6888,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨Z288,(R (R Z4147 u20 20) u84 84),Z288,Z288⟩,⟨Z1121,Z5036,Z1121,Z1121⟩,⟨Z2206,(R Z6015 u44 44),Z2206,Z2206⟩,⟨(R Z3234 u64 64),Z7111,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u65 Z430 65),Z4447,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z5138 u20 20) u84 84) u106 106),(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨(R u121 Z2542 121),(R Z6494 u28 28),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3456,Z7276,Z3456,Z3456⟩⟩,⟨⟨Z686,(R (R (R (R Z4752 u20 20) u76 76) u84 84) u90 90),Z686,Z686⟩,⟨Z1726,(R (R Z5331 u90 90) u107 107),Z1726,Z1726⟩,⟨Z2706,Z6753,Z2706,Z2706⟩,⟨Z3677,(R Z7669 u44 44),Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R (R Z3978 u20 20) u76 76) u84 84),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z913 u84 84),Z4923,(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1957,Z5752,Z1957,Z1957⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z6907 u28 28),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u7 Z317 7),(R (R (R Z4176 u20 20) u84 84) u117 117),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u7 Z1148 7),(R (R (R Z5063 u20 20) u84 84) u106 106),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u109 Z2334 109),Z6111,(R u109 Z2334 109),(R u109 Z2334 109)⟩,⟨Z3319,(R Z7148 u44 44),Z3319,Z3319⟩⟩,⟨⟨(R (R (R Z490 u76 76) u90 90) u106 106),(R Z4567 u106 106),(R (R (R Z490 u76 76) u90 90) u106 106),(R (R (R Z490 u76 76) u90 90) u106 106)⟩,⟨(R u126 Z1535 126),(R (R (R Z5159 u20 20) u84 84) u107 107),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨Z2602,(R Z6566 u28 28),Z2602,Z2602⟩,⟨Z3521,Z7433,Z3521,Z3521⟩⟩,⟨⟨(R u7 Z710 7),(R Z4772 u76 76),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R Z1763 u106 106),(R Z5371 u90 90),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u62 Z2781 62),Z6791,(R u62 Z2781 62),(R u62 Z2781 62)⟩,⟨Z3754,(R Z7728 u44 44),Z3754,Z3754⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4030 u76 76),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1044,(R Z4947 u90 90),Z1044,Z1044⟩,⟨(R u7 Z1992 7),(R (R Z5803 u107 107) u117 117),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R (R Z3093 u28 28) u64 64),Z6976,(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩⟩,⟨⟨Z334,(R Z4258 u90 90),Z334,Z334⟩,⟨(R (R Z1230 u84 84) u120 120),(R (R (R Z5083 u20 20) u84 84) u90 90),(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,⟨(R Z2423 u45 45),(R Z6194 u28 28),(R Z2423 u45 45),(R Z2423 u45 45)⟩,⟨Z3359,(R Z7192 u28 28),Z3359,Z3359⟩⟩,⟨⟨(R (R Z569 u28 28) u44 44),Z4667,(R (R Z569 u28 28) u44 44),(R (R Z569 u28 28) u44 44)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R Z5186 u20 20) u84 84),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2642,Z6702,Z2642,Z2642⟩,⟨Z3589,Z7505,Z3589,Z3589⟩⟩,⟨⟨Z770,(R (R Z4822 u76 76) u117 117),Z770,Z770⟩,⟨Z1814,(R (R Z5414 u90 90) u117 117),Z1814,Z1814⟩,⟨(R u56 Z2832 56),(R Z6829 u28 28),(R u56 Z2832 56),(R u56 Z2832 56)⟩,⟨Z3786,(R (R Z7764 u28 28) u44 44),Z3786,Z3786⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3859,(R Z7849 u44 44),(R u1 Z18 1)⟩,⟨(R Z809 u76 76),(R (R (R Z4864 u76 76) u106 106) u117 117),(R Z809 u76 76),(R Z809 u76 76)⟩,⟨Z1854,Z5638,Z1854,Z1854⟩,⟨(R u57 Z2935 57),Z6866,(R u57 Z2935 57),(R u57 Z2935 57)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z4119,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R Z1102 u30 30),Z5010,(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨Z2083,Z5959,Z2083,Z2083⟩,⟨(R u126 Z3203 126),Z7075,(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4408 u117 117),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u91 Z1375 91),(R (R Z5122 u20 20) u84 84),(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨(R Z2502 u104 104),Z6402,(R Z2502 u104 104),(R Z2502 u104 104)⟩,⟨Z3430,(R Z7250 u28 28),Z3430,Z3430⟩⟩,⟨⟨Z657,(R Z4738 u76 76),Z657,Z657⟩,⟨(R u65 Z1694 65),(R (R Z5273 u106 106) u117 117),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2666,Z6737,Z2666,Z2666⟩,⟨Z3639,(R Z7596 u28 28),Z3639,Z3639⟩⟩⟩,⟨⟨⟨Z35,Z3881,Z35,Z35⟩,⟨(R u65 Z854 65),(R (R Z4907 u20 20) u84 84),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u109 Z1902 109),(R Z5711 u106 106),(R u109 Z1902 109),(R u109 Z1902 109)⟩,⟨(R u121 Z2955 121),(R Z6892 u95 95),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z292,(R (R (R Z4154 u20 20) u84 84) u107 107),Z292,Z292⟩,⟨Z1126,Z5041,Z1126,Z1126⟩,⟨(R Z2212 u44 44),Z6026,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R (R Z3259 u95 95) u125 125),Z7126,(R (R Z3259 u95 95) u125 125),(R (R Z3259 u95 95) u125 125)⟩⟩,⟨⟨Z446,(R Z4475 u106 106),Z446,Z446⟩,⟨(R Z1469 u30 30),(R (R Z5143 u20 20) u84 84),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨Z2560,Z6510,Z2560,Z2560⟩,⟨Z3471,(R Z7288 u44 44),Z3471,Z3471⟩⟩,⟨⟨Z691,(R (R (R Z4757 u20 20) u76 76) u84 84),Z691,Z691⟩,⟨Z1736,(R Z5341 u90 90),Z1736,Z1736⟩,⟨(R (R Z2717 u84 84) u120 120),(R Z6760 u44 44),(R (R Z2717 u84 84) u120 120),(R (R Z2717 u84 84) u120 120)⟩,⟨Z3696,(R Z7691 u28 28),Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z3986 u76 76) u90 90),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z917,(R Z4928 u107 107),Z917,Z917⟩,⟨(R Z1971 u104 104),(R (R Z5770 u106 106) u117 117),(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R u57 Z3021 57),Z6915,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u71 Z321 71),(R (R Z4186 u20 20) u84 84),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u71 Z1165 71),(R (R Z5068 u20 20) u84 84),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R (R u109 Z2344 109) u125 125),Z6127,(R (R u109 Z2344 109) u125 125),(R (R u109 Z2344 109) u125 125)⟩,⟨Z3325,Z7156,Z3325,Z3325⟩⟩,⟨⟨Z500,(R Z4586 u106 106),Z500,Z500⟩,⟨(R u126 Z1546 126),(R (R (R Z5164 u20 20) u84 84) u107 107),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨Z2610,Z6622,Z2610,Z2610⟩,⟨Z3531,(R (R Z7444 u28 28) u95 95),Z3531,Z3531⟩⟩,⟨⟨(R u7 Z719 7),(R (R Z4785 u76 76) u90 90),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1770,(R (R Z5377 u90 90) u106 106),Z1770,Z1770⟩,⟨(R u62 Z2789 62),Z6798,(R u62 Z2789 62),(R u62 Z2789 62)⟩,⟨Z3759,(R Z7741 u28 28),Z3759,Z3759⟩⟩⟩,⟨⟨⟨Z159,Z4055,Z159,Z159⟩,⟨Z1070,Z4968,Z1070,Z1070⟩,⟨(R u7 Z1997 7),(R Z5816 u107 107),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z3105,Z6985,Z3105,Z3105⟩⟩,⟨⟨(R u40 (R u7 Z338 7) 40),(R (R Z4275 u90 90) u106 106),(R u40 (R u7 Z338 7) 40),(R u40 (R u7 Z338 7) 40)⟩,⟨(R (R Z1234 u84 84) u120 120),(R (R Z5102 u20 20) u84 84),(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,⟨(R u109 Z2430 109),Z6226,(R u109 Z2430 109),(R u109 Z2430 109)⟩,⟨Z3376,Z7200,Z3376,Z3376⟩⟩,⟨⟨Z620,Z4686,Z620,Z620⟩,⟨Z1646,(R Z5195 u90 90),Z1646,Z1646⟩,⟨Z2646,Z6717,Z2646,Z2646⟩,⟨Z3595,Z7515,Z3595,Z3595⟩⟩,⟨⟨Z777,(R (R Z4829 u76 76) u107 107),Z777,Z777⟩,⟨Z1818,(R Z5533 u107 107),Z1818,Z1818⟩,⟨Z2869,(R (R Z6839 u28 28) u95 95),Z2869,Z2869⟩,⟨Z3801,(R Z7768 u28 28),Z3801,Z3801⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3809,(R Z7804 u44 44),(R u1 Z4 1)⟩,⟨Z784,(R Z4837 u76 76),Z784,Z784⟩,⟨(R u40 Z1825 40),(R Z5550 u106 106),(R u40 Z1825 40),(R u40 Z1825 40)⟩,⟨(R Z2876 u120 120),(R Z6846 u28 28),(R Z2876 u120 120),(R Z2876 u120 120)⟩⟩,⟨⟨(R Z166 u20 20),Z4079,(R Z166 u20 20),(R Z166 u20 20)⟩,⟨Z1076,(R Z4981 u106 106),Z1076,Z1076⟩,⟨(R u71 Z2022 71),Z5846,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z3119,(R Z7007 u95 95),Z3119,Z3119⟩⟩,⟨⟨(R u40 (R u7 Z343 7) 40),(R Z4310 u90 90),(R u40 (R u7 Z343 7) 40),(R u40 (R u7 Z343 7) 40)⟩,⟨(R u121 (R u91 Z1274 91) 121),(R (R Z5109 u20 20) u84 84),(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨(R Z2452 u107 107),(R Z6334 u44 44),(R Z2452 u107 107),(R Z2452 u107 107)⟩,⟨Z3386,(R Z7217 u28 28),Z3386,Z3386⟩⟩,⟨⟨Z628,(R Z4715 u117 117),Z628,Z628⟩,⟨(R Z1653 u95 95),(R (R Z5204 u90 90) u117 117),(R Z1653 u95 95),(R Z1653 u95 95)⟩,⟨Z2652,(R Z6722 u95 95),Z2652,Z2652⟩,⟨Z3613,(R Z7548 u44 44),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3864,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u1 Z821 1),(R Z4883 u76 76),(R u1 Z821 1),(R u1 Z821 1)⟩,⟨(R Z1865 u104 104),(R Z5666 u106 106),(R Z1865 u104 104),(R Z1865 u104 104)⟩,⟨(R u57 Z2942 57),(R Z6879 u44 44),(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨Z247,(R (R Z4135 u20 20) u84 84),Z247,Z247⟩,⟨Z1112,(R Z5019 u106 106),Z1112,Z1112⟩,⟨(R (R Z2157 u44 44) u46 46),Z5986,(R (R Z2157 u44 44) u46 46),(R (R Z2157 u44 44) u46 46)⟩,⟨(R u126 Z3208 126),(R Z7085 u28 28),(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R u65 Z415 65),Z4419,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R (R u91 Z1388 91) u95 95),(R (R (R Z5128 u20 20) u84 84) u106 106),(R (R u91 Z1388 91) u95 95),(R (R u91 Z1388 91) u95 95)⟩,⟨(R u57 Z2509 57),Z6418,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3443,(R Z7258 u95 95),Z3443,Z3443⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R Z4744 u76 76),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R u65 Z1704 65),Z5292,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u56 Z2677 56),Z6742,(R u56 Z2677 56),(R u56 Z2677 56)⟩,⟨Z3647,(R Z7628 u44 44),Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3886,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z882,(R (R (R Z4912 u20 20) u84 84) u107 107),Z882,Z882⟩,⟨Z1931,Z5732,Z1931,Z1931⟩,⟨(R u121 Z2963 121),Z6898,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z297,(R (R Z4166 u20 20) u84 84),Z297,Z297⟩,⟨(R u7 Z1135 7),(R Z5053 u117 117),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R (R (R Z2292 u76 76) u106 106) u107 107),Z6058,(R (R (R Z2292 u76 76) u106 106) u107 107),(R (R (R Z2292 u76 76) u106 106) u107 107)⟩,⟨(R u126 Z3293 126),(R (R Z7133 u28 28) u44 44),(R u126 Z3293 126),(R u126 Z3293 126)⟩⟩,⟨⟨Z459,Z4506,Z459,Z459⟩,⟨Z1490,(R (R (R Z5150 u20 20) u84 84) u106 106),Z1490,Z1490⟩,⟨Z2582,(R Z6538 u28 28),Z2582,Z2582⟩,⟨Z3498,(R Z7322 u28 28),Z3498,Z3498⟩⟩,⟨⟨Z700,(R (R (R Z4763 u20 20) u76 76) u84 84),Z700,Z700⟩,⟨Z1751,(R Z5357 u90 90),Z1751,Z1751⟩,⟨Z2741,Z6779,Z2741,Z2741⟩,⟨Z3713,(R Z7698 u95 95),Z3713,Z3713⟩⟩⟩,⟨⟨⟨Z87,(R Z4006 u76 76),Z87,Z87⟩,⟨(R u91 Z954 91),(R Z4939 u90 90),(R u91 Z954 91),(R u91 Z954 91)⟩,⟨(R Z1976 u104 104),(R (R Z5779 u106 106) u117 117),(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨(R u121 Z3046 121),(R Z6936 u28 28),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u71 Z327 71),(R Z4215 u106 106),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1182,(R (R (R Z5075 u20 20) u84 84) u90 90),Z1182,Z1182⟩,⟨(R u126 (R u109 Z2382 109) 126),(R Z6154 u44 44),(R u126 (R u109 Z2382 109) 126),(R u126 (R u109 Z2382 109) 126)⟩,⟨Z3337,Z7173,Z3337,Z3337⟩⟩,⟨⟨(R Z519 u27 27),(R Z4614 u107 107),(R Z519 u27 27),(R Z519 u27 27)⟩,⟨Z1563,(R (R Z5177 u20 20) u84 84),Z1563,Z1563⟩,⟨Z2620,Z6650,Z2620,Z2620⟩,⟨Z3550,(R Z7452 u28 28),Z3550,Z3550⟩⟩,⟨⟨(R u71 Z733 71),(R (R (R Z4795 u76 76) u90 90) u117 117),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1788,(R (R Z5385 u90 90) u107 107),Z1788,Z1788⟩,⟨(R u126 Z2818 126),Z6816,(R u126 Z2818 126),(R u126 Z2818 126)⟩,⟨Z3773,(R (R Z7750 u28 28) u44 44),Z3773,Z3773⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3829,Z7817,(R u1 Z9 1)⟩,⟨Z798,(R Z4843 u76 76),Z798,Z798⟩,⟨Z1834,Z5575,Z1834,Z1834⟩,⟨(R u56 Z2885 56),(R (R Z6852 u44 44) u95 95),(R u56 Z2885 56),(R u56 Z2885 56)⟩⟩,⟨⟨(R (R Z191 u76 76) u84 84),(R Z4088 u107 107),(R (R Z191 u76 76) u84 84),(R (R Z191 u76 76) u84 84)⟩,⟨Z1088,Z4989,Z1088,Z1088⟩,⟨(R u56 (R u40 Z2038 40) 56),(R Z5864 u117 117),(R u56 (R u40 Z2038 40) 56),(R u56 (R u40 Z2038 40) 56)⟩,⟨(R u62 (R u57 Z3129 57) 62),(R Z7043 u28 28),(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨(R u71 Z363 71),Z4380,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u121 Z1280 121),(R (R Z5114 u20 20) u84 84),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2481,Z6359,Z2481,Z2481⟩,⟨Z3415,Z7236,Z3415,Z3415⟩⟩,⟨⟨(R u109 Z635 109),Z4729,(R u109 Z635 109),(R u109 Z635 109)⟩,⟨(R Z1657 u95 95),(R Z5226 u107 107),(R Z1657 u95 95),(R Z1657 u95 95)⟩,⟨Z2658,(R Z6727 u44 44),Z2658,Z2658⟩,⟨Z3617,(R (R Z7588 u28 28) u95 95),Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3874,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u65 Z840 65),(R Z4889 u76 76),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R Z1870 u104 104),Z5687,(R Z1870 u104 104),(R Z1870 u104 104)⟩,⟨(R u57 Z2946 57),Z6885,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z269,(R (R Z4142 u20 20) u84 84),Z269,Z269⟩,⟨Z1116,(R Z5024 u107 107),Z1116,Z1116⟩,⟨Z2200,Z6002,Z2200,Z2200⟩,⟨Z3231,Z7100,Z3231,Z3231⟩⟩,⟨⟨(R u65 Z424 65),(R Z4434 u107 107),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R (R u91 Z1392 91) u95 95),(R (R (R Z5134 u20 20) u84 84) u117 117),(R (R u91 Z1392 91) u95 95),(R (R u91 Z1392 91) u95 95)⟩,⟨Z2530,Z6446,Z2530,Z2530⟩,⟨Z3451,Z7266,Z3451,Z3451⟩⟩,⟨⟨Z681,(R Z4749 u76 76),Z681,Z681⟩,⟨Z1718,Z5312,Z1718,Z1718⟩,⟨Z2694,Z6747,Z2694,Z2694⟩,⟨Z3663,Z7641,Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z3939 u107 107),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z909,(R (R Z4919 u20 20) u84 84),Z909,Z909⟩,⟨(R Z1949 u46 46),(R Z5743 u117 117),(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R u62 (R u57 Z2971 57) 62),Z6903,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R u7 Z314 7),(R (R Z4172 u20 20) u84 84),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u7 Z1143 7),(R (R Z5060 u20 20) u84 84),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u109 Z2325 109),Z6098,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R u126 Z3306 126),(R Z7143 u95 95),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R (R Z487 u76 76) u90 90),(R Z4539 u117 117),(R (R Z487 u76 76) u90 90),(R (R Z487 u76 76) u90 90)⟩,⟨(R Z1498 u125 125),(R (R (R Z5155 u20 20) u84 84) u106 106),(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨Z2590,(R (R Z6555 u28 28) u44 44),Z2590,Z2590⟩,⟨Z3505,(R Z7360 u28 28),Z3505,Z3505⟩⟩,⟨⟨Z704,(R (R Z4768 u76 76) u90 90),Z704,Z704⟩,⟨(R Z1760 u106 106),(R Z5367 u90 90),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u62 (R u56 Z2774 56) 62),Z6786,(R u62 (R u56 Z2774 56) 62),(R u62 (R u56 Z2774 56) 62)⟩,⟨Z3722,(R Z7714 u44 44),Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z4014 u76 76) u107 107),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1023,(R (R Z4943 u90 90) u107 107),Z1023,Z1023⟩,⟨(R u40 (R u7 Z1986 7) 40),(R Z5788 u106 106),(R u40 (R u7 Z1986 7) 40),(R u40 (R u7 Z1986 7) 40)⟩,⟨(R u121 (R u91 Z3059 91) 121),Z6957,(R u121 (R u91 Z3059 91) 121),(R u121 (R u91 Z3059 91) 121)⟩⟩,⟨⟨(R u71 Z331 71),(R Z4240 u117 117),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1210,(R (R (R (R Z5079 u20 20) u84 84) u90 90) u107 107),Z1210,Z1210⟩,⟨(R u126 Z2394 126),Z6174,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3353,Z7186,Z3353,Z3353⟩⟩,⟨⟨Z548,Z4651,Z548,Z548⟩,⟨Z1606,(R (R Z5182 u20 20) u84 84),Z1606,Z1606⟩,⟨Z2633,(R Z6694 u44 44),Z2633,Z2633⟩,⟨Z3568,(R Z7484 u44 44),Z3568,Z3568⟩⟩,⟨⟨(R u71 Z746 71),(R (R Z4816 u76 76) u106 106),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1797,(R Z5403 u90 90),Z1797,Z1797⟩,⟨(R u56 Z2827 56),(R Z6825 u44 44),(R u56 Z2827 56),(R u56 Z2827 56)⟩,⟨Z3780,(R Z7756 u28 28),Z3780,Z3780⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3839,Z7830,(R u1 Z15 1)⟩,⟨(R Z805 u76 76),(R (R Z4861 u76 76) u106 106),(R Z805 u76 76),(R Z805 u76 76)⟩,⟨Z1848,Z5633,Z1848,Z1848⟩,⟨(R u56 (R u40 Z2897 40) 56),(R Z6859 u44 44),(R u56 (R u40 Z2897 40) 56),(R u56 (R u40 Z2897 40) 56)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z4113,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R Z1098 u30 30),(R Z5003 u107 107),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨(R u56 (R u40 Z2047 40) 56),Z5954,(R u56 (R u40 Z2047 40) 56),(R u56 (R u40 Z2047 40) 56)⟩,⟨(R u126 Z3200 126),Z7061,(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨(R Z386 u104 104),(R Z4387 u107 107),(R Z386 u104 104),(R Z386 u104 104)⟩,⟨(R (R Z1314 u28 28) u30 30),(R (R (R Z5118 u20 20) u84 84) u107 107),(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨Z2493,(R Z6386 u44 44),Z2493,Z2493⟩,⟨Z3425,Z7246,Z3425,Z3425⟩⟩,⟨⟨Z652,(R Z4734 u76 76),Z652,Z652⟩,⟨(R u1 Z1672 1),(R Z5258 u106 106),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2663,Z6733,Z2663,Z2663⟩,⟨Z3632,(R (R Z7593 u28 28) u44 44),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3878,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u65 Z849 65),(R (R Z4900 u76 76) u117 117),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R Z1897 u45 45),Z5701,(R Z1897 u45 45),(R Z1897 u45 45)⟩,⟨(R u121 Z2951 121),Z6889,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨Z289,(R (R (R Z4150 u20 20) u84 84) u106 106),Z289,Z289⟩,⟨Z1123,Z5037,Z1123,Z1123⟩,⟨Z2207,Z6021,Z2207,Z2207⟩,⟨(R Z3235 u64 64),(R Z7114 u44 44),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4455 u117 117),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1447,(R (R (R Z5139 u20 20) u84 84) u107 107),Z1447,Z1447⟩,⟨(R u121 Z2547 121),(R Z6498 u95 95),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3458,(R Z7279 u44 44),Z3458,Z3458⟩⟩,⟨⟨Z687,(R (R (R Z4754 u20 20) u76 76) u84 84),Z687,Z687⟩,⟨Z1729,(R Z5335 u90 90),Z1729,Z1729⟩,⟨(R Z2713 u120 120),(R Z6754 u28 28),(R Z2713 u120 120),(R Z2713 u120 120)⟩,⟨Z3689,(R Z7683 u44 44),Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R (R Z3979 u20 20) u76 76) u84 84),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R (R Z914 u84 84) u90 90),Z4925,(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z1959,(R (R Z5755 u106 106) u107 107),Z1959,Z1959⟩,⟨Z3018,Z6909,Z3018,Z3018⟩⟩,⟨⟨(R u71 Z318 71),(R (R Z4181 u20 20) u84 84),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u7 Z1149 7),(R (R (R Z5064 u20 20) u84 84) u107 107),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u109 Z2336 109),Z6114,(R u109 Z2336 109),(R u109 Z2336 109)⟩,⟨Z3321,Z7150,Z3321,Z3321⟩⟩,⟨⟨(R (R Z491 u90 90) u106 106),(R (R Z4575 u106 106) u117 117),(R (R Z491 u90 90) u106 106),(R (R Z491 u90 90) u106 106)⟩,⟨(R u126 Z1536 126),(R (R (R Z5160 u20 20) u84 84) u107 107),(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨Z2605,(R Z6594 u95 95),Z2605,Z2605⟩,⟨Z3524,(R Z7434 u28 28),Z3524,Z3524⟩⟩,⟨⟨(R u7 Z713 7),(R (R Z4774 u76 76) u106 106),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R Z1764 u106 106),(R Z5372 u90 90),(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨(R u62 (R u56 Z2783 56) 62),Z6794,(R u62 (R u56 Z2783 56) 62),(R u62 (R u56 Z2783 56) 62)⟩,⟨Z3756,(R Z7729 u44 44),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4042 u76 76),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1046,(R (R Z4948 u90 90) u117 117),Z1046,Z1046⟩,⟨(R u7 Z1993 7),(R Z5805 u107 107),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R (R (R Z3094 u28 28) u44 44) u64 64),(R Z6978 u44 44),(R (R (R Z3094 u28 28) u44 44) u64 64),(R (R (R Z3094 u28 28) u44 44) u64 64)⟩⟩,⟨⟨(R u7 Z335 7),(R Z4259 u90 90),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R (R Z1231 u84 84) u120 120),(R (R (R (R Z5084 u20 20) u84 84) u90 90) u117 117),(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨(R Z2425 u45 45),(R Z6195 u28 28),(R Z2425 u45 45),(R Z2425 u45 45)⟩,⟨Z3372,(R Z7193 u95 95),Z3372,Z3372⟩⟩,⟨⟨(R (R Z571 u28 28) u44 44),Z4671,(R (R Z571 u28 28) u44 44),(R (R Z571 u28 28) u44 44)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z5188 u20 20) u84 84) u117 117),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2643,Z6710,Z2643,Z2643⟩,⟨Z3591,(R Z7508 u44 44),Z3591,Z3591⟩⟩,⟨⟨Z771,(R Z4824 u76 76),Z771,Z771⟩,⟨(R Z1815 u107 107),(R Z5417 u90 90),(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨(R u56 Z2834 56),Z6832,(R u56 Z2834 56),(R u56 Z2834 56)⟩,⟨Z3787,(R (R Z7765 u28 28) u44 44),Z3787,Z3787⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3860,(R Z7850 u44 44),(R u65 Z19 65)⟩,⟨(R Z810 u76 76),(R (R Z4866 u76 76) u106 106),(R Z810 u76 76),(R Z810 u76 76)⟩,⟨Z1858,Z5642,Z1858,Z1858⟩,⟨(R u57 Z2938 57),Z6867,(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z4123 u20 20) u84 84),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1103,(R (R Z5012 u106 106) u107 107),Z1103,Z1103⟩,⟨(R u57 Z2086 57),Z5962,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u126 Z3204 126),(R Z7078 u44 44),(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u1 Z396 1),Z4413,(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R u91 Z1376 91),(R (R (R Z5123 u20 20) u84 84) u117 117),(R u91 Z1376 91),(R u91 Z1376 91)⟩,⟨(R Z2504 u104 104),Z6406,(R Z2504 u104 104),(R Z2504 u104 104)⟩,⟨Z3433,(R (R Z7253 u28 28) u44 44),Z3433,Z3433⟩⟩,⟨⟨Z663,(R Z4739 u76 76),Z663,Z663⟩,⟨(R u65 Z1695 65),(R Z5275 u106 106),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u56 Z2667 56),(R Z6738 u28 28),(R u56 Z2667 56),(R u56 Z2667 56)⟩,⟨Z3641,(R Z7608 u44 44),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3882,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u65 Z856 65),(R (R Z4908 u20 20) u84 84),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R Z1920 u117 117),(R (R Z5713 u106 106) u117 117),(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R u121 Z2956 121),Z6893,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z293,(R (R (R Z4156 u20 20) u84 84) u107 107),Z293,Z293⟩,⟨Z1127,Z5042,Z1127,Z1127⟩,⟨Z2285,Z6029,Z2285,Z2285⟩,⟨(R (R Z3260 u95 95) u125 125),Z7127,(R (R Z3260 u95 95) u125 125),(R (R Z3260 u95 95) u125 125)⟩⟩,⟨⟨Z450,(R Z4478 u107 107),Z450,Z450⟩,⟨(R Z1470 u30 30),(R (R (R Z5144 u20 20) u84 84) u117 117),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2570,(R Z6518 u44 44),Z2570,Z2570⟩,⟨Z3472,(R Z7289 u44 44),Z3472,Z3472⟩⟩,⟨⟨Z692,(R (R (R (R Z4758 u20 20) u76 76) u84 84) u106 106),Z692,Z692⟩,⟨Z1739,(R Z5346 u90 90),Z1739,Z1739⟩,⟨(R (R Z2718 u84 84) u120 120),Z6762,(R (R Z2718 u84 84) u120 120),(R (R Z2718 u84 84) u120 120)⟩,⟨Z3707,(R (R Z7693 u28 28) u44 44),Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z3994 u76 76),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R (R Z938 u20 20) u27 27),Z4932,(R (R Z938 u20 20) u27 27),(R (R Z938 u20 20) u27 27)⟩,⟨(R Z1972 u104 104),(R Z5772 u106 106),(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R u57 Z3029 57),Z6920,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u71 Z322 71),(R (R Z4187 u20 20) u84 84),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u71 Z1167 71),(R (R (R Z5069 u20 20) u84 84) u117 117),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R (R u109 Z2345 109) u125 125),(R Z6130 u28 28),(R (R u109 Z2345 109) u125 125),(R (R u109 Z2345 109) u125 125)⟩,⟨Z3326,(R Z7159 u44 44),Z3326,Z3326⟩⟩,⟨⟨(R Z514 u27 27),(R Z4587 u106 106),(R Z514 u27 27),(R Z514 u27 27)⟩,⟨(R Z1547 u90 90),(R (R Z5172 u20 20) u84 84),(R Z1547 u90 90),(R Z1547 u90 90)⟩,⟨Z2611,Z6626,Z2611,Z2611⟩,⟨Z3534,(R Z7445 u28 28),Z3534,Z3534⟩⟩,⟨⟨(R u7 Z720 7),(R (R Z4787 u76 76) u90 90),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1773,(R (R (R Z5378 u90 90) u106 106) u117 117),Z1773,Z1773⟩,⟨(R u62 Z2790 62),Z6804,(R u62 Z2790 62),(R u62 Z2790 62)⟩,⟨Z3760,(R (R Z7744 u28 28) u44 44),Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),(R Z4058 u90 90),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R Z1072 u117 117),(R Z4969 u106 106),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R u71 Z2016 71),Z5838,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z3115,(R Z6988 u44 44),Z3115,Z3115⟩⟩,⟨⟨(R u7 Z339 7),(R (R Z4278 u90 90) u107 107),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1235,(R (R Z5103 u20 20) u84 84),Z1235,Z1235⟩,⟨(R u109 Z2431 109),Z6269,(R u109 Z2431 109),(R u109 Z2431 109)⟩,⟨Z3380,Z7203,Z3380,Z3380⟩⟩,⟨⟨(R Z621 u45 45),Z4687,(R Z621 u45 45),(R Z621 u45 45)⟩,⟨Z1649,(R Z5197 u90 90),Z1649,Z1649⟩,⟨Z2647,Z6718,Z2647,Z2647⟩,⟨Z3596,(R Z7518 u44 44),Z3596,Z3596⟩⟩,⟨⟨Z779,(R Z4831 u76 76),Z779,Z779⟩,⟨(R u40 Z1819 40),(R Z5538 u117 117),(R u40 Z1819 40),(R u40 Z1819 40)⟩,⟨(R (R Z2872 u117 117) u120 120),(R Z6840 u28 28),(R (R Z2872 u117 117) u120 120),(R (R Z2872 u117 117) u120 120)⟩,⟨Z3803,(R Z7774 u95 95),Z3803,Z3803⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3823,(R Z7813 u44 44),(R u1 Z5 1)⟩,⟨Z787,(R Z4838 u76 76),Z787,Z787⟩,⟨Z1828,(R Z5557 u107 107),Z1828,Z1828⟩,⟨(R u56 (R u40 Z2881 40) 56),(R Z6847 u28 28),(R u56 (R u40 Z2881 40) 56),(R u56 (R u40 Z2881 40) 56)⟩⟩,⟨⟨(R (R Z188 u76 76) u84 84),(R Z4082 u106 106),(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨Z1077,(R Z4982 u107 107),Z1077,Z1077⟩,⟨(R u71 Z2023 71),Z5856,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z3120,(R Z7032 u44 44),Z3120,Z3120⟩⟩,⟨⟨(R u40 (R u7 Z344 7) 40),(R Z4311 u90 90),(R u40 (R u7 Z344 7) 40),(R u40 (R u7 Z344 7) 40)⟩,⟨(R u121 (R u91 Z1276 91) 121),(R (R Z5110 u20 20) u84 84),(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨Z2454,Z6342,Z2454,Z2454⟩,⟨Z3388,Z7220,Z3388,Z3388⟩⟩,⟨⟨(R u109 Z629 109),(R Z4716 u117 117),(R u109 Z629 109),(R u109 Z629 109)⟩,⟨(R Z1654 u95 95),(R Z5206 u90 90),(R Z1654 u95 95),(R Z1654 u95 95)⟩,⟨Z2655,Z6723,Z2655,Z2655⟩,⟨Z3614,(R Z7562 u44 44),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3866,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u1 Z823 1),(R Z4884 u76 76),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R Z1866 u104 104),(R Z5671 u106 106),(R Z1866 u104 104),(R Z1866 u104 104)⟩,⟨(R u57 Z2943 57),(R Z6880 u44 44),(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨Z265,(R (R Z4136 u20 20) u84 84),Z265,Z265⟩,⟨Z1113,(R Z5020 u106 106),Z1113,Z1113⟩,⟨(R (R Z2159 u44 44) u46 46),(R Z5990 u28 28),(R (R Z2159 u44 44) u46 46),(R (R Z2159 u44 44) u46 46)⟩,⟨(R u126 Z3209 126),Z7088,(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R u65 Z418 65),Z4423,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R (R u91 Z1389 91) u95 95),(R (R (R Z5129 u20 20) u84 84) u107 107),(R (R u91 Z1389 91) u95 95),(R (R u91 Z1389 91) u95 95)⟩,⟨(R u57 Z2512 57),Z6422,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3445,(R (R Z7261 u44 44) u95 95),Z3445,Z3445⟩⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R Z4745 u76 76),(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨Z1706,(R Z5294 u117 117),Z1706,Z1706⟩,⟨(R u56 Z2678 56),(R Z6744 u44 44),(R u56 Z2678 56),(R u56 Z2678 56)⟩,⟨Z3649,(R Z7633 u28 28),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z3895 u76 76),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z885 u20 20),(R (R Z4914 u20 20) u84 84),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨(R u40 Z1936 40),(R Z5739 u117 117),(R u40 Z1936 40),(R u40 Z1936 40)⟩,⟨(R (R u121 Z2964 121) u125 125),Z6899,(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨Z298,(R (R Z4167 u20 20) u84 84),Z298,Z298⟩,⟨(R u7 Z1137 7),Z5056,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R (R Z2293 u76 76) u107 107),Z6074,(R (R Z2293 u76 76) u107 107),(R (R Z2293 u76 76) u107 107)⟩,⟨(R u126 Z3294 126),(R Z7135 u28 28),(R u126 Z3294 126),(R u126 Z3294 126)⟩⟩,⟨⟨Z461,(R Z4518 u107 107),Z461,Z461⟩,⟨(R (R Z1495 u95 95) u125 125),(R (R (R Z5151 u20 20) u84 84) u106 106),(R (R Z1495 u95 95) u125 125),(R (R Z1495 u95 95) u125 125)⟩,⟨Z2584,(R Z6542 u28 28),Z2584,Z2584⟩,⟨Z3500,Z7332,Z3500,Z3500⟩⟩,⟨⟨Z701,(R (R (R (R Z4764 u20 20) u76 76) u84 84) u117 117),Z701,Z701⟩,⟨Z1754,(R Z5361 u90 90),Z1754,Z1754⟩,⟨Z2743,Z6780,Z2743,Z2743⟩,⟨Z3715,(R (R Z7701 u44 44) u95 95),Z3715,Z3715⟩⟩⟩,⟨⟨⟨Z88,(R Z4007 u76 76),Z88,Z88⟩,⟨(R u91 Z958 91),(R Z4940 u90 90),(R u91 Z958 91),(R u91 Z958 91)⟩,⟨Z1977,(R Z5782 u106 106),Z1977,Z1977⟩,⟨(R u121 (R u91 Z3048 91) 121),(R Z6942 u44 44),(R u121 (R u91 Z3048 91) 121),(R u121 (R u91 Z3048 91) 121)⟩⟩,⟨⟨(R u71 Z328 71),(R Z4218 u107 107),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u56 Z1191 56),(R (R (R Z5076 u20 20) u84 84) u90 90),(R u56 Z1191 56),(R u56 Z1191 56)⟩,⟨(R u126 (R u109 Z2384 109) 126),(R Z6155 u44 44),(R u126 (R u109 Z2384 109) 126),(R u126 (R u109 Z2384 109) 126)⟩,⟨Z3341,Z7175,Z3341,Z3341⟩⟩,⟨⟨(R u91 Z531 91),(R Z4615 u107 107),(R u91 Z531 91),(R u91 Z531 91)⟩,⟨(R Z1574 u27 27),(R (R Z5178 u20 20) u84 84),(R Z1574 u27 27),(R Z1574 u27 27)⟩,⟨Z2623,Z6666,Z2623,Z2623⟩,⟨Z3563,(R Z7459 u95 95),Z3563,Z3563⟩⟩,⟨⟨(R u71 Z736 71),(R (R Z4797 u76 76) u90 90),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1790,(R (R Z5388 u90 90) u107 107),Z1790,Z1790⟩,⟨(R (R Z2821 u117 117) u120 120),Z6818,(R (R Z2821 u117 117) u120 120),(R (R Z2821 u117 117) u120 120)⟩,⟨Z3775,(R Z7751 u28 28),Z3775,Z3775⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3830,(R Z7819 u44 44),(R u1 Z12 1)⟩,⟨Z799,(R (R Z4849 u76 76) u106 106),Z799,Z799⟩,⟨(R u40 Z1837 40),(R Z5583 u117 117),(R u40 Z1837 40),(R u40 Z1837 40)⟩,⟨(R u56 (R u40 Z2888 40) 56),(R Z6854 u95 95),(R u56 (R u40 Z2888 40) 56),(R u56 (R u40 Z2888 40) 56)⟩⟩,⟨⟨(R (R Z192 u76 76) u84 84),Z4093,(R (R Z192 u76 76) u84 84),(R (R Z192 u76 76) u84 84)⟩,⟨Z1089,Z4990,Z1089,Z1089⟩,⟨(R u56 (R u40 Z2042 40) 56),Z5868,(R u56 (R u40 Z2042 40) 56),(R u56 (R u40 Z2042 40) 56)⟩,⟨(R u62 (R u57 Z3131 57) 62),Z7046,(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨(R u71 Z365 71),(R Z4382 u106 106),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R (R Z1310 u28 28) u30 30),(R (R Z5115 u20 20) u84 84),(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨Z2486,(R Z6362 u28 28),Z2486,Z2486⟩,⟨Z3420,Z7237,Z3420,Z3420⟩⟩,⟨⟨(R u109 Z641 109),Z4730,(R u109 Z641 109),(R u109 Z641 109)⟩,⟨(R u1 Z1663 1),(R Z5231 u117 117),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2660,Z6729,Z2660,Z2660⟩,⟨Z3618,(R Z7589 u28 28),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3875,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u65 Z843 65),(R (R Z4890 u76 76) u117 117),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1871,(R Z5694 u117 117),Z1871,Z1871⟩,⟨(R u57 Z2947 57),Z6886,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z270,(R (R Z4143 u20 20) u84 84),Z270,Z270⟩,⟨Z1118,(R (R Z5025 u107 107) u117 117),Z1118,Z1118⟩,⟨Z2202,Z6006,Z2202,Z2202⟩,⟨(R Z3232 u64 64),Z7107,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4435 u107 107),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R (R u91 Z1393 91) u95 95),(R (R Z5136 u20 20) u84 84),(R (R u91 Z1393 91) u95 95),(R (R u91 Z1393 91) u95 95)⟩,⟨(R u121 Z2535 121),Z6450,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3454,(R Z7274 u44 44),Z3454,Z3454⟩⟩,⟨⟨Z682,(R Z4750 u76 76),Z682,Z682⟩,⟨Z1723,(R Z5329 u90 90),Z1723,Z1723⟩,⟨Z2695,Z6750,Z2695,Z2695⟩,⟨Z3665,(R Z7650 u28 28),Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z3974 u76 76),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R (R Z911 u84 84) u90 90),(R (R Z4920 u20 20) u84 84),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1955,(R Z5748 u117 117),Z1955,Z1955⟩,⟨(R u62 (R u57 Z2972 57) 62),Z6905,(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨(R u7 Z315 7),(R (R (R Z4174 u20 20) u84 84) u117 117),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u7 Z1145 7),(R (R Z5061 u20 20) u84 84),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u109 Z2328 109),Z6102,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3317,Z7145,Z3317,Z3317⟩⟩,⟨⟨(R (R Z488 u76 76) u106 106),Z4551,(R (R Z488 u76 76) u106 106),(R (R Z488 u76 76) u106 106)⟩,⟨(R (R Z1499 u95 95) u125 125),(R (R (R Z5156 u20 20) u84 84) u106 106),(R (R Z1499 u95 95) u125 125),(R (R Z1499 u95 95) u125 125)⟩,⟨Z2598,(R Z6562 u28 28),Z2598,Z2598⟩,⟨Z3506,(R Z7401 u28 28),Z3506,Z3506⟩⟩,⟨⟨Z705,(R Z4770 u76 76),Z705,Z705⟩,⟨Z1761,(R Z5368 u90 90),Z1761,Z1761⟩,⟨(R u62 Z2777 62),(R Z6789 u44 44),(R u62 Z2777 62),(R u62 Z2777 62)⟩,⟨Z3750,Z7716,Z3750,Z3750⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4022 u76 76),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1032,(R Z4945 u90 90),Z1032,Z1032⟩,⟨(R u40 (R u7 Z1987 7) 40),(R (R Z5798 u107 107) u117 117),(R u40 (R u7 Z1987 7) 40),(R u40 (R u7 Z1987 7) 40)⟩,⟨Z3071,(R Z6961 u28 28),Z3071,Z3071⟩⟩,⟨⟨(R u71 Z332 71),Z4245,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1222,(R (R (R Z5081 u20 20) u84 84) u90 90),Z1222,Z1222⟩,⟨Z2401,Z6178,Z2401,Z2401⟩,⟨Z3355,Z7189,Z3355,Z3355⟩⟩,⟨⟨Z551,(R Z4659 u117 117),Z551,Z551⟩,⟨Z1614,(R (R (R Z5183 u20 20) u84 84) u117 117),Z1614,Z1614⟩,⟨Z2635,(R Z6695 u44 44),Z2635,Z2635⟩,⟨Z3569,(R Z7485 u44 44),Z3569,Z3569⟩⟩,⟨⟨(R u71 Z749 71),(R (R Z4817 u76 76) u107 107),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1803,(R Z5406 u90 90),Z1803,Z1803⟩,⟨(R u56 Z2829 56),Z6827,(R u56 Z2829 56),(R u56 Z2829 56)⟩,⟨Z3782,(R Z7757 u28 28),Z3782,Z3782⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3854,Z7832,(R u1 Z16 1)⟩,⟨(R Z806 u76 76),(R (R Z4862 u76 76) u106 106),(R Z806 u76 76),(R Z806 u76 76)⟩,⟨Z1852,Z5636,Z1852,Z1852⟩,⟨(R (R u56 Z2900 56) u64 64),Z6861,(R (R u56 Z2900 56) u64 64),(R (R u56 Z2900 56) u64 64)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z4115,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R Z1100 u30 30),Z5006,(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨(R u56 (R u40 Z2049 40) 56),Z5957,(R u56 (R u40 Z2049 40) 56),(R u56 (R u40 Z2049 40) 56)⟩,⟨(R u126 Z3201 126),(R Z7064 u44 44),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨Z387,Z4394,Z387,Z387⟩,⟨(R u91 Z1369 91),(R (R Z5120 u20 20) u84 84),(R u91 Z1369 91),(R u91 Z1369 91)⟩,⟨Z2499,Z6394,Z2499,Z2499⟩,⟨Z3427,(R (R Z7248 u28 28) u95 95),Z3427,Z3427⟩⟩,⟨⟨Z653,(R (R Z4735 u76 76) u90 90),Z653,Z653⟩,⟨(R u65 Z1689 65),Z5262,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2664,Z6734,Z2664,Z2664⟩,⟨Z3633,(R Z7594 u28 28),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3879,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u65 Z851 65),(R (R Z4904 u20 20) u84 84),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1898,(R Z5704 u117 117),Z1898,Z1898⟩,⟨(R u121 Z2952 121),Z6890,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨Z290,(R (R (R Z4151 u20 20) u84 84) u106 106),Z290,Z290⟩,⟨Z1124,(R Z5038 u117 117),Z1124,Z1124⟩,⟨Z2209,Z6022,Z2209,Z2209⟩,⟨Z3254,(R Z7118 u28 28),Z3254,Z3254⟩⟩,⟨⟨Z436,Z4463,Z436,Z436⟩,⟨Z1458,(R (R Z5141 u20 20) u84 84),Z1458,Z1458⟩,⟨(R u121 Z2548 121),Z6502,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3469,Z7281,Z3469,Z3469⟩⟩,⟨⟨Z689,(R (R (R Z4755 u20 20) u76 76) u84 84),Z689,Z689⟩,⟨Z1734,(R (R Z5336 u90 90) u117 117),Z1734,Z1734⟩,⟨(R (R Z2714 u84 84) u120 120),Z6756,(R (R Z2714 u84 84) u120 120),(R (R Z2714 u84 84) u120 120)⟩,⟨Z3690,(R Z7689 u28 28),Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R (R Z3980 u20 20) u76 76) u84 84),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z915 u90 90),Z4926,(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z1968,(R (R Z5756 u106 106) u107 107),Z1968,Z1968⟩,⟨(R u57 Z3019 57),Z6910,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u71 Z319 71),(R (R Z4182 u20 20) u84 84),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u71 Z1158 71),(R (R Z5066 u20 20) u84 84),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u109 Z2339 109),Z6118,(R u109 Z2339 109),(R u109 Z2339 109)⟩,⟨Z3322,(R Z7154 u44 44),Z3322,Z3322⟩⟩,⟨⟨(R (R (R Z492 u76 76) u90 90) u106 106),(R Z4582 u106 106),(R (R (R Z492 u76 76) u90 90) u106 106),(R (R (R Z492 u76 76) u90 90) u106 106)⟩,⟨(R u126 Z1541 126),(R (R (R (R Z5161 u20 20) u84 84) u107 107) u117 117),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2607,Z6602,Z2607,Z2607⟩,⟨Z3527,(R Z7440 u44 44),Z3527,Z3527⟩⟩,⟨⟨(R u7 Z714 7),(R Z4777 u76 76),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1765,(R (R (R Z5373 u90 90) u106 106) u107 107),Z1765,Z1765⟩,⟨(R u62 (R u56 Z2786 56) 62),Z6795,(R u62 (R u56 Z2786 56) 62),(R u62 (R u56 Z2786 56) 62)⟩,⟨Z3757,(R (R Z7738 u28 28) u95 95),Z3757,Z3757⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4046 u76 76),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1051,(R Z4950 u90 90),Z1051,Z1051⟩,⟨(R u7 Z1995 7),(R Z5806 u107 107),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R (R (R Z3097 u28 28) u44 44) u64 64),Z6980,(R (R (R Z3097 u28 28) u44 44) u64 64),(R (R (R Z3097 u28 28) u44 44) u64 64)⟩⟩,⟨⟨(R u7 Z336 7),(R Z4263 u90 90),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R Z1232 u120 120),(R (R (R Z5086 u20 20) u84 84) u90 90),(R Z1232 u120 120),(R Z1232 u120 120)⟩,⟨Z2426,Z6206,Z2426,Z2426⟩,⟨Z3373,Z7195,Z3373,Z3373⟩⟩,⟨⟨(R (R Z572 u28 28) u44 44),(R Z4678 u117 117),(R (R Z572 u28 28) u44 44),(R (R Z572 u28 28) u44 44)⟩,⟨Z1643,(R (R (R Z5189 u20 20) u84 84) u117 117),Z1643,Z1643⟩,⟨Z2644,Z6713,Z2644,Z2644⟩,⟨Z3593,Z7510,Z3593,Z3593⟩⟩,⟨⟨Z774,(R Z4825 u76 76),Z774,Z774⟩,⟨(R Z1816 u107 107),Z5519,(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨Z2836,(R Z6835 u44 44),Z2836,Z2836⟩,⟨Z3789,(R Z7766 u28 28),Z3789,Z3789⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3861,(R Z7851 u44 44),(R u65 Z20 65)⟩,⟨Z811,(R (R Z4867 u76 76) u106 106),Z811,Z811⟩,⟨Z1859,(R Z5643 u117 117),Z1859,Z1859⟩,⟨(R u57 Z2939 57),(R Z6870 u44 44),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R (R (R Z4126 u20 20) u84 84) u90 90),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1105,(R Z5015 u106 106),Z1105,Z1105⟩,⟨(R u121 (R u109 Z2126 109) 121),Z5970,(R u121 (R u109 Z2126 109) 121),(R u121 (R u109 Z2126 109) 121)⟩,⟨(R u126 Z3205 126),Z7080,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R u1 Z398 1),Z4414,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u91 Z1377 91),(R (R Z5125 u20 20) u84 84),(R u91 Z1377 91),(R u91 Z1377 91)⟩,⟨(R Z2505 u104 104),(R Z6409 u28 28),(R Z2505 u104 104),(R Z2505 u104 104)⟩,⟨Z3434,(R Z7254 u28 28),Z3434,Z3434⟩⟩,⟨⟨(R Z673 u30 30),(R Z4740 u76 76),(R Z673 u30 30),(R Z673 u30 30)⟩,⟨(R u65 Z1698 65),(R Z5276 u106 106),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2668,(R Z6739 u95 95),Z2668,Z2668⟩,⟨Z3642,(R Z7614 u44 44),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3883,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z859,(R (R Z4909 u20 20) u84 84),Z859,Z859⟩,⟨Z1924,(R Z5716 u106 106),Z1924,Z1924⟩,⟨(R u121 Z2957 121),Z6894,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z294,(R (R Z4162 u20 20) u84 84),Z294,Z294⟩,⟨Z1128,(R Z5043 u117 117),Z1128,Z1128⟩,⟨(R (R Z2289 u106 106) u107 107),Z6030,(R (R Z2289 u106 106) u107 107),(R (R Z2289 u106 106) u107 107)⟩,⟨(R (R Z3261 u95 95) u125 125),(R (R Z7128 u28 28) u95 95),(R (R Z3261 u95 95) u125 125),(R (R Z3261 u95 95) u125 125)⟩⟩,⟨⟨Z452,Z4490,Z452,Z452⟩,⟨(R Z1471 u30 30),(R (R Z5146 u20 20) u84 84),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨Z2576,(R Z6519 u44 44),Z2576,Z2576⟩,⟨Z3489,Z7294,Z3489,Z3489⟩⟩,⟨⟨Z693,(R (R (R (R Z4759 u20 20) u76 76) u84 84) u107 107),Z693,Z693⟩,⟨Z1741,(R Z5350 u90 90),Z1741,Z1741⟩,⟨Z2735,Z6768,Z2735,Z2735⟩,⟨Z3708,(R Z7694 u28 28),Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z3995 u76 76),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z940 u20 20),(R Z4933 u117 117),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R Z1973 u104 104),(R Z5774 u106 106),(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨(R u57 Z3030 57),(R Z6923 u95 95),(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R u71 Z324 71),(R Z4191 u90 90),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u71 Z1171 71),(R (R Z5071 u20 20) u84 84),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R (R u109 Z2346 109) u125 125),(R Z6131 u28 28),(R (R u109 Z2346 109) u125 125),(R (R u109 Z2346 109) u125 125)⟩,⟨Z3327,(R Z7167 u44 44),Z3327,Z3327⟩⟩,⟨⟨Z515,(R Z4594 u107 107),Z515,Z515⟩,⟨Z1555,(R (R Z5173 u20 20) u84 84),Z1555,Z1555⟩,⟨Z2612,(R Z6638 u44 44),Z2612,Z2612⟩,⟨Z3545,(R Z7446 u28 28),Z3545,Z3545⟩⟩,⟨⟨(R u7 Z722 7),(R (R Z4792 u76 76) u90 90),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1779,(R (R Z5380 u90 90) u106 106),Z1779,Z1779⟩,⟨(R u62 Z2792 62),(R Z6808 u28 28),(R u62 Z2792 62),(R u62 Z2792 62)⟩,⟨Z3762,(R Z7745 u28 28),Z3762,Z3762⟩⟩⟩,⟨⟨⟨Z163,(R Z4059 u90 90),Z163,Z163⟩,⟨(R Z1073 u117 117),(R Z4970 u107 107),(R Z1073 u117 117),(R Z1073 u117 117)⟩,⟨(R u71 Z2018 71),(R Z5839 u117 117),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z3116,Z6990,Z3116,Z3116⟩⟩,⟨⟨(R u7 Z340 7),(R (R Z4279 u90 90) u107 107),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u57 Z1242 57),(R (R Z5104 u20 20) u84 84),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2435,Z6294,Z2435,Z2435⟩,⟨Z3382,Z7204,Z3382,Z3382⟩⟩,⟨⟨(R Z623 u45 45),Z4690,(R Z623 u45 45),(R Z623 u45 45)⟩,⟨Z1650,(R (R Z5198 u90 90) u106 106),Z1650,Z1650⟩,⟨Z2648,Z6719,Z2648,Z2648⟩,⟨Z3609,Z7520,Z3609,Z3609⟩⟩,⟨⟨Z780,(R Z4832 u76 76),Z780,Z780⟩,⟨Z1821,(R (R Z5542 u106 106) u107 107),Z1821,Z1821⟩,⟨(R (R Z2873 u117 117) u120 120),(R Z6841 u28 28),(R (R Z2873 u117 117) u120 120),(R (R Z2873 u117 117) u120 120)⟩,⟨Z3805,(R Z7780 u95 95),Z3805,Z3805⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3826,(R Z7814 u44 44),(R u1 Z6 1)⟩,⟨Z788,(R (R Z4839 u76 76) u106 106),Z788,Z788⟩,⟨(R u40 Z1830 40),(R Z5558 u107 107),(R u40 Z1830 40),(R u40 Z1830 40)⟩,⟨(R u56 Z2882 56),(R Z6848 u95 95),(R u56 Z2882 56),(R u56 Z2882 56)⟩⟩,⟨⟨(R Z189 u76 76),(R Z4083 u106 106),(R Z189 u76 76),(R Z189 u76 76)⟩,⟨Z1079,Z4985,Z1079,Z1079⟩,⟨(R u56 (R u40 Z2033 40) 56),(R Z5858 u117 117),(R u56 (R u40 Z2033 40) 56),(R u56 (R u40 Z2033 40) 56)⟩,⟨Z3121,Z7038,Z3121,Z3121⟩⟩,⟨⟨(R u71 Z361 71),Z4371,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u121 (R u91 Z1277 91) 121),(R (R (R Z5111 u20 20) u84 84) u117 117),(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨(R u40 Z2463 40),Z6350,(R u40 Z2463 40),(R u40 Z2463 40)⟩,⟨Z3390,Z7227,Z3390,Z3390⟩⟩,⟨⟨Z631,(R Z4719 u117 117),Z631,Z631⟩,⟨(R Z1655 u95 95),(R Z5207 u90 90),(R Z1655 u95 95),(R Z1655 u95 95)⟩,⟨Z2656,Z6724,Z2656,Z2656⟩,⟨Z3615,(R Z7568 u28 28),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3868,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u1 Z825 1),(R Z4887 u76 76),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R Z1867 u104 104),(R Z5674 u107 107),(R Z1867 u104 104),(R Z1867 u104 104)⟩,⟨(R u57 Z2944 57),Z6881,(R u57 Z2944 57),(R u57 Z2944 57)⟩⟩,⟨⟨Z267,(R (R Z4138 u20 20) u84 84),Z267,Z267⟩,⟨Z1114,(R Z5022 u107 107),Z1114,Z1114⟩,⟨(R Z2161 u46 46),(R Z5991 u28 28),(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨(R u126 (R Z3210 u125 125) 126),Z7093,(R u126 (R Z3210 u125 125) 126),(R u126 (R Z3210 u125 125) 126)⟩⟩,⟨⟨(R u65 Z421 65),Z4427,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R (R u91 Z1390 91) u95 95),(R (R Z5131 u20 20) u84 84),(R (R u91 Z1390 91) u95 95),(R (R u91 Z1390 91) u95 95)⟩,⟨(R u57 Z2515 57),Z6426,(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3446,(R Z7263 u95 95),Z3446,Z3446⟩⟩,⟨⟨Z679,(R Z4746 u76 76),Z679,Z679⟩,⟨Z1712,(R Z5299 u117 117),Z1712,Z1712⟩,⟨(R u56 Z2683 56),Z6745,(R u56 Z2683 56),(R u56 Z2683 56)⟩,⟨Z3651,Z7636,Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z3903 u20 20) u84 84),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z887 u20 20),(R (R Z4915 u20 20) u84 84),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R u40 Z1937 40),Z5741,(R u40 Z1937 40),(R u40 Z1937 40)⟩,⟨(R u62 (R u57 Z2966 57) 62),Z6900,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R u7 Z304 7),(R (R Z4170 u20 20) u84 84),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u7 Z1139 7),(R (R (R Z5057 u20 20) u84 84) u90 90),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R (R Z2294 u76 76) u106 106),Z6094,(R (R Z2294 u76 76) u106 106),(R (R Z2294 u76 76) u106 106)⟩,⟨(R u126 Z3302 126),(R Z7136 u28 28),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨Z462,(R Z4519 u107 107),Z462,Z462⟩,⟨(R (R Z1496 u95 95) u125 125),(R (R (R Z5152 u20 20) u84 84) u106 106),(R (R Z1496 u95 95) u125 125),(R (R Z1496 u95 95) u125 125)⟩,⟨Z2586,(R (R Z6553 u28 28) u44 44),Z2586,Z2586⟩,⟨Z3501,(R Z7334 u95 95),Z3501,Z3501⟩⟩,⟨⟨Z702,(R (R (R Z4766 u20 20) u76 76) u84 84),Z702,Z702⟩,⟨Z1757,(R (R Z5363 u90 90) u106 106),Z1757,Z1757⟩,⟨Z2744,(R Z6783 u28 28),Z2744,Z2744⟩,⟨Z3716,(R Z7703 u95 95),Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z4010 u76 76) u106 106),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u91 Z961 91),(R Z4941 u90 90),(R u91 Z961 91),(R u91 Z961 91)⟩,⟨(R u40 (R u7 Z1981 7) 40),(R (R Z5784 u106 106) u117 117),(R u40 (R u7 Z1981 7) 40),(R u40 (R u7 Z1981 7) 40)⟩,⟨(R u121 Z3055 121),Z6952,(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨(R u71 Z329 71),Z4227,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u56 Z1197 56),(R (R (R Z5077 u20 20) u84 84) u90 90),(R u56 Z1197 56),(R u56 Z1197 56)⟩,⟨(R u126 Z2388 126),Z6162,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3351,Z7177,Z3351,Z3351⟩⟩,⟨⟨(R (R Z541 u76 76) u107 107),(R Z4618 u107 107),(R (R Z541 u76 76) u107 107),(R (R Z541 u76 76) u107 107)⟩,⟨(R Z1578 u27 27),(R (R (R Z5179 u20 20) u84 84) u117 117),(R Z1578 u27 27),(R Z1578 u27 27)⟩,⟨Z2629,Z6670,Z2629,Z2629⟩,⟨Z3564,(R Z7470 u44 44),Z3564,Z3564⟩⟩,⟨⟨(R u71 Z740 71),(R (R Z4798 u76 76) u90 90),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1791,(R (R Z5389 u90 90) u107 107),Z1791,Z1791⟩,⟨Z2825,Z6821,Z2825,Z2825⟩,⟨Z3776,(R Z7752 u28 28),Z3776,Z3776⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3833,(R Z7827 u44 44),(R u1 Z13 1)⟩,⟨Z800,(R (R Z4850 u76 76) u107 107),Z800,Z800⟩,⟨Z1846,Z5586,Z1846,Z1846⟩,⟨(R u56 (R u40 Z2890 40) 56),Z6856,(R u56 (R u40 Z2890 40) 56),(R u56 (R u40 Z2890 40) 56)⟩⟩,⟨⟨(R (R Z193 u76 76) u84 84),Z4095,(R (R Z193 u76 76) u84 84),(R (R Z193 u76 76) u84 84)⟩,⟨Z1092,Z4996,Z1092,Z1092⟩,⟨(R u56 (R u40 Z2044 40) 56),(R Z5871 u117 117),(R u56 (R u40 Z2044 40) 56),(R u56 (R u40 Z2044 40) 56)⟩,⟨(R u62 Z3181 62),(R Z7049 u44 44),(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨(R u71 Z366 71),(R Z4383 u106 106),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R (R Z1311 u28 28) u30 30),(R (R Z5116 u20 20) u84 84),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨Z2487,Z6370,Z2487,Z2487⟩,⟨Z3422,(R Z7238 u28 28),Z3422,Z3422⟩⟩,⟨⟨(R u109 Z644 109),Z4731,(R u109 Z644 109),(R u109 Z644 109)⟩,⟨(R u1 Z1666 1),Z5252,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2661,Z6731,Z2661,Z2661⟩,⟨Z3619,(R Z7590 u28 28),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3876,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u65 Z845 65),(R Z4893 u76 76),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R Z1893 u45 45),Z5696,(R Z1893 u45 45),(R Z1893 u45 45)⟩,⟨(R u57 Z2948 57),Z6887,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z287,(R (R Z4145 u20 20) u84 84),Z287,Z287⟩,⟨Z1119,(R Z5027 u107 107),Z1119,Z1119⟩,⟨Z2204,(R Z6014 u44 44),Z2204,Z2204⟩,⟨(R Z3233 u64 64),(R Z7108 u28 28),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u65 Z428 65),Z4443,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u91 Z1427 91),(R (R Z5137 u20 20) u84 84),(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R u121 Z2541 121),Z6486,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3455,Z7275,Z3455,Z3455⟩⟩,⟨⟨Z683,(R (R (R Z4751 u20 20) u76 76) u84 84),Z683,Z683⟩,⟨Z1724,(R (R Z5330 u90 90) u106 106),Z1724,Z1724⟩,⟨Z2700,Z6751,Z2700,Z2700⟩,⟨Z3670,(R Z7663 u44 44),Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z3975 u76 76),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R (R Z912 u84 84) u90 90),(R Z4921 u90 90),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z1956,(R Z5749 u117 117),Z1956,Z1956⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6906,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u7 Z316 7),(R (R (R Z4175 u20 20) u84 84) u117 117),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u7 Z1146 7),(R (R Z5062 u20 20) u84 84),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u109 Z2332 109),Z6110,(R u109 Z2332 109),(R u109 Z2332 109)⟩,⟨Z3318,Z7146,Z3318,Z3318⟩⟩,⟨⟨(R (R (R Z489 u76 76) u90 90) u106 106),(R (R Z4554 u106 106) u107 107),(R (R (R Z489 u76 76) u90 90) u106 106),(R (R (R Z489 u76 76) u90 90) u106 106)⟩,⟨(R u126 Z1530 126),(R (R (R Z5158 u20 20) u84 84) u107 107),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨Z2599,(R Z6565 u28 28),Z2599,Z2599⟩,⟨Z3519,(R Z7413 u28 28),Z3519,Z3519⟩⟩,⟨⟨(R u7 Z707 7),(R Z4771 u76 76),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R Z1762 u106 106),(R (R Z5369 u90 90) u117 117),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u62 Z2780 62),Z6790,(R u62 Z2780 62),(R u62 Z2780 62)⟩,⟨Z3753,Z7721,Z3753,Z3753⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4026 u76 76),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1034,(R Z4946 u90 90),Z1034,Z1034⟩,⟨(R u7 Z1990 7),(R Z5801 u107 107),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R (R Z3092 u44 44) u64 64),Z6975,(R (R Z3092 u44 44) u64 64),(R (R Z3092 u44 44) u64 64)⟩⟩,⟨⟨(R u71 Z333 71),Z4251,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R Z1229 u84 84),(R (R (R Z5082 u20 20) u84 84) u90 90),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨Z2407,Z6190,Z2407,Z2407⟩,⟨Z3357,Z7190,Z3357,Z3357⟩⟩,⟨⟨Z557,Z4665,Z557,Z557⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R Z5185 u20 20) u84 84),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2640,(R Z6698 u44 44),Z2640,Z2640⟩,⟨Z3570,(R Z7491 u28 28),Z3570,Z3570⟩⟩,⟨⟨Z758,(R Z4820 u76 76),Z758,Z758⟩,⟨(R Z1813 u107 107),(R Z5407 u90 90),(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨(R u56 Z2830 56),Z6828,(R u56 Z2830 56),(R u56 Z2830 56)⟩,⟨Z3784,(R (R Z7763 u28 28) u44 44),Z3784,Z3784⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3858,(R Z7838 u44 44),(R u1 Z17 1)⟩,⟨(R Z807 u76 76),(R (R Z4863 u76 76) u106 106),(R Z807 u76 76),(R Z807 u76 76)⟩,⟨Z1853,Z5637,Z1853,Z1853⟩,⟨(R u57 Z2933 57),(R Z6865 u44 44),(R u57 Z2933 57),(R u57 Z2933 57)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z4118,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R Z1101 u30 30),(R Z5008 u117 117),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R u40 Z2052 40),Z5958,(R u40 Z2052 40),(R u40 Z2052 40)⟩,⟨(R u126 Z3202 126),(R Z7072 u28 28),(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4407 u117 117),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u91 Z1370 91),(R (R Z5121 u20 20) u84 84),(R u91 Z1370 91),(R u91 Z1370 91)⟩,⟨(R Z2501 u104 104),Z6398,(R Z2501 u104 104),(R Z2501 u104 104)⟩,⟨Z3428,(R Z7249 u28 28),Z3428,Z3428⟩⟩,⟨⟨Z654,(R Z4737 u76 76),Z654,Z654⟩,⟨(R u65 Z1692 65),(R Z5264 u117 117),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2665,Z6735,Z2665,Z2665⟩,⟨Z3635,(R Z7595 u28 28),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3880,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u65 Z853 65),(R (R (R Z4905 u20 20) u84 84) u90 90),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u109 Z1899 109),(R (R Z5708 u106 106) u107 107),(R u109 Z1899 109),(R u109 Z1899 109)⟩,⟨(R u121 Z2953 121),(R Z6891 u28 28),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨Z291,(R (R (R Z4152 u20 20) u84 84) u106 106),Z291,Z291⟩,⟨Z1125,Z5040,Z1125,Z1125⟩,⟨(R Z2210 u44 44),Z6023,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨(R Z3258 u125 125),(R Z7124 u44 44),(R Z3258 u125 125),(R Z3258 u125 125)⟩⟩,⟨⟨Z440,Z4467,Z440,Z440⟩,⟨Z1461,(R (R Z5142 u20 20) u84 84),Z1461,Z1461⟩,⟨(R Z2556 u117 117),Z6506,(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3470,(R Z7287 u44 44),Z3470,Z3470⟩⟩,⟨⟨Z690,(R (R (R Z4756 u20 20) u76 76) u84 84),Z690,Z690⟩,⟨Z1735,(R Z5339 u90 90),Z1735,Z1735⟩,⟨(R (R Z2715 u84 84) u120 120),Z6757,(R (R Z2715 u84 84) u120 120),(R (R Z2715 u84 84) u120 120)⟩,⟨Z3691,(R Z7690 u28 28),Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z3983 u76 76),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R (R Z916 u84 84) u90 90),(R Z4927 u106 106),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z1969,(R (R Z5759 u106 106) u107 107),Z1969,Z1969⟩,⟨(R u57 Z3020 57),Z6911,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u71 Z320 71),(R (R Z4183 u20 20) u84 84),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u71 Z1161 71),(R (R Z5067 u20 20) u84 84),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R (R u109 Z2342 109) u125 125),Z6126,(R (R u109 Z2342 109) u125 125),(R (R u109 Z2342 109) u125 125)⟩,⟨Z3323,Z7155,Z3323,Z3323⟩⟩,⟨⟨Z493,(R Z4583 u106 106),Z493,Z493⟩,⟨(R u126 Z1542 126),(R (R (R Z5163 u20 20) u84 84) u107 107),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨Z2608,(R Z6614 u44 44),Z2608,Z2608⟩,⟨Z3530,Z7442,Z3530,Z3530⟩⟩,⟨⟨(R u7 Z716 7),(R (R Z4780 u76 76) u117 117),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1767,(R (R Z5376 u90 90) u106 106),Z1767,Z1767⟩,⟨(R u62 (R u56 Z2787 56) 62),(R Z6796 u28 28),(R u62 (R u56 Z2787 56) 62),(R u62 (R u56 Z2787 56) 62)⟩,⟨Z3758,(R (R Z7739 u28 28) u95 95),Z3758,Z3758⟩⟩⟩,⟨⟨⟨Z141,(R (R Z4051 u20 20) u84 84),Z141,Z141⟩,⟨Z1054,(R Z4951 u90 90),Z1054,Z1054⟩,⟨(R u7 Z1996 7),(R Z5810 u107 107),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z3102,(R Z6982 u28 28),Z3102,Z3102⟩⟩,⟨⟨(R u7 Z337 7),(R (R Z4274 u90 90) u106 106),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R (R Z1233 u84 84) u120 120),(R (R (R Z5087 u20 20) u84 84) u90 90),(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨(R u109 Z2429 109),(R Z6218 u44 44),(R u109 Z2429 109),(R u109 Z2429 109)⟩,⟨Z3375,(R Z7198 u44 44),Z3375,Z3375⟩⟩,⟨⟨Z599,(R Z4679 u117 117),Z599,Z599⟩,⟨Z1644,(R (R Z5192 u20 20) u84 84),Z1644,Z1644⟩,⟨Z2645,Z6715,Z2645,Z2645⟩,⟨Z3594,(R Z7512 u28 28),Z3594,Z3594⟩⟩,⟨⟨Z775,(R (R Z4828 u76 76) u106 106),Z775,Z775⟩,⟨(R Z1817 u107 107),(R Z5532 u106 106),(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨Z2868,Z6837,Z2868,Z2868⟩,⟨Z3800,(R Z7767 u28 28),Z3800,Z3800⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3862,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u1 Z814 1),(R (R Z4869 u76 76) u107 107),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1860,Z5652,Z1860,Z1860⟩,⟨(R u57 Z2940 57),Z6872,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R (R (R Z4127 u20 20) u84 84) u90 90),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1106,(R Z5016 u106 106),Z1106,Z1106⟩,⟨(R u121 (R u109 Z2128 109) 121),Z5974,(R u121 (R u109 Z2128 109) 121),(R u121 (R u109 Z2128 109) 121)⟩,⟨(R u126 Z3206 126),Z7083,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R u1 Z401 1),Z4415,(R u1 Z401 1),(R u1 Z401 1)⟩,⟨(R u91 Z1381 91),(R (R Z5126 u20 20) u84 84),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R Z2506 u104 104),(R Z6410 u28 28),(R Z2506 u104 104),(R Z2506 u104 104)⟩,⟨Z3437,(R Z7255 u28 28),Z3437,Z3437⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R (R Z4741 u76 76) u106 106),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨(R u65 Z1700 65),(R (R Z5281 u107 107) u117 117),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u56 Z2671 56),Z6740,(R u56 Z2671 56),(R u56 Z2671 56)⟩,⟨Z3644,Z7616,Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3884,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z864,(R (R Z4910 u20 20) u84 84),Z864,Z864⟩,⟨(R u40 Z1925 40),(R (R Z5721 u107 107) u117 117),(R u40 Z1925 40),(R u40 Z1925 40)⟩,⟨(R u121 Z2961 121),Z6895,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z295,(R (R Z4163 u20 20) u84 84),Z295,Z295⟩,⟨Z1129,(R Z5047 u117 117),Z1129,Z1129⟩,⟨(R (R (R Z2290 u76 76) u106 106) u107 107),Z6031,(R (R (R Z2290 u76 76) u106 106) u107 107),(R (R (R Z2290 u76 76) u106 106) u107 107)⟩,⟨(R (R Z3263 u95 95) u125 125),(R Z7129 u28 28),(R (R Z3263 u95 95) u125 125),(R (R Z3263 u95 95) u125 125)⟩⟩,⟨⟨Z453,Z4491,Z453,Z453⟩,⟨(R Z1472 u30 30),(R (R Z5147 u20 20) u84 84),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨Z2579,Z6526,Z2579,Z2579⟩,⟨Z3491,Z7295,Z3491,Z3491⟩⟩,⟨⟨Z695,(R (R (R Z4761 u20 20) u76 76) u84 84),Z695,Z695⟩,⟨Z1744,(R Z5351 u90 90),Z1744,Z1744⟩,⟨Z2738,Z6772,Z2738,Z2738⟩,⟨Z3710,(R Z7695 u28 28),Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z3998 u76 76),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R (R Z941 u20 20) u27 27),Z4935,(R (R Z941 u20 20) u27 27),(R (R Z941 u20 20) u27 27)⟩,⟨(R Z1974 u104 104),(R (R Z5775 u106 106) u117 117),(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R u57 Z3032 57),(R Z6928 u44 44),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u71 Z325 71),Z4199,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u71 Z1174 71),(R (R Z5072 u20 20) u84 84),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R (R u109 Z2347 109) u125 125),Z6138,(R (R u109 Z2347 109) u125 125),(R (R u109 Z2347 109) u125 125)⟩,⟨Z3328,(R Z7168 u44 44),Z3328,Z3328⟩⟩,⟨⟨(R Z517 u27 27),(R Z4598 u107 107),(R Z517 u27 27),(R Z517 u27 27)⟩,⟨Z1557,(R (R (R Z5174 u20 20) u84 84) u117 117),Z1557,Z1557⟩,⟨Z2613,(R Z6639 u44 44),Z2613,Z2613⟩,⟨Z3546,(R Z7450 u28 28),Z3546,Z3546⟩⟩,⟨⟨(R u7 Z723 7),(R (R Z4793 u76 76) u90 90),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1782,(R (R Z5381 u90 90) u106 106),Z1782,Z1782⟩,⟨(R u126 Z2815 126),Z6811,(R u126 Z2815 126),(R u126 Z2815 126)⟩,⟨Z3763,(R Z7746 u28 28),Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z4067,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R Z1074 u117 117),(R Z4975 u117 117),(R Z1074 u117 117),(R Z1074 u117 117)⟩,⟨(R u71 Z2019 71),Z5842,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z3117,(R (R Z6997 u28 28) u44 44),Z3117,Z3117⟩⟩,⟨⟨(R u40 (R u7 Z341 7) 40),(R Z4306 u90 90),(R u40 (R u7 Z341 7) 40),(R u40 (R u7 Z341 7) 40)⟩,⟨(R u57 Z1244 57),(R (R (R Z5105 u20 20) u84 84) u106 106),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R u109 Z2441 109),(R Z6310 u28 28),(R u109 Z2441 109),(R u109 Z2441 109)⟩,⟨Z3384,(R Z7205 u28 28),Z3384,Z3384⟩⟩,⟨⟨(R Z625 u45 45),Z4691,(R Z625 u45 45),(R Z625 u45 45)⟩,⟨Z1651,(R (R Z5199 u90 90) u107 107),Z1651,Z1651⟩,⟨Z2649,Z6720,Z2649,Z2649⟩,⟨Z3610,(R Z7524 u28 28),Z3610,Z3610⟩⟩,⟨⟨Z782,(R Z4833 u76 76),Z782,Z782⟩,⟨Z1822,(R (R Z5547 u106 106) u117 117),Z1822,Z1822⟩,⟨(R (R Z2874 u117 117) u120 120),(R (R Z6844 u28 28) u44 44),(R (R Z2874 u117 117) u120 120),(R (R Z2874 u117 117) u120 120)⟩,⟨Z3806,(R Z7799 u44 44),Z3806,Z3806⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32329 ok32329)
