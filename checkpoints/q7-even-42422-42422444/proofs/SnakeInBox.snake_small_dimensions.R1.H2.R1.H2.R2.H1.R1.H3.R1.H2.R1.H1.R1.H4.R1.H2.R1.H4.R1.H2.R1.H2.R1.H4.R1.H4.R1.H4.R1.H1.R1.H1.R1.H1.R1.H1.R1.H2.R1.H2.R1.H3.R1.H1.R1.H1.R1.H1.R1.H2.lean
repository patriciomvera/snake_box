import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1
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
private def s37181 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 10469212171) (lf 1071953478270435348) (lf 90117)) (node (lf 30239724199971) (lf 1035933474257109032) (lf 30239724199971) (lf 30239724199971)) (node (lf 99739700883462732043010058) (lf 8265060189303468556360) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 7449960495) (lf 1130522265135022122) (lf 7449960495) (lf 7449960495))) (node (node (lf 221195) (lf 1116994971498381370) (lf 855775192826560538) (lf 221195)) (node (lf 7449468967) (lf 8412580083304722071596) (lf 7449468967) (lf 7449468967)) (node (lf 123709085524113) (lf 1035951066443415636) (lf 123709085524113) (lf 123709085524113)) (node (lf 2105581) (lf 828739306377019400) (lf 2105581) (lf 2105581))) (node (node (lf 945853788350218387) (lf 1117018060974129252) (lf 828755801064947750) (lf 945853788350218387)) (node (lf 12953559227) (lf 688180) (lf 12953559227) (lf 12953559227)) (node (lf 745557) (lf 1103492968507588616) (lf 745557) (lf 745557)) (node (lf 3277089) (lf 882802293115224072) (lf 3277089) (lf 3277089))) (node (node (lf 2214846491) (lf 8043699236229295472668) (lf 999910180299456586) (lf 2214846491)) (node (lf 97926681115941660810297348) (lf 7527136375461634375738) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 130307766132901) (lf 137999715434522) (lf 130307766132901) (lf 130307766132901)) (node (lf 3342673) (lf 1044912086343483404) (lf 3342673) (lf 3342673)))) (node (node (node (lf 1138823) (lf 136348770959400) (lf 765694402843852822) (lf 1138823)) (node (lf 1333122667058085924) (lf 1117004865827602472) (lf 1333122667058085924) (lf 1333122667058085924)) (node (lf 5167996941) (lf 119860189937736) (lf 5167996941) (lf 5167996941)) (node (lf 1666396739890462770) (lf 134705745100904) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 112711552966797) (lf 13422878792) (lf 96768163627040) (lf 112711552966797)) (node (lf 12282388627) (lf 11543429164) (lf 12282388627) (lf 12282388627)) (node (lf 119860928987282) (lf 1035951066443415638) (lf 119860928987282) (lf 119860928987282)) (node (lf 3260675) (lf 8559955857719852957704) (lf 3260675) (lf 3260675))) (node (node (lf 10256777044239291965458) (lf 16643981323) (lf 999900283486847014) (lf 10256777044239291965458)) (node (lf 11732412989545260630046) (lf 868404) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 123710025195727) (lf 1130494775330652172) (lf 123710025195727) (lf 123710025195727)) (node (lf 3260715) (lf 7674728314962298044424) (lf 3260715) (lf 3260715))) (node (node (lf 53330676293649) (lf 1026906483659030556) (lf 8560226109981379395658) (lf 53330676293649)) (node (lf 5839118409) (lf 1008908577555513402) (lf 5839118409) (lf 5839118409)) (node (lf 131407277777063) (lf 138000118136864) (lf 131407277777063) (lf 131407277777063)) (node (lf 3359079) (lf 936845488912203788) (lf 3359079) (lf 3359079)))) (node (node (node (lf 1409392645) (lf 11543830572) (lf 855780696290476054) (lf 1409392645)) (node (lf 102266058326154) (lf 14630469672) (lf 102266058326154) (lf 102266058326154)) (node (lf 1062963875027648652) (lf 1117004865827668044) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 9224480056518695862450) (lf 1130522266477199422) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 1302673) (lf 5772050443) (lf 936853181466918944) (lf 1302673)) (node (lf 105015777091735) (lf 100062672109620) (lf 105015777091735) (lf 105015777091735)) (node (lf 1777753) (lf 9150612004428334268512) (lf 1777753) (lf 1777753)) (node (lf 3293449) (lf 101164196773896) (lf 3293449) (lf 3293449))) (node (node (lf 118757323341960) (lf 94568469331996) (lf 1044936280029069354) (lf 118757323341960)) (node (lf 106115691389105) (lf 9150485880549023481910) (lf 106115691389105) (lf 106115691389105)) (node (lf 53332287299617) (lf 1130494775867523092) (lf 53332287299617) (lf 53332287299617)) (node (lf 3391803) (lf 666609712409772044) (lf 3391803) (lf 3391803))) (node (node (lf 15235063971) (lf 1008900880973791272) (lf 15235063971) (lf 15235063971)) (node (lf 5973286921) (lf 7527172407557188288576) (lf 5973286921) (lf 5973286921)) (node (lf 7047274537) (lf 1130496975964553252) (lf 7047274537) (lf 7047274537)) (node (lf 3252619) (lf 8191291194421656813580) (lf 3252619) (lf 3252619)))) (node (node (node (lf 7231862348606289805445) (lf 1035927978913873974) (lf 8560172038198548529174) (lf 7231862348606289805445)) (node (lf 97318390243469) (lf 1008900880973856812) (lf 97318390243469) (lf 97318390243469)) (node (lf 16040714443) (lf 126457528238156) (lf 16040714443) (lf 16040714443)) (node (lf 206716307161176) (lf 1130525566220091472) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 11879456909) (lf 126452897726550) (lf 792727003911766052) (lf 11879456909)) (node (lf 12953526455) (lf 109956800512052) (lf 12953526455) (lf 12953526455)) (node (lf 16711885001) (lf 1130484879457419272) (lf 16711885001) (lf 16711885001)) (node (lf 3227925) (lf 7674584199774221926408) (lf 3227925) (lf 3227925))) (node (node (lf 18143888236565) (lf 837755298369716252) (lf 999906881227702340) (lf 18143888236565)) (node (lf 811075) (lf 12214517814) (lf 811075) (lf 811075)) (node (lf 15504023779) (lf 1130496975025029142) (lf 15504023779) (lf 15504023779)) (node (lf 3162439) (lf 792716007184711692) (lf 3162439) (lf 3162439))) (node (node (lf 29140078338053) (lf 100061195714600) (lf 29140078338053) (lf 29140078338053)) (node (lf 128106595131529) (lf 12885590080) (lf 128106595131529) (lf 128106595131529)) (node (lf 136355080093924) (lf 1103489671985922086) (lf 136355080093924) (lf 136355080093924)) (node (lf 85764591550475) (lf 1071938082556870676) (lf 85764591550475) (lf 85764591550475))))) (node (node (node (node (lf 155659) (lf 100064618266664) (lf 8191237155624174780436) (lf 155659)) (node (lf 10847144912192706764834) (lf 918844280247222312) (lf 10847144912192706764834) (lf 10847144912192706764834)) (node (lf 120410416455883) (lf 981894675970031688) (lf 120410416455883) (lf 120410416455883)) (node (lf 16040902862) (lf 16845832368) (lf 16040902862) (lf 16040902862))) (node (node (lf 1400971) (lf 1116998270033264704) (lf 972870983906312218) (lf 1400971)) (node (lf 12886352044) (lf 9150485875051465343020) (lf 12886352044) (lf 12886352044)) (node (lf 1008921229322190992) (lf 1117018059967332436) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 1941693) (lf 8190984947447971807240) (lf 1941693) (lf 1941693))) (node (node (lf 46732801187861) (lf 15301959780) (lf 101166882275366) (lf 46732801187861)) (node (lf 12953559197) (lf 136347495612468) (lf 12953559197) (lf 12953559197)) (node (lf 794701) (lf 1130522262853320712) (lf 794701) (lf 794701)) (node (lf 3162407) (lf 999895883427069960) (lf 3162407) (lf 3162407))) (node (node (lf 2080595991) (lf 918820093004709916) (lf 1044949475108126800) (lf 2080595991)) (node (lf 125907840311491) (lf 8486367067296275890234) (lf 125907840311491) (lf 125907840311491)) (node (lf 9003074085041039229092) (lf 16845832218) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3293529) (lf 8560027917512914272268) (lf 3293529) (lf 3293529)))) (node (node (node (lf 1204363) (lf 819749699241558060) (lf 999881586956779542) (lf 1204363)) (node (lf 32438747504683) (lf 123151745450024) (lf 32438747504683) (lf 32438747504683)) (node (lf 114912724082829) (lf 9150611991234194735176) (lf 114912724082829) (lf 114912724082829)) (node (lf 2007251) (lf 138001461477438) (lf 2007251) (lf 2007251))) (node (node (lf 7527046286980976582794) (lf 112159514853452) (lf 96768432095264) (lf 7527046286980976582794)) (node (lf 169328347856916) (lf 119858310889516) (lf 169328347856916) (lf 169328347856916)) (node (lf 46734814781461) (lf 15301640278) (lf 46734814781461) (lf 46734814781461)) (node (lf 3326211) (lf 792716006916276232) (lf 3326211) (lf 3326211))) (node (node (lf 819742003734659206) (lf 85767544438812) (lf 8191210143922015158310) (lf 819742003734659206)) (node (lf 105015911309471) (lf 837769591886659638) (lf 105015911309471) (lf 105015911309471)) (node (lf 1008928926708908190) (lf 138001058463756) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3440941) (lf 8191264170624869285896) (lf 3440941) (lf 3440941))) (node (node (lf 10625756967207516225552) (lf 119857237147676) (lf 8560262142076933308496) (lf 10625756967207516225552)) (node (lf 1468229559387750466) (lf 981886979388653626) (lf 1468229559387750466) (lf 1468229559387750466)) (node (lf 1108016365787996386) (lf 138001460477984) (lf 1108016365787996386) (lf 1108016365787996386)) (node (lf 3441003) (lf 1071953477733564428) (lf 3441003) (lf 3441003)))) (node (node (node (lf 4630683653) (lf 102263909990452) (lf 999895884366594070) (lf 4630683653)) (node (lf 164929764409356) (lf 15033172008) (lf 164929764409356) (lf 164929764409356)) (node (lf 6376005711) (lf 13690912844) (lf 6376005711) (lf 6376005711)) (node (lf 8121147479) (lf 1130517868833275972) (lf 8121147479) (lf 8121147479))) (node (node (lf 1302663) (lf 126452897726548) (lf 999906875724562464) (lf 1302663)) (node (lf 105015642841255) (lf 1008908577555300404) (lf 105015642841255) (lf 105015642841255)) (node (lf 53332287348809) (lf 136354475212896) (lf 53332287348809) (lf 53332287348809)) (node (lf 3244301) (lf 747672307484590088) (lf 3244301) (lf 3244301))) (node (node (lf 118759605043336) (lf 1008892084880834588) (lf 111063023878218) (lf 118759605043336)) (node (lf 869299194305118384) (lf 8043699250522946633782) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 141302345441489) (lf 1130507970007253012) (lf 141302345441489) (lf 141302345441489)) (node (lf 3309887) (lf 6272559594774731063308) (lf 3309887) (lf 3309887))) (node (node (lf 12013887651) (lf 105557411659816) (lf 12013887651) (lf 12013887651)) (node (lf 44535120437257) (lf 109964048269376) (lf 44535120437257) (lf 44535120437257)) (node (lf 66527500738633) (lf 1130507971080994852) (lf 66527500738633) (lf 66527500738633)) (node (lf 3449251) (lf 792716007721582612) (lf 3449251) (lf 3449251)))) (node (node (node (lf 1122313) (lf 12214919222) (lf 7969930271034297679894) (lf 1122313)) (node (lf 103915460010125) (lf 819749695819005996) (lf 103915460010125) (lf 103915460010125)) (node (lf 5436465225) (lf 123151745466452) (lf 5436465225) (lf 5436465225)) (node (lf 136904835801273) (lf 1103503968992739416) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 14027202705) (lf 1008926172627337306) (lf 909823892758544420) (lf 14027202705)) (node (lf 136352328261814) (lf 13422362676) (lf 136352328261814) (lf 136352328261814)) (node (lf 6376087579) (lf 137997836353544) (lf 6376087579) (lf 6376087579)) (node (lf 3227927) (lf 7010510420318724866056) (lf 3227927) (lf 3227927))) (node (node (lf 1946378261) (lf 864776895999770652) (lf 972891880533196880) (lf 1946378261)) (node (lf 14161633475) (lf 9150566945342316298294) (lf 14161633475) (lf 14161633475)) (node (lf 15504007331) (lf 1130507970141470742) (lf 15504007331) (lf 15504007331)) (node (lf 3293511) (lf 8559964867118130970636) (lf 3293511) (lf 3293511))) (node (node (lf 125905692565667) (lf 1116992771199516712) (lf 125905692565667) (lf 125905692565667)) (node (lf 128107668906121) (lf 119859653066816) (lf 128107668906121) (lf 128107668906121)) (node (lf 136355080077512) (lf 1103500667102363686) (lf 136355080077512) (lf 136355080077512)) (node (lf 900805696441352220) (lf 828753600833699860) (lf 900805696441352220) (lf 900805696441352220))))) (node (node (node (node (lf 548883) (lf 9328820264) (lf 7969930269934786052116) (lf 548883)) (node (lf 100066766635142) (lf 1035937872303685672) (lf 100066766635142) (lf 100066766635142)) (node (lf 981897982156300426) (lf 1117002666804412488) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 7449944145) (lf 138001864065092) (lf 7449944145) (lf 7449944145))) (node (node (lf 80999653353768227677749252) (lf 918844284206678088) (lf 114361557975066) (lf 80999653353768227677749252)) (node (lf 1466419) (lf 112161729380396) (lf 1466419) (lf 1466419)) (node (lf 5839167571) (lf 868436) (lf 5839167571) (lf 5839167571)) (node (lf 17248821441) (lf 6124985639985762959368) (lf 17248821441) (lf 17248821441))) (node (node (lf 10537312389) (lf 15436144742) (lf 972874287676063782) (lf 10537312389)) (node (lf 35738356244527) (lf 14630469684) (lf 35738356244527) (lf 35738356244527)) (node (lf 630813) (lf 1130534357481406472) (lf 630813) (lf 630813)) (node (lf 3309863) (lf 882806691161735176) (lf 3309863) (lf 3309863))) (node (node (lf 6375596055) (lf 1008892084881096732) (lf 8191237178713918963774) (lf 6375596055)) (node (lf 1026932878649893058) (lf 109963645616186) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 1892455) (lf 138002668584986) (lf 1892455) (lf 1892455)) (node (lf 3277151) (lf 7674593209172499939340) (lf 3277151) (lf 3277151)))) (node (node (node (lf 1597587) (lf 918828887084204043) (lf 1044917583901622294) (lf 1597587)) (node (lf 90068884478223274941366282) (lf 136347495596072) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 130306155323589) (lf 1117002666804592712) (lf 130306155323589) (lf 130306155323589)) (node (lf 2023635) (lf 138003608961118) (lf 2023635) (lf 2023635))) (node (node (lf 647185) (lf 1026932874287022156) (lf 114361021104160) (lf 647185)) (node (lf 30239992635415) (lf 125355869110316) (lf 30239992635415) (lf 30239992635415)) (node (lf 5704818709) (lf 1008926170412744794) (lf 5704818709) (lf 5704818709)) (node (lf 3482023) (lf 7674521149379438624776) (lf 3482023) (lf 3482023))) (node (node (lf 12416376969) (lf 1035913683047612444) (lf 7969930279830390702118) (lf 12416376969)) (node (lf 105565935550622) (lf 837769593363054646) (lf 105565935550622) (lf 105565935550622)) (node (lf 6510338129) (lf 1130517865075179532) (lf 6510338129) (lf 6510338129)) (node (lf 3391797) (lf 8560226073697495678984) (lf 3391797) (lf 3391797))) (node (node (lf 2885984291) (lf 125354795368476) (lf 2885984291) (lf 2885984291)) (node (lf 5436416069) (lf 981886980462428218) (lf 5436416069) (lf 5436416069)) (node (lf 1108016365787996326) (lf 134704133701664) (lf 1108016365787996326) (lf 1108016365787996326)) (node (lf 3408241) (lf 1044936278015803404) (lf 3408241) (lf 3408241)))) (node (node (node (lf 11074084997) (lf 136348502523956) (lf 909828289865531414) (lf 11074084997)) (node (lf 103915728511147) (lf 1117019159478976552) (lf 103915728511147) (lf 103915728511147)) (node (lf 7449731147) (lf 9150566957436944203852) (lf 7449731147) (lf 7449731147)) (node (lf 7986667575) (lf 1130531062973005892) (lf 7986667575) (lf 7986667575))) (node (node (lf 1187857) (lf 1106004) (lf 999913472794427424) (lf 1187857)) (node (lf 135802505322647) (lf 918839882200645684) (lf 135802505322647) (lf 135802505322647)) (node (lf 66526963769429) (lf 15301689444) (lf 66526963769429) (lf 66526963769429)) (node (lf 3162383) (lf 936823494652723208) (lf 3162383) (lf 3162383))) (node (node (lf 50029859659795) (lf 7379517370382741323804) (lf 127555698294888) (lf 50029859659795)) (node (lf 1153027620231119024) (lf 981884780365381686) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 140752589668560) (lf 1103509461987557396) (lf 140752589668560) (lf 140752589668560)) (node (lf 3440961) (lf 7231790286609372577804) (lf 3440961) (lf 3440961))) (node (node (lf 55528088969251) (lf 5771788328) (lf 55528088969251) (lf 55528088969251)) (node (lf 48933703852041) (lf 8486421113790339317824) (lf 48933703852041) (lf 48933703852041)) (node (lf 8121032745) (lf 1130525563267301412) (lf 8121032745) (lf 8121032745)) (node (lf 3187075) (lf 765693303332225044) (lf 3187075) (lf 3187075)))) (node (node (node (lf 9740205152083120300036) (lf 918836583665713163) (lf 93461307195418) (lf 9740205152083120300036)) (node (lf 8707655931444491223180) (lf 7084387488397454164012) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 5436416017) (lf 704596) (lf 5436416017) (lf 5436416017)) (node (lf 9187586568371679461560) (lf 1103509466953613406) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 1812111379) (lf 1117012563684425818) (lf 1071953479344177188) (lf 1812111379)) (node (lf 1414164371814629402) (lf 13690830900) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 52232909905995) (lf 1130496974085505032) (lf 52232909905995) (lf 52232909905995)) (node (lf 3162395) (lf 8560036922513145774088) (lf 3162395) (lf 3162395))) (node (node (lf 1946329101) (lf 7527172387765978988572) (lf 1071975470382039128) (lf 1946329101)) (node (lf 55531042021443) (lf 9150593966940080570422) (lf 55531042021443) (lf 55531042021443)) (node (lf 1603338648727339044) (lf 1130517865746268182) (lf 1603338648727339044) (lf 1603338648727339044)) (node (lf 3195211) (lf 882782497342177292) (lf 3195211) (lf 3195211))) (node (node (lf 1026915284114751620) (lf 102260353220648) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1044953874296242312) (lf 8486529200181396406336) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 1630361895557480490) (lf 1130534359494672422) (lf 1630361895557480490) (lf 1630361895557480490)) (node (lf 85771235786780) (lf 792727002838024212) (lf 85771235786780) (lf 85771235786780))))) (node (node (node (node (lf 1138821) (lf 123154362794024) (lf 8560262109091584475156) (lf 1138821)) (node (lf 22542605918217) (lf 112155958018088) (lf 22542605918217) (lf 22542605918217)) (node (lf 44535388921925) (lf 1026930672914841672) (lf 44535388921925) (lf 44535388921925)) (node (lf 24696914000) (lf 138002669371472) (lf 24696914000) (lf 24696914000))) (node (node (lf 112710479126669) (lf 109960223178824) (lf 936859778536783898) (lf 112710479126669)) (node (lf 3557187603) (lf 1035922479140995116) (lf 3557187603) (lf 3557187603)) (node (lf 5839151123) (lf 119853881704534) (lf 5839151123) (lf 5839151123)) (node (lf 3195139) (lf 7231790284410349322248) (lf 3195139) (lf 3195139))) (node (node (lf 1252030385236402194) (lf 1106026) (lf 882806693175001126) (lf 1252030385236402194)) (node (lf 34638576148527) (lf 15033172020) (lf 34638576148527) (lf 34638576148527)) (node (lf 105784551419033653416149022) (lf 137998104739852) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3522857) (lf 999900281473581064) (lf 3522857) (lf 3522857))) (node (node (lf 14966841503) (lf 1116978477548601372) (lf 8560226106682844512324) (lf 14966841503)) (node (lf 1026932878448541828) (lf 918836585679126586) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 108203214782563847118798886) (lf 138004682096666) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3391845) (lf 7453250294686092181516) (lf 3391845) (lf 3391845)))) (node (node (node (lf 872488965) (lf 1026915279751708683) (lf 828753600967917590) (lf 872488965)) (node (lf 837764100167843978) (lf 125351037157416) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 1062963875027697860) (lf 1008918473160163404) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 2056371) (lf 1130511271360757822) (lf 2056371) (lf 2056371))) (node (node (lf 647215) (lf 112157300195339) (lf 107764488110112) (lf 647215)) (node (lf 11437512784544503578662) (lf 136350985551916) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 5973401623) (lf 126458467762266) (lf 5973401623) (lf 5973401623)) (node (lf 3178761) (lf 74768938385416) (lf 3178761) (lf 3178761))) (node (node (lf 14563844233) (lf 774704903452196892) (lf 855780697632653354) (lf 14563844233)) (node (lf 175926223028256) (lf 8265006136212335362102) (lf 175926223028256) (lf 175926223028256)) (node (lf 53332689952801) (lf 137998641610772) (lf 53332689952801) (lf 53332689952801)) (node (lf 3359031) (lf 8560289124092278980616) (lf 3359031) (lf 3359031))) (node (node (lf 3422871587) (lf 136349911810076) (lf 3422871587) (lf 3422871587)) (node (lf 5973352521) (lf 1035930175990972474) (lf 5973352521) (lf 5973352521)) (node (lf 66527500755045) (lf 138003608223776) (lf 66527500755045) (lf 66527500755045)) (node (lf 3539313) (lf 8560172032700990390284) (lf 3539313) (lf 3539313)))) (node (node (node (lf 13221601413) (lf 900819990092513334) (lf 1071957876451164182) (lf 13221601413)) (node (lf 95119232770189) (lf 837764092583641132) (lf 95119232770189) (lf 95119232770189)) (node (lf 14027448523) (lf 9150593979034708475980) (lf 14027448523) (lf 14027448523)) (node (lf 136356019617974) (lf 1130534361910591562) (lf 136356019617974) (lf 136356019617974))) (node (node (lf 2214731785) (lf 119856096297046) (lf 1071975465952673824) (lf 2214731785)) (node (lf 9076653869361651925142) (lf 1026926274868150324) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 12691900407449987481672) (lf 16643981418) (lf 12691900407449987481672) (lf 12691900407449987481672)) (node (lf 3293455) (lf 6125057697579801018376) (lf 3293455) (lf 3293455))) (node (node (lf 85232590831888008332066826) (lf 8486322014807327686684) (lf 972881984928546878) (lf 85232590831888008332066826)) (node (lf 5033730115) (lf 100062672355382) (lf 5033730115) (lf 5033730115)) (node (lf 7181475939) (lf 137998775877654) (lf 7181475939) (lf 7181475939)) (node (lf 3178821) (lf 8191020978444014092300) (lf 3178821) (lf 3178821))) (node (node (lf 55528357437477) (lf 136347495333928) (lf 55528357437477) (lf 55528357437477)) (node (lf 128107132035269) (lf 1008911876090396736) (lf 128107132035269) (lf 128107132035269)) (node (lf 128108608659657) (lf 138000521805862) (lf 128108608659657) (lf 128108608659657)) (node (lf 100064618266635) (lf 765693303332274196) (lf 100064618266635) (lf 100064618266635)))) (node (node (node (lf 13490069641) (lf 981886982677020730) (lf 96768029392922) (lf 13490069641)) (node (lf 3154468903) (lf 102266124582956) (lf 3154468903) (lf 3154468903)) (node (lf 123709085573321) (lf 119853881704532) (lf 123709085573321) (lf 123709085573321)) (node (lf 2105595) (lf 5534653800828964536328) (lf 2105595) (lf 2105595))) (node (node (lf 12013707411) (lf 1035951068926492768) (lf 7453367401470543560740) (lf 12013707411)) (node (lf 1126004373065261234) (lf 125351037141044) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 137453853434058) (lf 138001058430984) (lf 137453853434058) (lf 137453853434058)) (node (lf 3326235) (lf 7010528434717234380808) (lf 3326235) (lf 3326235))) (node (node (lf 12617752716) (lf 8265042150715703230492) (lf 936856486981271620) (lf 12617752716)) (node (lf 55531042086981) (lf 126456051843126) (lf 55531042086981) (lf 55531042086981)) (node (lf 128108474425541) (lf 1103509462121775126) (lf 128108474425541) (lf 128108474425541)) (node (lf 3178833) (lf 96766418747404) (lf 3178833) (lf 3178833))) (node (node (lf 1368103) (lf 12482723880) (lf 1368103) (lf 1368103)) (node (lf 50032947060803) (lf 1116998268758081600) (lf 50032947060803) (lf 50032947060803)) (node (lf 130307430383788) (lf 1130507971483648042) (lf 130307430383788) (lf 130307430383788)) (node (lf 1026906486276390940) (lf 936845489449074708) (lf 1026906486276390940) (lf 1026906486276390940)))))) (node (node (node (node (node (lf 155653) (lf 10470121500) (lf 936849887495585812) (lf 155653)) (node (lf 56628540203047) (lf 105560230330408) (lf 56628540203047) (lf 56628540203047)) (node (lf 99740291233317385855918090) (lf 9150503904843137646664) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 7449927759) (lf 1130525563669954602) (lf 7449927759) (lf 7449927759))) (node (node (lf 352267) (lf 12482723851) (lf 909818389160312858) (lf 352267)) (node (lf 7449600047) (lf 864785693569187884) (lf 7449600047) (lf 7449600047)) (node (lf 1008921229322191048) (lf 1117015860944044116) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 2105533) (lf 7231754255613330292744) (lf 2105533) (lf 2105533))) (node (node (lf 1220629) (lf 1117018061242564708) (lf 7010528451209908797478) (lf 1220629)) (node (lf 12685107373) (lf 119852807929908) (lf 12685107373) (lf 12685107373)) (node (lf 745549) (lf 1130514566271811592) (lf 745549) (lf 745549)) (node (lf 3326241) (lf 909823890879496200) (lf 3326241) (lf 3326241))) (node (node (lf 2214846487) (lf 8265060165114212745244) (lf 1044946176573243466) (lf 2214846487)) (node (lf 97926681115943859833552900) (lf 864793388674187322) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 128108474179749) (lf 137999849668634) (lf 128108474179749) (lf 128108474179749)) (node (lf 3277139) (lf 6125057699778824273932) (lf 3277139) (lf 3277139)))) (node (node (node (lf 1204359) (lf 1105960) (lf 101165136298006) (lf 1204359)) (node (lf 1333122667058085896) (lf 13690830888) (lf 1333122667058085896) (lf 1333122667058085896)) (node (lf 44535388872717) (lf 9150593976835685220424) (lf 44535388872717) (lf 44535388872717)) (node (lf 2023669) (lf 138004279984232) (lf 2023669) (lf 2023669))) (node (node (lf 6346382602072256233604) (lf 13422362635) (lf 101166210138144) (lf 6346382602072256233604)) (node (lf 12550824099) (lf 8486484153190006341676) (lf 12550824099) (lf 12550824099)) (node (lf 48933972369429) (lf 1117015860944044118) (lf 48933972369429) (lf 48933972369429)) (node (lf 3285391) (lf 8781316786604770230280) (lf 3285391) (lf 3285391))) (node (node (lf 12282159251) (lf 16644137080) (lf 1044936279760633894) (lf 12282159251)) (node (lf 106115691405495) (lf 16643981364) (lf 106115691405495) (lf 106115691405495)) (node (lf 123710025195679) (lf 1130496974353940492) (lf 123710025195679) (lf 123710025195679)) (node (lf 3309867) (lf 7969876220142187741192) (lf 3309867) (lf 3309867))) (node (node (lf 10625612834976808796176) (lf 10469687324) (lf 8781587038866296668234) (lf 10625612834976808796176)) (node (lf 6912925769) (lf 1026922976333430842) (lf 6912925769) (lf 6912925769)) (node (lf 135805324288167) (lf 16443113504) (lf 135805324288167) (lf 135805324288167)) (node (lf 3457383) (lf 972874285931233292) (lf 3457383) (lf 3457383)))) (node (node (node (lf 2483134469) (lf 11543085067) (lf 882802294054748182) (lf 2483134469)) (node (lf 1417261) (lf 1026943867054456872) (lf 1417261) (lf 1417261)) (node (lf 1695823) (lf 13690896460) (lf 1695823) (lf 1695823)) (node (lf 2040053) (lf 1130525565012131902) (lf 2040053) (lf 2040053))) (node (node (lf 1695889) (lf 119856096297044) (lf 972881979022753824) (lf 1695889)) (node (lf 135802505339063) (lf 12214255668) (lf 135802505339063) (lf 135802505339063)) (node (lf 53332287348821) (lf 125359358771296) (lf 53332287348821) (lf 53332287348821)) (node (lf 3326217) (lf 882780298318921736) (lf 3326217) (lf 3326217))) (node (node (lf 118759605059732) (lf 900805692213329948) (lf 7674755355251759988778) (lf 118759605059732)) (node (lf 141300197744825) (lf 109963377180726) (lf 141300197744825) (lf 141300197744825)) (node (lf 123710025179345) (lf 1130496974890811412) (lf 123710025179345) (lf 123710025179345)) (node (lf 3473723) (lf 666609712812425228) (lf 3473723) (lf 3473723))) (node (node (lf 11476983971) (lf 1026915279751708712) (lf 11476983971) (lf 11476983971)) (node (lf 7047028745) (lf 900825484228100160) (lf 7047028745) (lf 7047028745)) (node (lf 8121032805) (lf 134701986906148) (lf 8121032805) (lf 8121032805)) (node (lf 3375481) (lf 8560226075896518934540) (lf 3375481) (lf 3375481)))) (node (node (node (lf 1122439) (lf 100064618692662) (lf 7674755344256643710998) (lf 1122439)) (node (lf 130304007577765) (lf 1026915279751774252) (lf 130304007577765) (lf 130304007577765)) (node (lf 16040845519) (lf 13691076684) (lf 16040845519) (lf 16040845519)) (node (lf 206716307046488) (lf 1103509466014089296) (lf 206716307046488) (lf 206716307046488))) (node (node (lf 14026940557) (lf 136348502523990) (lf 101166882258980) (lf 14026940557)) (node (lf 136902151184567) (lf 109956934729780) (lf 136902151184567) (lf 136902151184567)) (node (lf 136354476007624) (lf 1103464381204840456) (lf 136354476007624) (lf 136354476007624)) (node (lf 3277077) (lf 6272640657369000624136) (lf 3277077) (lf 3277077))) (node (node (lf 18143888236557) (lf 8043618171436002656284) (lf 1044942877501489220) (lf 18143888236557)) (node (lf 13624713411) (lf 8265123229802647207990) (lf 13624713411) (lf 13624713411)) (node (lf 15369789635) (lf 134701986791446) (lf 15369789635) (lf 15369789635)) (node (lf 3211591) (lf 7231799293808627335180) (lf 3211591) (lf 3211591))) (node (node (lf 55528894341157) (lf 100061329932328) (lf 55528894341157) (lf 55528894341157)) (node (lf 128107668971721) (lf 1008911876090413120) (lf 128107668971721) (lf 128107668971721)) (node (lf 128108541542600) (lf 1130511269750145062) (lf 128108541542600) (lf 128108541542600)) (node (lf 85771235426332) (lf 792723704303091732) (lf 85771235426332) (lf 85771235426332))))) (node (node (node (node (lf 286731) (lf 102263909990440) (lf 8560172037099036901396) (lf 286731)) (node (lf 10847144912193109426215) (lf 109956800512040) (lf 10847144912193109426215) (lf 10847144912193109426215)) (node (lf 120410282221763) (lf 1008916274136907848) (lf 120410282221763) (lf 120410282221763)) (node (lf 1958094) (lf 134702926528574) (lf 1958094) (lf 1958094))) (node (node (lf 1663115) (lf 12886007872) (lf 1071950177184858138) (lf 1663115)) (node (lf 11879678096) (lf 109962706092076) (lf 11879678096) (lf 11879678096)) (node (lf 1008921229322158224) (lf 15301640276) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 1153058959936815292) (lf 5534689829625983565832) (lf 1153058959936815292) (lf 1153058959936815292))) (node (node (lf 10182836931262867980292) (lf 126453166194790) (lf 855780697364217894) (lf 10182836931262867980292)) (node (lf 12684992669) (lf 704564) (lf 12684992669) (lf 12684992669)) (node (lf 794653) (lf 1130525561388253192) (lf 794653) (lf 794653)) (node (lf 3211559) (lf 1044931879700856840) (lf 3211559) (lf 3211559))) (node (node (lf 4228112411) (lf 112160655638556) (lf 1044953873154637912) (lf 4228112411)) (node (lf 125907840344261) (lf 864793390150582330) (lf 125907840344261) (lf 125907840344261)) (node (lf 9003056068993060733092) (lf 138001460477978) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3342681) (lf 828753600296828940) (lf 3342681) (lf 3342681)))) (node (node (node (lf 1335435) (lf 819749693805658123) (lf 96767089836054) (lf 1335435)) (node (lf 58827831877675) (lf 125351037141032) (lf 58827831877675) (lf 58827831877675)) (node (lf 130305886871749) (lf 125357748158536) (lf 130305886871749) (lf 130305886871749)) (node (lf 2007219) (lf 138002266783818) (lf 2007219) (lf 2007219))) (node (node (lf 7527046286980775231620) (lf 112159246434380) (lf 972870983906312224) (lf 7527046286980775231620)) (node (lf 1387137825643986964) (lf 8412724198492798189612) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 5973385285) (lf 15435874390) (lf 5973385285) (lf 5973385285)) (node (lf 3350935) (lf 828744803935240200) (lf 3350935) (lf 3350935))) (node (node (lf 10134659209) (lf 981870486713860124) (lf 7674728331454972461094) (lf 10134659209)) (node (lf 864796144299327646) (lf 8043618185729653817398) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 123160269275294) (lf 1130507969470382092) (lf 123160269275294) (lf 123160269275294)) (node (lf 3457325) (lf 8560199052099731406856) (lf 3457325) (lf 3457325))) (node (node (lf 10625756967207516209168) (lf 8412724189696705167388) (lf 8781623070961850581072) (lf 10625756967207516209168)) (node (lf 1468229559387799624) (lf 12482953274) (lf 1468229559387799624) (lf 1468229559387799624)) (node (lf 9076870068535266394278) (lf 134703328296992) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3539307) (lf 936849886958714892) (lf 3539307) (lf 3539307)))) (node (node (node (lf 4630814725) (lf 109960223064116) (lf 1044931880640380950) (lf 4630814725)) (node (lf 1351104630041640972) (lf 1035953265466703912) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 7449747535) (lf 8265123241897275113548) (lf 7449747535) (lf 7449747535)) (node (lf 8121147447) (lf 1103500669115629636) (lf 8121147447) (lf 8121147447))) (node (node (lf 1695879) (lf 9060565076) (lf 1044942872669356064) (lf 1695879)) (node (lf 105015642841239) (lf 1026922976333217844) (lf 105015642841239) (lf 105015642841239)) (node (lf 66526963769431) (lf 1035953265735155812) (lf 66526963769431) (lf 66526963769431)) (node (lf 3260685) (lf 96766150311944) (lf 3260685) (lf 3260685))) (node (node (lf 32437539397651) (lf 1116978477548339228) (lf 114361558761552) (lf 32437539397651)) (node (lf 9445602264933595545776) (lf 8265060179407863906358) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 1153045214564909264) (lf 1103489670777962516) (lf 1153045214564909264) (lf 1153045214564909264)) (node (lf 3350935) (lf 792714907673067532) (lf 3350935) (lf 3350935))) (node (node (lf 15235113123) (lf 109955995041832) (lf 15235113123) (lf 15235113123)) (node (lf 57730333745221) (lf 918839882737614912) (lf 57730333745221) (lf 57730333745221)) (node (lf 66527500738601) (lf 1130511269615927332) (lf 66527500738601) (lf 66527500738601)) (node (lf 3473785) (lf 7231799298206673846292) (lf 3473785) (lf 3473785)))) (node (node (node (lf 40134925950981) (lf 12214951990) (lf 8560226081394077073430) (lf 40134925950981)) (node (lf 130303739076749) (lf 8043600165833586163756) (lf 130303739076749) (lf 130303739076749)) (node (lf 5436448841) (lf 125351037157460) (lf 5436448841) (lf 5436448841)) (node (lf 9445854497302812360920) (lf 1103509466550960216) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 936845489248239752) (lf 1026940571136852058) (lf 936845490522816548) (lf 936845489248239752)) (node (lf 1531963) (lf 112155823800372) (lf 1531963) (lf 1531963)) (node (lf 6107586635) (lf 1130493675550572552) (lf 6107586635) (lf 6107586635)) (node (lf 3277079) (lf 7231871349203642138632) (lf 3277079) (lf 3277079))) (node (node (lf 18143888187405) (lf 8043645193033766928412) (lf 1044949474571255888) (lf 18143888187405)) (node (lf 15235375299) (lf 119858981978166) (lf 15235375299) (lf 15235375299)) (node (lf 1876069) (lf 1103489670912180246) (lf 1876069) (lf 1876069)) (node (lf 3342663) (lf 747674506507796492) (lf 3342663) (lf 3342663))) (node (node (lf 125905692565637) (lf 12214255656) (lf 125905692565637) (lf 125905692565637)) (node (lf 1044953874766045380) (lf 8412724209487914467392) (lf 1044953874766045380) (lf 1044953874766045380)) (node (lf 61030076604459) (lf 1130522264866586662) (lf 61030076604459) (lf 61030076604459)) (node (lf 918820094950866972) (lf 7674593213570546450452) (lf 918820094950866972) (lf 918820094950866972))))) (node (node (node (node (lf 548899) (lf 9060401192) (lf 8191291198819703324692) (lf 548899)) (node (lf 126455045701766) (lf 1117002666804314152) (lf 126455045701766) (lf 126455045701766)) (node (lf 981896882577490058) (lf 13422461000) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 202317522337872) (lf 134703731834954) (lf 202317522337872) (lf 202317522337872))) (node (node (lf 81000833945388945089052676) (lf 918844280247222283) (lf 122058139484186) (lf 81000833945388945089052676)) (node (lf 3691421747) (lf 94563772039212) (lf 3691421747) (lf 3691421747)) (node (lf 6107603027) (lf 16643981396) (lf 6107603027) (lf 6107603027)) (node (lf 141303889002688) (lf 792714907404632072) (lf 141303889002688) (lf 141303889002688))) (node (node (lf 85771907383428) (lf 15435874315) (lf 1044931881714122790) (lf 85771907383428)) (node (lf 35738356244511) (lf 1026943867054456884) (lf 35738356244511) (lf 35738356244511)) (node (lf 12839366270349736509468) (lf 1103463281961631756) (lf 12839366270349736509468) (lf 12839366270349736509468)) (node (lf 3408169) (lf 909828288926007304) (lf 3408169) (lf 3408169))) (node (node (lf 6375858207) (lf 1026906483659014172) (lf 7674755366246876266558) (lf 6375858207)) (node (lf 918844288368394372) (lf 918836584202731578) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 7449944167) (lf 138003205521434) (lf 7449944167) (lf 7449944167)) (node (lf 3318163) (lf 8191102043237306908684) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1597603) (lf 94563637493771) (lf 792723704437309462) (lf 1597603)) (node (lf 90068884532267570048622602) (lf 688168) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 114912724033677) (lf 13422641224) (lf 114912724033677) (lf 114912724033677)) (node (lf 2023603) (lf 134705745166440) (lf 2023603) (lf 2023603))) (node (node (lf 385035) (lf 1026932871938015243) (lf 118759067680800) (lf 385035)) (node (lf 34638307581975) (lf 126455380754476) (lf 34638307581975) (lf 34638307581975)) (node (lf 12544182333624451366932) (lf 123159932829786) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 3514795) (lf 7969669054559328321544) (lf 3514795) (lf 3514795))) (node (node (lf 14563860617) (lf 10469310492) (lf 8560226090190170095654) (lf 14563860617)) (node (lf 105015844192414) (lf 102266795671606) (lf 105015844192414) (lf 105015844192414)) (node (lf 6510338081) (lf 1130525561656688652) (lf 6510338081) (lf 6510338081)) (node (lf 3424565) (lf 8191327221019652587528) (lf 3424565) (lf 3424565))) (node (node (lf 3422855203) (lf 1035913683316555804) (lf 3422855203) (lf 3422855203)) (node (lf 5973286981) (lf 119859250413626) (lf 5973286981) (lf 5973286981)) (node (lf 1108016365720846502) (lf 138002668584992) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3441009) (lf 8191210129628363997196) (lf 3441009) (lf 3441009)))) (node (node (node (lf 13221568645) (lf 136348770959412) (lf 936849887629803542) (lf 13221568645)) (node (lf 97318390292621) (lf 15435874344) (lf 97318390292621) (lf 97318390292621)) (node (lf 778319) (lf 119860458373196) (lf 778319) (lf 778319)) (node (lf 16712130791) (lf 1130534361507938372) (lf 16712130791) (lf 16712130791))) (node (node (lf 1140957193) (lf 688139) (lf 1044949469739221024) (lf 1140957193)) (node (lf 135801968320663) (lf 105558753935412) (lf 135801968320663) (lf 135801968320663)) (node (lf 66526426865737) (lf 136354743648356) (lf 66526426865737) (lf 66526426865737)) (node (lf 3211535) (lf 972852292208558088) (lf 3211535) (lf 3211535))) (node (node (lf 50031738740763) (lf 7527091322972686172188) (lf 130854233178222) (lf 50031738740763)) (node (lf 1153027620096901296) (lf 1008906378532257846) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 140752589619408) (lf 1130531059751780372) (lf 140752589619408) (lf 140752589619408)) (node (lf 3473729) (lf 7453151215494289850380) (lf 3473729) (lf 3473729))) (node (node (lf 55528894275619) (lf 123151745187880) (lf 55528894275619) (lf 55528894275619)) (node (lf 57729796874249) (lf 112163071557696) (lf 57729796874249) (lf 57729796874249)) (node (lf 7047028777) (lf 1130534359360454692) (lf 7047028777) (lf 7047028777)) (node (lf 3219847) (lf 936830091722440724) (lf 3219847) (lf 3219847)))) (node (node (node (lf 1188989886728839172) (lf 102260219002891) (lf 104457765650458) (lf 1188989886728839172)) (node (lf 8707709976289488486540) (lf 837764094328520748) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 101553310987325458780586000) (lf 1008926169741606996) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 9445854496202495295672) (lf 1130534363252768862) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 5570207763) (lf 14630838362) (lf 936849888569327652) (lf 5570207763)) (node (lf 1414162721943142426) (lf 5772050484) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 52232909840411) (lf 134701986676744) (lf 52232909840411) (lf 52232909840411)) (node (lf 3195163) (lf 8781397851398063046664) (lf 3195163) (lf 3195163))) (node (node (lf 103914386137229) (lf 900805693018800156) (lf 1071984266475061352) (lf 103914386137229)) (node (lf 46734412161093) (lf 123157516910646) (lf 46734412161093) (lf 46734412161093)) (node (lf 13134550210374361710628) (lf 1103500666028621846) (lf 13134550210374361710628) (lf 13134550210374361710628)) (node (lf 3244363) (lf 909804095509053452) (lf 3244363) (lf 3244363))) (node (node (lf 125355399856260) (lf 981886979388424232) (lf 125355399856260) (lf 125355399856260)) (node (lf 1044953874766045320) (lf 125357211287616) (lf 1044953874766045320) (lf 1044953874766045320)) (node (lf 15906676941) (lf 134701986955306) (lf 15906676941) (lf 15906676941)) (node (lf 85770967367708) (lf 855780696156258324) (lf 85770967367708) (lf 85770967367708))))) (node (node (node (node (lf 1204357) (lf 125353386082344) (lf 8560289130689348747284) (lf 1204357)) (node (lf 57727112241189) (lf 1008918473160097832) (lf 57727112241189) (lf 57727112241189)) (node (lf 5436448843) (lf 109958277021768) (lf 5436448843) (lf 5436448843)) (node (lf 974947) (lf 134704671359064) (lf 974947) (lf 974947))) (node (node (lf 112711552868493) (lf 1008916276754251848) (lf 1044953867785797658) (lf 112711552868493)) (node (lf 3959873587) (lf 94565114216492) (lf 3959873587) (lf 3959873587)) (node (lf 102157552558725185994768402) (lf 1117012562409111638) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 3219847) (lf 7453151213295266594824) (lf 3219847) (lf 3219847))) (node (node (lf 1252047977422446610) (lf 868363) (lf 909828290939273254) (lf 1252047977422446610)) (node (lf 96111964126363120197550110) (lf 1117018059967332404) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 12913153249393756454942) (lf 137998104789004) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3162411) (lf 1044936277747367944) (lf 3162411) (lf 3162411))) (node (node (lf 122058542669974) (lf 10469670940) (lf 8781587035567761784900) (lf 122058542669974)) (node (lf 1026932878649892996) (lf 112162668904506) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 131407277777123) (lf 134701180551200) (lf 131407277777123) (lf 131407277777123)) (node (lf 3424613) (lf 101166882062348) (lf 3424613) (lf 3424613)))) (node (node (node (lf 1409359877) (lf 1026915282369413164) (lf 7010510428015306260502) (lf 1409359877)) (node (lf 94569476931722) (lf 136347495612456) (lf 94569476931722) (lf 94569476931722)) (node (lf 936861435992506508) (lf 1026932871938080844) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 1859795) (lf 1130514569895690302) (lf 1859795) (lf 1859795))) (node (node (lf 9961593105864873607178) (lf 1117004867103031372) (lf 114361557975072) (lf 9961593105864873607178)) (node (lf 11437512784544503578646) (lf 100061195714612) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 5839151127) (lf 1117012562409242714) (lf 5839151127) (lf 5839151127)) (node (lf 3211529) (lf 738665108095582216) (lf 3211529) (lf 3211529))) (node (node (lf 14564139157) (lf 8043555121041219354652) (lf 909823893161197610) (lf 14564139157)) (node (lf 21475368992) (lf 105565330604086) (lf 21475368992) (lf 21475368992)) (node (lf 6510288977) (lf 137998641659924) (lf 6510288977) (lf 6510288977)) (node (lf 3408183) (lf 8781650052977196253192) (lf 3408183) (lf 3408183))) (node (node (lf 11208532131) (lf 837764092583575592) (lf 11208532131) (lf 11208532131)) (node (lf 7047094345) (lf 126456320278586) (lf 7047094345) (lf 7047094345)) (node (lf 57731273498665) (lf 134705744511008) (lf 57731273498665) (lf 57731273498665)) (node (lf 3359091) (lf 8781532961585907662860) (lf 3359091) (lf 3359091)))) (node (node (node (lf 11074183301) (lf 981884783653765174) (lf 8191210135125922136086) (lf 11074183301)) (node (lf 130303739125925) (lf 864785690750517292) (lf 130303739125925) (lf 130303739125925)) (node (lf 14966989007) (lf 123158993305676) (lf 14966989007) (lf 14966989007)) (node (lf 2039929) (lf 1103500669920936016) (lf 2039929) (lf 2039929))) (node (node (lf 5435957257) (lf 123154362794070) (lf 792724804888477732) (lf 5435957257)) (node (lf 9076626847213796245654) (lf 1035933474257109044) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 136904298930377) (lf 1103458883646619656) (lf 136904298930377) (lf 136904298930377)) (node (lf 3326223) (lf 6272631650169745866760) (lf 3326223) (lf 3326223))) (node (node (lf 85232590957989897477251082) (lf 100066027552796) (lf 1044939578966605886) (lf 85232590957989897477251082)) (node (lf 5570601027) (lf 1116992771199762486) (lf 5570601027) (lf 5570601027)) (node (lf 7181492323) (lf 1103472078725873686) (lf 7181492323) (lf 7181492323)) (node (lf 3195205) (lf 8559955859918876213260) (lf 3195205) (lf 3195205))) (node (node (lf 29139809902597) (lf 426024) (lf 29139809902597) (lf 29139809902597)) (node (lf 114912455598217) (lf 1026926274868314176) (lf 114912455598217) (lf 114912455598217)) (node (lf 136904835915977) (lf 134702523793446) (lf 136904835915977) (lf 136904835915977)) (node (lf 112159246352395) (lf 936830091722489876) (lf 112159246352395) (lf 112159246352395)))) (node (node (node (lf 900799099506311300) (lf 1026922976333217803) (lf 882795691481792538) (lf 900799099506311300)) (node (lf 4228243499) (lf 864785692092792876) (lf 4228243499) (lf 4228243499)) (node (lf 123709085556937) (lf 1117012562409111636) (lf 123709085556937) (lf 123709085556937)) (node (lf 2056429) (lf 630578716367486984) (lf 2056429) (lf 2056429))) (node (node (lf 14161191059) (lf 15033491552) (lf 8560172045895129923620) (lf 14161191059)) (node (lf 1126004373065261226) (lf 126450682986548) (lf 1126004373065261226) (lf 1126004373065261226)) (node (lf 137453652033738) (lf 1130507969201946632) (lf 137453652033738) (lf 137453652033738)) (node (lf 3178785) (lf 8191120055436793167880) (lf 3178785) (lf 3178785))) (node (node (lf 103364630315148) (lf 9150485866255372320796) (lf 972885284000301124) (lf 103364630315148)) (node (lf 55531042021381) (lf 12214681654) (lf 55531042021381) (lf 55531042021381)) (node (lf 128108474425509) (lf 1130531059885998102) (lf 128108474425509) (lf 128108474425509)) (node (lf 3211601) (lf 882782497342226444) (lf 3211601) (lf 3211601))) (node (node (lf 30239321546787) (lf 105558753935400) (lf 30239321546787) (lf 30239321546787)) (node (lf 58829979623499) (lf 12885770304) (lf 58829979623499) (lf 58829979623499)) (node (lf 1957999) (lf 1130511270018580522) (lf 1957999) (lf 1957999)) (node (lf 1035913685531148316) (lf 972874286468104212) (lf 1035913685531148316) (lf 1035913685531148316)))))) (node (node (node (node (node (lf 286725) (lf 94567328481320) (lf 1044936278552674324) (lf 286725)) (node (lf 10846928735012546469922) (lf 1116998268757737512) (lf 10846928735012546469922) (lf 10846928735012546469922)) (node (lf 99740291233317385788735498) (lf 112163608428616) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 7449927727) (lf 1130534359763107882) (lf 7449927727) (lf 7449927727))) (node (node (lf 614411) (lf 12483387450) (lf 999890383049900058) (lf 614411)) (node (lf 106114751766673) (lf 105564659515436) (lf 106114751766673) (lf 106114751766673)) (node (lf 8265082710607389065360) (lf 15033172052) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 2007277) (lf 7453115184498247565320) (lf 2007277) (lf 2007277))) (node (node (lf 29139004465171) (lf 15301927012) (lf 7453250308979743342630) (lf 29139004465171)) (node (lf 12685107357) (lf 123151745466420) (lf 12685107357) (lf 12685107357)) (node (lf 745501) (lf 1130517864806744072) (lf 745501) (lf 745501)) (node (lf 3195173) (lf 936845488643768328) (lf 3195173) (lf 3195173))) (node (node (lf 4228128799) (lf 8412634117704157593628) (lf 972891881070067792) (lf 4228128799)) (node (lf 112713432342723) (lf 8043645209526441345082) (lf 112713432342723) (lf 112713432342723)) (node (lf 130307497435301) (lf 138000118136858) (lf 130307497435301) (lf 130307497435301)) (node (lf 3490133) (lf 792723703766220812) (lf 3490133) (lf 3490133)))) (node (node (node (lf 1335431) (lf 1138728) (lf 855766396733440022) (lf 1335431)) (node (lf 1333122667058069512) (lf 5772050472) (lf 1333122667058069512) (lf 1333122667058069512)) (node (lf 114912724082885) (lf 123158724870216) (lf 114912724082885) (lf 114912724082885)) (node (lf 2056437) (lf 134706147754094) (lf 2056437) (lf 2056437))) (node (node (lf 7526974222789667537028) (lf 112159246417996) (lf 882796790993436704) (lf 7526974222789667537028)) (node (lf 12550824083) (lf 981879283881033772) (lf 12550824083) (lf 12550824083)) (node (lf 5704933445) (lf 15033172054) (lf 5704933445) (lf 5704933445)) (node (lf 3293443) (lf 675614712641273864) (lf 3293443) (lf 3293443))) (node (node (lf 12282224791) (lf 900805692213231644) (lf 1071957877524906022) (lf 12282224791)) (node (lf 106115691405471) (lf 7379535399074901999670) (lf 106115691405471) (lf 106115691405471)) (node (lf 123160269373646) (lf 134701986709516) (lf 123160269373646) (lf 123160269373646)) (node (lf 3375405) (lf 8560172030501967134728) (lf 3375405) (lf 3375405))) (node (node (lf 10625756950164884652048) (lf 8265123215508996046876) (lf 8560262138778398425162) (lf 10625756950164884652048)) (node (lf 1468220762757857346) (lf 1035930175722389562) (lf 1468220762757857346) (lf 1468220762757857346)) (node (lf 131407143526567) (lf 16845766688) (lf 131407143526567) (lf 131407143526567)) (node (lf 3359083) (lf 999895883695505420) (lf 3359083) (lf 3359083)))) (node (node (node (lf 4630618117) (lf 11543863340) (lf 936845489583292438) (lf 4630618117)) (node (lf 24741897609229) (lf 1035951066443415592) (lf 24741897609229) (lf 24741897609229)) (node (lf 5436465227) (lf 981896874993303628) (lf 5436465227) (lf 5436465227)) (node (lf 2007269) (lf 1130534361105285182) (lf 2007269) (lf 2007269))) (node (node (lf 1302667) (lf 125353386082388) (lf 936856480001851424) (lf 1302667)) (node (lf 101717107859607) (lf 864793387331960884) (lf 101717107859607) (lf 101717107859607)) (node (lf 48934106603593) (lf 126458870415456) (lf 48934106603593) (lf 48934106603593)) (node (lf 3178765) (lf 909801896485797896) (lf 3178765) (lf 3178765))) (node (node (lf 972878684649324680) (lf 918820090991247388) (lf 104465954111550) (lf 972878684649324680)) (node (lf 106115557171377) (lf 918834385179476022) (lf 106115557171377) (lf 106115557171377)) (node (lf 141302345490649) (lf 134701986775060) (lf 141302345490649) (lf 141302345490649)) (node (lf 3244351) (lf 6051198665889813790732) (lf 3244351) (lf 3244351))) (node (node (lf 12013854883) (lf 1116987273641295912) (lf 12013854883) (lf 12013854883)) (node (lf 48933703852101) (lf 900825484362317888) (lf 48933703852101) (lf 48933703852101)) (node (lf 7047258185) (lf 138000521789476) (lf 7047258185) (lf 7047258185)) (node (lf 3408249) (lf 8781587004781436207116) (lf 3408249) (lf 3408249)))) (node (node (node (lf 1237127) (lf 1116992772206690358) (lf 7969903249436533407766) (lf 1237127)) (node (lf 103915728511117) (lf 1116987273641361452) (lf 103915728511117) (lf 103915728511117)) (node (lf 1071978771065200842) (lf 136353133035596) (lf 1071978771065200842) (lf 1071978771065200842)) (node (lf 136905775456441) (lf 1130531063778312272) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 11879456905) (lf 1106006) (lf 855780697230000164) (lf 11879456905)) (node (lf 16711622839) (lf 981894675969933364) (lf 16711622839) (lf 16711622839)) (node (lf 1794139) (lf 1130485978969063432) (lf 1794139) (lf 1794139)) (node (lf 3162391) (lf 792724803009429512) (lf 3162391) (lf 3162391))) (node (node (lf 2214830107) (lf 102265050841116) (lf 936859784979284042) (lf 2214830107)) (node (lf 14161584323) (lf 8486484158687564480566) (lf 14161584323) (lf 14161584323)) (node (lf 15369789603) (lf 138000521674774) (lf 15369789603) (lf 15369789603)) (node (lf 3227975) (lf 7453160222693544607756) (lf 3227975) (lf 3227975))) (node (node (lf 88253503491431971867082756) (lf 1008906378532012072) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 119311039013001) (lf 1026926274868330560) (lf 119311039013001) (lf 119311039013001)) (node (lf 1117020816129425608) (lf 1130514568285077542) (lf 1117020816129425608) (lf 1117020816129425608)) (node (lf 774704900767711243) (lf 7674584206371291693076) (lf 774704900767711243) (lf 774704900767711243))))) (node (node (node (node (lf 548875) (lf 112159246352424) (lf 8781532965983954173972) (lf 548875)) (node (lf 10847144912193109418018) (lf 109956934729768) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 8043708269824413548682) (lf 1026930672914825288) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 16040902862) (lf 138001461411902) (lf 16040902862) (lf 16040902862))) (node (node (lf 1155085) (lf 12885426187) (lf 12349472794) (lf 1155085)) (node (lf 105564995944592) (lf 918828887621337132) (lf 105564995944592) (lf 105564995944592)) (node (lf 1008921229187940496) (lf 15435874388) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 17249018081) (lf 666607513789169672) (lf 17249018081) (lf 17249018081))) (node (node (lf 10182981046450943836164) (lf 1117019160485757030) (lf 882802295128490022) (lf 10182981046450943836164)) (node (lf 1564735) (lf 119853881704500) (lf 1564735) (lf 1564735)) (node (lf 696397) (lf 1103509461182251016) (lf 696397) (lf 696397)) (node (lf 3227943) (lf 1071953477465128968) (lf 3227943) (lf 3227943))) (node (node (lf 6375596059) (lf 85767679016988) (lf 1071975470918910040) (lf 6375596059)) (node (lf 125907571875973) (lf 105565599039546) (lf 125907571875973) (lf 125907571875973)) (node (lf 9003074083391570215076) (lf 138001863180314) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3178845) (lf 7231871351402665394188) (lf 3178845) (lf 3178845)))) (node (node (node (lf 1597579) (lf 837764092583575563) (lf 855766396733489174) (lf 1597579)) (node (lf 58827831894059) (lf 126450682986536) (lf 58827831894059) (lf 58827831894059)) (node (lf 112713566560397) (lf 9150620998433449492552) (lf 112713566560397) (lf 112713566560397)) (node (lf 2056439) (lf 138002669437008) (lf 2056439) (lf 2056439))) (node (node (lf 253969) (lf 112155958018059) (lf 104465416306720) (lf 253969)) (node (lf 169328347742228) (lf 123156845821996) (lf 169328347742228) (lf 169328347742228)) (node (lf 5973385237) (lf 136347495776342) (lf 5973385237) (lf 5973385237)) (node (lf 3416479) (lf 7231799291609604079624) (lf 3416479) (lf 3416479))) (node (node (lf 12416376981) (lf 1008892084880736284) (lf 8191237165519779430438) (lf 12416376981)) (node (lf 105565935583414) (lf 8264979114614571089974) (lf 105565935583414) (lf 105565935583414)) (node (lf 122610177917086) (lf 1130511268005314572) (lf 122610177917086) (lf 122610177917086)) (node (lf 3522861) (lf 7969930263337716285448) (lf 3522861) (lf 3522861))) (node (node (lf 1335331) (lf 8486511165991677591580) (lf 1335331) (lf 1335331)) (node (lf 1468229559387799618) (lf 8265123232001670463546) (lf 1468229559387799618) (lf 1468229559387799618)) (node (lf 1071984270166999206) (lf 138001863180320) (lf 1071984270166999206) (lf 1071984270166999206)) (node (lf 3285391) (lf 972878683977744396) (lf 3285391) (lf 3285391)))) (node (node (node (lf 9463472261) (lf 9060401204) (lf 1071953478404653078) (lf 9463472261)) (node (lf 164929764360204) (lf 1117018059967332392) (lf 164929764360204) (lf 164929764360204)) (node (lf 647243) (lf 8412697194487219961932) (lf 647243) (lf 647243)) (node (lf 7986798679) (lf 1130525565414785092) (lf 7986798679) (lf 7986798679))) (node (node (lf 1695903) (lf 9329000532) (lf 1071964470836232224) (lf 1695903)) (node (lf 100617327796375) (lf 1116994970222805044) (lf 100617327796375) (lf 100617327796375)) (node (lf 66526426882121) (lf 9150621013826612281444) (lf 66526426882121) (lf 66526426882121)) (node (lf 3293453) (lf 101164196823048) (lf 3293453) (lf 3293453))) (node (node (lf 50029725442067) (lf 10469408796) (lf 118759605272664) (lf 50029725442067)) (node (lf 1153027620231151800) (lf 8486421108292781178934) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 123709958062288) (lf 1130511268542185492) (lf 123709958062288) (lf 123709958062288)) (node (lf 3375425) (lf 828743704692031500) (lf 3375425) (lf 3375425))) (node (node (lf 8338730055520019054755) (lf 112155286732840) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 48933166948361) (lf 8265060184905422045248) (lf 48933166948361) (lf 48933166948361)) (node (lf 57731139051561) (lf 1130514568150859812) (lf 57731139051561) (lf 57731139051561)) (node (lf 3506553) (lf 7674521155976508391444) (lf 3506553) (lf 3506553)))) (node (node (node (lf 1188972292932182020) (lf 900822189115768890) (lf 8781587010278994346006) (lf 1188972292932182020)) (node (lf 6936768500368374268044) (lf 8264961094718503436332) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 6510223437) (lf 7114244180) (lf 6510223437) (lf 6510223437)) (node (lf 9445854497302812360888) (lf 1130531064315183192) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 1204243) (lf 1035947770391609434) (lf 972874287541846052) (lf 1204243)) (node (lf 34638576050203) (lf 1008918473160097844) (lf 34638576050203) (lf 34638576050203)) (node (lf 6107586587) (lf 1103473177297993736) (lf 6107586587) (lf 6107586587)) (node (lf 3293463) (lf 7453232278088559411208) (lf 3293463) (lf 3293463))) (node (node (lf 2214830101) (lf 8486367050803601473564) (lf 999917876343980120) (lf 2214830101)) (node (lf 1017928978064244931) (lf 8412724203990356328502) (lf 1017928978064244931) (lf 1017928978064244931)) (node (lf 57731139018789) (lf 1130511268676403222) (lf 57731139018789) (lf 57731139018789)) (node (lf 3457353) (lf 765688905285713932) (lf 3457353) (lf 3457353))) (node (node (lf 94569074278532) (lf 918836583665713192) (lf 94569074278532) (lf 94569074278532)) (node (lf 972891882211803272) (lf 8486511185782886891584) (lf 972891882211803272) (lf 972891882211803272)) (node (lf 1630363545429098570) (lf 1130525563401519142) (lf 1630363545429098570) (lf 1630363545429098570)) (node (lf 85770967351324) (lf 8191102047635353419796) (lf 85770967351324) (lf 85770967351324))))) (node (node (node (node (lf 9518817198302440800260) (lf 9328836648) (lf 8560226080294565445652) (lf 9518817198302440800260)) (node (lf 1035927981061849222) (lf 13422362664) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 981897982089117834) (lf 981894675970048072) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 24696963176) (lf 138002266718282) (lf 24696963176) (lf 24696963176))) (node (node (lf 81000834017446539126980612) (lf 109960223162440) (lf 127555697704986) (lf 81000834017446539126980612)) (node (lf 3959857203) (lf 981879282807242796) (lf 3959857203) (lf 3959857203)) (node (lf 6107619411) (lf 1008926169741606998) (lf 6107619411) (lf 6107619411)) (node (lf 3162371) (lf 828743704423596040) (lf 3162371) (lf 3162371))) (node (node (lf 1237015) (lf 15436177510) (lf 1071953479478394918) (lf 1237015)) (node (lf 35738356211759) (lf 1035951066443415604) (lf 35738356211759) (lf 35738356211759)) (node (lf 1826911) (lf 1130484879725854732) (lf 1826911) (lf 1826911)) (node (lf 3424553) (lf 936849886690279432) (lf 3424553) (lf 3424553))) (node (node (lf 12819095703) (lf 1035913683047972892) (lf 7969930293024530235454) (lf 12819095703)) (node (lf 8412634141899923931268) (lf 8043699252721969889338) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7047274535) (lf 138003608223770) (lf 7047274535) (lf 7047274535)) (node (lf 3342687) (lf 8560036924712169029644) (lf 3342687) (lf 3342687)))) (node (node (node (lf 7158066364012550996100) (lf 94567328809004) (lf 828752501456273430) (lf 7158066364012550996100)) (node (lf 90068884532267569981440010) (lf 119852807929896) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 130306155323533) (lf 136352864600136) (lf 130306155323533) (lf 130306155323533)) (node (lf 2056419) (lf 138004280049768) (lf 2056419) (lf 2056419))) (node (node (lf 385055) (lf 1035940073541779532) (lf 127555160834080) (lf 385055)) (node (lf 65425170161687) (lf 1116987273641803820) (lf 65425170161687) (lf 65425170161687)) (node (lf 6376071255) (lf 125358956118106) (lf 6376071255) (lf 6376071255)) (node (lf 3547567) (lf 8191029983444245594120) (lf 3547567) (lf 3547567))) (node (node (lf 14564139159) (lf 7084324429206577840156) (lf 8560262118987189125158) (lf 14564139159)) (node (lf 1581121) (lf 7379562420672666271798) (lf 1581121) (lf 1581121)) (node (lf 53332690018385) (lf 1103509461450686476) (lf 53332690018385) (lf 53332690018385)) (node (lf 3473717) (lf 8560262102494514708488) (lf 3473717) (lf 3473717))) (node (node (lf 6644080675) (lf 126454307012636) (lf 6644080675) (lf 6644080675)) (node (lf 7047028805) (lf 123157785346106) (lf 7047028805) (lf 7047028805)) (node (lf 1908841) (lf 134704670638112) (lf 1908841) (lf 1908841)) (node (lf 3457393) (lf 7453367388276404027404) (lf 3457393) (lf 3457393)))) (node (node (node (lf 10000375941) (lf 425995) (lf 999900282413105174) (lf 10000375941)) (node (lf 130304007577771) (lf 868392) (lf 130304007577771) (lf 130304007577771)) (node (lf 909391) (lf 8412724216084984234060) (lf 909391) (lf 909391)) (node (lf 16712130743) (lf 1130517869235929162) (lf 16712130743) (lf 16712130743))) (node (node (lf 2214731789) (lf 1138772) (lf 1071971067906097184) (lf 2214731789)) (node (lf 7010591510958326464662) (lf 105558888153140) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 66526963769417) (lf 15435907174) (lf 66526963769417) (lf 66526963769417)) (node (lf 3244303) (lf 999873890375434248) (lf 3244303) (lf 3244303))) (node (node (lf 50031738707987) (lf 819740899725983772) (lf 882809992380973118) (lf 50031738707987)) (node (lf 1597507) (lf 1026920777310175286) (lf 1597507) (lf 1597507)) (node (lf 1859683) (lf 1130534358286712852) (lf 1859683) (lf 1859683)) (node (lf 3522881) (lf 7674512144379207122956) (lf 3522881) (lf 3522881))) (node (node (lf 29140078370853) (lf 125351036878888) (lf 29140078370853) (lf 29140078370853)) (node (lf 99135754527527676485861384) (lf 105558888316992) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 66527500509225) (lf 1130496976098770982) (lf 66527500509225) (lf 66527500509225)) (node (lf 3416479) (lf 999880487445151764) (lf 3416479) (lf 3416479)))) (node (node (node (lf 1188989886728896521) (lf 102263910203450) (lf 114354578259994) (lf 1188989886728896521)) (node (lf 8707709974640019669132) (lf 8043618180232095678508) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 114912858317001) (lf 1026940568519524436) (lf 114912858317001) (lf 114912858317001)) (node (lf 2056411) (lf 1130534363923857512) (lf 2056411) (lf 2056411))) (node (node (lf 1812127763) (lf 14630871130) (lf 972878685588357156) (lf 1812127763)) (node (lf 105016045559979) (lf 119852807913524) (lf 105016045559979) (lf 105016045559979)) (node (lf 122610245066955) (lf 138000521560072) (lf 122610245066955) (lf 122610245066955)) (node (lf 3244315) (lf 792727002032717832) (lf 3244315) (lf 3244315))) (node (node (lf 10537304204) (lf 900805693153017884) (lf 972881985465417790) (lf 10537304204)) (node (lf 55530505183301) (lf 125356540198966) (lf 55530505183301) (lf 55530505183301)) (node (lf 1603336999258325028) (lf 1103503964563554326) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3260747) (lf 1071933684510310412) (lf 3260747) (lf 3260747))) (node (node (lf 1026915284114751620) (lf 1026922976333217832) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 8560262142083443753096) (lf 1035933474525855808) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 15906676909) (lf 138000521838634) (lf 15906676909) (lf 15906676909)) (node (lf 981870490002604060) (lf 882802293920530452) (lf 981870490002604060) (lf 981870490002604060))))) (node (node (node (node (lf 1335429) (lf 125353654517800) (lf 82465519779862) (lf 1335429)) (node (lf 57727112241161) (lf 1026932871938015272) (lf 57727112241161) (lf 57727112241161)) (node (lf 44535388921869) (lf 1117002666804428872) (lf 44535388921869) (lf 44535388921869)) (node (lf 974899) (lf 138003206242392) (lf 974899) (lf 974899))) (node (node (lf 95118293049477) (lf 1026930675263766600) (lf 96768029392928) (lf 95118293049477)) (node (lf 12550856883) (lf 1116987273641623596) (lf 12550856883) (lf 12550856883)) (node (lf 14698569923) (lf 14630469718) (lf 14698569923) (lf 14698569923)) (node (lf 3227907) (lf 7674512142180183867400) (lf 3227907) (lf 3227907))) (node (node (lf 1252047979033059346) (lf 1138794) (lf 936849888703545382) (lf 1252047979033059346)) (node (lf 11732417495893935505438) (lf 15301640244) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 12913153249393488019486) (lf 1103472078054785036) (lf 12913153249393488019486) (lf 12913153249393488019486)) (node (lf 3195179) (lf 1071957875511640072) (lf 3195179) (lf 3195179))) (node (node (lf 53328528777233) (lf 981870486714236956) (lf 8191327254005001420868) (lf 53328528777233)) (node (lf 5839069251) (lf 102260353433658) (lf 5839069251) (lf 5839069251)) (node (lf 128108608643239) (lf 137999715434528) (lf 128108608643239) (lf 128108608643239)) (node (lf 3457381) (lf 855780695619387404) (lf 3457381) (lf 3457381)))) (node (node (node (lf 2483101701) (lf 1116987274648551468) (lf 792727002972241942) (lf 2483101701)) (node (lf 102266125508746) (lf 704552) (lf 102266125508746) (lf 102266125508746)) (node (lf 1062963875027697804) (lf 1035940071327039564) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 1859763) (lf 1130517868430622782) (lf 1859763) (lf 1859763))) (node (node (lf 1187979) (lf 13690830859) (lf 122058139484192) (lf 1187979)) (node (lf 101717107957927) (lf 981884780365135924) (lf 101717107957927) (lf 101717107957927)) (node (lf 6376054807) (lf 14630600794) (lf 6376054807) (lf 6376054807)) (node (lf 3227913) (lf 765686706262458376) (lf 3227913) (lf 3227913))) (node (node (lf 14564139145) (lf 774704904928591900) (lf 972874287944499242) (lf 14564139145)) (node (lf 106115691421881) (lf 900819986669961270) (lf 106115691421881) (lf 106115691421881)) (node (lf 6510288929) (lf 1103472078591655956) (lf 6510288929) (lf 6510288929)) (node (lf 3522871) (lf 8781695088973470040072) (lf 3522871) (lf 3522871))) (node (node (lf 11476967587) (lf 864785690750451752) (lf 11476967587) (lf 11476967587)) (node (lf 5436416009) (lf 12483117114) (lf 5436416009) (lf 5436416009)) (node (lf 8121032807) (lf 138004682096672) (lf 8121032807) (lf 8121032807)) (node (lf 3391859) (lf 7969903243938975268876) (lf 3391859) (lf 3391859)))) (node (node (node (lf 13221666949) (lf 1008906378532012043) (lf 7453367393773962166294) (lf 13221666949)) (node (lf 103915460059277) (lf 94563637559340) (lf 103915460059277) (lf 103915460059277)) (node (lf 16040730831) (lf 9150611993433217990732) (lf 16040730831) (lf 16040730831)) (node (lf 1693419988264484952) (lf 1130522267685158992) (lf 1693419988264484952) (lf 1693419988264484952))) (node (node (lf 5436088337) (lf 125353386082390) (lf 828753601907441700) (lf 5436088337)) (node (lf 9076653869361651826838) (lf 1116998268757737524) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 15101272265) (lf 1130480481410842632) (lf 15101272265) (lf 15101272265)) (node (lf 3178773) (lf 792723703497785352) (lf 3178773) (lf 3178773))) (node (node (lf 85232590957989897410068490) (lf 7527109337371195686940) (lf 936856486444400708) (lf 85232590957989897410068490)) (node (lf 614467) (lf 12214501430) (lf 614467) (lf 614467)) (node (lf 7181459523) (lf 1130493676490096662) (lf 7181459523) (lf 7181459523)) (node (lf 3227973) (lf 8781316788803793485836) (lf 3227973) (lf 3227973))) (node (node (lf 55528894308389) (lf 900819985864507432) (lf 55528894308389) (lf 55528894308389)) (node (lf 128107668906181) (lf 1035933474257272896) (lf 128107668906181) (lf 128107668906181)) (node (lf 136904835899593) (lf 138001058676774) (lf 136904835899593) (lf 136904835899593)) (node (lf 9060384779) (lf 999880487445200916) (lf 9060384779) (lf 9060384779)))) (node (node (node (lf 1138699) (lf 1026922978950807610) (lf 765703198936973338) (lf 1138699)) (node (lf 7449468971) (lf 864785692227010604) (lf 7449468971) (lf 7449468971)) (node (lf 114912724066449) (lf 14630469716) (lf 114912724066449) (lf 114912724066449)) (node (lf 2056381) (lf 630578716770140168) (lf 2056381) (lf 2056381))) (node (node (lf 12013723795) (lf 15033171979) (lf 8560226089090658467876) (lf 12013723795)) (node (lf 1126003273486450858) (lf 7114227764) (lf 1126003273486450858) (lf 1126003273486450858)) (node (lf 1126021967331868874) (lf 1103489669972656136) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 3211553) (lf 101166882029576) (lf 3211553) (lf 3211553))) (node (node (lf 103364630315148) (lf 109961632350236) (lf 999906881764573252) (lf 103364630315148)) (node (lf 97926090784102505085681668) (lf 136351656640566) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 125909316706469) (lf 1130534358420930582) (lf 125909316706469) (lf 125909316706469)) (node (lf 3244369) (lf 936825693675978764) (lf 3244369) (lf 3244369))) (node (node (lf 30239724216359) (lf 1008911876090232872) (lf 30239724216359) (lf 30239724216359)) (node (lf 58829979639883) (lf 136352327729216) (lf 58829979639883) (lf 58829979639883)) (node (lf 7449960551) (lf 1130514568553513002) (lf 7449960551) (lf 7449960551)) (node (lf 1116978478555529244) (lf 999895884232376340) (lf 1116978478555529244) (lf 1116978478555529244)))))) (node (node (node (node (node (lf 548869) (lf 9060122664) (lf 7674728321559367811092) (lf 548869)) (node (lf 10847144907794660253730) (lf 12885426216) (lf 10847144907794660253730) (lf 10847144907794660253730)) (node (lf 113813212455107) (lf 109956934828104) (lf 113813212455107) (lf 113813212455107)) (node (lf 1958118) (lf 16443179184) (lf 1958118) (lf 1958118))) (node (node (lf 1155211) (lf 981890281211904064) (lf 909820588183601178) (lf 1155211)) (node (lf 105564995944592) (lf 900814489111822380) (lf 105564995944592) (lf 105564995944592)) (node (lf 941365585509941392) (lf 125351439925332) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 2007229) (lf 7674476113383164837896) (lf 2007229) (lf 2007229))) (node (node (lf 46732801122323) (lf 15301640203) (lf 8191120071929467584550) (lf 46732801122323)) (node (lf 12953559213) (lf 125351037157428) (lf 12953559213) (lf 12953559213)) (node (lf 794709) (lf 1103500665089097736) (lf 794709) (lf 794709)) (node (lf 3309861) (lf 972874285662797832) (lf 3309861) (lf 3309861))) (node (node (lf 6375612447) (lf 8486421093999130017820) (lf 999913478834339920) (lf 6375612447)) (node (lf 125907571876035) (lf 8265006138411358617658) (lf 125907571876035) (lf 125907571876035)) (node (lf 9003074085041039229124) (lf 16845766682) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3178841) (lf 7674584201973245181964) (lf 3178841) (lf 3178841)))) (node (node (node (lf 1597575) (lf 94561490010123) (lf 936831191234068502) (lf 1597575)) (node (lf 1400875) (lf 119852807913512) (lf 1400875) (lf 1400875)) (node (lf 130306155323595) (lf 8486529204579442917448) (lf 130306155323595) (lf 130306155323595)) (node (lf 2007267) (lf 138004682637422) (lf 2007267) (lf 2007267))) (node (node (lf 7527046280383705464964) (lf 112155823800331) (lf 936839987327189024) (lf 7527046280383705464964)) (node (lf 169328347856932) (lf 9150566939844758159404) (lf 169328347856932) (lf 169328347856932)) (node (lf 5704933397) (lf 1117018059967332438) (lf 5704933397) (lf 5704933397)) (node (lf 3318163) (lf 675614713043927048) (lf 3318163) (lf 3318163))) (node (node (lf 100615985488019) (lf 918820090991149084) (lf 7453340380972290916390) (lf 100615985488019)) (node (lf 106115691372703) (lf 7527109351664846848054) (lf 106115691372703) (lf 106115691372703)) (node (lf 123160269373598) (lf 138000521592844) (lf 123160269373598) (lf 123160269373598)) (node (lf 3391789) (lf 7674755336560062316552) (lf 3391789) (lf 3391789))) (node (node (lf 10625756967207516225564) (lf 8486484144393913319452) (lf 8191327260602071187536) (lf 10625756967207516225564)) (node (lf 1468229558850879554) (lf 12482936890) (lf 1468229558850879554) (lf 1468229558850879554)) (node (lf 135805726941351) (lf 16845832224) (lf 135805726941351) (lf 135805726941351)) (node (lf 3391851) (lf 1044931879969292300) (lf 3391851) (lf 3391851)))) (node (node (node (lf 2483200005) (lf 100064618266676) (lf 972874286602321942) (lf 2483200005)) (node (lf 164929764409380) (lf 1117015860944044072) (lf 164929764409380) (lf 164929764409380)) (node (lf 663631) (lf 1008918473160179788) (lf 663631) (lf 663631)) (node (lf 8121147495) (lf 1103496271069052996) (lf 8121147495) (lf 8121147495))) (node (node (lf 1695883) (lf 125351037141003) (lf 972885277557686304) (lf 1695883)) (node (lf 135802102669479) (lf 102260219002932) (lf 135802102669479) (lf 135802102669479)) (node (lf 66526426882133) (lf 15033253984) (lf 66526426882133) (lf 66526426882133)) (node (lf 3195149) (lf 1071931485487054856) (lf 3195149) (lf 3195149))) (node (node (lf 118759605059720) (lf 85767544537116) (lf 107764488994884) (lf 118759605059720)) (node (lf 141300197695665) (lf 918834385313693750) (lf 141300197695665) (lf 141300197695665)) (node (lf 141302345490641) (lf 138000521658388) (lf 141302345490641) (lf 141302345490641)) (node (lf 3277119) (lf 6124985642184786214924) (lf 3277119) (lf 3277119))) (node (node (lf 15235080355) (lf 11543085096) (lf 15235080355) (lf 15235080355)) (node (lf 57729796874309) (lf 9150485886046581620800) (lf 57729796874309) (lf 57729796874309)) (node (lf 7047258153) (lf 138001058660388) (lf 7047258153) (lf 7047258153)) (node (lf 3424633) (lf 8560262104693537964044) (lf 3424633) (lf 3424633)))) (node (node (node (lf 1368199) (lf 1116992772475125814) (lf 8191264178321450680342) (lf 1368199)) (node (lf 130304007577741) (lf 11543150636) (lf 130304007577741) (lf 130304007577741)) (node (lf 1712209) (lf 119852807929940) (lf 1712209) (lf 1712209)) (node (lf 141303956185273) (lf 1130534362313244752) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 14026940553) (lf 704523) (lf 882802294994272292) (lf 14026940553)) (node (lf 16711688377) (lf 1117002666804314164) (lf 16711688377) (lf 16711688377)) (node (lf 6376087627) (lf 137997836304392) (lf 6376087627) (lf 6376087627)) (node (lf 3211543) (lf 828753600028393480) (lf 3211543) (lf 3211543))) (node (node (lf 15944730714125) (lf 7527136358968959959068) (lf 972888581998313546) (lf 15944730714125)) (node (lf 15235326147) (lf 981884781439172662) (lf 15235326147) (lf 15235326147)) (node (lf 15504007363) (lf 138001058545686) (lf 15504007363) (lf 15504007363)) (node (lf 3260743) (lf 7674521151578461880332) (lf 3260743) (lf 3260743))) (node (node (lf 88255274378863047984037892) (lf 1035927976698888232) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 128107132035209) (lf 12885606464) (lf 128107132035209) (lf 128107132035209)) (node (lf 136355080093896) (lf 1130517866820010022) (lf 136355080093896) (lf 136355080093896)) (node (lf 819740903148535836) (lf 792724803814735892) (lf 819740903148535836) (lf 819740903148535836))))) (node (node (node (node (lf 286739) (lf 9060384808) (lf 8191264177221939052564) (lf 286739)) (node (lf 127005875298467) (lf 1026930672914726952) (lf 127005875298467) (lf 127005875298467)) (node (lf 927853687049044106) (lf 109958277005384) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 16040902862) (lf 134703329181764) (lf 16040902862) (lf 16040902862))) (node (node (lf 42334217805837) (lf 12886040640) (lf 118759067680794) (lf 42334217805837)) (node (lf 12886352016) (lf 8412634126500250615852) (lf 12886352016) (lf 12886352016)) (node (lf 1728595) (lf 136347495776340) (lf 1728595) (lf 1728595)) (node (lf 17249018049) (lf 6051198663690790535176) (lf 17249018049) (lf 17249018049))) (node (node (lf 10537312403) (lf 1117019160754192486) (lf 936845490657034278) (lf 10537312403)) (node (lf 35738356244535) (lf 1117012562409111604) (lf 35738356244535) (lf 35738356244535)) (node (lf 696349) (lf 1130531058946473992) (lf 696349) (lf 696349)) (node (lf 3260711) (lf 855785093397463048) (lf 3260711) (lf 3260711))) (node (node (lf 4228112407) (lf 981870486714220572) (lf 1071978769453793374) (lf 4228112407)) (node (lf 125907840311429) (lf 900822185693216826) (lf 125907840311429) (lf 125907840311429)) (node (lf 9003074085041038983332) (lf 138002265882650) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3211615) (lf 7453232280287582666764) (lf 3211615) (lf 3211615)))) (node (node (node (lf 1335443) (lf 900814492534374444) (lf 936831191234117654) (lf 1335443)) (node (lf 90067113590792198824411146) (lf 7114227752) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 130305886871693) (lf 126457259802696) (lf 130305886871693) (lf 130305886871693)) (node (lf 2023651) (lf 138003206307928) (lf 2023651) (lf 2023651))) (node (node (lf 385041) (lf 981896878281670732) (lf 107763951239200) (lf 385041)) (node (lf 1499191) (lf 9150611975841031946284) (lf 1499191) (lf 1499191)) (node (lf 48933972254741) (lf 868438) (lf 48933972254741) (lf 48933972254741)) (node (lf 3449251) (lf 7453160220494521352200) (lf 3449251) (lf 3449251))) (node (node (lf 14563860629) (lf 1026906483658653724) (lf 8560172046994641551398) (lf 14563860629)) (node (lf 105565935583390) (lf 8486340043499488362550) (lf 105565935583390) (lf 105565935583390)) (node (lf 1843297) (lf 1130514566540247052) (lf 1843297) (lf 1843297)) (node (lf 3375413) (lf 8191291192222633558024) (lf 3375413) (lf 3375413))) (node (node (lf 2617548835) (lf 123155772080156) (lf 2617548835) (lf 2617548835)) (node (lf 1646665) (lf 8486484160886587736122) (lf 1646665) (lf 1646665)) (node (lf 1108013067185963174) (lf 138002265882656) (lf 1108013067185963174) (lf 1108013067185963174)) (node (lf 3375473) (lf 999900281742016524) (lf 3375473) (lf 3375473)))) (node (node (node (lf 10000343173) (lf 125351036878859) (lf 882806692101259286) (lf 10000343173)) (node (lf 97318390292645) (lf 15301640232) (lf 97318390292645) (lf 97318390292645)) (node (lf 6375989323) (lf 8486484170782192386124) (lf 6375989323) (lf 6375989323)) (node (lf 7986798647) (lf 1103509465208782916) (lf 7986798647) (lf 7986798647))) (node (node (lf 927828394321723526) (lf 136348770959444) (lf 972891874627551264) (lf 927828394321723526)) (node (lf 105015642742935) (lf 12482723892) (lf 105015642742935) (lf 105015642742935)) (node (lf 53332287332425) (lf 126459138850916) (lf 53332287332425) (lf 53332287332425)) (node (lf 3326221) (lf 882780298318970888) (lf 3326221) (lf 3326221))) (node (node (lf 50031738724379) (lf 7084369465202851627036) (lf 122058140155998) (lf 50031738724379)) (node (lf 1153027620231151792) (lf 112162400469046) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 140752589668568) (lf 1103500665894404116) (lf 140752589668568) (lf 140752589668568)) (node (lf 3408193) (lf 7010429357724455305228) (lf 3408193) (lf 3408193))) (node (node (lf 1351717) (lf 5637570600) (lf 1351717) (lf 1351717)) (node (lf 57729259970569) (lf 8412634137495366893632) (lf 57729259970569) (lf 57729259970569)) (node (lf 8121032777) (lf 1103500666968145956) (lf 8121032777) (lf 8121032777)) (node (lf 3539321) (lf 8191029990041315360788) (lf 3539321) (lf 3539321)))) (node (node (node (lf 1188989885118226436) (lf 900822184887795723) (lf 8560289131788860375062) (lf 1188989885118226436)) (node (lf 8707709976289488486564) (lf 100067101294636) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 6510223433) (lf 136347495612500) (lf 6510223433) (lf 6510223433)) (node (lf 9445854497302812229816) (lf 1130534362850115672) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 1543675923) (lf 119856096428122) (lf 1044931881579905060) (lf 1543675923)) (node (lf 1414164371814629418) (lf 1117004865827602484) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 6107521051) (lf 1130494775062216712) (lf 6107521051) (lf 6107521051)) (node (lf 3326231) (lf 7674593206973476683784) (lf 3326231) (lf 3326231))) (node (node (lf 2214830093) (lf 105563585773596) (lf 1044953872617767000) (lf 2214830093)) (node (lf 1613893) (lf 8486511180285328752694) (lf 1613893) (lf 1613893)) (node (lf 1603338648727339076) (lf 1130514567211335702) (lf 1603338648727339076) (lf 1603338648727339076)) (node (lf 3162443) (lf 96766418698252) (lf 3162443) (lf 3162443))) (node (node (lf 125355869642914) (lf 102260219002920) (lf 125355869642914) (lf 125355869642914)) (node (lf 1044949476249731208) (lf 123158187999296) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 1630363545429098538) (lf 1130531060959739942) (lf 1630363545429098538) (lf 1630363545429098538)) (node (lf 85767544340491) (lf 8560036929110215540756) (lf 85767544340491) (lf 85767544340491))))) (node (node (node (node (lf 1106053) (lf 119855827861544) (lf 8781587009179482718228) (lf 1106053)) (node (lf 126456052375686) (lf 112155823800360) (lf 126456052375686) (lf 126456052375686)) (node (lf 1679437) (lf 1008916274136924232) (lf 1679437) (lf 1679437)) (node (lf 202317522337872) (lf 134704134488144) (lf 202317522337872) (lf 202317522337872))) (node (node (lf 95118293082253) (lf 109956800512011) (lf 999903577189629978) (lf 95118293082253)) (node (lf 3557187619) (lf 1026915279752036396) (lf 3557187619) (lf 3557187619)) (node (lf 5839151171) (lf 1026940568519524438) (lf 5839151171) (lf 5839151171)) (node (lf 3187075) (lf 7010429355525432049672) (lf 3187075) (lf 3187075))) (node (node (lf 47832447049751) (lf 136348770959466) (lf 855785095410728998) (lf 47832447049751)) (node (lf 35738356211743) (lf 1117015860944044084) (lf 35738356211743) (lf 35738356211743)) (node (lf 53332690034775) (lf 1130485979237498892) (lf 53332690034775) (lf 53332690034775)) (node (lf 3457321) (lf 972878683709308936) (lf 3457321) (lf 3457321))) (node (node (lf 14966579351) (lf 85769021194268) (lf 7969930296323065118788) (lf 14966579351)) (node (lf 1026930679425286276) (lf 8412634134196832010298) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 7449927719) (lf 138004279394330) (lf 7449927719) (lf 7449927719)) (node (lf 3375461) (lf 792727002301153292) (lf 3375461) (lf 3375461)))) (node (node (node (lf 1089541) (lf 981879282806915083) (lf 792724803948953622) (lf 1089541)) (node (lf 102815948431523) (lf 123151745466408) (lf 102815948431523) (lf 102815948431523)) (node (lf 130305886822541) (lf 981896874993287244) (lf 130305886822541) (lf 130305886822541)) (node (lf 2056403) (lf 138004682702958) (lf 2056403) (lf 2056403))) (node (node (lf 647199) (lf 1035940073810214988) (lf 130853695766560) (lf 647199)) (node (lf 65424633159703) (lf 11543593004) (lf 65424633159703) (lf 65424633159703)) (node (lf 52232775720983) (lf 1035947768177016922) (lf 52232775720983) (lf 52232775720983)) (node (lf 3383707) (lf 8559964864919107715080) (lf 3383707) (lf 3383707))) (node (node (lf 12416360585) (lf 7527046286976412385308) (lf 8560289140584953397286) (lf 12416360585)) (node (lf 21475369022) (lf 864791189650931766) (lf 21475369022) (lf 21475369022)) (node (lf 53332690018337) (lf 1130534357749841932) (lf 53332690018337) (lf 53332690018337)) (node (lf 3522869) (lf 8781623031379431981064) (lf 3522869) (lf 3522869))) (node (node (lf 2886000675) (lf 10469851164) (lf 2886000675) (lf 2886000675)) (node (lf 4899512329) (lf 125356808634426) (lf 4899512329) (lf 4899512329)) (node (lf 7047274597) (lf 134705073340448) (lf 7047274597) (lf 7047274597)) (node (lf 3482023) (lf 7674728317161321299980) (lf 3482023) (lf 3482023)))) (node (node (node (lf 11074117765) (lf 1138740) (lf 1044936278686892054) (lf 11074117765)) (node (lf 103915460059301) (lf 16643981352) (lf 103915460059301) (lf 103915460059301)) (node (lf 7449862223) (lf 8486511192379956658252) (lf 7449862223) (lf 7449862223)) (node (lf 16577781943) (lf 1130525565817438282) (lf 16577781943) (lf 16577781943))) (node (node (lf 5435957261) (lf 119855827861590) (lf 1044953867785797664) (lf 5435957261)) (node (lf 9076653869361651925158) (lf 1008911876090232884) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 12691792317210438565960) (lf 136354877866086) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 3260687) (lf 1044909887320227848) (lf 3260687) (lf 3260687))) (node (node (lf 85231410240267290920763402) (lf 8264961085922410414108) (lf 936853187909517374) (lf 85231410240267290920763402)) (node (lf 565315) (lf 1035927976699134006) (lf 565315) (lf 565315)) (node (lf 6913040483) (lf 137998775828502) (lf 6913040483) (lf 6913040483)) (node (lf 3547567) (lf 7969660049559096819724) (lf 3547567) (lf 3547567))) (node (node (lf 24741763391493) (lf 126450682724392) (lf 24741763391493) (lf 24741763391493)) (node (lf 119311039013061) (lf 981890277923520576) (lf 119311039013061) (lf 119311039013061)) (node (lf 136904835916005) (lf 134701986922534) (lf 136904835916005) (lf 136904835916005)) (node (lf 3383707) (lf 1044916484389945364) (lf 3383707) (lf 3383707)))) (node (node (node (lf 13490004101) (lf 102260353220619) (lf 118753161642010) (lf 13490004101)) (node (lf 8707709976289488437388) (lf 8412553061706957799468) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 123709085573325) (lf 1035947767908483156) (lf 123709085573325) (lf 123709085573325)) (node (lf 2056379) (lf 5460866824533992112136) (lf 2056379) (lf 2056379))) (node (node (lf 10134659219) (lf 1026943869671735392) (lf 1044936279626416164) (lf 10134659219)) (node (lf 9224227824150620029098) (lf 123151745450036) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 137453853434066) (lf 134702523547656) (lf 137453853434066) (lf 137453853434066)) (node (lf 3277083) (lf 828755799051681800) (lf 3277083) (lf 3277083))) (node (node (lf 12617752724) (lf 8043681221830785957916) (lf 1044939579503476798) (lf 12617752724)) (node (lf 55531042054213) (lf 1035927976967716918) (lf 55531042054213) (lf 55531042054213)) (node (lf 1603338648727093284) (lf 1130525562327777302) (lf 1603338648727093284) (lf 1603338648727093284)) (node (lf 3342667) (lf 765688905285763084) (lf 3342667) (lf 3342667))) (node (node (lf 125355869642884) (lf 1035930175722176552) (lf 125355869642884) (lf 125355869642884)) (node (lf 1663051) (lf 126456722931776) (lf 1663051) (lf 1663051)) (node (lf 15906480301) (lf 138001058709546) (lf 15906480301) (lf 15906480301)) (node (lf 1008892084880637963) (lf 909823891684802580) (lf 1008892084880637963) (lf 1008892084880637963))))) (node (node (node (node (lf 1597573) (lf 9329000488) (lf 747680004065935382) (lf 1597573)) (node (lf 57727112224777) (lf 1035940071326973992) (lf 57727112224777) (lf 57727112224777)) (node (lf 42336231399437) (lf 13422477384) (lf 42336231399437) (lf 42336231399437)) (node (lf 811059) (lf 138003608895582) (lf 811059) (lf 811059))) (node (node (lf 112710479093893) (lf 1117002667811340360) (lf 936838887815544864) (lf 112710479093893)) (node (lf 12282388643) (lf 11543412780) (lf 12282388643) (lf 12282388643)) (node (lf 14698569875) (lf 1026943867054456918) (lf 14698569875) (lf 14698569875)) (node (lf 3252619) (lf 8191020976244990836744) (lf 3252619) (lf 3252619))) (node (node (lf 1252047979033116695) (lf 16644104312) (lf 972878685722574886) (lf 1252047979033116695)) (node (lf 11732417495893667069982) (lf 15435874356) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 12913148743045081579550) (lf 1130493675819008012) (lf 12913148743045081579550) (lf 12913148743045081579550)) (node (lf 3244331) (lf 7453367386077380771848) (lf 3244331) (lf 3244331))) (node (node (lf 53330676293661) (lf 1008892084881113116) (lf 8560262135479863541828) (lf 53330676293661)) (node (lf 6912811075) (lf 981886979388637242) (lf 6912811075) (lf 6912811075)) (node (lf 135805726957799) (lf 137999849668640) (lf 135805726957799) (lf 135805726957799)) (node (lf 3539301) (lf 882802293383659532) (lf 3539301) (lf 3539301)))) (node (node (node (lf 4630585349) (lf 1116987274916986924) (lf 101166882144278) (lf 4630585349)) (node (lf 837764100167843978) (lf 1035947767908483112) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 1062962225558880396) (lf 112157300260940) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 1728691) (lf 1103500668712976446) (lf 1728691) (lf 1728691))) (node (node (lf 1187975) (lf 9060401236) (lf 127555697704992) (lf 1187975)) (node (lf 105015777091751) (lf 1008906378532012084) (lf 105015777091751) (lf 105015777091751)) (node (lf 7986667543) (lf 136354072559706) (lf 7986667543) (lf 7986667543)) (node (lf 3260681) (lf 96766150262792) (lf 3260681) (lf 3260681))) (node (node (lf 101165137297544) (lf 9150359765465805717532) (lf 1044931881982558250) (lf 101165137297544)) (node (lf 106115691421873) (lf 8265042165009354391606) (lf 106115691421873) (lf 106115691421873)) (node (lf 6510223393) (lf 1130493676355878932) (lf 6510223393) (lf 6510223393)) (node (lf 3359035) (lf 5534689831825006821388) (lf 3359035) (lf 3359035))) (node (node (lf 12013838499) (lf 94563637493800) (lf 12013838499) (lf 12013838499)) (node (lf 7047159881) (lf 136351925076026) (lf 7047159881) (lf 7047159881)) (node (lf 7047274569) (lf 1130494776941264932) (lf 7047274569) (lf 7047274569)) (node (lf 3424627) (lf 7969930265536739541004) (lf 3424627) (lf 3424627)))) (node (node (node (lf 13221798021) (lf 1026920779659116598) (lf 7674728322658879438870) (lf 13221798021)) (node (lf 130303739125901) (lf 94563771777068) (lf 130303739125901) (lf 130303739125901)) (node (lf 14966972619) (lf 125358016593996) (lf 14966972619) (lf 14966972619)) (node (lf 206716307161192) (lf 1103503968455868496) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 9731940489) (lf 125353654517846) (lf 7674593222366639472676) (lf 9731940489)) (node (lf 9076653868811560468630) (lf 12885426228) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 16711950553) (lf 1103463281693196296) (lf 16711950553) (lf 16711950553)) (node (lf 3195157) (lf 828752500516749320) (lf 3195157) (lf 3195157))) (node (node (lf 1286173) (lf 837755298235498524) (lf 972885283463430212) (lf 1286173)) (node (lf 680003) (lf 981884780365398070) (lf 680003) (lf 680003)) (node (lf 7181459491) (lf 1130494776001740822) (lf 7181459491) (lf 7181459491)) (node (lf 3342661) (lf 675616912067182604) (lf 3342661) (lf 3342661))) (node (node (lf 55528088969221) (lf 918834384642424872) (lf 55528088969221) (lf 55528088969221)) (node (lf 119310502109321) (lf 105560230494272) (lf 119310502109321) (lf 119310502109321)) (node (lf 1117020816129425608) (lf 1130507971215212582) (lf 1117020816129425608) (lf 1117020816129425608)) (node (lf 9060401163) (lf 1044916484389994516) (lf 9060401163) (lf 9060401163)))) (node (node (node (lf 106507) (lf 102263910383674) (lf 101166210138138) (lf 106507)) (node (lf 4228243495) (lf 8265006130714777223212) (lf 4228243495) (lf 4228243495)) (node (lf 123709085556881) (lf 1026943867054456916) (lf 123709085556881) (lf 123709085556881)) (node (lf 2105589) (lf 792710509358055432) (lf 2105589) (lf 2105589))) (node (node (lf 14161207443) (lf 125353654567012) (lf 792727004045983782) (lf 14161207443)) (node (lf 1126004372998078634) (lf 136347495596084) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 794715) (lf 1130511267736879112) (lf 794715) (lf 794715)) (node (lf 3244321) (lf 855780695350951944) (lf 3244321) (lf 3244321))) (node (node (lf 1302559) (lf 918820091528314908) (lf 1044942878038360132) (lf 1302559)) (node (lf 97926681079912863791333380) (lf 7379562422871689527354) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 130307766132933) (lf 16844587034) (lf 130307766132933) (lf 130307766132933)) (node (lf 3260753) (lf 999876089398689804) (lf 3260753) (lf 3260753))) (node (node (lf 56628540153895) (lf 1026926274868150312) (lf 56628540153895) (lf 56628540153895)) (node (lf 58829979607107) (lf 918844280784126024) (lf 58829979607107) (lf 58829979607107)) (node (lf 7449960527) (lf 1130517867088445482) (lf 7449960527) (lf 7449960527)) (node (lf 1116978478823964700) (lf 1044931880506163220) (lf 1116978478823964700) (lf 1116978478823964700)))))))
set_option maxRecDepth 524288 in
private def p37181 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4ac0bb52298cfa0134027817a8d2f00e43538071040e1ae400986970ec20e9a384c45924511aae3b580bb0d561b6a353c7090e221a5c35386b90ed24992945c6d501754a2605d86d10daa1a5c34f86b90eca49969328070a50f02ec1d386d5250b1f043b25283835a0902940c1b7040d48a60438675245149fe1ae84bd075949f633a852ca4f7165c1d352798cee081491081ad048237d293bc5eb06ba13cc20252758dd20462939c0f51b09496e03680030231100e02891d683bf077c2018e08a45b022c22c80ce8807496c91680670cfa19dc33a82bf0666084406280cd033200cc0dd8179082a36946c38d271b8a37d470f8e1502c613cc122893a83bf019c20181bb03bd49c693580ba8d471a8c05d526f8f821ba2936c4bd1acd49ae37492698f821b52351c6a30dad499e0c4818d1aed499600383a6a4c702040418d84a4a7015c0f6523f8fa21b92201c40300ce077e10882bf1c11076e0eb81df03b6298a91dc03d01b201b490fc0bb243e1ae2917c4bd0241489603382bf0421100e33e867b010e38dc137869b0cea0074019922f018203340bf8199014e028c20a841702be37d404192251b0e387c70a80f508ae13cc2f58403248a056237bc7ad0ded48be33e86790cee0cbc19982bf06a5489633b922506660afc1678d66a44b06546b24dcb9b960edc6754e378cee489234dc67d0cf619dc91f869b010e498c6aa8e3704de48960e182409c6f355471b8e6f8cee0d0415f832c9aab498c6e9869b24a637c491282190436344471b8e7500c6013403d83e107d204c409b83e71b7a394c7378d7d1aaa399c8e684b90a8212bc6345225a44a498c6e98df1035e1a6c0439253247e19dc71382531c0a020c13c923b245e0ccc19782af0682081438687c124321b540678443017548be91f869b04a6381413c80830cee0664739845301761b5434f870d24420abc917523b9be248fc34d8e2704a6381413c92630c6a18e40e68dbd1ba606bc04392530cee036406e8d111cce013493281951afa366407a923b245f48bc196523b855e48ea351c6a30dd60462932c0630cee18e431b86350c5a0ccc19780cf068211648e482db06da048c8f152638d3648fc1308e26a4c30cd4157832ca46b48d4384525d83120462925c5d903e5488e3e887088d371a6c06292608d3734dc6de80d500fe19f492e8e05249649840648199032a39cc6be8d9902f2058c07a8453244648f405d82791be2084415781190dce1a6c3798157045a26da930d23f24b619dc930524ba47e496c33b924b24c348bc197524b9a6e48fc6de8d9902c64974702867d0cf609d40dd8df104f200cc06a922300fe19d40668199032a10547398d7d1cb2114c07a84f32495497e3e986f2a4bb34dc91f925b1b7a0354911807f048619dc33a824f0482374c01980431b32058c04886c50d2e1bc492e832f019a06640ca84151ce635f472c80f509e6056292ed23f245e496e33e867b24b319dc139827724ab022492a525784ee49560de8240a4a748fc33b80c1065e0a14713525188be14b2927c7d10ec14936223818d01761b4436a86970d3e1de43b284730a2e0e92925c1590176492637992478fa61b4a91fd23f1c6d491637b87ad0ee9490e37d81a4a47b03d491e52138cfa19e433b9212a48319dc19780cf066a110c0d180bb243e1bea90ed21d02c6021c69b52198c7218b4032806705b6486291fc6771c4e0d0419780c1050d48f636886d30daa1a5c34d869f0df61bcc37481a502b2145c08d523b8232081437587ad0e1d48e608c806d246f1b9491ac7d10d7148ce3e986dea4631f5c3dd522f868238da916c6772457022411e5229885210428eec08b23b9489e35387108f4f1f543d341f78e2202ec35386d883df07bc00e81f6a44b36f4911c1811b3148860db8204a43f1f44368521d82be05840b18d551a6e486e02a80a2a43319dc0648332a42f0304199521580ce1ed60dd82108d631ac43da521381ca0d4c19746258cf618d4312805100a61632908c65d0d5f1f1c35787b30c291cf600f873b806607b235bc05323911ad635a873c8d5b0bc439f87410d6e1ab439787c30e760a9c32f821b057147ee8fd873ea41f07140e386408f9b0c2424646b38d661f32906c099088147e68fc873ea4170aa4904c7c5240f1f5439852058f8e1abc3a88336a4071954321868f05c619ba3a6c6b70e99480602b81f0a3ff0ce415d91fd8e9a1ce63eb8738a3f71f5c39747bf8f7e18828fcc7d70f8547de33b82f905f60a8c11d47338f921cca8fac1cb0475123604c81788907120c061848ca3e7006c0188392a3e306fc0de91eaa3df47ac8f6c089037a08ea339c68d0ce50bf633b830305f947ae33b82fca3d30c1c34551e78ece47963d686eaa3c7031c0658034a3c306fc0e08640a3bf022c68591dd88be10528edc463019d47663478672a3af018c1f3807aa3ab116c24551d38cee2ef28e8c06301ca01ea8e7c06307c201ea8e6c6790aa5472e2a3868aa38f340c2798d0a8a4f022c1b191c68a4b149c0668524a393018c07383db00f5471e2128459081947162fb86370c52470e185868aa3830c243454239838608e28dfc65f0ae246f63e287998faa1e628ddc6370c5246e62fb868aa36f03ec0bb51b588f2120406751b38c9619828d8c5ff0c0202ea8d7c29b061e0bba8d6c1ff0441) (ReplayFast.packedGroup 6 0x4bf469053599b06020419a80d90182376494c82871a42090c9abc03925f9372e0608dcb051e361a6e5c17f1b96036404093110dca1bac3e887ad0d721b5c3878d391a4e1cec01c821900d94cf62c8860ea5fb058c0484e499c0a4c6c6e94dcb81b205fc0608dcb01024c4437286eb0fa21eb435c86d70e1e392410c828f0e7705fc0669255036e09e405d820d08aa16443078e2687fb0cd433e817907fa372c040867d02f205fc6e593110dca1f4435c86eb0f5a1c3c72482190dd21f0437a80f502be1cec0ac815709e64b9c92a8e1f044e066499152e7a6624b9c6e88dc103324cf46e44e4981b205fc066923900da09e41408005007a495410493310b22183c7024dcb81b205fc6e5923904f2361c9988d849b970864724473b82be03640bf86750e761eb437587012622047c0d2852f0a4a12f46ca473b81b21afc6e5873a9c934bf46c34dcb8dae19f40bc80d902fe033406286750cee00fc6e584110e1210b40508e49047a111c6fd82790175372e01e8dca8e7719f40bc817700d201b403782190e76372e6e692e71c291cee02a80cd018a19d42088415085a372c050873a87fb19f40bc815f01b204540bf80cd018a19d46c1808101ea4c4437286eb0dd21f443d687c10d721b5c37a815702b20ff46f284110e1210b46f38de325c70ef401f806e87fb02040bf86390c5a13cc6f6819905be377c971831107fa02ea9aac27b1c194d4e9988dd8879f00fc1e7806ea6a30a0c702534f81921ed29a6c3b7074d4d2e2c88212a6930c7c941c335051d496e06685a10c1d48860628677244208149418da0a473496c3c98711040a003c0029238a4b71b04376925aa4d349a410553478cea2daa9a2cda1263636729a1c33504860a1a9a0d3311a2d4cfe70682b31ac94cf607a818901060bb41598157262249bc37a5247802a02ec92386988e471e4c39152558cee371492a8df4a6774cec6cc531b837a4c6a99dc2ed1c094ce620a8e148ebb1f043ae5337837a09ca3b5c74b0ed54cd607093311baa09ec6ef933386820a3a998c0870cee094c11e532f88861154996c60b1be14cae90492e0a5274a4c05d532980ae0964993c1bd03d94c9636980baa4930bb405d924902ad4c8e6fa82ed1c194c860448e36a63f4af419d531d82be058c94c8d28a63719dc044824f047d4c6695881a2a62f0afc1a752258376489298ac0d3262934fe01c803b1a7e345494c8d46a62b02440379313a55e1b22988c0f502314c3e176822ea61b182c713530b810608ba398c7d50e614c2633a9307997a140464853058c1636f23a0c7d50e814b0e06c8183034604646c9d26f0dfd34e6060828e856b0ad46c34ac18cea19e4292852d08f2154a15acd9325ca364c15a86390c5a4bc46c992c3158234e2981c0e125ed4bfe3c0874b0d9d364e6c992c31a7204ec6c44d93851e364c33c80e91b2235fc2a98541198d4bf66c092e781c2098414352c39b120ad46bf92c3030a4a8c1608d8aa587361c33e810302ee362415a82e1136e34ec94c8d8101c2021c15792ff1b164b9c1628d571c6e0a1c9618d8524c6090c375827b03621eb497e52e7856a36241708a551b064b9c10c93018262339a97fcd870cfa040c0bb8d89056a0b844db8d3b2532360407082af057e0b046c18d57050e06bc961824304a61bac6c292630f5a09e497ec72104614a6604380e104c24a6295ec7c70ea10ad633e82b502ee26dc95e8d38a5f714bc29252f98e4600543c986a4a5ef098414552f58e6a1c5e3db8716a57b2c84356c10919210ad6356830d25c62e2c9798ce71582355c08189191b120b9c5bd91d30d5a295414d82b505662c8466c8d8305521ed439b8d810eae087c95e52f38cfa19e409b834c958319f433c812d06991e163058d7c8d671acc3c246ad8d5a474a3a6c67706820cb2356cb7b053629543a68cd90c961ab4590474d8e9a2fec1738d888e9b2b0414d874c95832b0414a874ca5e30b8416c47c78f921f1a977c2e106994bb614a82a8a5d7105471d52e9848237e2971c33525c6474a5c5c67725c62e2a973cd831b1618e431686771aae0b7c15992e316614b961a08d88a5c72dec1878bfa8e9b0bc439fc3370e9a1cfa970c295054d4b7e71d84511c8916e62dc91bea5bb117430546df8dbe1f4c35d52db9b0a17ac6c752138182484a8e3d1c719cd4b66231860aa5af117406752739c0649cc917c191245d4b561ae8014a5a74b2419952d18cee06541608332a59f037c94852cd837607b290dc0c1018a486a69dcd3b259a34540b08d18a59b05ac0b18d389a7734ec6bf81671a354b1e33b92c6a59719dc17382e506594b26066860aa58f0ccc170832ea3f70a548fd52a3a546355c0c08d58a58b36840c08d84a587046407a80ef1a714b0611892bf8176491c38e471b8fa21c6a95ec7cf0cbd4aee0cc852ca57300e404952b7836e165c10652b5817649a491052b38f821c32958c6ff255f1f0435e52758102360a34fc69f24e94ab605d926b02414aae07a8d82a3f70a9c8fd82f0a553033419952a7854e4a96904865ea547060c0c48d7e8e631cc415352a18b2e379294fc7d30d8d4a762cb8d82a46315c43cbc62124621e5a94dc5fd19794a6602b80a2a52f1f4c38e5269a4d21c3294ac18102c602ec04992938da21f443625291810e0134051528f8cee2eea946c67d24cb)) (q (ReplayFast.packedGroup 6 0x31433a80cd032a115c0bf808101761b4c3e986f30ee2372c20884170da21f443bc867723620bb45dd8bb50a72165c6f351b19c7a14e41de84729b97020422b817f0e4246c471d84f30bd6372a8d8c6750cee0bb42748bb28e4319d433b87211b511e161fe81950d9a19d433b80d901a6036c6bf8da91b7236f46d28d1b1b664cc43848da10e4336bc17685eb09e62ec21fec6cd07fa05fc06286771aae357c6bb80810e42114c3c28d61048206f46ae8219259235f414085971716034c9a08d64971707dc103478587fa03343c283fd1abe09e43668d7708a6355c040817f171635bc27985eb1ab2036405d86d30fa61bcc3b88dcb880a00440b281589717355c040817f019a031433a841506aa0d8c2cb8d6d076e0e9c3b287c10daa02ec06c8d588d9b0ff431c862d0cee06640cb82df1ad2355c6af86cd043235946ae931b1ac20bb45c581ff16652e2e1fe81971abe1b346b292c91aae06646b482191aba4c6c6b082ed0cee2eec39dc6350c5a16ca366c3fd032e357c0cc8d691ab2033436687850e42355c040827f01b205fc39d87110f261b6422a80ba8e7709fc33b8205061e27e2366c3fd032e357c39081991ad209fc06686cd040e164430785971af91c860628677035a06dc1208d608d9b0ff40cb81991ad2355c6ac80d9010218e431682df02fe033433e86790e221e4c36c86cd069e2e2c8d887848d9b065c1fe8d571abe06646b4827f02fe1c443c9870d0f821d1436687211ac20bb418e4721832e355c0408d5901b2031433b823d2662090c9ab8d1687fb05fc31c862d022a0ff439d8dcb25560c3413f82b305be4ae46bf92e701a61c849108d1b0e1a4cc43e08da10e8a4cd2973c17f056609fc95c8d7f0102033491087110f261b6405d845526091c866bf830d0cfa19e41a78720a57335fc10c82b30cee36949a282ed16654aae1fe8da907fa03046d393331b4949d60cc8da89b970cd41fe80c11b951ef63ea87bd0c411c8604082b304fe05fc06093110dd61eb43878721244208646d29345050e06dc1768243045d372e1478da48e770ff46cf46e58cea19dc9a3830f17651af633a8be887fb0ff495c86bd0dca1cec157874d1bb91cee37283fd25721af40cc8ded08a64aac93a8d8301b205fc066931125861bac0b187ad1a421b5c99880bb1baa09f499646e5a5720ff46ec86bd833203640bf80cd018a19d439d86e51b961bfc38087c10f5a1a7435e86e90dae4b9c03681fd03f6361c70f808101ea02ec00a844f06aa4ce2973c17f0006046c25e8e1e9b9705fc06c81a3035219e433b873b055e0cb433e86e506a606646c38e1f02c214dc6a3813b1c391b9639d82af033203640bf874d1b1238c407a8dcb1b8e4cfc35c87d10dca48f625e811a9b97362404080d902fe4c6c98e8df7247a09e422980ba8e771cec6c38d890682372a39dc17f01b2020407a931125861b94375815f02c61f443d68dcb0d721b5c387933f0e760d04973533f843200f403652e79a524a646e352b987fa03640bf92e7267e362c70680f526224b0c372815f02c61f4495c8d2b0d7201bc94c803d1b914cfe99f92e7022a18e431682df07fa033431a93530c16366494e85b316f14d4e0bf80d904fe48e410c80cd0cfa19d433c808101ea4c4496186eb0dd21eb43e08dcb0dae1d141a780bb0636182c176814f1c9217fc5b3533fa5ce04540cd83fd02fe360c6ef9311267e1ba469087c10e8a4d4c6ea827b266b0bb418d52e7822a066c1fe80d925ce360c6ef933f1a424d640af9353266a360c6ef8dd505da19f433c8677069e2e329acd33f1a42360c06c817f25fa0bb49a98dd4a67f360c04083fd01b205fc062867702c6068c97e870105da1eb46ea86cb047a090c01c8090a66b02040bf80cd26624a646ea8dbf04f60bb40d892fd02c2350490d8243045e182c38e8df10fa6115499252fd81ea020499a8156a5cf03640bf867d0cf20acc6c5808101ea4bf40af817925ce068c1a786ff0e024cc43e087ad1bf21af437486d704f2046c05d933f074201ba99fc0c1007a4bdc6e452fd85664ba408a92b9267d0ff608a8677066a0ff4157832d25fa0acc97392b925d24cfe9ac8039007a34ac6e49299267d4d666c580f50102036406680c50cea01bc35c87d10d2a00541aa841506ba38ea974c0c50cee06b40db92e8a57304540cd8675075e0ef471e92b91c720f3472085430a494ae66c580f5010204540cd80d902fe0334060935902361b943e886c50df64d740d2852f090a105c21992b91a554d7606080c502c2058c6a48d2b00aa4d6e21980a4a6b319d49ad8524a5cf19dc157832d0566362c07a8115033603640bf867502be4d640d286ff0f821af437492e7023614941de8e3d26b7150c25c8e40a6b319dc157832d022a066c33a92faa5cf19f40bc815f0cee0abc19682b31b1604540cd851501b201bc01e92e7267d4cd633a86f30fa61bf4997d2fb03494bf619a867707fa0abc19680d902fe19f46c18ddf010203d41878ddd25fa057c0bb815702761bd43798ba71bd61f043e986e90dfa046c26181a4a5fb360c06080c50cf219dc4b2816102c6067c6a08d21176a015409d80a51bd6154c219847b1bc60f345c843fd866a03640bf80c107fa372c6c1808126221b9437587d10f5a1b1436b932f01764d646df803d1bb2377414393350486) (q (ReplayFast.packedGroup 6 0x12f428f431ba6824b241fe80cd0192031433a9361082a4d141b18d8c83a307441fe932124c64d040bf92c9269e02ec36b87ad0f221b543e086e90da21f4437d831b1a9a37fc6d08d4326ae380c29c851a9a9b0c6c1fe932124c64d040bf92c9269e02ec36987d30e3a1bcc95580c105da055c007822f04860a2a6a1c31b03a20ff49909263268205fc964934f01761b543e086e90da21f443bc86fb019a031433a8dff1b420ef49ab8e0309e614e46fe8473082e104218dc3fd2642498c9a0817f25924d3c05d86d30fa61c7437992ab01820324062815f0a0a0c6c69d8d2d05da4d0c0ae800f01e208bc6a6824300b2028a696cda102c2350a18dc50502be07441fe932124c64d040bf92c9269e02ec36b87ad0e8e1b4c3e9871d0de64aac06080c526b60bb418d815d257200440078d2d045e090c051936b077a34c29adc15f03a20ff49909263268205fc964934f01761b443e886b9255637fc6d083bd02c6348c94c8dc126b300f4037534d882e11ca95cc1631b4236740d88245045d34b61fe932125924d3c9a092ab24c605fc06080c900ba015469193431a590c6e1fe9321269e05fc06080c903760c6a0e8c3fd2642498c9a0817f25924d3c05d86d70f5a1e4436a87c10dd21b443e886fb269a4d849b78dfd1b424d640e893572572380a0e8c35d0da61f4c3b886990da21f443ac86b926824aac1fe932124c60304062815f02c24a646a18dc100aa00f49ad80a51bf6105c1db840106fe01c40a681d100294dbe964934d26c20ff49909263268205fc9a780bb0da61f4c38e82ed26e208bc121936ea6e34b249a6936105da0ff49909263268205fc9a780bb0dae1eb43a392ab018203240d69321269e0c6e10882af25060c6a9b7d2ab26db0304145536b87fa4c84931934102fe4b249a780bb0dae1eb43a386d50f821d9495580c101920e9c2c89369842e0a1c157833506354d0e05d86d70f5a1d1c36a87c10eca1b4c3e9871d076e0d5c1d385910426085c0d682af045e4d0c18d5367803a084a9b2c6750cee2ecc5d584f326c712f46b7536187fa4c849afd30925b636629aec5eb08094d6e06080c526b54d5e1fe93211b0a05fc9ab535987fa4c846d08d8502fe19f4691817902c64d447019357832e358498892fd26a70c3c0d153518cea13cc4d4534f84f64d429a6d34125920ff4990926302fe033406480c50cea104420a84250e12105c9a68e051bf60a0c9a280baa69b4d041fe932124c605fc064827b01764d146c68d2d00724a546d653458daa1f043b2835500660edc9a583a6a6834b241fe932102fe115422984471ba63664702869b1ce6399c3848e45032e34dc1768dbd1afa058c97e5339882a37f299ad2751b714cb67378d66a61b4abc3be52ab87fa05fc0668d87255638340ca819903be359470f860f24b603d42c88e230786114c25e811b260b479c1d552ab819a4aac22a930ca5d717ac92643ff84f60bb4008801302ba0ffc11a52ab87fa4c849318df504f605fc05d86d70f5a1d1c36a87c10dd2361c1fe93211bea0bb40bf80cd0192031433e867b1b4a4aac70f81971aca03d408c92fd055e057c0b081631a8e349c9a7826f24354aae9908df504f60bb433a867717660c8427982af1c2a10540198210a49b13bc5d851b1897a4ab2729c3fd264237e493180cd018a19d401e81b1002a08c41aa85eb25d5374e22a844d1cb1372e72181971ad11e1636880ba87fb033430583fc88af0bb45d643fd87fa065422b86cd8d9a0a041418dde8d9b37c413f8e4488af1e141fe81950d9a05fc062867708ae37c46cc8dbd1c8a39cc229808101761b443e886b91b96381412081bd267e374a6e5cd99010205fc22980bb0da61f4c38e86f3019a0304062867505da06dc1178243243a055c0ad8011000613cc72c8411082a105c1b192951ca634dc1db8709249a399a22bc78507fa065436684571bda390c6ca8dcb1c060bb422a8dcb1c0606dc6ca808102fe0334062867501761b4c36a87d30f821c743b282350bd6395c20a835506c6165c9a68e4c9b973654040817f019a031433a8677048200cc0d681bd082a374472b821908a24aaa22bc7852362372c6c38dd9260a115c10c9254a60b06bc92a445788ae05fc04092aa9b9746c46e58d86a363115c3c2817f019a031433a91b12612360c982926325b602ec20a86d5253a0d541b187c11b1a1d949a6530582fe031433b824126624c6c0d68d191b0201fc973c2192557165c5c551b188ae1e140bf808101761b443e886b91b9646c46cf933f268946c622b878502fe020405d86d50f821d946e591b10dae1eb43c886350c5a16cc9558de5257313cc299851aa557115c0bf808101761b543e0870d0da21f4436280c50cee165c9108241047a4cc498d81ad0486081c10c93571a3d488633a8dfd09e632e28d8c0cd018a19d433b841500660d541b182411bf648846ea4dcb88ae1e140bf808101761b543e0870d0eca1b4c3e987710de61b443e886c507fa065406680c50cea18d43168dcb082210542d9841706aa46c41b1870925564ae40408de31a4200fc0b18092a57302042cb9281074e01ac1db92951a594aae6cf8dad2443165c9a651b1818a033433a83fd032a115c0bf808101761b4c3e986f30ee2372c20a83550daa1f043b291b11b3e36cc1de927aa3631b341fe86790aa2) (ReplayFast.packedGroup 6 0x4dea1fec3fd25694dee9bd8e1e9c9b19d41db83bd1c9a149c730537b8116052c1fc9361077a39829bcc59317714dde6f68e7326eb18d4316867726e716cc95cc59717714ad627484ef1cad1c460a58677256a0cba36cc081029619dc0448e371bda09041998281035a06f41578dd10432081438887930db24ae405d414d829a00529a6c5fd0a2f0ef404586750dd60eac1aa8517269a104a9b8c14b0cee4d6e6ef935b065d4dbe1578332a6c3022c33a9360a6d70d8c9b2c0e108814d8622c80e926734ce420a535b86823772722c69b1c890c76990934f25060c721fec08b029619dc06880d301b60ff41208025019e116470c93311a614d5e01c8094a6971b5c3d687471cb209f40c682ed063a0cd470a934581860a3a9a1ce590c6a18b433b85b325422eea97ece550cf219dc2a88daf0a722ed2968ce2b068238520a8d32d25ba05443054d77888a0d74375c3bd074d05466bb8e571cc2031c1ae83bd25fa390c0a88e030dd64ae696892668dd719dc0a58333077a35dc72b835d088a1bac95c52b5868238c2375c2af1cae111406d80810eca1d9c3e087ad0daa1bac05d82791bda0b3c9888d4882a3052c33b8333055e398406d80811c6e09046f681ad037a374410c803d00e21ae43e88695002a05440a692b4a5fb35dc1de835d018e111406d808103160fe4701827b25ab02ec36a87c10eca4ae61d392778b22181a1fcc6771c6e09046f681bd04fe0fe46e84d778c1635dc93b84f308c24bf49b25277a5ba4cb493b827b268613cc0c68d770102352472a80f501b6112405d86d30daa1f4c3e086f30e3a1d940ab860b1caa112406380cb01860ef499792d5045d49de279818d010219d495c9277011611840138414a6874b740328d7724ee09ec996860b010213cc72a80db031a112405d86d50f821d9436987d30e3a1bcc36887d10d72019406380c3077a4cbc11792d502ae4d06001806ea65f06b400981b7074e4d2c6f252d582be19ec12192d5014602a402c8438a5ab19ec33b843d1a5e023c5cd5277831a49da95cce550892494a6bbc153029e055499792b91aee052c33b92d51c860ccc19782af066a4b0c6dc5339804e033a95cd32d257213cc9978155029e052c33b8d491c760ccc19782af066a4b0c6d752b989e619d433b82ed2572009401080270196090499c532f82aa054c99792d51c864b469688e30a56b398404084452682380c13c92b4a68339841fb867d0cf6387c9988d33087a05e420e8926a5ab020433b82ed1c06022471b92f9048237b472b81ad037a09fc6e8803d25aa4b7473052d581b6111405d86d30fa61a6496a532f80ca4ae427992fd265b118430552fd9c764b4471552f98cee022412080330cea118420a52b985da054c93b52ab8116033a93bd2dd08a613cc040814b0cea19ec929808b08c2104420a803306c6110433b80cf048203846fa52538cee36bc6fe8e5501b2022471b8241077a37940de827f1b9a0fe605d8219007a1b549578070829703340a580d301b60fe468c8d910e12182c9b04dad9ce612f46be419b8cea390c6b48e451c7a34ac25e870903363262390cd330e1239821fece031a4637fc27987091bf90fe60a580d907fa36941fc8e6f1b4d0fe60a580d901a6346c06d8db30e1236bc1fe93211b424b246de85eb0cea19dc6d4872105da0d645d88dad07f210cc5cc4721829603640698d1b01b636cc3848daf07fa4c846d092c91b7a17ac6d280af24c636a439082ed1b72065c6ac80f524ee36740dd826124a549de01e81b125f208d293ac00700dd49867378df6a43b4c846fb521b8cea19dc6fdc2ed176535b66de8e45243a0bb4121815d001e08ba6a6c6db017535266bb84f31add0c6e3e0869c83a34d3c95c414b87fa4c84931817f25924d040a58d991b0a0c6c13e80ba833717ac71d414b8cea052c33b8bb3029649dc0e8817f1a92066c0cc927525fa35a20cdd27726824b241fe932124c605fc0cd869b1a9a02ec13e8dfb01ea35826a6cd6d1a9349dc9a092c9029a35240cc8dfb1a99052e0a5927703a24d0496483fd2642498c0bf9261255602ec99786750336486c34d52aba4ee074495583fd2642498c0bf86d30fa61bcc0ac80f5265a35a2930c14b24ee07449a092c907fa4c84931817f02aa498405d8dfb265f066495ccdf904fa39126fdc3fd264205fc06680c50cea066c34d827d1ac2380c25e84f3023637f437584150f5a0d541b18767074a0edc6fd526183a205fc33a86d10fa21bec6b6932f24e935b636a87c10dd21b443e886fb24ee4aac1fe817f0cee066c7378da71ada068c93093109adb49dc9a083fd019a032406286751aee13cc6b78415268a0d8c6b6527783a24d0496483fd2642498c0bf8115032a372c6fc8e4504fa02ec36987d30ee24ae493b8e3aa5730ff49909263268205fc0e892c91c8a37e413e80bb019a032406286751c7310549a283631c71052e0a7814b1a9206649648d490d3606541fe93210cea353490dc27d1ac2380c729c4bd193935366a4819525560ff473793412642498c0bf80bb0daa1f043748d67023612f47184d4982be07449a092c925560ff4990926302fe37e47228da904fa05840b180bb1a9234ac369929924361f4c6e482430d321c7472941d1a6824b241fe932124c605fc9a780bb03a20c6a6a1c6750cee2ecc1768d611c06)))) (q (q (ReplayFast.packedGroup 6 0x55430585b3080a377c9298e44880b055430586cd088e02040c5840501754ce604593389a874d7420e84579baa4cc46904405888e182c36a87c10eca1b4c3e987710da21f4435c814d0cea115c202808b082a0d5494d86ea880b0ef4223814d010249d437592a10bfa101222bc4670cf215440a686750cee39cc6de93810a72115a0aac14d0cea18d431681551c86377c0c68d4326e339149b7c5b324a7165c65c4d43888e053404084611c760d746968d3fa4ee35da696c7630eca1f4c3e087710daa100405d841d04f20fe669593311bf105561de84470102062c69686cd01761b4436987d10fa61ae4379925307f2032c0a6814b0cfa18e4316815502520b5c096806f02ee00f469f43f98102062c05d86d70f5a1e44063814d0cee350c6d683f92636090425e8d5d035a4b9c6af52538daa1f043b286d10fa21ae41de844726b534b6230818b088e119c0a680810cea19e433d85511a5a02ec13d827f24a637b46ea8d9f266214e421e8d21083a312a696c461088e1b4c36a87d30f821bcc3b2815124ee1baa119c0cb0c7218b40aa8129026a0b5a0aac18b018e020433b802f01da03dc120815d02b20bb4696415183160534040801106ba05741769252829b052c33b81510466053406880d901a6036c6d48da51a360cbc0438db30682116c0aa53678c163912935c0bb24d6046a0a6c1510cea052c0a6852ca6b701bc00383a4a54719dc0c092a31b524b161678332a4c319d468fc08b0829055690c80ce829b054422d814d1c32052c33b823302a2116c0a68e3d065e0d04716414d846605442318155029a077c706414d82a2118c0aa82331c8a053413e845f0886020433b8e150bd6347c05d81531779347e36a87c10eca49846bb41558466054422f8d1f02aa38ec7378e2a82ab0554119815108c639140a692c38cee4a3e2f58bbc82ab347c0a8845f0466052c33b814f02aa13bc71d8333065e0abc16783351b5e4b0c6b74d1f846605440a6845f029619dc68f928f1c760cbc1a08e2aa51f0544231862d0c6a16cc1198e45029619dc2f58bb90b2e4d6a68fc23302a2118c722814d04fa117c2218081029619dc0a980bb0daa1f043b2870d26e206dc2cb8d77041a4dbc71d414d82a2118c119814d1a3e4c840ef8df89a3f0544231814d0466391422f84430c6a18b42d98d1f02a64a3c930c5971bb1347e68f86c7850237620a6c233029a4c849308df8829b08cc0a884631c8a117c22d8443010218d431685b30d8e4d9c9ca814d266237541409383258a1aaa0a6c14d0302346a9cac67b011a107421e867717351b1e1198151088602040a5867702a6053c9ca86c7029a4cc46fc832f068237da0a6c23302a2118c722845f0886348c0a68d20a72b08cc0a884631c8a117c2218dfd1bca0536140814c8d8f00e420e80930d8e1f4c3bd92b4a7230acc9c3c5eb166108ce11980d901a6036c68d80871b4a4e3c17680d102964e1c9c993910e1236ca9c9c067019d4e1e0a8845f270d4e4631a862d0cee182c2d98daf1b7a367c2f592b8a6cb395473385eb26c94e3e6d093311a354e3669893311bfd4e2e70293311a6d4e1e11980db02a2116c2778e54a6cb18d4316867726e6379a119c67502a2052c9288232a65f0f242394e37811619d420a8363004e104433d936126ca033a119c151029619d411984430a590ff60c5808107f908ce0a8814b0cea14b471b827b0102062c05d86d30fa61c74277823300ce1b543e0876505da054422d8e55077a4cbc11782431c2a030c1454233846617ec71b82ed0c6a18b42d984ef26cf4a84947423382a24e2c9c680671c6e09ec040818b01761b543e087650da61f4c38e86d10fa21de41768151029619d433b93871aee4ad42c8841707f610749b3887f046614b412180c308c6029c69b538b82a24e2c9c6d2d91cb14e2e71b827b0102062c05d86d30fa61c7436887d10ef20bb40a89387029619d495a83fb046a14b40db84631be14e1e0a586750a5a4bee22d84631ccd4ad633a83bd25f611ca71bc1511c6e19d40a592509c6f054495a8dd31c6e0a0c0c58151010202ec36a86d70f821eb43b28747270e4c849a4cdfd26424e249a48df4a713052c93e5349a642019c14180c308b637fc6bb8591042e0abc9a453879c6e0a0c0c58151270a0534141818b1a3f38540408dd901761b543e08765029619d42cb8d770a5a116c70c414d811219dc98d9331047a090412181ad010202ec36987d30d321b443e886c51a3e00f49738de51a420d740a64d1f8da61f4c34c86d10fa21b140408dcd1a3e0d7401c814d829a02429c2c2830102062c05d86d50f821d946fe8dd52707052c33a85971aee37fc22d852c9c6f054495a8dd31c0a022471b830d0d9a062c04080bb1c4e4e0636887d10d7238140448e371be24cfc7245239856648e29bfc44d088e4b7472a537d84fe376295ac675029613a2929d2dd24a5393633a84e988c614b21fec0f505664ab20a8c15109d24ad41fe831d1c861c863888e1e863b1c84040818b05da0c72390c0d301b61c8218ece1f1c9a39cc22a827d01761b443e886b90daa1f043b2937d00ce1b5c3d6874702964d84730831d0dd6164410b82af06410c76045867506aa1054061831ca6fb39cc22a8ded26f7165c36cd275074d0ff60a884e91ce64ad422a80811c060ff436c8e430316) (ReplayFast.packedGroup 6 0x359c29687208e230c740aa814b0cee0ccc16782af0e224c840a68081192a1a6c7298d670e42116c22f8dff1caa09f46fd4e53863a05540a5867706660b3c3889321029a02046b88d6126c209f46b78dfb81764d749c186d29acf19d47294c95810219d422e8e391bfe35c471680f5097a326411692ac863b1c440aa9321029a02040a5831d0c16074405d86d30fa61dc472e8d6701020554990831d0c1607446fd431d8e2205549908081192a38e40e880bb063a38f422d8e42863b1b4c3e987710e2238e40aa9321029a02049a4831d08b6117c97d935d1ca938e6231845d1cc13256388815526420534040814b192a074405d86d30fa61dc471c8e5d9bf238f4722936126ba38ea71cc0811bf702ec0a686750cee37ec36b87ad0f221b4c3e987710e220554990814d0102052c6ff93610a3637f41ae850908013256040846108ba395471e8dff06ba09ec17680bb0da61f4c37987711cb91c460aa814b0e2223a60c592a28e8f14e447447118e8e05540a5867706660b3c1578e6f061a1c449908c9526cd1d1e388815526420534040814b0e8e182c0e880bb0da61f4c3b88d671bf239149ae8e371c75359e36987d30ee20554990814b0cea14b418ec14d010239cc701831d26ba395a3a3c71102aa4c84033814d010219d46b381d101761b4c3e987710e8e37e4722935d1c76022c71c47478dae1eb43c88155264205343a34d678e22182a64ac0811bee09f405d86d50f821ba49888d668e231c440aa814b0cee0ccc167832f066a0c349518e6f029a020433a8c950d3649b4390845f243a09f405d86d10da61f443e986fb0ee21494297935d035236ba9aec35d26b94d461d2801106ba04846b7521d82aa39bc90e526d829a49b469fc6751939325638881551cde118c718871102aa052c33b8333059e118c18692a3264205340408675192a34fc05d8e2d045a32f2716c6750cee2eca69fc4610e2205540a5867706660b3c18692a30daa1f043748d2b1ade03d491e4d2b8daa1f043b28d3e992b119c33c85510cea36846b08539097a32523a3c6750cee2ecc28d82ed0a723682388c15502961c440c581891c5a35a2388c15526421c440e8814d010202ec9a886d30fa61dc43a38e431c8a117c71d835d1a551d1e0aa93210e22074404080bb0dae1eb43a386d50f821d9436987d30e3a1bcc9a880c300ce05349a482ed02ba004400786eb045e16441219368a6934c84701845f0dae1eb43a386d50f821d949909349270138b67168e28a6a3020405d86d70f5a1e440a685318a62146a716c067058a084401781288e23118c3888dc78316063472143ff88ce19e429c855107fd1c46230846302aa4c84040871102a202ec477cda904f63682388c46702aa4c840a680810cf215440a880bb07fe14e4721827b1c050ffe33a8cb282a349dc36a87c10eca1b4c3e986f31aee1bac0a88e3a82ab05541ff84430c16115434d43ff82aa19dc0a5832f068248640a6867507fe1c446e38de701d24d8430580cf1bca1a6c04488ef0bd637526e3c71107fe055433b814b065e0d0490c814d0cea18d4316860b0d3616cc2cb8e2d11da03a4067471187fe05540a5927d1b4e119c33c85511b8e1c426d3c14b0cee0cbc1a08da69b8f053433a931c87ff05540a58677065e0d041ff81811b4d0ffe1ff81550d3619dc0a5832f0682371c6ee531d8a7232ca6e3c14b02aa19dc19982af065e0d0419a80810502165c05d92690da208643e88da71b8e1bec98e81a287ff052c0aa8677065e0d0422e83ff1c5949a693480ba87ff118c1ff8d29831a06046dc43ff82aa19dc0a5832f068237740aa84610cee052c197834101020ffc13c92771c560d746bb867702960cbc1a0814d01021d8c3e98771080210746fb93311a510ffe0a5867706660abc05d86d50f821d9438692770dd6004c106415587fe05340aa860b269739146ef8d438cea18d4316936e82ab05541ff8e3d1bbe053433a86350c5a11749b843ff829619d41ff84430a5a23cc22984551ce523ce221860a87ff0ffc0aa9389029a19d431a862d08b6118c97d936f1bcd0ffe0aa814d029619d41ff8d431bce03a447988f5019d350e0c5808107fe182c3668d43017537ae07493409adb058c9a84d438d9a05540a686750c6a18b42d992530da61f4c38e86f3031605340408e67270203a4176851f9ada056a1ffc1551a861b340c5808101761b5c3d68791029a19d431a862d0b660ffc6f68de71be2147c65c84b50746164c6f58c2107c637ba1ffc14d0cea494c0c5808101761b4c3e987710e3a1bcc0a68e731cce4e0422c934b05da0ffc72ec15b0a2210026a1c18b02aa0534040814b08c2117472a8e611bce0d7413f80bb0da61b543e987c10de61d9493b927f074e35c41e082331cb905560aa8d4308864e226a1cd431bbe05540a586750a5a0534040846308be391471d859706ba35dc695876327071f4c3b84d43888e05540a586751a8614b29a0c089019d4ad604584109a87062c0aa814d0102118c22f86cd01761b4436987d10fa61de43b893411bca37c41ae8d4325694d061de846308be02040c580bb0da61f4c37986d10fa21ae40a693410102062c05d86d50f821d949c093850b2e4c6c9448d77043237329a0c2ed26820572695d35d080237e420e93311a5510162fe8cb882ab053433a86350c5a)) (q (ReplayFast.packedGroup 6 0x13cc5af4233846610449af851f196d32c67218da90cea19e42a88e3d0a7232c265bc62d0c6a16cc65b867d0cee350c71d8ddf1c8a4d2c2cb85eb1772053c93289b29a870bb49a186750a5a34ae1768677251e2ebc739451f8466104465b851f026238aa28fc62d082218d49318233196e34ac2d9845b082a19dc28f8ddf1c8a165c2f586e91772053c94689b28a3f110c06186750cee0bb49b284ef176217ac6de80dd01761b4c3e986f30e3a147a695cd2b1c760bb49a14d2b9a56390c73982ed0bd64dda695c4f324361ba42f58e448c4b0f9c2f1862500f532de0a586350c5a19dc6778cfb1a06344417685eb26e5104696e8415196e36446bf80dd0822182a65bc60b25ba08cc20a846308222ea464a8baf1b72037471c4c959caa03746d74baf85da13cc7164ba99c7a03746d44aa3829633a406e8d048e8f18d431685b30d2e4882119cdfd0e8e361493182330cea14b47028dd51c0613cc6a142339b4237f47028451082a18d43168233017603746ff845b0d2e380c2d9922084673814228814b19e21b543e087650466380c22d835d0d2e37fc1d383b902663802119c6d70f5a1e4436987d30de636842288df909e6146c29b82328e8f4b746ff814b19e203946c28dfd00ca105433a86791b4203742088e4d019e154470184f30e8d105620a827b04f2377a20acbaf1bf11046231844325ba498c05d8411082a4d12371c4f31c61105633c8463029619f41a69301029610540988cfa882b052c1768131238e38b2208c6d70f5a1e4436987d30de6110c6fc8dfd1b0a37fc7018da109e614e428c84b5046708cc700414d8f5a1b8a0a5c415082205340a5867725ca0cba34fc69f01751c465d48d7c8e1338546fa85eb1c4d104620884148a2f4d546fa4415829a361a208c14d1b161c440a586750cf6145c3849321196e3254233808b082210549b593928e13145c0a586750a5a18b438886350b661b3428b814d0cea1c84695808b082a0d541b18d8d1b324a741db8455074e244c3b287c10daa02ec0698aa30e123462695c7110a2e34ac31686350b6605340a58d911b32360c64a80e90b2e022448880ce9a571c440a687210d9a036c6e9814d1b32360c6c7859702a132560a6935e8a2f145c64a8711264232de0a69309029636446cc936125b5325628b8c95029a116c6c84c958a2e05340a58c9526c2364264ac14d0e421c443668443018e053498486771b32360c6c792db010a4c6c99882411b0234640d680d325cd1a7e10886d5055e1a7a28bc7110a2d2ea62f58d608ec314c46b746979c0a165c6ea453185662de228bc0db088605349848d990506145c990926325b6117c3908d9501761b4436a86d70fa21f043d687790eca1e449a685308a2f05346cc8283077a036c22193090cea18d431685b31b06165c34b92db08be145c65c4697829a4c6c9988d811a32086434b4517829a36646c185970c5a18d42d9828301b6119c221872108ca365448980bb0da21b543e887c10ef21d9428b4711829a362c30592dd029a36440a684611b1e1d84990814d08c61c8422192dd1546361413d87108ec311845d48760975f09fc6ea4ba9829a118c390844325ba2a8c6c1827f0e212a8e06c80db1b6528fe15991b091d3493c35c4761829a363a390c1931b291c4693b8151810a1aac6bb414d82a203646d2814d02a203646d3414d82a2053406c8da88dd3377c72286750c6a18b42d98597196d1b963dc87570eaa0cea0a6c14d02a203646d2815101a603649c746bda4be1d8a0a6c2ed029a38b218ec6e50d79055622a8e2682a305440aa814d1c320c7438881df1bb2389c33e86750c6a18b433d86770b2e16cc65b8baf147e086492a82270bd608ac70a8aa30e1209ca18ec1550e22053418e93210dd11c460aa815125ba38620a8c44702aa053433a86350c5a054438881df1aaa16cc9298dd88e231c44990814d02aa1ba2388c15502a2053418ec62d0c6a16cc33a8dd924a6389a0a8c60b02aa05340a89321063a077c374c6750cee4c8c5d9431d82a2052c33b8463063a371c9629266863b1184231815126420ef40aa814d029619d433b831d06660abc15f82cf0e221ba43908c99045a2ea2374c3bd010202ec36a87c10eca1ba49a88e3111d24d8a390ce1f097a3592388ce031bfa35841ae9273097a1bbc3b583a4863b11840aa80810e220544990831c82a30ef40aa814d0cea18d431681510b661b1c3b0818b031a39147068dd91c3e1c842cb845f196e17ac70a47219bb24954390859704321a9a3b0c15502a21b1c040814b0cee02ec3b086d50f821c3464a83331aaa0abc95b8dd8992b05540a886c70ec2089c0a6862d0c6a16cc33a86771bb24c8c7138597175d1b1e36686c71aa91d860aa81510102376492a8e27035e4b9a0a8c15508c605440c68e1e82a3118c0aa8e1f02aa1d840a882791bb105460a5867702a20cbc23092d111d3020469580ba8ec319dc23080c7077a05546fa8241035a05540408dd91c2a49541ae803d043201c435c87d10ec21a541d28015097a12d40788d651c3a04bc6a34721829619dc19982af018e376492a821924f1054623081551c1a0554040937d02a11c469aa815182a202ea18ecdf502ab052c0aa84470886113418e93610c16374a18ece371ca905560aa814b11d205340a58675063a1c44305869b1ca6) (q (ReplayFast.packedGroup 6 0x10563168ddf019a182c7228597029633ec31a85b30cfa19dc3748bb9029e26cc714813702ed10466ef80cd0c1639142cb862d0c6a16cc33e8675022a372c6d484f30dd217ac6fc83f92662058c0bc89a6863708cc18d80cd0c163964950862d0c6a16cc33e8675268632e4176814f1bfa26d499881788637104411980cd0c161b3431686350b66374c040817f01820324062867d0c7219dc23282df09ce1054113931b266208f41208179048606b428f85311abe367c22b8dbf06ba03d40b1804301aa005418d80908a63052c1598ce51ab2357468b86250b2e03546bd821b1715147e0a5851f0a6233bc2c986251bdd14c62cb851f8cea19dc5978b65029e256220ac62d0c6a16cc33b851f082a18942988dd51bde0bb42f5937889cf18b431a85b3029619f433a86771a2237c46be8625056639d42ca8b2f16ca4cec0a7933102f22562232c62d04660334305867d0c7219e40cb8b4702620b5c1a686e3063910463168233019a182c31a85b30c7210446f28e592542119416f876088cb395433c81971b5e154472b85391989104611980cd0c161b3431686350b6605fc33a86390cee104416f8465011a4cc427384150a62115c388c2ed25d514c6159871105da358220ac677082a0bb49c3451f829633c4176851e89cf18b431a85b31ba602040a586750cf619dc6888df11afa399c6de933b056603d406e8b3116562cbc95683fb0b2a0e8c5938e75164a0f8421c44658c5a18d42d98dd30cfa19ec21e817908ca139c6f38d211b3e10740b1898a89cf19ec21e8ba90b2e1c82232c6771be235f47338d3708ca0acc20e82ed164d104611980cd0c161b346e980810cfa18e43168679032e2d1c69584e7263604c416b834d063a13cc6e88e611b724cc42088d3289cf1d1c70144658102399c9c58e491b7a104620e80d700864a52119c23309ce36646c18d8b0c7218d431685b30b2e104416f85311aad1046119814b19ce04c46c442338466089c20883f92636372402184e725be38ec04086cd0cee022412081ad06ba11946b480f50312005434c87d30da602ec06a8da888cb052c67d8233011219dc51f82408823062c04084e70d9a19dc11980890482009499886750c7218d4316867b0b6628d416f8411196e10f42328de51ade396495082b316ca140c5a644658cf64cc421e8089263619dc11e82430482020431686350b66374c0d6822708ca2ddc5d484571bce36fc20e80d700864a546cf4ba98cf610f41598d711a2e10742cb8c6096ef089c390859708ae2ddc6f347218cea1c845b24b77883a2d3a390cb7707f62d32232c0811afa399c9c58e4901ea3252208c6390c5a02040c58a3505be139c31a85b3082237946b78e59254214c2208c67704660224120802526364cc411e824309ce02040c5872101ca18b431a85b3019e11943128a350c720b7c00e867d0cea2ea4208831d00f64bcc8da817b1966142c4d44ba98c5a18d42d98675175237c46f68def09e6164c5b24ba98cea13bc5b28b5f0b2e36b2390cdd30296340c3908cb7168d28d631684e71ba619dc1198089048200bc012823d04864cc498d8639188a32dc51a8ba8996f03a422d80ce988b139c33b82330112090451f8b478c5a18d42d9814b0cea33bc68891c724a5139e33b823301120904998814b0c7218b433d92dd087a182c23184e71b2a362c6c78ce71b06364468c8a3f083a0b7c6ab82b3097a2d1a273c2330c16118c33d933125ba10f433b80890482089c0a5867509ce33ec71d8e3d07f2390c51f841d09e635a45d8c4bd1889139e04084e725ba08cc0448677047a090c120933126364b649bf8ba9147e2ec46f28d6f1caa34bc72b827f056603d425e80d725592ec696c862d0c720b7c30580c3010219ec99892dd087a19dc0448241035a009400e823d04864c6c113867d0cea18d45d880f5196e13cc18e860700f616bc9a392f307c20acc0bd8d411bc6115c6f381670846260265bce611ba234cc64ac35d0086107406b8095002a0c6e18d86c8976319ec21e86751a9235c468b841d18a52ea60a587211a0528fe01780250c7218b451ac13105ae04a2390c14b19de34146758cdd04fe010c20e80d70d2f4a4c04a42338c6a18b433b823309ce4d7c0c58e3b1bbe37e472285eb0b661ba42cb81531771139e2738d8b25b21c82273d2d91b8d10462798d49056637b2119c4e708224d7c316814b0c6a19dc2d9823319f638ec6ef8e4500c603942cb85eb0dd22ee4279814f1c8638a44d9922900f604f456042338c5a104431a85b309ce4d7c31c823305be19dc17686971bca35bc72c92a105662cba34bc4e708224d7c31c862d04660b7c34b47118cee0acc6be871125711a5e17686750cee13bc5d88b2b0bd637c41598d7d0e224dd228fc14b0cee33bc67293911a21139e208935f0c7218b411982df1bf237f46ea8d610566105633a86350c5a16cc34b84ef16c9104631c862d04660b7c2088d8b1b1e360c6ab82b30cea4b646ca84bd09ce2d7a208c23308224b7431c862d05be105493186750c164b64221851f1c76377c7218d691c7a0d7425e84f316be28d40ff83ad175234b228fd2d90c164b7417684431c5a352428f80f51bca395c64a8a3e8a3f110c2798d491bda36e471c80f50566037435144118c7218b416f8df91bfa37546b082b31ac219d496c8e03097a) (ReplayFast.packedGroup 6 0x1d3411641d183a20ad40ad80bb0e9a19d465e815b0cee0ccc0cc86e283a302ec0ad874d0cee0ccc0668df70bd6182c6aa40bb82b619f431c862d0daa486416d81950dae039405d80892662139c0bc801d025601ec69d813315820744116c6e31b11074633a89a881771b5c31686390daa0b6c0e880bb045908be33a8cbd23a6053c4db422d8cfa05e40958d3b136d0746072815b0c5a18e416d92190cfa147c0728087009a19f431c86350c6e0984095807b039a05dc0918035014a0e141b640bb82b618b431c86d505b6065490c867d0cea18d433d817901764b642d9869b26be17ac6ea8da11a46058c2cb87fb134e32dc1fd843d130d02ee33e81790dae18b431c86d505b619e433d80bb1afe36549af8d1925ba10f46c885510a721074116898281771b5c31686390daa0b6c05d867d02f219d40e884f30fea08b60958d3a83a3031c305822e8177056c69486d701ca18b431c86d505b6065490c8085019e110c1168d9f1b72368468d827909e617ac6aa92dd03a236cc05d841d06ba1b6c20086e98e961dda116c15b1a521b5c31686390daa0b6c0ca92190dd2056c31686390daa0b6c0ca92190dae039433e8179010a19d433b8df70bd6355496e81d1025634ec4b1822d24811ba60728d29010a13cc6f68e031a6609e40b180d524811b5e20886d582b619dc1a08d39065d1b4e3e886f083ef07dc10646d1804600bc10846cd81de0462277c0e509d108be1178e0289d30b84147431f866a0c7a273c677048110460a58cf887f30394147419b819a4cf20adc19b1b1e056c990935f06ba11346c58d8504f6498c96e82331b22365c1dd8d7f030a037496a42338b42181a0cdc19b1c1a066c70a815b033608cc20883f888cb06ec0f9441185da4b0c71343ff837607c21fcd3211be90d2e22284511ccd08d606080c30a5908ce0ad819b2642019c30580c7019a118c366834a8337056c0a58233046a33ec1fc8235029633ec1ff819a846b08cc0ad814b046a340c1fc819b046a052c1ff8d02846b08cc0cd815b046a0ffc1fcc0e5264219f433c867b051e0a2c1a6841107f209d21ffc0e50cfa19d433c828f08ca0d3211ad321029619d433b8d110e2233c2119d2d9033507460e88db301ae346a0e8c0dd01aa34c20cdc15b2642498c0a58dc7046633ec71d8df91b52390c22784f3046a39140e885eb1962119c9ae87710fa61b4c05d80d5033604cc72084b51a7d08d67218da925ba0ffc71e423382b64c840a582331a06395c6fe80e505da08d497e828f02b64c846fe8daf0296340c33e86790cf60d341fc84111a5e05e413a8dcd02c609144a042359cae4b7497e423382b608cc27380e5051e03946e3932124c619f433c867b069a104411a83f904ea0a2a1fcc0e500ce18d4316804d00f60b841f385a9042d08d636884e91b72037422286790aa24d3c1fc84e91ce6380c17685eb03624afc11a44e98cf2154433a84f3175e4c746d0423382b64c8496e823301ca0a3c99092dd0daa23cc27784e88dab09ec4778e031bfe13cc1ff44efa64213bc368ce61175e37fa277d32101ba36845d78db889d3371c990926309d202ea1fcc6750cee37046e88d9d05da13cc1fc44e98da61f4c38e86d10fa21de433e8679069a104407292dd2642498c033867b0c160a2c063824304ea0234026807b25e60b841d78177042202940d68417261e4e346d08e030a7211ca208c06705c21ed2119c14b19e20bb4208415b82b608cc6c3415b82b608cc706431d80c6014403d415b846638540ad823309d2065c31c862d05be19e433e834f09de0c72117c5eb1ce5056e1198e150466056c11786d68c4b14bc0d4422f8cf219f41a7937d031602040a5867519ea37640aa8e27045e387c11e804d01be14b40a58cf500c6116c70c862506ba165c36a87c10eca01ec1d783a6847b022433e867b0cee495c11e422f8c7218b411746d78466056c33a86770e124c8c926415b84663854119815b259219ec33e80890cee08f412081bd04ee00940a586cd08c6033c06f8cf48d9b052c33a867919ea369470f80df09e6033c22e8551263a38620add2c9046638540ad845d0cea14b427445318dae02ea274c6790cfa08cc1a7831b0c7218b470f822f89e608bc18e841582620b7a1a5c67d02f237d417686750cee36946938e1f02c613cc4b1415b82b608cc6ec422f8cfa18e4316867905ae0d2c18e415b84660c6c9be8675082a13a406f818b010237d417681b70d9a1b4c3e986f30e3a08bc12192910a62057c0ad815701ea3522366ce190c4b111405d80dd1b4914c606f867d0a3f499494844158cf219f4119834f0cea19ec21e817909d219f433d82730cea19e433b85511bea0bb420a84f312c62e545d68b8514ea023c0cf8d1a8637052c67a42338cee08cc062817f0636362c6c78d83010a09fc964935f1b324c6c998823d048211446c08d1904860074021851f0d2e03546bf451f8296339c20f841d1b1a47246c844e7829619f48e38d0b19d2486c678933102f235b466e4465827a154c292445789ba154a20ac6771a6636e47308163083a2572208c6790aa2052c33a8677238e342c6828ce907f314e45d6431b810208cc0bf80cd0c16374c366831b1c76377c72292e906ba165c2088d6901ea10542f58df907f24c6c6e48043002a1a643e986d30ec602ec93f80d52669))))) (q (q (q (ReplayFast.packedGroup 6 0x94c0534e3b849e06f411f4e398b8615dc71bd1bd0cbd15d62ac8574916338dc4488377116138de1bc8373113938c620e84191ea138b635887ca9a9335241d24d65888e0ef46b283aa9c5700e420e80929c531bdc36580929c4f062407a8156965f01245974e1f8a4e3d4a36fc3cd095e1b7c0374e1d81de03d47a046df8dbe043270ac6990d75381602f8e038b0607ca700c05f006937fe2b38dfd8cae19026fdc0c30c1537e614283070bee026c1394df78b1a17cc2fa80aa9beb11542c983a69be3060c938811e9bdf03840534ded86460a7417b4de7814205f26f2c54f0aa213742434de39bc627642e38b1a9bc717442e189d49bab37541a94ddf89be19ca6eaccf50aa5374e2ab85709ba3155c9184dcd89be153a6e5c7ab0e5a09226e4c2e70cdd0e6e3c287a887230e4400f839a9b8f038c0534dc186c60e4a6dfc66b0c5e16226dec63d0b1936e603f808304911e3631d85890b0e017c1b283928e4b1e343924db38aca00d26d7c7c50cc136b632286f29b5315942b180349b4f0c0c3454da1a57a0ce23a1c2490a3e1d0a6cfc13b02ed367614a82f29b2f02140418d909b2b1f1c3d44d918ab217c26c6c769250a489c945800b040d362e00d81ec9b131f3418480cf1b03021c0bc4d7f834633940484d7d80b202926bdd2b51a3e0d8c2204d7180b607ca6b7cd71031235ba6b8cd71204a064484b4d71831e062c0c990289adf06340c5905a9adb4a7c3b14d6986ba0f0c6b3c3a71acb23a40384d6185063e72090c4bd0f6e479c0904d5f808203546ac86cd1abb48fc3624d5982d602426abc64503e5355601f83b7074e3526474806e9a8f0edc1e0915e9a8701340524d4188ba182269fc5f7087d34ee26e854c9a6f024467281a49a670394698c053239d34be0c782b30231025606b804508460252696c05107d201ea3e9c3e30fa534ae074828a9a5300f40384d27810609ec9244d238e0e1a92690d235040d346e1a08d169a330d9c1c9427184ce09c219fc33f051908160d7933f246a081268bc0e9051d34461a2868a9a1f00e41e4842300de342e98980929a1347f419b4d05a47e490a681c32f06620c1467c4cff81d2121a67dc2ed0316055a67cc29d23d533d60cc8cb699e306648ed4cef8a8211ca675c357074933a607b812899cf06940498ce5a53e1bf2168c4630c190b2e16882cb0c81338637086c899bb4ac40d24cb18da6056264ac29505dd311621180929773039c8eb4baf872e17cc21e4bad854e2ea6903874f066d2e562a081a4970b160c33485e884d709ac134868a96ef16442f34b658e0a105c1bf4b478ede490a598c54309152cbe257810c965747c40f64b27821a05360a686a0964b18843974ac18b2a29d61ab83a6947f0bac1954271886a029a136c2710d1209b251ac583072d1f5604887d50d9126ce2c181ee934f038c21980a686cf0d9c1b2864092c7015c1358437014d256612180a28faf01b491b88f28fab4abc03647d38cd2179a16ec71f24de23ca16ac2d50c660b7234fc0670d3d1a5e03f86968fa3035494a4151889a05423e4c18324751f06041930e8f7f036c99747bb810a4d721fec27f07f91ede227927e8f5b01fc98a46cd83061b323d2c18302351bae22386ea8f4701fc9ab47a18296471a3cec05b03d91e6e33a91de82af02040ab409580fe0252118c08304610566040815882bb02040ae409180fe0242200c0850801024e03f80928f2b1f243df47158f921c523c2c7c90f351c9e3ea87268d3b1f0434e46e18f821b823b7c7d10f091a563e886948eaf1f443b747558eae1d5239bc7570e6d1cb63ab872c8e331d5c38c47938f6e1e8a3b6c7b70ed91e463db879c8c431f5c310478d8fae1e923c5c7d70f411d2e3a587948f071d2c3c547818e961e023afc74b0ebd1c1e3c9870689371eb424d475b8f5a1e42380c7ad0e011a663e986988e0b1f4c3ad46a98fa61c12310c7bb0c41144e3c6851289371e0c24d40158d520052352c6a500291a8635080148d3b1a7400a46998d32005234ac69500291bc606c86f091e703d492e46db83021b6a477c08923e919ce32186728feb190c8ec440d81161032055c0870155029e04380a68b1319142c4421180ce0842207c08b081d104e0458412842b019c10a421380ce084a10bc067042d090604482408477022411d4239811208e211fc089047d0be633b82f88cd7190c33544f78cea13da27cc67509f113ee33a84fa8253019409440a5810e0292051c087014502a604380a88b0f19142c3458f8c8a163a2c5c6450b151636322858c80f7018c03d466d8c8619b2338c6430ce119be321866e85ff19dc17f42fb8cee0bea17bc67705ed13f633a84fc81770fdc05d44e78112139a3dac05123a1100e07384028eef052c6884771829634223b2c14b1a091d860a58d028e93052c67f4747829633c23a2c14b19dd1cee0a58cea8e57052c67447218296339238ec14b19c11c460a58cdc8e1b052c67347098296343a379c5f30d151bc698c806c8dc7090c0f646db810203c40b081568daf10cc24346d58e6a147e3db872a880b17dc13743518d220c1c8dc43498bee10e215ac18b05664c42117c7930e9108b638687c10e8907461a88683069102ee33e81d1266205e405d822f056902ee0ad80bb0cee0ccc066860b0e761a6c33a840502b619dc05d83330332) (ReplayFast.packedGroup 6 0x33dc7888ecd1f5e1a2c7f2827904fe3bdc7878efd04a20cfa7f2c3b100c63c441d78027002e0e4c20b935d01ba01947558183088e02fc3b786fb03520cd49ad4fdd817e0a2a7eac0cb00ce018c01392611fa702ec3b048c58976018c7e981f691630a7417c48a5916222941ba88c49fa704ec78a44bb876e12ea74fc0cb017e109c24344bb91f607dc1d7806700ca12ec2a18e9f01b204ec7e983bd20a6424488e83c3010203d48c48a3521e600f40d7933f0d7248fc34a839d0f493f4e1de91789f9f48849764faf804e005c1cb85f307253a7e09d83bd21752cc61de90c4897712ec09d90bc89770ebc1de84bb16613a5e8c88d1b22c112ee25d813b22f93a3e24385f30bd112ee06c806700ca009c00b8393082e1094219813b2126448482a91811f5e03d40c484ba966304ec8c3490d875e138a470c7c5240e47d240cc027002e0e4a2bfc3af261d07de1d780cb017e07dc1de83c3078215fc80c90151662406a2bfc1f726460ebc2bf930f076e0ef4803881926223f9240cc0671fd6086440c457f875e07dc1db83bd264602fc0338065004e005c2bf88e11f9a3fac8038fdb01b2060c51a83971fca15ac01e81af04324cfc35d86bf0d521c040f381a50486057c0518f5502c63f4a470c06500c623262a181408aff019c03290131fda3f3c8048fdd0fb215fc7ea47d9819602fc243457f81ea060c06c8417084a10cc8078f59097711341afc16326e10ade03180671d2202fc13f8e9726663a4a158c59705024a2c94283ad00220d841af92ad056e0ac432e86210f8507de0318e8d00c6019c7488e9f00ca3a2c66f8e950e3a0ebc01380170306050426088fb0a86151426f8e9d269a4d5c22383bb076203741cb8a350afe15e4747868b035e23247518597050212ec2d9865726c63a5c15987d903ed2326065860a8977243446488e1097612fc25986b30cb94e2e2458e9ca7131d9c94291e52516002408d4f21876a3c829c3c5610b114e162f485e70ac216329c0c0bf0bd217d414547d181021f429bfc27f24714df62c18d70a6f3122c80a45b1a40e0ab22d6c5b10c5e16b26a5c027002e19141cb8d4aa6ef0edc8bc4a35804e005c51a5375801a0eb29b9c17301454c462c19310a6e301fc01c80930d921b14957926f0ede01b40fe811899c305ac670536fa47e04629b5c265050d4da6159827f1be14d9e2fb80a108814d960c48e48a6c7032419e8330a6c31cc43e24e7da6c239f40b38eb8a6c305ac0b08e7aa6bf078c2bb4ce181263384086535d80c601fc04287db1d0210b4789535b851e3bf29abc06307763a826b3c013000a359a9aac06500c60eec75b5351860a05da9a7c06300ca04fa9a6c3bd00c60ec474c534b9ada024a2bfc027002e15fc1cb53498caa0b8c92b4203a67e1ae4101876e975b0a4c5d64d5586ae35529a3c067221d4d0e10c8f06a677374c99ad1fd054d4cc68d38d1722d94cbe2ee81f291f723ec991c50711a14c7630585b09b4f19dc6d3531b802e00942f985f703e9379e1858de6a1bf02fc1474ee180ce018c98d931d21be0874770531d80ce018c10d821f1ddd4c6e03380631e6244cc10c90fca6330864871531580ce4c4e2b085aea623005c01281f2a61f032c05f848aa0e31a1c8385309803a0842980c6bf0ece0ef49ad46a78d4e081a8ffc189031647fa97ec24104760a7497dc30305f14bce1ab83b307494bae0d78281040d4ba61d380b9040d4b9e1b1840ca5cb028c96fc3050d154b6e279815ca5ab0dac32052d184f20832961c0df00f54afe6d086629bdb0c046f652b980ca018c0a052b780ce084c01580cea54719dc180868aa3d31a448f452a186ee4a762ac856ea52b0dd42e4856ea527170c94987910ae2186c30f865f24120aaa949c7350f960aac30e865ea5231ec430c528f8d1205e40bb8055014d49562b092549b8316242c3805f1b814a362fe927f8ab617b293cc30b0bee02841395277870e0e3401a52738f3249c63d88614a4db3b9c1db9118a4cf1e143d95265921e170441052638ba2209292bc68f0cd934866908070a28b40fc88482b322892ebe0458087005a00645d7843aa4ab17642c3525390a604243ff524d83b215da924c08b09f13d8e9248f6708323d8a924c41d083e417a921c02b0421490626f866e91ab471c401850f11a948ee23d8552a4630aa4910c7370f9e198290ec307243719142fa868aa433021c044827304da17d484b51fd8f221cd28fac2930551477e043817a9fb307541498fd9054d476639992e09f3b09147ce51d78a5613e27ecc7370f9e47427e8c5590ae13dde0448fd11eee058c0b38fd89eef3f4404380891e9205847bb51d3818a022c199815aa3a3174432f51cf8b8e15c28e4c7ff0a1e233a8e3c3091b0146c600c802b03d946762e38820a193031401481288b37166c32050719aae09d27e8c08701123db4838816b1fa1416e2ac905aa18f02f41474d69889a35a284bc019005607ca82dc5c30ae11ad632582bb0cc21ad43e750298f6a0d4a73ac48b087939ce01c806f26261e8a424c109109139be05e828a9ccf070c1094e61879e48dc08c4e5d80b2029a0e4c1c90396190272cc641039647aa72bc1bb042539566e3830b0149394e0d786949c9b165c1d54e4981ea49aa0f2c219035e0792721ce430a6a15048644e43a33a14e48634e3d81c2)) (q (ReplayFast.packedGroup 6 0x18c32186690d1a3c9438488bf06ee0dcc46e86f311551db613c8ef48bbf032c05f86810aa2121c2f985de8e3b0ebc03280630e42338c75683b1076a3ac475b85490cd21db215bc06500c61c7415b813b1d151c7603183b502763a6215bc4bd08a6061c031871d1d1e352c343867d0d12018c00b80250cd204ec73b82b703da01fc06a91e90a620ba48f282af023d3a3e00b802504d207b238ec689075e1c740318d4b82763a82676c2b104a2019c0318ee702763a4266ec06300ce33b43a2876d8c2e1a2a3a5ccdd00d91c7633493848c2f032c05f8e8e86bf1f2c33142b187860ef41db81f7040609441d780cb017e0d7c38e93770916019c88c84bd0322114c26090b909be03643ef88e30562198c71686168e3b0ebc1288203076e0f0c09d8d4b201619a438e8ff486bf0194827813b1f95080e1d78027002e0e4c101825102760d7a1eac06500c6061c0c88ea686bf105c0fb845304060944033874b1da63c4c0c883d50eda0f0c80a8fef08663d6c7ef835f1fad1db60c884530196019c0318e9d1d223acc75084250866165474d8e771d1a1edc06a928525160a043058ea287ab07dc12882030e963b4c78984bd06de13042da86691fca0f543b687cb0cc6238a7f2c251040619a40fb874b1da60ebc462871d1fca3d2c2198ff89fcb0ebc4628f130cd21c747fc842501a60ebc2f485e70b0616440338fe71fee3f8c3db88e9267d1c76031871d1e593c4e031871d075e23140328fcd067e15243458f0f1f913b4e3a58203075e094476983c31e26018c38e83af118a4c3c3348ff91e5b4e0478cd0df1a230d1c6884f13819602fc9bc4ed380c6032c05f938a8e9707dc229820300ca018c1de8e8b097a1d2c29c8e8c8e97018c75984710e953ace03f80851cee10b474d474b80c60adc0328e8b032235343a5851c9a8f04ec1284817845646ba359c6b30cc50d7e06c835e8407080c1d78027002e0e4c212806303ee145403288171d563c4c25e8ec109f213cc46b481783ee080c1d7851500ca0f0c40b9057097a351a40bc203075e009c00b8393084a07dc28a806700ca28d46a384bd20a240e4811903509f213cc10c88169a8f009c00b8393084a13e445f850111ad080e03181f7075e019c03284531a8e3c54829911d0786064425e9189146a43cc85d803d0432036403686b9249e48fc08f87a50012004410183ac9a8f07dc0318065077a351c75543fd8c9219821afc0f506bd0946128806507fa0f0482381f71a8f12f44724d07a416197a1fec25100c63c1c0fb84b511c90d1624591e9051509460fb82511a0e0ff41a290de9a0f1a0c28a83af019602fc2a7848a84a301940318251028d236e032884180c6051a1fec84107820ef48c2425183ee09441a390de84a314541d780cb017e09444628d070a9e122c1fe4547876e0f0c1e0919e87fb0ef41db83c1232d09467ea85150d16153c86f83af261e018c1a083fd0a8e0ee4173938104a1151e03280631da63cb47598539097a236a1fec45300ce01941de83c1219e44c4834919501b212f43ef936884a30efc1e08f3083ef23ec12883fd0a8e07dc2a983af076e0f047f58547029601940318d47067e1a2c78781469a8f3fac06580bf22f6345c78c848683ef0ff447d82510a8e154c12883fd03ee351a75fc1b7171507de12883fd07820f0c8b788fb04a20ff41e08fe500ca411c0fb825107fa0f0499183af00ce009c00b8025222242cc9be80d9030643b401e8219035e4cfc35d86bf0d521c040d28ebf0486079c2b5908f072a058c2198fa29d7f3afc7d18163211d401e0f182ad1fdb47f42bb47d9875e1f627f2c3af076e0f047f585471fca154a7f5c8c51c953f960a583af0d160cfc6a34f3384f24a0219fc0cb017e0cfa102c21904093c661a291b905153bde01180170225151e34883bd07824cc42a390df22d10ff612888fb07fa3bdc2a980630d22437c7834ef780c60ee42a9869121be3c12420c0631e2e0ee478a43fd84a201940318147075e032c05f83fd090d12ee1d98f2487fb23ec0fb825109760ff468388409d7f02fc00b93729a0f018c68383b319f921062a38ef7017e018c4208ebf0d1617dc1458f069d7f018c7878f06908321042a38ef71d7d3c3e1a28d169d7f0ebc05f806307660efc7928ebf0d1617dc1458f009d7f1a249c28063017e0b9c1478f0090833bdc0118017004a4c6c3ce8d5723960c2c08943fd91f6094425d8431075e23141fe8ebf017e0a3c03188409def032c064927c9d7f018c72491cb068a210678583bf1e0d0ff61d788c5086210cc21288fb04a212ec033806500c6210472491cb067a0d1477f8ee51e0e3b2c7548f031cfe3afc25c844d01aa0ff2724c0631faa0c6a420c3af118a10c4219842511f6094425d8d171dee472c72488409e134a948fa4e4980ce01940318ee51e0e3b2c7548f031cfe060c25c8085089a03549b48eff05ea3afc77a82791c9121060fb83af118a10c447d82510976109477b91cb1a2e00949be843300c6008c00b802502260c2c11f88411cfe3b741228ef49def032433b832f02b5231601380170c8a0e5a25dc0631e660ee4797854f0d22345c784433f8862121a128c8fb03ee018c25d82510a860cfa128c4bb03ee018c128833f82763c62128c1f711f612ec99183af017e019c0318545118a0ec409d84111dce) (q (ReplayFast.packedGroup 6 0x19c0318eeb1d9e080474144f180c61a143228cfd087e22921d0c3af00c615fc67986f2873f0324963815a856f032c0318027010a0adc9308760856f0e7c15b8085075e032c05f8063074210a468086f309150e8615b83af019602fc03184850fb61bcc3ee837319f90e7e15b808500fe0ebc06580bf00c6336c3888e851d3e122c1a2c5490d150ade040807f00c639ec0408085017e018c00b8e5508523b12132c6e704ca4c92128c1b300c607f4128428d8dfe1bec937876f04cb0e8408d41fd83663a6c74581f7075e018c0fe88d70f42060c33493811fba437c9c28243066a098415b804102d603546bf41fd875e018c0da81fd03f70ebc0da80cb017e121c2458fdd0a86152426f85f703f507f668683b519f907ee7ea80bf00c63444345828d0616099473e87fd0fe612f42e78f38836b3f5406580bf0cd2345c9c0848b0bd20a2c32291e883673a2c1d780bf002e052c1db81fb036606d436b8dab215e09c478c41b5836607ec1db814b075e019c0da90a5068a42820dac1b303f60f0c1db814b1d363a2c1d781b503fa36ac86586691a2e4e0468841fd82960ebc462833f1e3106d60d981f7036a07f40698f7883fb0f0c01d80ef1ef242d41cf9311213906d60d983b7215d06ce0fd83c3076e07dc74d8e8b075e032c05f81b30916060c06c803b01de009c00b852f0a8615240fe81b50726105c30b84f11d3234bc7d98d1b1f4913c606c80bf24de479437f86bf03524cfc19a828f1f4e28d47c241b5830603bc0da926f0dfe06940d4816b066a345c7cf41fd8a5e060c06c814b017e005c36b81b524de479437f86bf034a06a499f815f066a028c1478e0f04d6439a0dace991a5e3a5a0d9c18301b207ec1e183b703ee00ec74d80ef075e019c98785430a92137c0d981b51d321b5c89641b58a5e03640a580bf00ce005c93786ff034a057c05280a3086a10cc8978de104d64e120d9ce9b0a8614bc0c181f701de019c0d98f8d225a05ac6828e9883673a6c2a1852f030613040fb80ef075e019c01380170726105c21281fd0dc628d430b8f8f1f263e0c226835d097a3a6447186e70dde198c9c186990ed61f1420081b503661edc27886470f791b8e0778f95226e33b46ae8e9883fb01fc0428f8e83f70f0c1de83b703ee052c74d8e8b075e019c40486f1100e07ec0fe91330cd23cb49a341fd81b20ebc1db83bd1012052c371874b0cd2204c40781fc9027052c99f8812901f0ebc1db83bd101200ec0a580ef0d7248fc3d28819073a10dc2168f1922ca43ac0428e528e9703641e183bd076e00ec07783af23323b8487e806d035e1ae435d8819247e10b43d291a1073a021434c46e3875e0edc1de88090786052c05f86e32332258c8b582611a951b8e1d783b7077a20240a58669262207f6796915c83f70edc1de83c30e9607ec7db93111f8507ee1e183bd076e019c0fd9133262244aa0fdc16b00fe036401d8017004a203c03681fb0dce4a7c371809083f7060c06c803b01de1b343d281fd03f60e741d092468e9703641e183bd007603bc033890d0e9644cc1cf90fc921b03641de80cb0192019c7c88f87267e1ae491f8e990a563f02409cf2d21d5203e0b58e8c873f01fc1cf4807875e0edc1de8809078600ec07780671662429c86988071efa01fc0699311213e0e7e0d7839f267e0e7470a48078296206421b8f1921610e7e0d7821900fe034c99f86b9247e488c729811b073e02d4103474b8cd22432378c4df0a5e0ebc1db83bd07861bc486f803b017e019c0138017216245ac8ae910f01b2060c1cb8a350ad643ac10c933f035e1d2c35d815f02d61aa47d0895903cd1bc6404814b00ce0b84378880722d645748878a35043243aa404c8c51c8d201e6888f2d1f5e4662378c3350076052c404880f1026201c08b81090de236c48698f2d21613a8e25086409d434c7c3314e9d8d1a154a74dc1f702064ae2100c04100fe03bc0c18ced01aa1b24362926f0d3a1dbc10081188daf032c05f86d6868b0cfc46280cb017e0d1468b4e99832248f274ac027002e3a4621283929d1f19a47964e8d8306036435f870126460692740cd111d013a2e0fb8103269d3a0605f936a9a9702fc6a3cd11050d33b60b58cec99ef020c0db869899db0354049461782d6339a158c017004a09ac0f642038082035467041f7875e032c05f81f709160ac410180630c2e3c441d88f148c2f080c158861691af018c76783b11da11e8603188ab1e4a0ec479846179a8e235a15bce8707623a0a128cf0107623c120fbc2b104a207dc15b806302763a3228ac5150c2d0ade0fb82b100c63b320fbcced0562080c12881f7075e018c15b841119ee3a5478883b106ae3c543d08d4b1d021bcc0b98ef69a971b3c06580bf00c603540228487082e024c0b18ec08f43018c0328eab097a114c065876b075a16442cb860d1e391bce2a4868b019602fc21a8486856f07dc28a825104060ac43d082b7075e01940318d471d323a2c1da84bd1d421bcc30b476d80c61db46a680d51cfd177e22985150196018c3b583ad0b22165c2ef860d1e79337e03280631d5a0ec475848ab87763c82452c3af11491e8610182b104a222ac0fb87a1056e1a2c2a4813b11af018c9a68e9c8f431454065806500c6009c33a872124c212f43d088d69157018c09d8cde8c2f1a0430b85508de7) (ReplayFast.packedGroup 6 0x6cc44a4d598b8a4a826a5c46f0c31351e0e182409a8716cc2f04c1d899e13442618c1c9a5f34bc29a85411b6d34de3258ac2961313442618b089a5f36d429c8e689a4f16dc99d4d0f8cee4b92682c0d51a6d34060cb812899ef062c69341fb81aa07ea676c68520e1338e06d930099c3036c6b24121832204820a8c0db02a11fae31e87ea8743021c1d048ab878622aa66fc18d25b5079601e81e499bb11547264c4581ae3112616c0411ab1309e06b8d0e8f8309ec3e047bb889a1eea3d6c0390f590cfe02f833e856f111415b4b31808233b251ac195258928462db8dd293030664198496381c63952138c0e304e11e8e06987a28f37052c3cd4819810202146c780831b0a4c846c192f91b3218d4316881892b3013496148ef8cee474a452c8a511de029a486d1f1240123be00e823a91c7165c35348d789ee18fc8f548c58102020c6ce48a5818608ec019840e9033165c2d989129027078c125480f82060ab2404c29d05ad201e0ee91ce8ffb16ec0ec8dd28fe71e6438947ed805e006c0f947eb85f20bfc18188ee8fbf365433047dd9ace08223edc63d0b5d1f6605c83aa8fab186471686628f4318fc16d476d80a24b323a5c35707511c7667481488de7118430446a79ace1a9a378c1b725a11b8e02d81128daf1404287850d13011a5e326864919ad12fe2e284be8c2f17142df85cf1999177e61785fd186515fe32b85610b5115262de85d1142115168f5824f23dd13c625f8c290ba2283a25fc5d30b9e2932215c5b70b8a170c61643d5985216f46134251807209421e3d2730aed0e8603180df23b50e7e02683e725850e7606f8d42867f093c2c181bd03e10cf606b844b0d2d0cae3208367060315a401a42b786b21064200428d86660cc418091ea84bb070c11d425181a61f520fec04b078e15b41bf41f78116019416982cd241e19041b58034836b016405141b39d3606d4032806303661c8474583af03ee0edc1de83c3051a4c3c12841f780c606cc0328ce3036a1c8474583af0afe3ac49aa86691e5a3aa20dac1b31d1607dc0fe81b504b90a3603288c51ad506d61e18543075e019414682b7030e41bc0da9048856f019415b428d878601941d7828d056f40c40da902a851b0f0c1db83af00ca0a3415b9061036a410a15bc0650dae3da40da8f60851b036401d852f0c2e105c3ec425d83fa150c032806303661c8474581f7075e338c7538eb507aa09741a282b7051a39e215bc45300ca018c05f80170dae3954756841708523a941ab8eaf01e205842798401248a0562146c06500c606cc0fe8e8b04ba150c75a83d51d4e14bc0fb804101aa05ac14682431a6d0a3603181b300ca338c3908e8b017e351c754425d875e1a2419f871c83fb06cc12e8e8b03fa0ebc462806500c61c847d78f191d5109761d781b303fa231403280630e423a2c1de83c304a341ac3348f2d208907f60328cdf076e0ef482f41fb8082185a0d9c1f71d363a2c0d9825103fa07ec12e808d08ce0ebc013801707263ebc21e425d83ee3a2c74d81b303fa09440fd83bb073e0ebc462806700c6097477886691e5a3b9212ece8b036607f4128839f075e23140318faf04ba3c64765425d83fa3a6c47d81f71d1606cc12881fb0a5e018c12e828d010a0204762428d81ba060c077828d056305b40d2425d83ee03bc74d84c11d1606cc0fe825103f6111c1dd88fb09be0ebc01380170726097425f828104f20eec0fb9211020618543d8872702da09243fe8de71079097606e81830a5e1f7c471811b24de4da437f81a90403481433141fb875e019c0318027002e09740fd8eef1da20804132c417072507ee12e83af118a206420b81fb008203bc033806304ca3b240c180d50c2e141c670426580c63b2c100c04100fe03bc0c180d5040233b212ec3af00c6097436b8e7f075e23140fd425d873e0ebc46280ef00ce018c7938eef1da23a1c226835d03063c1412e811b0dde1dac1d685951d1e3cc212ec063073e12f479788fb118a15147d78e810d1509460fe83af004e005c1c983af03fa009c0659261118a3a2c2158f1904a10806364929f24de099408d80b9073a0802128c1b300c63b2c0fe842d082e0ebc74a81b300c639fc0c181b303ee018c02080d50c2e11bc78241fd83663a6c0fb81fd04a209742bf82b10a5e150c2a4835700921f640c18063082e10a415b80b108a6185c74442b780ce018c77282011cfd0ac60318eca84bb3a6c0d98251056e07f40fb806304ba0ac4226835d1e02018c765804901de019c03181831dfe3b9469782b304fe1b9c351869919ee03540d78ef51cfe4ca476e42b180c63c0a12ec1b303fa018c7818e8b073e3a6c0d98251056e07f40fb80ef0192018c1ae83a10d061a1c19e84f10a9201242ef832b055e0ac412e86e70d9a23cc75c425d80ce018c34c825d0dc606dc0d88ed88dc7019c0318ee3035e3b6a12ec02504ba08ea2efc6870d061a2405f801706064b922a4c0631e0113c60318f010d1210fc278451583da1632278c10300c639f40ba87ed06e61faa1d0ce8b073e3a6c0d9825103fa07dc1d783a1261e0e7c15b80630a86152426f84f10306064476a44f189e21a2c1ae844d075e018c01287d9082e34fc11d86e3076a177c76b85151da9177e03380630bbe337477845df86ba113403182010eda3a2425e85de8dc7)))) (q (q (ReplayFast.packedGroup 6 0x17f48a94d678be60c14775838b071e0d0c6b34f2f9e5e321282ac2e50ce1320e2838c829fab0c14420928f018614aa641c50915d52bb657b850d15d9316662c850719053e3e19891f6990714246204c599906143462c4eef88be103a013c0271db3235c747c50718b7142462148d7990a143462d478d91ae13e2152cdc10f1a13ea151cde11dd60a8c15292769ceb06c434e871f2615312e2b0858a988f131c6234c39989630e26fec01d00660e4a61ccc390a1213fc61b4de18af247bc2c44d8f8c8a15846fe4d8997fe14246054d67860a15e42f985870b120e248f8909299d317cc04f8d66983b17cc00f809f071e3a3a5b8cde11909226e5198f8d153d1ace5b884cf168112ce35984b28af318f42b28fc083972d4c2698b3e804f0c140138579108217cc29580c701961024231865909f60e241c5838f0c6218ec31f849f006a47ac12e81cb0b66179a420c0c520a5196622d8409087115e62f98eef09f10d0e043808b017a031c73a432b9aba141c44d4027804e0e2c2718c73065619642bc8343108115e62f983050af20bea420c8db108203140638d8890830e3c1c485f3060a15e484891ea8657009c1c584e3071e0e2463983050cb2363c9a8884106861324195863305f11326010909e8133026460e8de1099121061c78389060a3b647e08305054a478c42081d11a66051c032909e90830c9467488411b113b661c7838b060a00ac8fb8305064a33a42468fd48af3072c11d432b8af2179c6de9093004612841954dbd805e12848354c23804a033a195c64520d60cac8f180670c1616ca04ccc231db202626c7c5f30cb2009c1c58ded04ba3e3c32b823b0bce072a611cc691906133460546598d2631ca28ac02b1f81026661184c51945009e63980990d2617cc28a8e8f013e363c8588e5518e60c1482a8659217641ac0318065004e10e485e834305ee07b46de50bd860a051c1f185870c7a3f0285dc5f31d1e42c4043809f20d6424a264cc6f0992304285cc73d0b1942c6182863b0c7e47bc2c640998be6026428ac033003e158c28a40998be60c147478087013e026485c84390916032c85850b98be63a3c04f8087060a009c858d0911b1e47aa852c55b0bfa17ba850c45f0a55272e2e785d11395427e17c82fb01124242849c3051f82424615182a5006941c613f82049d1f3a3c21f506f86c6103a835c6450cee0a8c2b286409f1f0c8c7c7506983aa0a9a775c5871dd6163a82acd8f1bd9414e0cc91f6a0a313fc63e4e558be63952639c6450be63ce261ccc730a0630e2827d1e103d9202632a829d060a2022824c24d011a05f281ac2472063147c3a98336a047040c0bb501b83c63f942589292a033331c2838c90a0270754764500f8b9e1f5246bc8d71d8217cc777480985ee097440450098a0e13fc63c432b8cee00d4151832a9da337b41918ed09fef0d8c2094fef8c962dea7f5c10325251cc68df87c50c3e1cc27f2c1e30b8638e49af8fdf8c3a4cd27eec0550145202617288089fab01ec0a349c183c607744e04aa7954e3b2c5b44fcb8cae15a43204fc383c607744e24db78c7618c46db4fc1847647aa7dbc29324613ece3248c9c9b6f083c2d9419f833e36da7d7d1bd0cb93e960ea8a4298ef31dc2818c3c9f4331f42818c429f2b190c33b829d0caa19026c7cd8f04753e4e31985ae9f232d4427f8b529f1f0b844044f8d83aa091a7c3cf8709fe14144c84f8798e6142c4c74f83a40a197a7bec29d05fd38de71b929c9ed307745d649bd83c607744de49a58a1e2692626c5010a1a31326c7c5651b1d2696280850713493ce633b92de98a714042868c529b5f0a4c3de8dae98971404286850718953cbe280850719653cb62638ca49e4f188c31385a89e4312f47ac4f1d83aa28aa78cc29d1bda0c8c32a82e304ba0b5a78ac1dd138d3c4e194934092af141c4ab45b98aae191c2dc4f118526193c3104db38b1e16241c78db29d0b3a1463f4f03a3fa0ab277ac5cb14653bbe18284f70c7618fc8f7858d085a05e2775c63d23dd3b8632b82da9db3131c2698c169dab078c74bce9723653b4e0f1866185264d843304eb78cee0c1475b4ed184ba2022766c5c925413b2e0f18ec985260a9a46bc30511ad3b161b492d4993f131c2688c9e9d83229475cc30502f13ade27b86290d15260e4c18eb712fe14244c84eb78a16144461c49838a1a141c28789829d672f2c28889689d57132c4c64b05898e2c124d0c4c713413a9e22c840e9d3f19dc14e8dfe9d37131c4cf489b8366226a74bc29326c13a5632985b29ba7374c3304e8f9a3e116422048a18366228244fc1b3113d3a369c2858e9d17039c03d4e8382064bb223ec47d019d009e0138e829d13190c346868a9d0f4c7c3304e85899631aa741c0cb1a3d3a061b58d1e9cf7118473d4e7d86d60d8c2c341cb839606f42c44e7b848200cc68f47df8c8e1f7c9464c1b898e134c60d4e5587164952729d3610cc539362e186149c2b175c2b08e149c8f04241564e158ca616a2397c72f054d378626584d5180d374e2d887c4873715641cd92a09b6f0cec95e865e9b57007c0f9471d8e3a051a6ccc28504ed0e6e1cd85f09b2b17f46464d8f837a16326c2c38b0b19360e39b82a891c323848d94d7f871e07ac2c64d67871e1102425c1b3109535960a183df027d1fa60d987e89abb) (ReplayFast.packedGroup 6 0x3362603c29d0c7e009c581c30509ee13ec2918ae581163e3a3d5c501193612443d54795961e140457f44958f2a12546488ed30a0232f22bac50116191256013829d05221254760850115ca2d7c55481e30aea3082572cb5f0ab22c0c55e8ae5092219443cb8d58892b009c14e86331da62a7c63e8b010d1a308c2da866b09b617142ac8c07092a2cf2769c0271d830c1433b8e890c7e10be21784fa98472c048968b5c8aeb0ddc2ba47cd804e1a441828fc123d64d440bc801d1c7a371c3e68352956b2ad43ca8c930a1a319255acc2315693a561828840956b2ad41928e951977323c2808cba97f3372c6494ab59d2a2fe455a830505f247ac186822702f2023481882489d2b3a546494eb7860a3adc8f5848d0a42148c9a04e95957237246e5c501197d3726013830523d6089c28a852309f205e41fb808d1b9636425b4c65316d136be182913105f231ee194851498a31a346e684df0a5a11dc2a94c23804e1a3418286771d1205e421a84df0aa52da634684db16cf176c3354b5f8d1a136c91d4b258d1a137c6e44325860a0be41928515860a14540138fc1091a009406784090a4213e2553caa70a02140c6204aa798f6143462848cd8f2e2842465c37718051eae5b487ab154d1f3609d85528f2b0c1401386770bf23a223c6c47b08ad11d623f8477019d009e23a87cd0a0e11d40138c8a88eb11d46118f2e8cc32d9c76a8aa488eb1984592863f08ea1e3426888cd1196402428484fb0f2a30fa3c6cb25053a11d43308fef0f1a141c5ac8ed3153519863c68b250c7e428423a8559053a19846e9849389262a7a330c4ff16be3a54330478d8f1a308e6118b24994b3f7c2b843018ace0c02592c4751d822c941828ca51e5a3212652caad194a078c3248dae9d832c9458c435f86be15c2330c1e30cc244ca74ac4cb09a2319a6e9c4cb09a22a4a6d7d0231ba515d699a85749993186429f833a96bf19243258b5e89272aa42498bef94ce204c5374b2588ea141c18291eb044e2a7c6488b0103c62c9223ac4751992141c5f74c238c7e42825f7c47519252dce660850719112d8e97f8472964b170c760824686bf1e441af489b8a022d8a409c64b1b5d114622884008a3f2eb428f82a6901319248df451f861a1cd417d851f044e091a247c65d237a3f4223ac48f08ea1f360138cc2891f11d4663848f10123c642ac847519661f34556480988ea123c4098809061a2fbc58c8559066e1d3c3cc88071491204e5568cb30ab21f365b98ca5163212560f18293092a19445928ec88f5719441498b248f2b0c1420590b12121123e2ac84750c86009c18287ab0d1e3c6495190a10bf2123c31d863f0f9a145417c91eb1f820c94113825d004a033c20484f908c63a5484985ef16e6329458c87950f511eae78a8475060a428444d863f0a2a47ac7e08227091a1eac7c78c23081213e42318db7212617bc5568cc50f52078c3c28a108f570c14850863f23d6089c28a8f1508ea414c0bc84f9011a0fdc6c887ab0e5a204c5564f1588ea2c626dec1e31e2911d68c084751b791e5614986510f2911d689b8475004e428431d863f060a3f0401291eb04ba0be419286430d1e4a8c2fc87cd2682102427c84631d2a3c642838a9f16ba32340f190d29e2b3c5453351658b8e1852899c5071f2111d623a8dbc8bdf15642f7512f83ba44ba125c1e304963b068b28fd09cb317f458f447588ea226e18290a10c7e3f048f5801d1d82210429580c3014e05e232cc6771cb23f0223ac475004e0c1489986310c7e12747e091eb003a09741cb889b108214ac84f865905ca19c416d812f02ed226e18291330c7e47ac1138027137e13e428383f7160232446c887ab0e5a226a23ac475004e0c1485086310c7e12747e091eb003a0974270817707323b044208fd5213e0b9416d812b07d93b0676084f8a1430c1427b84fb1082428223ac4752303009c4dfc507191519c631f86310d0244c4337c2e50cdd11d618291330c7e47ac2708631091a089c7e080250a2a44dc4df909f268211d417284090ce219bc27c85b50d02196421e836f011a45ac8bec507153d45ae0f1935f04964596396879e937f0c14899863f23d6089c28a84e1226e414c0bc84f9085a10a41fb90191b220fac3d485b50f0a3f440f181dd0a0e26fa8b0c50715f144de2838b00a2630c1428a909f20a644c2899c30509f613dc20488410a5544c627c842f885e05e2897cec923fa3f42896c2932257078c87ed3351fa11b9637286189dd7186477583368b33499c30c447d8ab6193c2fe81ff0b3111d623a847ca1e70774869c2931a4d41462c3805f03d93f566e381789dd71ac43a949dd8ba22772747ce2d0c31378622f92b49acf116495a4af58ba21f523fad2330ec51e3628384ff15e915e617392568547138417387f4804f009c151868f18e63a3c2bc42a3860a4144775878d108223ec6b38de1213e18fc27d808b05453786182878d11f6359c14e8fd51bc143160ea8a40a17b49dc2c350bb85ca19b2828c02720a215e2858c09f02f1427e19882f8a0a3175c2ee850718e232341d18c129dd715e46dec50720a1235e1c6858a8af3009c2bc868f18e6235a3d7c63109f51e2e3c587ae8af33bac46b42a5806636f2151cfd50af20a8c15250938bfa3312775c02718e6331c47d8d670bae199c1448607198a)) (q (ReplayFast.packedGroup 6 0x2c348a851bda41e0852402c089010e09b44024fa1807603c40b080d902b23e8403741fd883207f28dcc45325e5466622384b925e54656226835d07494646078818102b11b7e01d86dea30f0d5c1d984af06f92fee1f280e70a862fea7e7c6491f9d349e0ee8d26a3030c4419b5179860a0be2899c10923e944c614a82f0a25703640d192b100dd43d61db91989c5b38b432f50d380ce019431e862f05b50ae614d830f0571428603380650cae1acc31e82dea13f195c2d9509383924bf2829c0a11a7d3e1e3488550934b26947c34d7f8bee35fa1d0c199074130b606a8c2c96fb17d45be50518caa1a3417292409b9306048ff4d49895e0e02671c1831b911e9667183bd23ca1e9400880031a9140c60409364a037017468c4e8f8ba23a3c8e8500980ba0e4a6d0cda10cbd3fbe12082749b33025c6cc4fed810e022c21f4f35811613ea791c5471e460ed479a4fe582460b6a7efc6310c660402264c3050112031468184c89f8f037c05348af8a0214344574fa1a4be1aea7c7c5a70c813626184817c98033624283850d18011ace32b85ae8397072c3594f2f8826056a5bec56503d216225adcb7d17f92a866998f1721ea2d6c10c911e8d2f1a5c5504bc58456091a3d5c7ab098e134c5e24f19a1ee3ec41229140939b14344e64f15811247aa75bc08b1d6d3c4e0cc82f89deb141c5194ed5a27a3e8c12290ec93db27b428689ee9da7141c2848bca9d830c3c5614eb980be161a622c045188906fe31e81bf20a1362e0178d8a9d6f0d8c01a4dcd8826158c1b1858c9b9728a40ff8c809b9303bc08d42318bd608c25a0d26102b513561b4840c8397072c26a8b409b5f12f49b24b7d977e0c3c5be4d7b893e13dc77784fa96832cf459f84d11681356632b8c090c812ef61878bbc9a1f00ec0374cbb93d627e41878a06993707541104c5183aa4b82612c0ff0c81308e51985011481302614f8c0885ab019c16a49a780b2269a60dc197028d303e091814098130a8401a4bfb88b612125b8cbfb16e1301e5d392e116012d6e78b82511f591ace3598b5a97f7134c2688c24975b442498c8efc81f303e407d8640969313843354b0da212087477e4afd9e6a1eb47e34ae58cd245e216ac06501920cbc16a4aa5893e13da550c6471955277e0878176901309bc04b828e8ce30c3c5d6466f939a14344e7457593c214344ef442f85f60664681432598a63e8204fc24b098210bc01386910a9e3a542a9847708fe0c14296832502f218ac04f84351a1d14562338552885f092c26086710a2a009c3378aa5085e32ec581847b0f1a34ec3408e950a5a117c21c836f10123f942ba48099fca2bf2337c24b0ce2130428a866f10122a4e54f84c71541202640485011083131c64e48098ab2170c5808c7103c62022337c24b0ce2130428a88410cde32fc2808a9c8cdf130433748418ce210bc4204515853a009c1828515091a47ac7e082f908ee009478948419926372c14e8dc88a2b210428a466f804e1a3432a866e880f10f46bd840723b919c6125867115262b92552caa515352b966ac8a9e9527130457246718ce2092c2608ae5260e2a4c58685c309a62ba48968b4295cb009c182867702f22b9421a842909f613e431491ca961b3bd46114a93804e11ec69d8e95060a36047c74a87952613345434b039836303c2668c6c8f572f0c2668bd48f2b1e5426984c718291e5663384cd181119c6125842f0982009c18286770f2a19c4340867f15ca472c581863f09ed19c63ca8027060a19dc338847b113e1eac31f862b09f6109c34547ab804e36bc75b479599b215643ca87ab19252b961828841213e18fc57284fa9083009c18288410a9919c62608553004d10be013868d060a19dc744824b0982373474a8c510ce210ba581c027060a19dc8988179239610a427c4ab59fda0a9a3e6c559252919865788503162117e611383f70be117b60608330892b15642f6449388c24ce2125c24b14d6124c013824b0d221254182867716061f3431f862b0d1617e421786608f9b2c0c19286618a021982249c677004e092c3488305161a18ac345829d0c7e156424a85f9085e1f3455a8492961b092c192849514d61f346ac832514d61f3455ac50116d63b5458847cd8ab21f342494a6b804e1a44182832325dd1f365ae8ed516010c9619287cc84971254125829d14d6301c3308b0d0a022ad2586c50115f92af6280850d169129ae586824b053a0a4424a8bfb14d6140455e4a6b993614042ac8a6b0b86192c40984a51c6d326e2e1912a957b156455e85c30c9646cc71b87c5094a1ef25fdcc0704952c365fd84948cc319845864b0395fa2ad654d8ed516b1092e125849519362ad45814aa58a022a9255acab51ab314045544ab58ab2170c55a85011621326e6488bfb953e15642e18ab516012c0e2808b0d20362a9255ac1e306bd092e182849505f20c348f582271d72023455a850d0b862c0c1258caf17df19247c1424b8b860c1417c855904962a44550851509220ca45f7424b860a47ac113824b1b922bc2581cb0317f52fe632b85aa9607170c56f824b15092ad664885c31602092c54f48cb86f2232a24acab5092a18ac182867717f217e43458aa7004e1a4414e863f16052fe6315863f004e0c1433b8c9b0d221a2c5fc842f860a10ba64dc29d1646324c60387ab0ab2) (q (ReplayFast.packedGroup 6 0x16d4198828d072a18cc2bc890e88170bec01585b50422031404487db05190bee0f885b511aa102c3fc886711121fec17d8881061e3bfa17dc08905f61fac34486728ff7222443380890056243c10a87fb11020bfc17d863f060a3cd43ff850511e11fee18785951dd11fe60f8840b0ff20e5448a47f9818e182c70a43958b2a0e52339d215270d102e20585b50ff61fe440a80bd010e0224435830f0ce621142fa826d04e6215c0e7831d06162d2440191fb0f5e053c47a4673861e24740448672902b021c04486810d0609cc4358845123a0c3c33947f98b6a221404482fb1df61a2434187f88ff7235444747f9817a0064015807b09c207b46df440b91aa222441088670c8a16d419a87f911020c3c20547f98042031406380bd250223bc04482ff1df60ba431f8633209e2942205c3350042031406380bd250216d43fc890f05d2102a3fcc0bd0042031406392810c1616b2339c22b227107c60f8881f0ce6240a3edc6330fb51fae04482ff0fd63e4a3f1cf450ada3d42339c0c7018a008405e80870032022401585b500f64a0427082a306620a3c43e935b102a18cc329867305fe04dc0ba81f310763ddc3fd87f90b761f8a40ac5b5017a006403d91d31d62205243ec0c7018a022c3d791d323ad1ebe04587ae8ce7022c31884fd0ca616d43398814903f07c42da8903103b195405e801900f6138482a4815902a16dc47b84ff11d5205647c84ff11d907c60f8881d12290e56063860d07291ede1768884872b00ac10a808b1dda02241ca8ef30b26242a1cacee30bd63bca0f8c0c5011207c41ca86330cae0a321caceaf26b60e540f88591018a022c04485b526aa16a431e828d055e207c3db8f29097a20542e388de8f6f21f42f58f3b0f6e3b1a43ec08910fa3af240fc81f0b8e23fa758c0c726393abe04585b509f618c431d93550b510e5604585b5072a4d6c27d86310c763a9696c85a89cf3058c0d24395872a07c406380c5005216d40948657059e4c721cac591011600b400c8ea51d6a3abc279845306ba0e542008773250a0e9c1d783b5072e3ab21caceb501163abc75284f3010e39e420e8eb1072a4924478439581163abc0438e79018e02f40168019082e107c756839516d212220f8c9030b6a07c432980c724864c72484c0c50a551ede0c480f5097a1edc3b391e5023507c632980bd010e0064044802b0b6a4d247be82e50cda1a04341828f04e607c441d8ef9003200ac0f9808912122214412885703ba3aec1768eda9df7022418182fa8d7b1edc35e8cde90fb03d40908efa9077021c044826d233a171c47f883b045621f28cec81f100a08ac4054903a33a240a9adc0c7018a14b29abc28f04d920762db85c110394d56063860a9b6717cc6d9534d8be6161a6c1d29d1c6e1e7c30e8d829d9b3ebc94e45c98b923b322e5c5cb25a94d2e285850713254d1e13a80e10149041614c810505514cee1bc929ca673036c70b411d81de04720dcc1af03720a9a104c1af04320822991cc8903ba28c27d2c9b103ba24ca555c64b254a3b224e9c9d31626076453049c193823e945554c6f895a31ba97fc61f054d4ac603792b1035531be97f932315e6191463586430e6231ba99ac34f05d14cc632286430bd14c8e3228a2518d60774579531f8c8a01440f981bd03de1a1c34289590f6a09ca98dd24f0f0d4c663228c7f1452077457b48e991d2465292bc42901c6495a3cbc7970add397e94f8b309b63061c0fd4d2f898234bc72f8db0a623493c3ac4e5f8a6e150472f530f885a0e62983c4331af9494e06b9195083a4d2a8efc0db25c536863258da0919f040c343864323be494c46752ff8c8a190c97f8a3b2603170c51c52ff8c8a190c2e885c7194d4be633f84810aa5461e0249186a5df195c16f42f3852a08ac1794e7d9cfa103a64dd2f5193513d61b484f51a3d4b9607c8034a32f078c3984ae595ca465a96dc6410b66483c96d52df846e0bf296dc2c904214b560ee8730a5a317d42c452cd88d618622ccc5990aed4b1e78592c5a226086487752c38d1205e27e3c1bb1ae129de0268fc694b3015c6e349bb94ee29640ee89baa57b2d041b1815a9d9b3b342698faea55b192c8e8458f8be6163a94ac68702ed102e2ca911686db102c1b6529383760b3c10848e388aa238a666c4b919c5193e0c280dd1a990ae632781ff05711cfe8d7830f0e7d29468a890e304364422424c84910e9292e0cb840f006204a24ecca4b199a29342db8a50938b29344ec81e313892c6e0ea81d9163538b67168618949717442e185bd1495413e028904e999b171c2e08ccc99cb03540b58b3119ca06aa940d243019d49f607a811aa4e703d40ac5267861205e2904c4cd0c92175432e920920d144ae0c1912a83eb160c0fa525788b2121a812c1852049491e159811ea48b0d7422683a6a48300e4037522181820334243506f88b241ba178c29b05e1484604180811ed9482e35b8552840f06bc10352058ebe1b3a900c05103e607b42fa8586972b03745ca51ff8ac2175c2c44d8d838608425c5cd8d074e00340098b8aa3ef4d143064cef877233ba652c3631ddd1cc6398861b19491cc6398865e83eb017c0fa478f841e07b21b5c63b09ee13ec1b58eee8a3314640ac925f0f1d0c9e19381d0a3e30b840e851e180be3ada8e9c68d09b619aa8e7c069161b) (ReplayFast.packedGroup 6 0x1d435c923f1add1a7e73b80d90d3e3d0287fc24f05151a7e87f817f1cee02042c9845507864a2434f821f03763d1234fc0f5010205fc34f50ff9cee02bc13e82831e923d3c7a581c3032a3cfc7a08e3b1e8a00f410f87d721ef0abc1084e3ba42a0ca471d428d9e7e12f41468f589df33be47aa428d841e070c0e2819905193c866818e7681d7070c7a481bb1e8a00ac01280eb0c4a3c82075c1c31e9206ec7a2802b004a12f425c8f591eae33c40cc90551a7a03aa790ccf11e4143a613e8f5d1e96189482a50e1832a04a26e9c02121923d3c8708dd31e9113a62748d8ca1930a0c86450e184fa43267a58f5d01d211749c947dd878608742ca87dca17736347a444e981ca13a47a650858376380a841ce57042e3bb47a25081859a19041b380ff094141f61ae83a683fb0d640fe42078432081a612cf3f059e3d3a312c0c3018202f43128b499cee26067bb8f4a8c4b16847ad80d1007a0f0c10f80710d723d2c0748f55088e3d0c0748f5501a2030c060923f249e00f42c880831a2a344c1de8ce10dd63ac400886bf0e022d2405a827b04fa3d3c7ae85a50b4e309479f84bd02323d6415789810a560cd43124c25859e04a407e8c2496932d243b750798c223d6a837d23500e141560748f55088e3d0c0728e770306020c0748f5501a20ef43d284bd26b23d6435c876f04fa40ee1688f5ca03f0d044c04ebf897a3afa7c9cf4d244a3d12491c6b71ea2248c7a68f4b0ece346c8f292471e9d3e1600c808b017a00847a98f5b00f60f9c7188f549eef018c07280ce9e773d24794c24f05113bee041827b251537ae13c8f4b1bd63d2269ec45d1a793bce77984471ea93bce7798ef981d23d2a779c12500ca110c22692ab1ea53bb610c8f4d058a3d1a700c3671c013ba67a68ee3858a3cfa718cf4b169234cc71880e51a420374222854119de1dfc3808edfa50606a276dc3b91a413af61d385951eb53aee0e181bb04da3d5422382431e86037475d8ebd1d8f0d047a64ebf82523cfa75ec1c31e92020c0d68f4f1d5e23b613d932511da3d0275dc1c303760fe41364eb581ca3d2a758c0db00e13abe0c28f429ce70b147a64e15a61201ea6e9cd8d1aeb0afc7a64d6f91e63d026adc0831d7d34f62a1852a9a433d5c681c13d1e99238e1de88e299831094837400b8002002c6904c19a4723cfa5f3ce671e912eee09881351cee0f047ab4bab9e862d260c08f4094a304c47a649238b2e0d5c22a83ac8b3f09844d3459b8b3e166a48ecbf717760c3c5bc491596ea2fcc1878bb6921f2a14537830f14f1242e55c89039ba62ab247fcdcf1ab623ac69e48f986ae37d247bc64508c923d60c184b9023d23be07786a291db4a5c3e048eb897231ba46fc05f073123660698e729187015408948af80b2191445748b780ba044a457c363261d22a663788858c8622a444284c309962bfa442c8a90c86221498c48a98c8a190c4549319098e33040ee8a469153191432184c309964c8a447c4c71471222625c84b51ae912de25b8c6e910f131c60c4885898e2c5a43ece671cae09d243cd26b271221ae00883a490cf219c87b912304323c6a433c867043a086c76f4867a1ba087c773485b89be19aa42bcabf14da078c5b6483b8a0e142c494481da58e20742bc8edc904b2d745d3830f17c120865d58b61061e2f9a40fc9c9137a27fa40ed2c7043e086c772415781ea1b2436286cb24de1b4c38088f326a6055a40ac3bd07623c923fdc0e50ff3014c03d47eb8a1e144461e47b78c1615fa010d26300411ebe8d991f9235d053e115808b010e02240478f991eda0fec0a7887e8d5722bc4618503115118260458087071610ea1cac02d005212820f8c5f72385031e319863d0b5100860f880bd072a23543048021051e4862010c8250042235405e8287043e022c043807d0032022401581ed018e438c87490791f0a438410982c5057e11341ae83c301a6164481990e5074e062413d86aa8c13008432a85b50d0642ea010c0211049031e05e801900561eba010c021018a031c05e928111aa006401583310c123bec3d7c28703da15e2304c0c50042031c05e92810b6a18249ad87af0b823ac448a4609811613e446a8021018a031c05e9281043a1824198808b01121edc83e9105220613cc43c8887061e216a3dbc8d50042031406380bd2502087430490c9066235bc045808700fa1edc8418f6b203e420422783c301a612f413d86ab23291ede86488d5018a0cc410e8021018e02f4940808b0f6e449c81d84f3097a2362304c0c50662022488391290f6e42122bcc21d043e436a1cad1c9238e16d40f888210af2008406280c7017a0e522bcc8892392208448b81f1043a02f4045808700fa022401586091efa22042bc8287107e08ac87f913b1f2e44e410983c3089a0d740698313062216449434579817a0a3c18585788c13472406280891a0515e6043808904e617d44814395a5020ba414791ce85f71914151c5f523d107c617d8395054607c493290510b6a207406386090fd617cc2bc47eb8056084c06380bd09121f6c47c88b708da3c123edc5930b2a3bca2bcc34307163fb21cac2fb072a0a8a205c08905fb0a7417e4395817a16d4147934924c90bee15181f10b6a4d542bf42a391aa431c2da82fb072a031405e801900f60cc41518922872b102c17d80c50112)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1dac3b786b9077a08c2171c1251a9a1dac3b786b9077a1644118d2750dd508be13e8230838b16440e28f47042e0a3c145830710fa17d42f082e31e9907162c885972075066e073845b1e86018c0008f85019d06569c483a482ff00044c041278f0211ca092c0dd1e8503160de824f047500060628f5500023d1c0bf80cd088e049479f8195032e3d3c7a08f591e8609fc04080dd25164a140938e77077a07140cd84b51eae08bc7ae933d0d4e0e9c10e83571eb60f747a8422f818a3d540938e77077a00047a381251e7e3d0c06e84471e8202040bf81951e9e09fc94592af250a4dea0cdc0011e8e049479f81951e9e09fc0bf8f41010203147aa8f4301ba049c73b83bd088e4a2c942822f063a165c0cd8f5c863b1a9c1d38219043a0d5c7a28f4d1eb62e147a841c580023d1c0928f3f032a3d3c13f817f1e8202040628f551e8603740938e77077a111c9459285019a0712093c1251e7e049c099822e856b0ec4675422f818a3d540928f3f1e86065c7ac85391eae15341dc84b5182d049e0628f55088e049479f8f41010205fc0008f471e8603740ca8f4f04fe4a2c94281971eb203341d781271eae12d40e2c3ab19ba1a7a092c0c51eaa111c0008f4702fe3d0c06e8125097a3d640cc8f4f1e82387413f82b31c3d049e1d783e907be3d6c5608f50824b03147aa8f43088e03743d28e771a423d0c25c80c51eaa0ee422380dd0a82049437787810f0611cc28684d6818b00047a380c1038a39dc7a182b51eb6031410d8f4d1e8a04f418e81311eae08bc79f876723ca0492062cf43063e3d5c06286ef06a23cfc092c0011e8e23d4092812686a307145288e76863f071479040c58ed60314117c2b51eb6071473b80011e8e0ebc1f283db1eae3d442ca874b096a12e41178f58818b071473b80c100f6007c00d831d056a3d6c35b87e31ea2033406480c5091648846d98a0f079612fc26f8f56856b071473b8d151a263d2c1f380cd01820a2c68b848b06a24882117c1971e7d07160e28f4f1e9a346c7a541c5838a3d6c0008f4702fe0334060827f045e3cfc0cb8f411eb23d0c04080d91e960c7c3e486fb05691f260bf84530edd0c7e19a8d16856b06a4297853709160f8c7ab422f80023d1c11782b51e8108be0008f47056609fc0bf86ed045e3d2c18f8d168d3f16443068f5c8b47093c69541c5838a072606c8f42838b07140008f47043a05fc2ca83c3171609fc7a78125246e01d20e3c1c9048107160008f47043a02c40e284531eb107160008f4702fe065c0cc8f3f26fe3d3a093c2b31e9d04960bf819503323cfc70e923d1eb1000600081251cee39cc0e24125824a00047a180d91e8206547a781c7018201b435c871b225239cc0004125800203240628d151a2600f401f8f451ea206ec10982110cae0b340938e0081d735d47a740018b463d0c79f8e77038e03640008f5d024a06ec7a2803d00da1ae491f80eb0d3e3c3a075c17f01d6387408d40019cee03640e3817f08aa1f244f18001000600f43518f4504fa35bc7a58e3b1e91278e0e380d90f92440a2d1c5a3038b071c6c68211038a27c479f8f4d027a3d5c25c8f4313c61f249648f5c93e33d240ca819702663d3c7a082ff1eb23d5c17684b513e1071e6818f3f14a2071a681cd030b46071a681d2c90422007406081c700f60ebc7a18d8d1e92020c0dd821702fe3d7422a827d1a063d6c7a6813d1eae12e443c80dd1eaa1adc3f18c4b1951340e1d78f4307d20f9c7ab8f550972037443c45a39e9a13bc7a541c79cee168c72b82171e8a3bb479f8f4d057e071a2d1cd031eb639dc0bf80c10b2216842d18f5d08aa441479f81951e9e3d047a18283010203646aa93251ea24a5c8839129842236340d68f490f82090c893c28b1e95441e06480c51a2a344c1078eed059a049c7008f44a20b03047a5828f1e9a3d2c1a081c7838e3d0a681ce77043e3d147a69215058a0afc79f869f1e85049610985a1024a44121d4d1e7023d04967ad8211024a3cfc1d484bd1eb206647a18d030d3d0ea610881251e7e3d6c15782130b2205fc08f86ef23ca1dac35f8d031cee0f0c03980070751441610985a11eb60844157859102fe3d5c1df81251e7e12e408f86ef23ca1dac35f83a90e960eac0038f51088e01cc7aa86b71ced3c3e92d8f5a8a3b12d48dc851d0eb61d9a730c4bd07551f261578d8d1e9209f4041821103763d1400e821702fe03047a687c900f604f41d78f5708aa12e443c80dd1eaa1adc1f38f5118963d6c2b68a388f9339dc22a87c8838f1a7c7ad8e7701b23d3c0bf80c11a2a344c73082af242a08446c682171e9a3d1400e8033038e07147a485910b4616843208f5d1e96115477d8d55255e3d449ac83af077a3d5468b8f0f07260d1c8dd828a9cc31a7c7ad8e7701b23d3c92d8f5d02fe0a0c22a8f411c3a387e04086a29adf1a7c7ad8e7701b206ec72b85910b423d7422a8d551c0a3d4234fce7701b205fc06480c51a2a344c34f8f5d1ade087c7a28f4d0376485472b82c7057a0abc2c885a50c820f0c7a08e1d11e6398437791e51ea21dac35f8e0100de127c00386eb074e3d542268e1e9adf1a7c7ae8e7701b23d3c0bf80cd1a2a344c6b782af242a3d1401e82170422363403685910b4e3d24957920f1df635a42298f5309ea3d62881c7d71e8135be73b80d90786) (ReplayFast.packedGroup 6 0x66c7338e570329066e0308f5b0bf6008403180b10b5a066c02881bb006a159c2d486572429066e2fd80610b5a06542748f4a832b01847ad817f1eaa1adc7a284551ea20ed41ab83a70ec64a5c073802100023d247a581b1272611647a9828b048608ba0bfc06120f100362238183077212e40bf800d10f101860308f4a82ff0ee40ca40619e863e140bf8f5d00c23d320bfc19b1eaa3d0c000859b1c623d4a030cf431f0a05fc6998f5103363d547a181f71c623d640308f5282ff34cc7a88a511e7e04f47ab84b903363d547ab83c51e86150460b854d1c623d4c22f817e8337066c7a5459b88c23dda0cac183097206522a2c447076229d20c9c19103263092298c0012726085c0748f5508933d3415782c5057e3cfc3e08f4e85db3cfc0c78c18836f06dc7a542d38b424ada0dbcf5b08ba345468980e91a8206dc103c4871e9a03a468b8d110bee0a2a0dbc5a11e8e066c73b8591075e0f647a8803f1e9a346c7a18f4f05c609fc35c81b72446081c7a2419d878637d2090c0e925ad03f622180010a56045446440b181623d02059c1831e8502c67a581211eba03f47a380b11e7e062404080b301da008c014800105a6067406780e91eaa111c7a68daf0d463d6415782b3203e3d3a0cec1211eba02c479f8189010202cc221846108c611746a68f531eb23d543b5835d097a1be41d2412181fa3d1c2cb80b11e7e03b4011802900020bb40ce80d1024a04840678f551e960acc22d84591e9e3d347ac8f53068228fc35e419d9e9602c479f80fd1e8e11247a682b31e9e0bb4000819c85db115407e8f470b2e02c479f8189010202cc07682af0d4604860588f3f01da008c014800101a204940678f5508b611647ac81211ea503f6017821305da3d6c07e81251eaa3d2c0cd851b839239da07ec2ed1eb6168407e8f5d089311540588f3f0102062407680b30d450bb6011802900020bb422184471df2033a176c0b10b6a0bb416985a51e7e062404080b301da00c400d8023005200bc0008d151a2614c48f280fd245e3d64231852d093e356410842ed9fbe031c2d4863b020106761a08330800b01bc002820c80170874005926881fb00bc87b40b18052008c00080fd019e02c47a78f4b1e9a0b041a085ec82bb0b047a640fd818602c47a78f4b1d8e0a3a075c21d00e902c67a080fd01da00bc18680b108921bdc075846308c23d647a98cdf05da0672075c4490dee02c41698f41061a03ac7a380ff01fa00a40178d151a26146c2c8859b1eb615140ce818b016603b401882ed1ab6057422684e51a3e3d4a2a2c001043a2d2228dc60d0161112605882d31e82062c04080b30a62111c0588f410316020405982d30a6200a401180010886033c2248f591eaa32dc7a5444988923be2169c023005200040688125019e11747aa40b19e82062c18680fd01da008c014802f00023d742a280d1024a033c7aa845b08b23d647a984f301621dd43dd819d85a63d22058c1251eaa116c7ac84591ea613cc05886f70eb6056428d819d1e8515167ae84551e9a03ac7a385971e820204059818b25164abc942813117761b6473b42d384824bec11d40eb9ce61b42059c0b3005e084405982d31eba0a0c07542d3816603b4017854508ba118c2308f551eb23d4c3748215055e1be41698f3f097a48bc8f3919485a700bc05986e9042a345468980ff05a60b3c7a790930f911be61de8edb1ced1ba62a284611ea60d742318f5908ba3d5405980b901da16442d08f5b07760e9c3b1925f0dd20bac66f8f408dd315142c884611ea6118c7ac80b301da00bc00082411e9209ec7a78333146a0abc312c1211e7d15160598023005200bc00080cf0a8a09047a4827b1e9e084c3128f928a8b00a401180b30062006c0178d151a2642442a282130c1f16947c7454580620bac076800101fe127c79f8d1f1e823d4c30785910d7a14b47ac42f5a5f6097417f40b39e8e0a047ae860b1e8e09e47a4802f04820a047ae84611ea60d742318f590046248c7aa82791e923d2c13f8f4f017202cc0768031003600a4175909105ea3d042798cdf0dea1be494286e9056e3d442a28f45035e1a7401e8e771a663b6c75e492385023d74000845d1bd521f62f089d91eb51f8e14f8db71f951f2613d8f4889eb063c95781251df63d2435c924f001200443b7827f1e8e3d2c2748e7709ea399a3e0c18f024a14743c186b9255e493c91f81190022111c3758efb0b222f9a3c1c1250b470ef4037451d831e001c001803d02323d143778e570ed613d62c886ea8797112c141928a863f3d2404186b90ede3abc7a741b78b463d240db831e86a3115493d431f8b463d2468d8f4f0d721c6c69582430f823d020fbc539030e111c3088f5b07d214747ab40618116000422f8f770116117c18f8f5d1ea2000468a8d131cee0d442c885971e8e395c9c98f4500c2399c10b82131e9200bc82a84f503ee3cfa1a8c447024a355218fcf510002117c7bb8e77088e049416885911aa90c76072933283373d0c074800100c63e1496b8f5d063a3d1c7a1819b1eb2061c5288f3f097a248a18ec0e907ce0fe470a82e11e990b8e06c806e846308c40c38f4284630ef4092845504fa020c298876f1a9a479435c876b05c608c42cb8f471cae085c7a282af007a01c48418f3f097a21ac9174231810609f422a81251a9a)) (q (ReplayFast.packedGroup 6 0x58c714815883ef15842ec88d683930c2c0bb41c5a3fa15ca0e1c47b26cd01860308fa6836f11ec22041a98d220c241a6419d8bee121a0cad2d90d350576033815c832717d42c64153969614345a940fd885a3fda058c309069d01c62798bb080c344fc12290ee801710ac1ea4009885a3972000c001055e02c47a3800b1e7e002403892151e8a43a485d40019e9602c47a3800900163cfc03880fd1e9e00047a490e91f2500060588f470002002c79f80611cee01c406881c31e821f5c01b803d1e8a093c0f640fd80e203a47aa80b11e8e00040058f3f00c239dc00480b9016a034428e806d0d7213d49b740b19e9a002c79f80611cee01c406880b11e8a00f4004827f1e9e3d2c1a0800101fa054c157910282a70ba4334814081fb01c40048f4b04fe3d3c1a08f5b0bda018473b807101a202c47a2933f0d72488c00480b9055e1f72058c00904fe3d3c7a5834104f23cea000c00900c239dc0008f4704fe09e410c8f4b1e9e3d247a28f4d06823ca2000c009017201c405e80611cee00040588f4f21923d2c7aa844902a502c600480b903250026004800b1e7e018422384531eaa03f47ac4009801202c47a381939aea002c79f807101a2018473b8211042e3d2c0748f551e860a343d240b19e9602c40c9800b1e7e01c47a1818301d23d5406880611cee1dbc35c83bd00e902c60058f3f00e203440308e771e9603a47aa8f430306064c3b7928b0d724a14058800700061a8c0ff86ea832702047a040b180e2034403085a31ced00260058f3f00e203440308e771e9e063c7a580e91eaa02c47a382b326fe08741028f5b00123d12058cf4b01623d3c0a9c0611cee48547a2803d00e2002c79f80e91eaa063c0688d8d1e923bec9578782816302c47a381531df201c20aec1bb1c01054e03084491ced02c6157800b1e7e3d3c0c7807101a2018473b937f040a08747a28f5b1e9603a47aa800980121dbc35186b90006168a004c07101d23d540058f3f01a2018473b808300123d2408c833f23ca3d4435f92e280173d2c05880010252002c0ae8f4e801701c4058800102523bcc15780c302a63d1c00585970d3d002e03880d100c239dc13f82051e8a3d0c0c280e91eaa0ef46aa800b1ea23d6c19f819d1e91054e05880011ce604a2092c4cb09a22f52063c54323a902ce0dd8e0480e33d2c06380711eb634546898195016606dc7ae820707b23d441ab80611cee0f647a8803f075e11541d3876b0d86064a059c195018e00047aa81251ea6054c7a4808926824e4c7a381c500ca3cfc0308e770166054413f81a882a7031c0308e771eaa04947a981531e8e09e45d5815082a70a3c11380c700c239dc7aa81251ea635dc3b19383032a01c47ad800100ce4a0416993931bda3d7413e85eb0f763d040a8815310fd04967aa8125051d071600090df268104960ca800101164e4c7a381250c163d720cecefb25661bc2092c44700c239dc1de8125018e0a040ce82191e8a3d341a08f431e9e061487f8f49063e3bec94286d883533b1c7a7419d80c239dc09288e28337363490a8274832b0a2c22180611cee090c0ca828f04aa098c7a48f45010606c47a683411e863d3c06c818511d906561478d151a2634447a6419385c63d0a063c0c71e8e16442cb86071eb905fe10c81af007a3ac40f387070d81031e2c880711eb6395c7338217018e3d5468b828b060e09d42fa85e310fa0f8c90140c78b2201c47ad8e671e92181c7ae80611cee08c40e28f5880e3018473b80b1000200840638591032a064c7a385311cae05fc7a2803d0b260f0c7ae807108c2118c35c8f531eb2493c8ca8f4d097a3b8c75f41938b2a031a075c209007a41ba063cf4d018e4ccc0308e7700ce3d1c10e806503923d3c13f82ec818f00840308e770162000468a8d13018e087410f8f471e8a3d349c9921503760b1c22182bd039238046aa8f50818f03ac7ae80210002031c0cd8f46818f06a40758f5d004216d40308e7700024e4c22180c7078607dc7aa845908b6374c7a98f5906ba06743b586c3032648547a2803d00e5064e0308e77010a0f0c0c981c9251107de0308e77078600840588d151a2604940fb8f45242a06ec32b8e011ea2151401f876b0d863ac20d4c02100c239dc0d48f470a62395c7a2817f03ef018473b83c3007a110c05880011ad201c47a986b908be493c7ac83ab1cc23ba475f41a981d63d7401080010337033c14080611cee110c0bf83c30d4d05fe030851a81d700840308e77000204847aa80cf024a0f4c2308f531aee1dac361817f032a35a401e8f451cae03ac7a3419580c239dc10e821f1e8e395c7a2417f800200840908f5500c239dc2308f531aee1dac36184631eb20f4c09280eb1e8e169c03780611cee02c468a8d13000600fc01e8f511e8a48540dd8e01055e0b3431240eb80c203ac73b406180c2164475a817e80c33ad40308f5b032a3d1c2ca817f9e9605fc7ae80611eb600847a18063000204842cd828f1eaa033c7a98335024a111c1dd846306ba3d641d381870a721d9c38081a8832b05fc7ae80611eb60084031800104263ad4067845d1d76449a0bfc0611eb6164c0bf8f5508aa01847ad86b71ea20ed41ab83a70ed2489c0ca8f470502066c7a58a511e9a3cfc159831d1e9d066e07380611eb6082c378821b1e923d2c87f8f44832b) (q (ReplayFast.packedGroup 6 0x411a2becd4704e513be27780d701ba3d7a277c4730efa4a141d344658cea1904221c49f093a00d203ec07d037601440f9856124010b1e0dd924a851b3d8c1468f650846418a03ec1bb042623cc1f0807d00420f7c1d781bb00a2018c90a89f108ca0e1c2c2838b24ee15f40f682c704c209641ce860f021e057c076805113e20abc2c886bd1ade4b6430584431ab61bd437f8cdf205613bc85590c319f641da6add28524de49141d5811920ca12d48334cdf81ba069429c8b9522d9183e0dd806307c201f4010846524ee0e2c163839d021e0f7c479860f0d7b48940a1460f8376018c1f0807d0042119493b921500a20e1c1c582c7073a043c479860f02be1adc4f881ed04b203b42c2857d055e16441d78d6f02321b9c377925f0ed6491484c919319f6450a2d2d03f211a452435e914e858f356c02881bb00c61adc1ef83e100fa008447992150cae27c4232838724ee07b42c2838b0b4a23dc66f8d991a263594163922525fa09ca4bfc6d712fd36668e6898289df13bc08c4d5b88ca06ec35b83df00a207b41c586830616154c4c14a37898e134451b460f91e61adc3078fcc93e306ec2bf81f291e70f8403e802103760144031821103e6048c93b460f8c1e1adc822460f87c201f401086b7075e06ec028806301ca395c90a828b04c64bdc2c881f30afe090c1c3838b24ee15f409190631ece113483e8763253e30b4817411d88aa4c1408f407d80a206ec0f9860f26aa0e1c30792150376084c2d2807d11e6047402888f700c649dc825929301fe056c6ac460f8376183a479c1bb265a183e10881bb1b32084a2bec57d08c2498203ed21500fa395c6cc82c7a42a01440dd81f3070e0fe41708d650246478c305411d8376084403e83df0d6e0ebc02888f70376018c15782c7202a46a473284b9023a07cc377858507161dac8ca91a101163adc4f8860f0afe084a163c1bb04260b1c1ef83af0b22111c47986ef0ed60eac25c90d691e70abc03e83df11e63f5c08e84b9213515f60458461081a27c46ad44ef89724c12163c3df242a045403e82c709de050a163c3af07be15f490a8e571b321644157811500fa01440318465070e0e2c7ff86cd0dde1dac6d782c708c219d42064daf888e37d22bed2150d6e0ebc1ef91a9097201f480a8ccd0dde1dac8ca91a11cca04540288063058f06ec75b82a111ee07cc0a1857d07160b1c320849f1fed01f635b807d026e462203ec07d1ba6375490a83df075e03b40c182af02321bbc3b582a100a206ec22382130b220eac25c8e6d01f501f603181bb23c2375490a82af1ba60f7c35b83af00a236bc72b859100fa46842268e0080fb385403e8dd5242a0abc6e983df01ba37aa70ace570b22375490a82af1ba60f7c1d780b91c013816121876c9c0337d43b391e511ea23cc84d4df5875641f425c91a49bd7060c223800d0d4603d484d40fb81f6363c0f94dd5825604dc82b4dd3826e42fa6d7d27703e536662bf846580a211920cac19502b522de37188b70b1935d602b81f29adf35bc0c48183031e41ca6b7cd6f0302062c8164d6fa04a40726adc067006a084c108849f1b1d183e230821325ce127c3074d3d893e0402690cd6d0129346e04491da819b0304066848a9a2b4cac32e4d1380c6013c9724d119b7a276c684c1d903ba299a681c5110a1a25ca66fc10f02e9337658584c7160132de8f38782984b03a424549e993ca27a426889e098331a042a94c17a5ea08925f3c43d036a10e25eac1dd0b8e0bb25ddc46125cd0ae61878d0905712ec63258d06975717649c34b8b85d2050a5c2ca3314ae134c50a426d810e09b25a5c99b09a625f25a4c1cf270d2b065be90bc94eb29d437f4ab5959e25940848ba694eb49bc3c14a51a3e622da51fcec1159d0bc618782f09423266c2858c849293141c4a44a0f852a077487e49318a1e24c24f8c63d054242f24f1c68906d6163213dc27f04f64402319cc8b0a1e26c20e3c6330c5618e431f81c69303192c5b047a183021e82491c1811f4123e60cc8d3c91db114c730400d81ba0032471c183023d20561dd88148af315e496248d78612366204fc56b013d092e2b5824a8eeb0f4c3ba48c981d2147243fc6910a9d0ad622382b490fb039470a459b8116166a143c0e9050d21e606992408fbb137497c47d7896a46e23e4c16123210c9e1708326899300b426446978cb61a5a3e0c07f24211eee07193068f4b19f40bc44c9803213223d0c0d51cf11e0e0c4927c8eeb00f410f8eb08eb70ed447c47078c621e8237cc5f308f61bde1c584388dd33c5c20191848dbf181430a46d188ce1862360c0270d4f17dc79c469f8ad61782339c6530ce64c4a312c76b0a89185e2b08ea4839b083c0e6460d89be3a722f6d0510251169e34883091baa06a22d1c6af0cbd15ce2fb8da68a63335c2fe8cd88a3b1174245451b97c204244b744f581064b0223ec5c108f913a61828fc088933c0c508442b85361ef21eac6190d621cd21a0c04506fa4814049433f83c61e6490392ff0ae10c7e22387a4863b060c0d242ed852a2ad2169c38b0b1d0a367b1905c805f00bc0198dfd1b660e5a13cc691254508fe2298537096a0e9498d84d684630c3c5e4421b88b21032105c0f10dbd05ee0bc805502ed016e02d805702f5082602a80a48017185c0054207806608fa102c04501aa) (ReplayFast.packedGroup 6 0xcc42d282e5111607cc42881dd066e1d3c307c799240e4bfc40341f380ce018c05f828f004a005c0f98823103a16d444588230b4a172c5f7884c8b4b208c03383310cae019418692ef0c7a16cc2fd90a10b6a0324172860f10a21694426460f866201941868025002e228485085d903e602fc14788fb09ba24140ee903321da12e447245a58c92168a2bec5cb11390cc619888a08a5717f42d1433186622342278c293176113be18580a10bee09da270c30b0bea3a22198c33101920ba447d8b5f0a1a2032198c8e510d2032405f806700ca0a3c17484e111f62da45af833109de07fc25c903689df143445a433180ce018c00b80251e0e444410c821d21da4cbc8b740c991f6032426e88da81934d3c08180c9113e06cc03280630046005c012884b1aba044c0a384c10a1a224444c86491f9e48c44368291060a05e48f580a104750b5616a84d3099a22fa16ac899098e2252064c06700ca032438390d31f2a0b52064c0bf051e032403380650662451443444d583e62eb221dc5c30c96168a1ffc5fd0c250ea62ab85b70add0da640a90f51e610d56871866921d90d261c5934c859b11f43c58614851b17fc234861284b715940dd858884af134452e4213883a1e8a0c8c9c113a504761ce8349259d02e605c85c309e102e625f84f10b8e284a059c397072617cc9c3400d80a201f403d8dfb001901c61668465210100360dd805100fa084403d8e570b22039c06880c301821ed44ac89f100e242140598dd30172003482182131ec1003622383b9055e003425c83a907564a143be811d098214bc2958f7f0426390a08ec473215e108c7bc40b981a202e481790d50972115481890748173164415780d1017212e447a86ef0ed6047422a93751be104768cd83b30e9502e62c8906d1ece417c03f83b3058e060481340b38166014403e89590376084403d8e5713e2421415780e7023a096c05c813d219e3efc80881ed0486357a05cc05100fa01ec72b81bb042227c44ac80e7210a04747d5805100fa01ec72b8063017a06ec10889f111ee034407382af0cae167403890850166047412d807f01723f6c86a80ef08aa1a8c0c88d6f04ae434205cc07f00fa06ec0288211055e01ec07380d112b20a3422a8e0501710a360c186a301de400a12dc069026e04e4374411d816601c4028807d00f6395c0dd82110b2203443da89590239095e16484650469084e2a280b50ec615ac94f83ff0486025208ec051023a04e48b890b31f46457c0c1807f023f0ec4163411d855e07cc2b5811d00023de47cf811f0d990476223807f016a42bc7fa818311dd02ce028807d00f6395c0dd821113e2164407387b512b202cc8158f61208a411c09c81f31f92160c0b59043188a35b42a240b5884601141d883570a8a4c441bf40b380fa1ed40988133229901c63b680b500a201f403d8e57037608444f88591055e039c4ac8243051a01c405980b9023a436409c81f31fc2160c07790cd023e046208ec07d12b2014403d80e70376084415782430172395c2c8811d026e04e48c6411d855e07cc2c1811d1abe1b347dd811f8c4a1bba08ec001201a34842a240b9a35643547e281391abe405a059c0b9016a0abc25c811f0dde1dac1d592f30772380c8cd4071851a014403e807b1cae06ec10889f1016a164415780e70f6a01c425c811d07720ecc059915c80e30a34031805100fa01ec72b80bd037608444f88d992642090c2ce8657055e039c06180c10f6a256447b835505924b6c23282570426344c1b48365087614b4038425780a201f403d80bd0376018c72b821113e23664990859d0cae23dc96d82c908ca4894146811504b6095c2c882af01ce030c06087b512b204e40f98583088213542be82eb0a5a13bc07785a489df3fe47fa8ffd07620ea21aac2831ac242b48ac8d5f02723fca146c07d048602d43da8daf05060a341aa9293026645621aac05100fa395c0dd821113e21ed44ac904720563d8409c81f31f92175c020816b09c614bc682428d9b5e0a0c028807d00f6395c05e81bb042227c46cc9321048602e42ce86570b22039c3da895911ee13046ea9041208a183c91282c925b60ee40a18d1306d20d541b2828d09dd375614180b500fa014403d80e70f6a2564949812b1ac2455c8568ff30a8201040b58d049b5f01f43da904d0262454a6ccc24300fa06ec10882af0f6a25646cc8deb1b5e37540988133231937ae6f5827d21523e5c89e8d5f02723fc26f5d1711f5242dc09c8d5f2001375603e87b51b5e41326ccc05100fa01ec72b859d0376084432b859101ce030c05e87b511ee018c6cc8daf209a374e260805100fa01ec72b859d0376084432b80e70186030405e88f700c60b340f984650bae14b42a680989b5f01f43da828304fa40f494991389b3302e405a82af0972047c377876b075a0eac1aa835d077230242328d1f234609f48a148ed897204721d4c191097a0ea44764d6f8306063c8604d6580fe02147b94369811619041b48d129ab7479c47a4071a2be45b48b39169211e10640384d4988aa0eaa3a5c74b233533ee18182f6930319244c04cdf944623ce2868a32858f0d5c16342139f4642cc6af8ffa80fb395c109807c858f1154943423f895e08fa109c1bb058e084a1c0c4af00920e0235ec04906ae3522163c051058d183e822902b0a82)))) (q (q (ReplayFast.packedGroup 6 0x222c07d8585019a16d40a2801709ba0fc207dc021019a222c92a8387116a017c38385b50ac2005c15e8b7d0f3a137432b892500be303c07d8679130d0af645a80cd1116495402f85610b6a21b40f642a18cea486a066c88b0b1622d444585610cae191401085b50b0e0a840668dc123e64c4c15f82bd02b60572066c5b5111622d40668b7d054215842c3805f00420e243838035113e16d44458b7d08ee379c2e7891888ef03ec09b813b0ee103362da80cc854322d444585b50ac2161c0668b7d0a92008402f888b07121c1c32b803502460a8400680170b6a04fc02f865701f619e430b87b708ee154245ac88b0b6a195c00b88b5131f13744c749ab898e143450c4927924e285c2888928924f143c2868926931f4e1c34089878c2e153a44fc5cf113d22d644585b5270e162e2f985498b9e282c2868a08802f005c241451d8b7a28b2241c5d10b7a29142838a2c865f16f4529425b8b9e152211eca371169005e44580170b6a009632b9312802f00844458017004a0e341c387071caa158432b8645041e119461c4025911600940a2c5b50ac2162c32b8924804b16d401283ef002d01f603e858a802f196c2718099047a222c2da856125a207ac2fa858716fa195c3228021028a0e24989800d0ee2346400b82bd028d051632d84e30132222c2da8561047a17d42c392d103d62df432b8645004216bc01a83930e0e003423281450ee20b843b68693238a269211ec23d111617cc2e78c00847b222c2da9387019b15842c3805f0cae096c0f640259116158432d85b50a3a00942fa85870d6e261c2da856125a207ac2fa858716fa14743228021019a120c612848b08660e2401a8657047a1a4c2b9832f168203e42718c0e847b048c6fc82e1047a03e409f40258b6a222c28e8025130f39542448dfb0afd147622e857e804b16d424185f3270e15849a6805f03da00946fd851c92f328cc4bac50f126525ce291855084b7096c2d7497189a2311a1fac0210b6a161c1fa80770e9525265ce84cb174124be3248c70924b003498942db990a132c6384125824a2f8c2638bd8828b048c16d800d0ee203e40a2491f9d36264248cc9250a1e282a0dfc63d037e1622488cc6b0a02325a482c50d130d240600683f091f7141c2848c3c91cb3a0c5db48dd9cce395c13748db8a2230ea468c50d18fd013e0a18147009e3a2a466c5070a1a286a465cfd3063501f603e83ee917f267c2878c68882b105416b48b5944a132c51448b18652033a450c26f1aea09ca44fca0d098e282a44ec503131d14b629685509133143c4a448958332033a445c5c31115135626a85529123154c2a7852309a90a861508fe491171744527488785c213742d3486d841e1aca434c5071455219628485071875218e9a5850f135521862e88a2a90bf143c4974851967e141c59e432b865621444b9416f82de0932065c0cb1a062ffa41ec83d1855216608191f516412146195850b181521364438c0c90970c2c423c0a102f120f6574882f8b962852058c691016120a60848d0690471a441a940718a1e01c240dcc130a1e25f240acc130a0230822d3d1c70b4e21fa038c07112e508c640a8b35102a08c45bf481597220c3c5a146d18da24d9a406d1f50fd3040c6f341ab861606aa3f3c63b0b6501c64bd84c712e9005e00b80708f47005c68d4465802e1192221c01708851e7600b8ac08b4f005c2d3402f802e00ba180c01706011e2e00b922c8243005c090476d802e35623a5c0171b511cbe00b8eb688eb005c23a4707802e302237bc01721211ba600b8db28d6b005c93b45a5802e4d022bec01719e1144e00b8cf4819f005c06744d5802e46d201ac01700690ff62b9809e867314345e040cb8a1e032a195c50f0a0e25e216ac5570c9a23320b2c29b05e20c3c35a8dc9067203d40b281590da6144a155c30f04c7192c7c141b383ba155c1498f110e5d06ae2fb80a104e906a62798c14819714344b840c9983e131c60940bf9822232c614406795c6131c57040658be61102031c2bf1b1900961078bf8802f005c06482e711f61ba400bc823002e227c012801705aa03240d98d5d11320ff43e2920700c64d3c77b8103109606a4976886d06460aa4149885880c70ff43e29207036603243488e4905c2212c42c850f20261fa44178309243615f2012c32b002f005c47d40238be61bda00bc0c900460b8401180c90d2239240338063002e009403280bf060e1a2c2fa80cb09a902fe05f806700c6005c012828b03da2eb2032c06700ca18ac31182da8197434c065806700c6098c3058867213e1782011c2ab10ca008c3f385a510be219442381ab03ba3faa2d2c0c9061217443488e49017e005c01286450d1617d42f9828b1052029c431823b1b1216943ce88610bb20182011c15f0046005c08981ab89ba4ae20d3c1ab015a069a155c2ab0f8a4ab448f42ab8192137495c80170046044c18481030d223924903870710a20a4c155901303ba20f490d89008e0f032434885530c96119c74746e989be236a351d11504323c32312c5fd0c29184e18288b08663111c1d242e58b7a16920f9c17712c605d2064c823019217440f989110b4a2462064c0c906620b9448f45a58c8e14aa0f9c8a10662195c0f985d9262907ce06483310b4a0b9444581f31202206c2e88f830c9223720f9c8230192) (ReplayFast.packedGroup 6 0x2c9a15dc46f15e9045e18b8117057505d60ba8a630f5e2b2a0bac64b0cbe1f149038aab055626ec80989f4829b14044b54125824a0194325865f0f8a481c4b7850f15a6146c8fa412580ca04940a68be102ea1eac19c849b26a227345428adf0c9619743e2920720d2281a24dcde70a1a2f4a19cc64b0cba1f14903810323ea2b7a0bacbe10c96196c094865f02061f143e592070f2647d42868ad11caa272423e8ada829b05d40328125029a196c094864b0f5619743e287990672379c24d43398d424a8419c414d8206192c032865f0f8a481c2ad91f5029a2b6426384910ab2092c4e687bc8ab7192c90387a723ea2b6456a89e7098e26320bac065024a156c325865b025205d40a6858f099a20f22c7c64b0ab6196c09481750cba1f143cc849ba40e27fa0bacde70f563ebc24d8bda825313745c5817702ea1a0c3c6854f0aa6065c4b1801b0251156e32581031e122b4a20dc5f3270a163a092c1250c96019432e87c5240e106c5ec855b14fe2b5c80989fc8ab714345e68de70206238456b441b8836141c09280650c9619743e586b1178601946a5442b99621b7220dc41b00ca192c092865d0f8610ac5ec8be3092214345e68e5517da156c7888ad68857106c032864b024a19743e587931da6141c72a8bdd08fa27ea20dc41b08551a865ed850d179d126e5e587cd178510ae032864b024a19743e287a70f322f645f18beb0a1a12442ac929d1fa22f34215836f039e2e1c2fc824a88370494769806512a2192c32e87c50f4e481c4c685070835053656a8a7d225a2f9200ac64b0cbe1f1490391f51556011c14987a70ab2365c71b81d3029a143c3de81050a2214141ad86a1002a126c3af84cd06f90536023865f0f8a1e9c2ac8d971c6e074c3de80f306b6053459749cd85262732521c1dd1d9128de2338af4945b404c4a04a2b862e2d1a514cc130c9e143409349fd93fa141c4fd4a1d8bce462a4ffca1d13fe2a048098ad8943b3f444dec9bd103e076452d49e795a2143456948578a0e215a4c5c5050a06262a4e6c29b15891c8e14d84a48d4b46cc3e1864b05261292276ca99102e2e92275cecb05e1106e5ed8a7b1d962b4a178c04b1b2e15648fa81d310260d6c07986a50d421c8c24d84eb09da12546c882f104fa4c2a1ffd28d08360ffa4e0c3b71e3526ae55d8b55232e29a24c6c48f0ab23b344b8c1cf06de17e24a1c16d067500be015802e9133037444c431f81b20c7a374c5630dd1227e0188d7a8ac7158c44f491f8102359247dc1811b0d216e346885a82af062c0ab4519831a1462339c5d70ce500be00e802e81d70864075489b88be292a44cc44719dd17e60d585f920a5222e48f84d11d5521a62f9858890c318c43f344a58ab238dc25286208193032426684d318e120964c6850518cd19be5aa850716d916f65de83368a3b3e44283889a80e319ec07c817680cb005c2de85d100ca279c00b806500e217444458e550ae90bce5ac8abb14d20bcc594406580ca170c430851d098e01942e893008a3b01942e885c3070a209403285d10b8601c426e80170cb621846f1850d11c22874081935114120ba447d438590d2290a1b6c567070a12741b643f58a1a25c2032c5d100e201941fa8e551131120e58a850715f50fd6032848281f732445d38be1102e2a7a032c07100ca39542e880fb135628ca07dc017104a01c426e85b500ca39542b085d101f6073c625938725a2250c08188e10cdd03ee74b89cd1381019641285d10b7a01c428e80fb09ba16d423d838b05a617cc03280a11b160fd250fc199066524c61308dee90bf137450d4825904a174428e85d10b7a24c2412c07110be39544124a1b8d22154a42fc5d10b86217c5154a098d221e324d6c6d7113b22742888505186d25fe55f84d11575241648285070a1e26b2482cc810a1626523f5ca090fd624124a2c97f128e14344a2497f8a1e1444575489d8dae22744bf4a1989a22c12412c5d1124d0b6e16d84d11e59208641084c71049284e6268c3b0a0631d2506cba30a1a2e5a4a8cbeb0a0e2f6a46dc95111b5282e64f8e8491a32d546438a97102e2f6a432c86511a2315246dc8db132528263f5899493e326d42878c8c93c32dbc2688b56919b23345ba49d399062bb24e5cb4f0a1a2d724c3cc5f0a1a322a0a9c1530a12141c5a24985930a266c286898a930b143c2888c4292af3acc287850d12cd254e4ab8b530a1625524a8c50f0a1a2612431c863168a14444aa48638a1e14344a9425ba696218c63f407180e2096a1fdc3fb0456023c7cc407180e2173c2e88a0a80e301c42e8865b1709250e3448c19134e05f2038c9cb130e173c03885b513a6192c74b8fb7039e040c9c3868902ed01c632d80170b6a01c44a8850f1285254628780cb12a217cc5a48e9693bb10cc3d2847693a7005c4ee49cf96a2140c5a249c1939e3a5c4f0492d8a1e141c49649af8a1e141c4d749578a1e255a4c3c65b0171246626684d318d523ee196891522e923365f98cd115622edc3d7c22b0f5d22d6185921a913f0e249a64899919a28a42848a1685b303fc16c461785c20b5a2c5c899128e142c57b45498246043c69e44fd853a13a223bc69123810cbe22184fc857b23ec62b850d1901005e2e88016828b0e2c23d83ea802f005c19740fb8a1a287a066c34d0a9e144c2a94017916a)) (q (ReplayFast.packedGroup 6 0x2a320bdc30509f605ec22141e792d214145eb416f92de143c5f04153867607540b7414d9bfe0c043b64015802a2dec00a81cb02a6212c4c080650cbe1f3c3aa87cb0d621f14393814d02be14bc00a8b3b14de36e430a861906760cdc30085ff01ba09420e5cb5d0a1e256a0cfcabd139d054e00a89ca829b054c0a680150cb6067c0e58e5505ca27820cfc153029a005403286630f8a481c4a9825b004e067c131850703cd098e55d92e11651067e00a814d02a6254c032825b004e1474272815f0cc61f143a09207033e141c55f8a6d03aa27920cfca69166e2aec59482f303c20a54976822b05de03c40cf425b92a6057c33187cf0eaa1f2c35886d107161f5430a885108d211c4300846f1672217419d833704a306145a341e7957e4b845964153802a01940a981e70cde25fc4d588570e61079e0a9801500ca19bc4d5855910ae0d7a0cfc10d062610aa0a9c14d002a019432d81530cde25fc2e589e882a7198c3e287a70f32254c337855906be25c494e414d82a6005600a864b00ca2c8432f82931a0e1f143e792070eaa05340cf81e7226626da0f3c943132d067e03282930c96341c081865f0f9e1d549a885bc829b0054590829300ca192c32f87c5240e053454190691405066e49e8109153505360a680150c96019459082931a0e1ab44db417592b209da0a6c0150c96019432f87c5240e21640e4412992b23b9a092c1cf1555045e287814c820f0a4c41440f39916131c65440679b2e12546c8827d1ce9008e03384d3099a2bca00ac01519ba008a00ac023002a192c09280650cbe1f149038293155647d40e780f3020e04a4064864b0cbe1f0c2f98e5507161be408b858d07ee155431e86210946192c32f87c50f4e05d42f8822702da36841868cfb104105d694689948253192c32f87c5240e47d43e78755111644cc0cf8250820f2614079c64b024a019432f87c5240e47d408180230cb6057c079880d02ea14bc09484ad00ca041a0bac903202608f2079c15f0c960494032865f0f8a481c8fa81030046005432d80f30a5e04a40e484ad020f066c54340f38c96019432f87c50e8203cc01383f51206205c4a440f380ca2aac0e7864b0cbe1f2c3c9865b0bea02645d582bd08fa08f2011c0f302ca03cc00a80230a5e0494032810702ea143c0cd894082eb0194325865f0f8a481c08841178be613741c5847b036e4b3c1f641078c96197c3e2920723ea2aac023852f0ad61f3c3aa8243022e143c08384a7102615742af817504c60cec57a8317062a168c06e85ff10022d1a0bac7e102e9045e325865f0f8a481c8fa87cf0eaa250c4cd4111953e404c51940f3804614bc00a864b024a019432f87cf0eaa1f2c358865b02be03cc088885515d20cec30a8619051a180419b80dd1455044626e8111067103ce011815f01e614bc09280650336192c32f87c5240e47d4081880d26a2243c13140f3930a03cc14d41118bea0c2c6c084dd0252043c088874b0f3a0ba42ec8607163e17f48c640f38046057c297812500ca03cc0cd81170a1a2a420cdc64b0cbe1f3c3aa87cb0d621f143938db90676185430c80dd0c0217fc5158f82822f192c32f87c5240e47d4081935103cd03ce325865f0f8a481c8fa81030391008e0cd858b03363b6400a812500ca2aac325865f0f8a481c8fa8047039e1f0c39c82930f9e1d543e586b10cb60ba4011832b051a03cc12888bf0a1e24b408b87f704c60cec57a831501ba2d1a128c943132103ce15d883a804717cc20b8e5507160b4c48280f30fbe0f8c1fb802283373b6400a81250c96019412d819b004e0aaa0cdc15f0be6197c3e586b10cb6090c05082e50906395427182e923163eb40cd858326ce119c2018af504a23c5a0cdd18b01420c2c121815f09de1b440cd8aa084b7005476c864b024a019432f87c5240e196c8fa880d004e096c17884e306730ba4144914c85e3192c032865f0f8a1d0432d8e55071613b417482890962451a12dc64b0a5503ce71791f50c8a15ac2c6825b22f618ec2aa862f102646f4079835b223e0e0c0dc8dcb0eb21a5428587ee8557123c3d78a5d0a0e298212dc58d22f61554254881283cf0aac53941759a46079a07dc9591a6609da00ac12500ca03ec00a8cdc820b286457984cb15ed0056325865f0f8a481c32d801523ea282c0818105025205d489989a082eb192c32f87c5240e47d43e787551286264a082c919109903ee092817501f604140b2cb010a1e2532082c0650a5e18cc325865f0f8a481c8fa8aab008e1f3c3aa87a70e8215647668d97067244b40e986a510261444082850502da0bc424b8165257e1a7418a871f0ee64c2c2f784511b2103ee12d8b1d04b6192c032865f0f8a1d043e18499049603ec3918ace8933192c32f87c50f4e263414dcb010a1a2bc212dc64b024a019432f87c5240e47d4081815f0672096c40693511199096e0e4864b024a019432f87c50e824d4450687af11a21434547417582ea162c0ba812500ca096c325865f0f8a481c8fa833902da3a1a0bac29b02ea45845894175824a0a6c32580650cbe1f149038865101a009c0ba429b82be049403283390c96019432f87c50f4e1f0c4e9898d013e123c14d87af094a2972247cac70a0e2b2219cc64b091e3b34025865f0f8a1e9c6cb85590e82481c8fa81d310261a9427584970932) (q (ReplayFast.packedGroup 6 0x1ce618487238d2236b2390c44508321efa38fd23f249e12f4229886b1d311c7601f806f23be0364853433380360cca36bc453224119b62eb866c80fb4b7403e46ad8a2225ea1cbc23703990b6616c8640846b08d41cb46a593621a5e34b8b1c8d3b0e241c787068d2f0424645466f93b217848774621851202e42f490ee8bdf2a74084893e88273b1420942d589220b522e4cb1716122bfa2cacc6506f2324a296cef5149113f68be8aac89a344dc58c4397a4a22f9a136c56b1379031606291f0805b006401683971fd9092e044826c8483041c00a41d181aa339a083c5c3020d064e21889dc820f16540c9852d020d064e12584fd0cb607440c987c50482242a0c9c56b0f323f440c8819309a228ca0e8c5590ad60d7c68481d089fb13f4590424b820e1654125852d8142499a125c5950ad6092c2608a1b08f620f42698b01232e2a7a125c1070a5a198c3e29207067e092c53c8dbd25c114b62ca856b1a6e2c8458085c90a59165615181cf0b2a17bc4c091be8bdf186c30f92a68b2b0a8c0e78d37237e1564590458b806636aa2afd02325d915760f782a28a5b282441e41078b86041c0b244fda32e2ada033c3f700cd07362b481cc89cf1a444b943738cf219d4292855308f6359c0ad847925750dae1f08924840b060410243658066084216ec50d19210a8e151829b05ba172c47942dd8b96288a083c5cb13d624cc0838a32854702644c3429f85460a7c14d42a38132236a14fc5cb124d095e30e87b1240e41a2120c65f232e34da0e8c9c7149e465c4ed4193832207640ee825681330b740e88561053e064c2fa8bab01320a8c322824106162612120cdfd1fde0164120880906e50d6e3578662865f2e4c287895c85430c2c15042dd83a2158414f81930bea2eac15186570c8a19dc14e8303203619dc32b829d1a3201640be8984853f074416e829f0546195c2c582da85bb032414fc1d1053e0a8c32b858b1db10a7e0e882a3130a158403282dd0b1a0a7c33d8657053a13f46c7820f251e0c9e6fd87e685bb0a8c4c280651bfa13f414fc6630f8a481c3e586b10abe14345788a231736314454842858e5e0cba0e8c0650d2e197c3e586b103a21262080c305053a043c09191b702010746286855c81330a8c4c28099110e3b6204cc1d1098202645b88a1b06b621fa04cc1d10546196c14286ad01310a1632d81d101320a8c0e884c10d220b8435086890aa6153c027845b024616541b588b713c61adc0a441d18cb626140e882a3055e0a7c2fa82851d1a1fe46fe8ed90bea090c18486450d2211dc2ad86d71b4e1cec3d284e701fa1d1c0ad87611fa606c41198a350e1a1ddc39082dd045d0a7e0e889850516038493341d1854619143378561053e0c240e885f504de09dc0c9809d0481074614f83090cb6074474686810c420d4a0e8c66f053e0a8c2b086450c420c2432b81d106a619e49338e5d00b237ec1c9836525b509066fe839304820d9474f429f93060a8c352866f0ac2163452882a30c421a4419391f1053e014c3fc86b70d3a030c296429f854604fc16785ee839b0a7c0e646d78c8a162431a868a8da337340ad442b827210aa337c6210cb619bc2718065143919be151866f0d5b0c24350466f854619bc352c6890d430b84411466f935a196c2f3866e8d3b47cc6fe83930e5e0d9427d466f86d61622310c2e10545120e1ee84828bdf2eb4493458b8bb2263a151c9cb19be0a8c322858b0bea17bc00a8dcd11ae188423b8c388c4318d40ad819325a234c4208874d063517be2c58ed90cea17d432291e90029162e14d864b1fb21476548850d153d0fb62808a9e820f192c08342a390c6005403289450c960a4c32f87c5240e260c34882a307da1444493889d20d219d490e8a8c87db0a8c00a89830d220194325865f0f8a481c32289290b160c1c2fa83ed11390a8e4c180650c96197c3e29207128a0a4c00a91330c8a143449386d720d219d4151893684a30944287851c8b7b176462545958d22153c95d81d08b272ba42358af0867b0a0419e458f9446140c520458b928e24e480989548abf310c9668c128abb31843128c628ab71a441f645558a22257a251c5f30945151e3a584648a57022404380bd26ad147649c850d126d146e1c4841a89db171c51044eb9462171c64444cb93de14044f944bb80ae24c2253ca170a06289a11ec23d148e28ec2618a30894b11d421e44a386ce16320f3c01d014502fe0f380be829f245c3ff8881107e22ec0a788f086cf0d9c751449b98ee14042868c4e892b26bc508425b84b6143c24a449987ea185224bc4970a1e141454a44979272140449d44958a0226a2247c4c51331120e1ec855288fb1cbc21e44518a02143c4ce444398361c72215ca7702f90fd66ca8c9086e74d1c13741e787ea0dcc6444117822e079a1b9c37306ee31721fac37506ee31021f6c6750d150efe2fe8cce87070d9c48085ae85df19d433d815b257a0bba1b4c1810e190d6e074834d88b6121a19cc08f04990aee79183bf05750cce0188396862f0c5c773432b8b2a164c8924317877a4472180d111268643b2179d147076e3bf2178cb03195a323c2628c3085df110495a4001807600e400042bd91560da215dc54709750aae3b283b10e910a3696c92dd0a99098e1a9834d26da0cca12dc99b0a0a31f2128c9390a22) (ReplayFast.packedGroup 6 0xad2022c1472232428c83f81810466057c29780451dce00fc06c81a50dfe4abc0b1d26d00dd011609c911f028e44640228f8b20fe05cc1198ddb1bba0ecc0b1842908f610d488d91cb224213e425a81a882c7051c88c83570272447c0228f8b20fe02040b98055046603946ed8ddd014e442413882611c7a472c86e91012242012c0d887d70ec6134434c4147808a3e2c851907f030205cc02a815f0466051c0b183458d6e3b9a0b1c52f1bb6377406c81a50dfe4abc0b190dd26b20f04884911f04e20d120b1c59f2211051e0228f8b214641fc0c0815f046614bc88e80dd034a1bfc38192af0f02051c773831726b203d486e84bb2211051e88e8447214608cc297815f01ba04e488f83b9028d03d620b842d09ea11ca022c04520fd034e2899108808b428c0228ee70072034c046823302be14bc07287a102f21bfc37e8683255e49bc94f887901260ebc20b831701ea0d342a740f58466150c890812f207203d474c4045a146011488e82330d8e04e488f815f0a5e0ee4223814782c6060c18e84b902361bea022c0452232039409c83db0256051a022c0450d8f035485140458466011488f86c7207204e41b7815f0a5e3b9c851831d0dfe4abc93688788d8f0114097911e808b011481c83a5874a41fc119852f079a21e435f87010d371e8485143a582563b9a022c4b9046613042d3815f074a1d9c02243a582be08cc2978701063a428a022c357076601142979199074a447405b90a31a0a090c14391088b9321e40698d0a820b04142e4467d81ee230a1e7c03f01b2060c89583cf1aaa1ae419586d30ede23e488b83111c4e41fa2f5c3f92211046e927923f074a004408d453d81ba03941048417085a446c22284730efa4abc9ac853c8bbf03743be92af10f24d647c5853da1ba4a6488443ad9dce4abc43c80751f160eb4586453b996e0ad2296c0e5082e108c1048f8a875b4c0c43340e99dce10cc7c58425223614b41e19123089a0d740748b77075903a677380d30072105c3b1929f01d2024a145c0e5051644220a3c7f9028d14b647488788a2f1814892434188460d0227ec42316c6311218fc4b9063d13d6222911a89a303d40b144398972058e095903881d3058c83f40e581ca13448518f8b1dce10e437f80e90f4241fa074c0e90a7e447221cc439255e21e2268c0e12211124e1dc911e887303a418b80e581ca442220ad32503061016099903881d303a488443bb8e3e04bc81c4389888e036c239877d250a4abc36c43699aa6354434543518e7a362c25042338466125412180270466406429684d10daa2ed42838ba682ab07543e281550f9d0d2e182829d0c2647ac186822720690cf634e84652456073218dcbc523b21ca2187ca0b16e509d613a853f0a763a8213ac7d50a7a1b92127c30f0ffd08ce27e849510963b620efc1d50f621ee40aac727240e1d541269069055a0cdc19d8299030a080c28381fa823f0cfc3a787b1199103ee329866a813718d442585f50136158c9688587071603ec94c8959063503ee33e80fb0ff6496207dc6750c6a18b438480c1084a347c3b28461077616a42ef87768183056c46592250821026e2fa809b0182093c2c18259101a1102060c6770136351c33e86750c7218d43168637082e17d4121874b07160e2407d870d0e761d1406082770e223f4c02184251cf61e6c3b28777031a0cf2060c2530635026e31a8d7f0cfa19d442585f50486026c13a8df7080a03f42198d3302b63f4c3a387610e762a8c1b4830d046606c41a58e450bd609f427a409b8cfa17d42c18fed0182026c1398d3f0882116407480ce813719f442592990bea030404d8809023e0d3c2c1843902aa077c18d86390c5a19dc4ac84151caa177400a860716b639120efd32d001a1dda0aad2990a2e160c40c85fb063638646d28e1102aa383400683570762193c6ec876b06a1047e2c1843925322064249869b03be1b1c70c8da511f638446ec859701ba047a1b4c3690e55124e33a849290134a6440640c19096202494c80c1101b100c18d40c1a532030433a89a4818303042a98d2d063520262c184170bea110496e84030eee1c443a4870d0e8e1154022827d0fa21caa403c237013d1ffe6f3810317524bb23fbc6751b591fbe8c784bd20b11f4e06c92b08e9719142c6867b0c811cbe72a8e7c8a4b1d2c9a6436589ca1492073c0e713890bbe02d81ec81cf039c58d8fc314c9039e5268b1b155d00c600f80c3082219d433b82ef06ca039c00f80c30c6a18b401880330fde3f4c39785b305561d241da87d28fdf007c061831a8fa70ecc38487d30ee1039e00f80c30066084433a867701ce0bbe96992c91bf6124c0ad40e78c6a18b43bb85b30bbd030e33b895900f6030c073921705dd146e32d851b01311f9e03286188fc306642d2466d8ca619b23efc5c103fe326c809478f867e49c212bc5a304ae1852059c6570ac2158c9a6838f0b5e1e3c059478583ba091c39487330f0a41a430f88068f9b21a404c46d583aa2f1436a8c5080030ef400047c395d24b845c84001800201ba3dec6f705fd1ebe06c80748f570214226928a8d3f108c1d886c90eba4a141ab854506fe164434f479d8a8a16dc1bf426d84da207c56c81d515010dae1b592548f272a5c78e8af8887b021c045843c8ee7174c966475f8be636123a6c32d02b5))))) (q (q (q (ReplayFast.packedGroup 6 0x22e851812b085244740228fe920fe02040c0816102ae029409c8167011603940678199222e09ec884825303ce08ea052c0451fd2428c83f81610302020409c8167025610a488e80a5011603949b38177060a055c0678199222e48ac13d4157888e037429f8b46827304ac214911d014a44641d884472146037420b912102ae061c29c81a508e6057c3be85df250a04e47734167825610a488e90a301ba01140b38fe88257428c0228fe90256447406e81fb02cf117c0b3421b834a08260b0907e83f701140fd8ee7073a072453b41fb82564474851853f02564474052911923be1afc38081fb2146037404580e50236033a0fdd0a30256447406e80451fd2059e89081870a720ac40abc0a522321bfc95791df1dce4a148908139824e0ad2095d0a3025e007a056c3b1088e02a674c84bd0dde1dac67540a5808a3fa40528f8b0152086c00040a98412007a052c0e5085a397402c8228803f04e47c581fb009a007c890911f008a3fa407284b50152029420b8429085a447488c82b52622461a054c01f2242447c25a86d703f601147f4907f01e204e47c5815f025644642168167223a0ee429a8c1f0a320f84272912317760cac2d6854d1941007e00f81391f1610b488c8429223a105c88f80451fd2461c3ae877d02ad007e22f80451fd241fc07881391f16447c0728ca52232099405480a714ee057c00f8ee7165e082c20686dd015a13946584265808a3fa4652911908be41fc09c8f8b223e099400f804d081a3b9c27283cd1246428a132c1391f160394114c0a5008a07220c6c75d0efa226209cd0a3045244840228fe902d6000488f8139032e0632114c1fb008a3fa488f80d5030e05ac29b8001034a059c37f9119250a1f5a10dc16b214507ee022814883a723a40374001808a3fa4000801181e241fa000d11d0002447c1dc80111dce1eb4085c24305150046000911f0216022c0728011096a12e4890903908be065c0674011a23a042c008836303a6105c029839307c211b48918045011a184489291091776166c1fc84e71b12267a0e9d11d0002447c06b80451fd2010404986cf0f02055e44c90a28217000488f8011223a035c0228fe90082039488d841d01261b24370810d02163b9c0ab83af0ff1055e0228fe90082447488f911b083a035c04986cf0f02111423984c324a5042e1e885c88003042c773911d01ae01147f48041011a000435c86bb0da648cc08690a3008a3fa428087c920fd042e008911d008a3fa402983df214604cc81c810b22360d8c0ab818304ca07ea0abc08b223a035c29c912108be41fc23680451fd20104072809302ae225488b410b8306107429f81fa802344740228fe9008244646138c451dce1b243708011078a447c11484b10219004688e9119188a1b243708c271dce01147f480410436447c00884a90452042c62286c90eba4a14362842300fe0d5c15a854506fe1a5432681d30b6e0a5c6e84229808a3fa407784048023311436486e101ae01041a080110219086e62286c90dc2035c2578b2f00220d02104c425025e428a102c0451fd2338c373929f08422cc20f9c417084a10a410491191f161b2c380907f008a3fa407887a109fe08120a3cce3207104be0228fe920fe03c40b08181025e3b9c01d80d903e61bfc37e92af24be01bc0ac814724d907ce0978ee701b201147f4907f0302058422c80e5034a14bc24283af09fe248a097d07f08b2011407283e517f61214890812f1f1601340f980a4841301147f484170852081e5988f8a831b03943c5416786c6014c1ed8e90828f13942934139808a13040a1412f808a3fa4020807f08a614bc078818d02ce428c06a87a11a0a2d1c37e824324be056436d84e505d608a410d8207220104ae3eb87f5165d049e25a84bd080a447a08dc0451fd2065c81c90a320fe058418e40f7a3be4c3439040e9807e0b8a022c04502363e2c074867d207103a6093823301d2447c07b9119076612e460f847b223a14ec83f412781ca01141048f8b023703a488f82330a5e046c81c84b9214641fc53a87a0823703a488f80f7074a446207bc11b223a03a488f86b71dce0f04074811b223a1adc77380450f763e2c02e911f10f21ae491f811301ee40e483f84b90f05046e074911f008a039422383b9024e1df43bc92af0272446c0978f8b10f23b9c0959039214612e40c1811a825f10b4104412781d2447c1dc82330a5e051c77381271f1621e435f8701025d051e07484670466286c2f5413981d2447c1dc8045046614bc94292af232a10e47738879214614f47c5412f8d3641fa093c0450f764474072820901d2447c119852f01b60f4407a40e981ca08cc02281391dce14bc6ee81a901d2447418b844701b6051c88c8127082e0e2423985910efa4abc1d6887926b23e2c86e8fdd086e160c1348e890bc9049e0a3911901b60114119852f01ca35f48048f8b06c621e488d86c3083a049a074c1a90466011409c8543214644841389119025e137c81c84bd01d22942138c2332146150c89081391dce03641db803f00de0eec35c41a989ba08ca0a3c045046614bc29691df261a1efa022c2330a5e057c851907f0302051c88c8045223a03740d286ff255e477c77381a90272447a0d4c233028e4464022911d214641fc0c0852f02be03740d286ff255e477c77392850872) (ReplayFast.packedGroup 6 0x61c0729109002249bc37f8ede802301147f480ef1d320002007c001030e007c88d80451fd2003c88c80490022016405283af07ca3b9c06c806f255e1eaa052c0590022003c0008187003e446c0228fe901e21eac052926f0151029600880451fd2003c88c80490002061c00f911b01e21eac94292af00de02948ca40a9a4da04cc093814680b3447c02c8787008a3fa4000800f223212bc29b84b50766135a02cc00f2232000492787d68023004402c80a59dce022e093800080b3003c88c8001015e007c88d844f1aaa16446a08516802302bc0228fe9001e4464024801f22360044773926d03a5004600f911b001e44641ac8001008a3fa400883af07ca08fc88f4011802240e40079119183e0ecc026c133223d004600f911b001e44640228fe90002338c0088ee7040a3e2c4ac80451fd203bc00f911b089e0ebc0544011a3ca1afc05780451fd2003c88c804900d2058a007c6b720fe3b9c06c80451fd2003c00f911b0002061c27987c90da61bec0d183351a2e4422007c0451fd2057c0b587bb1f15000600f911b089a022c000800f09264472007c08b223e00041e08ee7001e1adc88c400f8116447c1d98001801e44940089117030a022c88f9121003e446c04280451fd203940268ee70076036417180c70d761afc13d929f0e0244243d1800102363e2c2a0907f04a644740b0820b134e4462026c00f224a004488b808b2242011407280a5009a09ec02c87a2814b4484045804501ba035488e8f8b2212021c0908059832e050a026c00f224a004488b808b223e01147f48209030a007c88d8085264a4a7c3b786fb00023e2c945875d168e2e542979109223a23241cf83db2246013488c4001830a01147f4816b000230b40d1824322120cd4143400f801e3e2c0228fe901aa004488b8283030a007c88d8085264a4a7c0858c2c801f003c88c808b224203946ed8ddd00b20ebc249911d08b6269c3dd84330149016600891170506061400f911b010a01147f480591dce00ec06c80c7a43e0b8a02cc00f2232004488b82830116447c89080e51bb6377402c911d08b6269c3dd843307b60296185819d2396121202cc185003e446c04280e501ba15043278b470f02057c07a8d7c801f007c88d80850116447c0089117030a0a0c02c8ee7008a3fa400780a51f16035420f8e5f264902961d78958801f007c88d80850116447c0089117030a0a0c02c8ee7001e037406a911d1f1644241cf9123009a1d64927875a809b007c88d8359008a3fa4257804907020df42b6841709764372007c01f223602140c2828300b23b9c1ac80451fd212bc024928b264a1b843ae929706fa105c20f8f8b009a0e7453b815f04862cbc884800f1c7a08bc8804059879a036490f80e88023022c0228149008a3fa4045911f014a44642579121003e446c02c912507423e2c20f8011040501660228fe9014a446402491210332039402c845b0b4a440400f911b04fa4424289808720fe3e2c20f87d0814b01641a2808b223e0f0406c80451fd200ec890805905c61aec94f80a51f1605ac04882431a564422052c08701a50166045911f2242007c88d80451fd2039488e800101ba15047c580870afa44940528ee7007603dc1e882e322321ae436180590e361e0488480f5014e38f425d8243220243740d8822e814b022c88f911d003e446c0228fe9014a446420c818d018d029688e80e5224200047c580870afa4494308912307c20292063c419230d0296000811c8117448404580a5018e000408e8316818f448404580e5018d04764ac8f8a814b448404580451fd20394052811d1dce00ec06c806f0d764a7c094845b0a86121420b8433040d04a60228fe922420474773803b01b201bc35c86d3247e007c88d844d010a00047c5812b207203bc0c181190ede04a40cc907f222e0c6436d412ba24200047c580451fd20474773803b01b201bc35c81970252060483f4129810e007c88d844d06ba493c1d3808501ca1dbc06784630a2d0476052808b01ca1fe2000c0451fd205ac00040f181aa03640948f8a814b0394052845b0116047424540a5803e446c226835d0116446408e80a50d7603c41d38085223a1c7406e8ee7082a164430282d12249047688c801f223611340228fe90a5e150c88e80dd083203dc2398ee70ef61dfc94f870116623e2c08e815f02660c7481c40f18116007c88d835d089a1d8c942877d014a14bc2a1911d01ba106423940a5a706007c88d80e5014a447422d8485082e0d9420040a5a7060292045c0f1011601147f480f1223201241d7801f22360d74226852f0a86447406e841901ee11cc773877d07d24a143ae879d224503c61d7801f22360d7422680451fd203941eb83df07ba4474773912301ba00ec0378021075a1ae437a924f247e0e9c195857d222e061477d91010f46065c83f903901e2058436d912b0e7e0462045c3af003e446c2268085008a3fa407291190116116c1f283e31dce448c01080cf032e41fc81c8161079d022e88c801f2236447404583e91dce477c35c8757014b0d9415b408ba232448c83f8021003e446c88e80dd008a3fa4024835d089a021407280f102c200047c586110116442489290dd0afa07f488b875919ee1a5488081ad04a608ea045c0e525ee442200fc08b1f16428c0228fe902d6000400f81f3025d)) (q (ReplayFast.packedGroup 6 0x15640b18065030e31c4324865f003e46fc3e2836f039e1e9c2fc418780ca2a4c8cb8cdc8303114441241638192058c32484c7046601944c28c910cbe1f140c08c8b1466172c0b241818f4e1be472a83f7251a27c20b3ca090029058e4d1850f18e105861548b20824334e40904157a0b62c820a4c65316cd051e29986e48287187409cc0170cbd04be032865e80271704009412b8e661f1c153861d23a104a61b58baa81af035c7154127860a277a074c3cd01d104762b4886c8237062493940d99146036208cc6450945043e1a384d4821b159c1c140718d1201c2066c0cd06a5042e322854681f704dc81440f7a4920a1207ac68d009f377c26f90511d3a153c22183e71772013c00d8d0081e30b9c26f85a681cb19d40188f2e813719e404d40d981ba28a2069c84b013103468288232818f089c02340b5a68a33fa057c1d5182e41a2054c1dd044a183c38940a79cb21852052cd0d01170edc727406f81ae13f2036c677060a3a24013405d8bae03ea02cc4db046501565b48232809b00ac00c921903d9012e75c8588808f22c47be40459a22293c55881d5163900fe6f08d671f0d00ee2f986750c8a212c0138477002a0a7463d8612803f019471b40138bfa0b32002c28903de011c025801f008a004c8cb90e305d20abc31083af21de19bc2dc803b0aee439c71c83c70b321e7c1f0864908961c6476e89d10756036c11087690ed60a0491386c3000900ee8cb803f0c3619242b8879f0f321c643d88e4d0c3200ec026403f8cbe168c71687cb007e00ec38b804d844a2742025c01f008a004c0238731009607bc00f80470512297487684c714bd012e0238013008a007c0f784c106be186c71c82890e62297425890e302763f8a024c52f0465011e6888012807f197c3e2879921c615dc01d8edd027a04c487684b9206500ee2c8844b01b63552009c1ef0512004c84e801f008a0124009826d06761d3c3a887c70cbe1874324803b095a1e4a01dd20705522c1a009c04d0bd20ebc2f085910092011400f81ef0512011c025805d05d2015476e803b05c61ae435d924f24461c1401f9033058a04b416090db1fc6439413f820d00260e0487383d90dd643aa01fc3af05c61ae491f88f4807700fc01d90e71fc60f6409690eb063e40ca02ac26d00aa076c4e181e113a901561d7805d0b22130402a8141058a0b0402c80d905c603ac35d86bf1fce442c3828701030a01b488783d90d7a443202cce931dca3bfc0d7818504fe0834385870f0e0a1c0402c8f0500db1a5c5ca4059875e0f6435e8f0080ab016406880dd01aa03640d08f051cfe064402a847b014d01661d7805d025a164402c806d1d523c342d088f509723b9437686ef035e489c3b587d9041901b62c882e301d61ae491f806d0b4223d4826406d91ea40da02cc3af00ba04b42c880591d52060c4764059875e0b8c35c83af249e164402c405d8b2207bc8718efd007a036417180eb0d72000492785a122a601660528d48809713040f782af0c960ba432f90e302923bf43e587cf04da040c01e80d905c61ac43aa84f1255e0cdc42781850b460f2c30c4047809a17a41d785e10b2207bc14483e107ce012c17482af008d012e87191472296012c05a854506ae3e6c3b18b6514ed011e02685e907c201240f78289026e04c402390331f92410c2578792808f0a2402685e9026e0f9c1f085e10b2201240f780590d9a1bbc3b5804721ce151487540478d9a1b9c91980ef0092011c02e40599fea3fe46ad8544809b0124022801f03de0a24877915105d20abc02c804d0116412c037813700da3ffa037c1ef22a2022c82590ef03b63c2c06c82af03de43bc1e0806f0d7248fc47180a5898e1e4a045c2c502622072036c1db01de1b34373923300bb12b402e404d855e45440f790ef0982270c4ea81e1009a3c2c09b81311ffe412c07786cd0dce48cc51c84c700bb05b4086404d855e454403480d9009a01b40a0904b0d72040c0c1923f11c6046432482991a0d016614480452169013615782c50582444c838915a80930114144804922a245340d485e88093007c02286630f9e1d54026826d06760a2417482af009217a48b7813b026a04f47ff904b1e161b3406c926f0dfe1f540b6853f063901261d786630f9e1d5419d8201030a1f2c35887c50e4e1f5430a853f08960a0c02c8db901ba012202cc0dd107201260248d4c809b07bc1448621035243b2022c01f0172005c17482890b8617441c281ef21c613748a6888f0f25007e00f8cd30b8e295a00fc28903de039c310866f0466334c55c828921c60ba415783af0b22007c5028add067e011438987b12446089430c86b901b6477c6879006803f007c52b4049968e1e042888472803f1374876852f055e0ebc2c8801f0a1e13643c4922715fe011619f87850e261bc4110401f8a5e01143c28083003d011626e90ed1b8a370c429894b15fe140428684ad09562c3c5778fe321ce0f1c1b6805d021e17ec3f18034803f0cfc3c787850e261d3c3d8827d044a0cec19b861901b606142258b468023062c77d400f8042021c0448e6f00c220fa000d0a3002240e4000800f223a007c18b83b90099007e00f911b06ba4abc942800f223a03740228fe90662022c6878ee68003003c000911d0a7203740c380451fd21bfc10d4011801e000488e853901ba) (q (ReplayFast.packedGroup 6 0x175c61a412b8cae3b4450a81d50cee0a742b086450b6a04ac2c3934d0d0219b45e38c0306961ab2095c657004216d450a828903aa438c6c5815d0b5d01be57481991856005c32b8ed1142a06941448a8b1792095c0ea90e3025609d42c187290ea21ecc8a3824d02a61864225806e8333196c32b8ed1033106961449150834727048bf41a18526147a0cbc04f0bc105ce2fa809b0da105160ea8338818b19b434091fe81772824553405d9caa2a9a02cc0c5197e016402e8c2118fa02ec65a85dd046605141924059818a32fc02e8059184104be09780c5197e195402e8c210bba051e8e98232818b2c4412d80c5028e005c5b58c7d10823a5a062c0c5218a2aa20a3c0c515523ecc32f87c5240e1c9c15692e102062ecc1829048818b31f40cb832480bb290402e8cbf0baa031465a92d516210316520805d197e17540b986630f8a481c0628147039e3b245884147818a290402e8cbf0baa05cc33187c5240e026458890130345031602e8cbf018a32e452085d502e6198c3e586b125361852062cb6b0cae1644520805d197e17540b986630f8a481c0a382e1018a2c4404c8c7d0a1e26a44258aa91da206820a3cbe91622290402e8cbf0baa05cc33187cf0eaa1f2c38b87c5240e0cec19b8185028e073c0ea809903472aa463e81979096143c4d4414784424b840dc827f064208b410640c5839e290402e8cbf0baa05cc33187c5240e2c449708bb31bda0c8c062405d80ba137c119405d832e051c346805d025d051e52081970ba605cc0a3916f0bae04be0978cb4828f32cc2378a410ba6013c5f481731a724d1468b8529028e469a0d0cc511765067e1828e88832f32e41d18c9c82e731f42628c9c825f31f405dc0bb197e2c442e58a4081772c4405d8a4103ba05cc11984b116d2112465c40bb98420ddc2e2812f039e078c554825b18a617dc2e28643061606ac27782270a0e32cc3468e8907fa32f46a380bb073504be32182ed025d05ce3218bd5025f2ecc119825b064a1a341fe40d39b8609146f940859de2165c79e40838ebe0262040c0a11b1101fe5908aef12962c3c56683fb14c9006e03f801b00ca246c0408d9680ff246c00d806500fe02063d487c7010101fe00d812f066a0054042807f0106241c2f8861b0c3e04e43e287cf0e4e481c3aa824910862154154833b054e05b40e780d3100104be00d8173025e006c32488e682e722340b98197060e006c0838907033e1a4447e8509117a212c2858800833f206490d41978036041c3e28741032e20e4415819f0132209c41988c50a1e140441687e5007620da0cfc7c5240e073c764882682e722340b987c4832f1f143938db882e71d0442a88c511060c8c469850f0c262002040c01f0cc5006e00d88010a1e234a00dc92104660204042808300360c2c40c8e8902e6097c84388190c861a340f881971bc2359c2a584db033d065e321868d103207c41858e8904be0204041889f032e148c2f69021010602040cf8b6909b6181c844908b09720fd428688ac833f495c30641978d1a153c2a884db24ad05ce3e0830b10323a2412a808100fe3dba00dc8190c1a006c0cf81a109024a3a00dc1a1033e136c7448e9d0d1a136c2a7830516d2068c0b98a771b8e006c0a081970bd9068e489808100fe020c7b6891f04721bcc7b585971ee906865af819f90aa137c0d0868d0c86067c0d181a5035a0ff448341ad80fe020c45988a71062224c1bb85c522d50696040807f082e14341c88833118e225c0f1837520f624347b841a38d1a36b402e89130346143446083a3112d068e03f8083106222e412487252149067e26f81a11d121834421819f010a01fc439886f10ee14342628871084e10d47de41a18d1a01fc04183051086067c439886f0342194c02e866b10f616d41bb916a833f01fc041819e83430c1443788770746244a0cfc743118906762b5865b000906662b58004832319dc3a6418da66e09da0c5c0350dee4b7a0c4c411242601ea0c3d31706a5025634f809482c706ec6ba404f85ce013a061c7452452030a086c50f1369013e347804f046503ce2be834e803f007c648823302c6019400f810d18e2192432f87c50f4e03243c68683108e062c66e8a93232e03ca00fc10d003e08cc0b184d3098e307c23d81870be60e2c37c8609241a102469d8523019d061e07984c700ca32bc25684ab1b063372086c10d01e604942638cdd029b172c519410d82c6019404c81cf19ba2aac4e5810d024a131c32492a5180d0496638850d189104361828101853a05e48f5825923dd007e260823302c6019400f81891f661e540c3865f0f8a1f2c90387a70d620494080847b183234ec20380a1021a24442638c74821b0e2c37c845f23ba3a0485c41018f2a13043558a130132198432281cf25c20a9c1568291095a30dc5cf83ff0cee0c14080849b00b6053432b85d9021a1282092c065002a28245098099033e04943304189864a007c064850100ca0624497865e8313062428082330f8a1e9c079818b8df239541fb8c8d07ea49fa0c4c5030a02058c11980650cb60bc46368c3f0c92212c5048a2f1642197c54d815517bd007e0b1823300ca196c00f82f11642465c0c385010a062a6c61f85f7014211ec2038d3a830f32642638c78803f019400f84ab0a023ecc71b401f803e19842e584a6803f) (ReplayFast.packedGroup 6 0x7410781bd064e028c220843f08b2011a05ec6770c8a158432b829d0c82127c2f9858d071e042c1078327036a36dc964932d0949024e32b80710cee19142b0829d0c820c1401d82a5236e0bbc08c402980f6008c03880ab0f8a481c04c81cf055a040c9a882508003196c000802881070b84768407b8cae158404980710816191414e808308ca01ec425825a810707a41cb407b80f6008c04c93290cae158404980710816191414e81e908ca073c05587c5240e26b4181880f02f901ee17e8071803e01ec0af800f004602ac3e787550f961ac43e29207002e01c49708233017a020c0ea8a15140e14bc19d8619066e0374234831306220102057c4e51845020e03d808310960fb403d80831096003c01180ab0f8a01c490392e1039e02f414480af100a28dc5d740bda40e0c242af40af810617cc2b0802301561f14903807125c2073c2c6869d00f6212c1c786450cae48ac0e68465155101c6041807b109629e404185f30ac201c40e7858d071e008c03d884b0c8a195c0ea880b067a132a038c02300f6020c42580ab002e01c40578a7280e302ac3e29207055a040c0378070815f08cc20b87cb0e2e27bc0aa82251706052c39c40838106008c05587c5240e02640e792e11735020e01180ab0f8a481c04c81cf25c2003c2868b8f08d62bd44f6407b804602ac3e2920700f602640e792e1065e14342aa407b801e032401180ab0f8a020c00785f30ac2073c2c680af240e0e3c03d851b0179026e04d82fa817b17cc2b081cf0b1a1a741c78645174e266c282865701561f143a0920725da05b40b491311b3a0c3411381cd006a11947d98e8702464bc45eb407b839e191404380bd10ea20443f8807b25da07540b8883504661c448f4852a815f143c40180ab001e005c28780c50a0202bc283850f0f9e1d540b7893312fa0cdc19d8af506260c44357847108960102057c5f30ac2020c0e7858d071e191400b8023052a02bc34e80ab0f8a1d0407680d7030102be33a814b0136125c057892a81db17cc2b08083039e163434e823300460a541c7800f0c8a02ac3e2874105f6035c24b8977241224aa06bc65708ca083c0e68227192a0c3430b40c58be6158404181cf0b1a0dbc00b850f12c2124455a84b28107008c05587c5240e4b8455a82ac801f035c06285610106003c72a802301da0a748f780230ac2020c0078e55018a03b4170830512ad03b605587c5240e073c17092e1170614345c040d781ae008a062c023018a035e11984dd0cae17d4094824301561f1490385610106073c1568103054e0a4497085d9075e005c00f80d7010e102c4248afc81af195c2b0808303d2024c72a864508ca07244d640c5803e0cd42ec8017051208cc26e916e811f299c5e28ace804708cc14d8023061a023c2f980c4811f19d404740c58c8a02ac3e787551602143c19b894d08ee2b7a011c29b0046212c0b2402380460a748bc81648047299c72a8023011e19d42f984170a5e191405587cf0eaa1f143938b010a1e2c8491589db02ca2b3c57a847704562f141448adf0492075c89c833b06262ba42388ce6811f023c58040ab8272192458581390c9202ac00b8663019204e432386491956395409240ab9952172c51e409383d635fc04c408f8a0204ba03fc40b108901f619d8337049a06140e84071a5c20ab4081850d00e2379c5cd4071a5c227e4153861d02724b845c692e102aa29e2037c30902ed01760e7805d0e52163c02c8f8d0a06089c6318ded0daa2e6a02ec7330f8e050c153401b803623ba020c01b168d009600d82c68023006c327400f801e00442ec856100fa15fa008c5d90049003e2ec8657028e0e1c0078021071a1c1c32b86450ac2176408e8465002e0172007c5d91caa158432286571c6a01bc08e86b3002203142de8bab03ee4b441c3868904ba003c35a87070eda03e4038849f1f824014055841300fe3c642f740118bb20104008845d0f6d00462b085d90d66003408e804107e60fbc2ec800d1e360f5c2c291890022460c230872e8023036c22385d9075e1644922835d0ec61d9c9429383253e4794047829d038e0b248a0917700224252047c5d91c6a158432286571b1e024c35a8367010e13947d884010426023c06b4093855e03b407f905724ba4252037c0410bf6007c1ad40418bb215fa014c657002e3b4414480290bb24542014c657262601bc32b8ed1053a19dc6c780290132106c04982891dfa0f041de900e805301bc32b8ed105120a747708583228e0bcc1d883b3080604cc8b440018cae3b4414e93310bd20a2403780410bd2195c76880010b3a0a7404c85f3083604ac0448029017a132417f87f9116e0b3c09f412b8bd2000404c841b071e167428d8677053a195c998820f006a119409582d8822f0cdc08b412b865202642f9820f053a13a47e08683046611d411a8550808346c402040018bd204ac55c86571da207e42da8153061a295c0008add066e3bac3a883bd0e2a088a0a9c29d05e9024e32b83270ff101067048d8b001a05741794001851200040ea820f21c607d400682f280030a245fe80010b2216fc2f391508003000414e8cd70cae0b5c186804103aa295a020c3370e9e481c3a986b10e4e0abc123824d055a1bc40b880410e164a7c52b85d30ee61864238809280df01bc095cae71512195c768812b034a)))) (q (q (ReplayFast.packedGroup 6 0x190c2f483af0b6a0094017801919e6370c6eb933901d634a4073864b0d72168c91192ea80c70064322864300c5009600c86450c860094031c5e113b23882012c0d70b2200bc00c86870d0a388470b8cf30b42036c71283bd012a032c69280d304de36347038063058a382c6b18283031e00940a880bb1c1d034e00c802f01ae388470b80951b86191402240cb8032388470b80951b860ef432286870cfe190c342808d04ee001407382a3082e236406981871b19025600c86450c86032c47b816303de383c01b8d250486025206bc01919e600bc70b83d300da16d42c883ef07e600ac06d80190196370c10f87750d764a7c06b8d25007a35a405d40d78d7e1c0400c813b026a35146d18d63166205ac236831c8197017c47b40bb915e384a017c02f0b6a191431386230c864b74039c5a913b1014e2f48e20805f00bc00c805307c63882029d331014900be01780191b86006467980bb0032014c1ec8e2080a7014c05d801907e2383c01e83af0b2200641ab80730432375c2d08e2508aa0e9c3b586c305c6368a039c03d075e164400c80730d72493c91183a7019611546eb85a11c4901ce1d78072819b006470d40cb835e4ba205dc6450c8602ec2f48e6a8177006467980b3878201b2016c6870c563c5400c824b0c523cd432286430d0a00b46c0829f029d014e00c8e210c8a190c2f0402f805e014a045c6270c46190c2d789d88107006410e8cf280a7020c0458052816300646a2408b8b6a06a41f840838106022c052c0191c41022e02986450c860f8c2f0808b022a00ac0a086450fda07bc84b80190c4e188c31586870cfe190c3428fc71ae21b8c2d9818d037a49e422e80e3091237942be82df2669022e0158019011604b46b1408b803235143218645005617842c8805307c6050432287ed0032022c70780191c360b14157864503de090c00c8da31bae03a435c86bb24464a7c3788c2d1be64ca4692408b80321a1c33f864305d243841a74083803233ca029c06d26620292017c05f00321914343868503de162c6ab839908660632015ce070033014c01586450c8617a401580b30162022c00c8d0d0f6a21f44ac8083024200ba058c6270c4602ec05885ae817702cc045802b0c8a190c2f28d0d12b21ed46a0802e8167022c015806d0c8a190c05985e5001634343fd8e4f076639ac09e8e32816702c4793408b811600ac03686450c860ef41e185e91cc5022e034802b00da1914343867f0c861a14998808b072210cc20b80b300a638cc1e08e6b09c6150c297813b1ce236ec6d88368811701a405d808a814b029405dc3b5078633f2059cd350786336a058c02b2661014e01586450c8602e2017c06d0c8a1a147318d0d0762393c1c88333005e014c23e402b8162006600c80890056021c6768e6e816308cc05980b10cfe190c26e88910175006e6b98db51cb637a471f8d4f0566037413f8447003502c6058828e8193154c11940c58c8a190c082823d110a07745058ca6816702c4119828f09ba1914343867f10be282406684791bca1574087852300f6499c4d640b18fba08ca051c5fd19a102161df8cca80db01b461780b30146021433980850ca6304c06485b501662d0c6158ae9142a08cc0518085016204244be80c7164a08c47b48bc8816330ac57480b3168628540ee82330a5e16c43a787b101622f2419b833b22ca186418a80c4819308cc42d808480db02c403688150146021433a82331d120c2c40d406d979203245c88ae9142a170454580a3010a01b461980cb0c4a105c0ef40c995162ba450a86d51865031e33b819e8167034404240a395d202cc61585f30162028c5e0850d17c1028e344867b016630ac340921b1516028c0ea8a148147028c344867b016630ac340921b151630cc18d81a11721028e344867b016630ac340921b151617cc6028b43142a07540518511069625f205ec50300b102ce0598a8b01622f2405e811f067e1e3c3a787b106760cdc30c8283018b112c06c40bd8b8e2852059c5f7180a143460940b1809e0212051cc3315d22e4436a8a8a810b2ba461a8085103630d41198ae90a5e019461980a3002a2f2405587cb0f9e1ac43aa833b066e185430c86010bfe0362051c6910612028c5558c13039e140404c87f700b1028e5a180ab142a1f1490380a3039e075404c884b1515028e15687c30127040c9a84085905e30aa041c2e11c6501fe04d8691054222d405884bb02e500b6016847b087901ee13082a280e31fb415140578fb60212023c9d725c227da014c46b1c59008e2eb865310b5003e00a800181561f14903802300e2000404c81cf055a040c9a889848003195c03880290486020c00782890be6007c33b86450ac20a7432080010b1a146c1c78047039a015c24f8465068610f407b80870a863b5202bc29d01561f3c3aa839523d61ef4182830d022d011e03880290486195c02382a50475011e044800100e200a4121803b017a08ca000c00f00e200a412180b3000217cc33b86450ac2195c14e86410e7a362c8d88583094200ec051846500ae10fc20491ed0cae011c7be82bf064d00a6038807f00f6003c0118029016617cc32b8071003e19dc3228561053a190405587c50f4e481c00b82330126125c05e81cf0b06394c156861f0336028c2328057088210fc23f845907ee031c2f840a38cae) (q (ReplayFast.packedGroup 6 0xe487d80fb1e4900c61339162800f000c03685f505f6212c045926700fe025c04e8959000e00c49548393090e0aaa003c2e10311000e26e887f000e03c4504800300ca13ac669850d09d9000e26e887f0006001e1b982fa8007000c26e887f1412221c07891c70612001c12080710546162c02d8eef006a07040dd8033032a18b414680a31a8616ac66740338d2201d403192c2800f165466940038d222824443885f075e14bc121815f066a03340d386ff0dfa4a14957925f00ae01a40a587ad0fa61ebc03a82fb006e001c001803d00ee120c1cc80330b1608447c482670af101de1d783350196065c2c89245074e02dc03b90f900c63ed203bcd671d4e13942c5815920f5015e0af852f066a03340d386fd24be1bfc94284dd10fe169c443885f14120ebc3488057019201dc06582fb032e16449228f1f1ace226c2728ead02363b0a02bc3af0d221adc66084831e5649142c882170c0e015a066c4dd0b4e217c348852f02be0cd406680d30d6e120c76b40d380ee3b3a066c691075e090c0af814b0f5a01d40668f7b04ce42ba066c15f04860ebc3d684831f02099c85a40cb8486432c79287ad0fa63ee401e806321f501de09b807702622ee480590612196467c6668d93034d03263a48e5100ee2ee2062c4c500d902ee3488262816319dc11985f700e902b63f492ec8017002c23b40a980160ff2052c00b0595028600586c0812b002c353408b801609e2041c00b209d020600581f080f3002c32c4075801647a2039c00b241d018e005826a80bf002c3454053805e006c03685850b02068a017c01b005e08cc0058015061202642f9827908ee156c31b862d0c6a18e43a587a5032603f47c38a1f02b500be0e5801b00da00bc119809900ca134c33187c5240e005404d850f12660146516894c805f2d7400d80650132192c32f87c5240e00545808111013608ca00dc015003600bc32d80b9020e01365ba8045155500a62808058803708cc02680650d2200bc083806d16ea192c32f87c5240e00a462f801b11ca0202014c10716ea192c0328028809b00bc083806516ea0a4c32586a51a0d00be0838b1c805b1dcc036402b88ce00962e38019252100862e380a8803b0ddc036401b801615ca00cc1dd0c1d00360ec82248017006c03184c10032007432286270c4619fc321802b026e002c2a980210bc216cc062800d11fd008600e802b00c6130433f81370016154c3228643014a08f42e3830e8017006c00580630032007432286870cfe190c34283e71e4e27646bc88eb06d1006e00580630982007433f801b07ce032200dc019003a191431386230c8604c40398e328017007400586b70c8a190c99880b900da018c1d98e4e8017006403680630c8a190c9988f2700160ee47314019803a00ac0128131027a006400d83e707c200840178d731cb6392c73480ef01590086015801d027a04c400c802500360f9c33f854f0042190c69788891945006e00d8019003a00ac3428687026e04f4098867f06d239ac6bc84b71ce1006e2da801d00361914006808a8033007401586850d0e006c32281ef00a2355c09b8019031a04c406f9097001a0094311862b0afa0b7c03a401b8056007409e802d003631bc0108103004a00ac00e80190c8a1a1c33f86430d0a04c447f80e7110a09dc2a9847b02ee0e7200dc04d004200b44678103004a00ac00e80190c8a1a1c32186851b9e39ac1f383e11cb6392c073827701be04c46da8d73030603bc0568e690afa006c2d088dc809b006470d802d004a0084015801d00a60f6c0988c6f020623fc02684b91ad5014e01685b50206009401583eb003a19fc90580c5026223fa026c6450c8612bc2b68c88805f007409e805e805b00ac00e8019026e3512012c01d00321a1c342802d02ea0092016d31f0039009600e8959003a00ac09b813d00da0084343864302fa02c40128d9b1a3a373c0b5848f18dd009601086450c86039a010c02f08c600643438021009a00b44844021805e0084081805300ea02ac3e292070056007403c8131027a118c311862b0d0e19fc2be82df001a033c7899295053e48ec06680251152301a03ac01d00f200ac098813d00321a1c33f8643171623540794053804201b402980638056007400c813d1c35014e2668c6e804300ac00e86450d0e19fc3218685004201b409b85cf0bd20da2010c02b00a6018c017801d00321a1c33f8643026201e403a8021002e15f41a78b8a80eb018c01580531a9e0074343867f0d0a0da41f3855305b5018e015813d0039017e09b8d4e80a704dc00e402f846600ac00e867f027a153a012c4c718dd0076012802f0032191432180630b22017c00e8cf31be6375c99c8f3324461ae403a83af097e014a00ec05f0d0a00643438645004a02ec0f788a1003a09cc2c587ed00c6164401786431c2e33cc6eb9339010638842f483af012a383c45788df1c2602846bb81130ed635143618d0e812b16442238d5480bf00bc00c8645012a07bc0de93290486355c02f8e1719e6349470784230792236204ac063004a189c31185af0032370c0128dd719e600f401793391c2e190c05d80630b2219142da85e9012a0ebc1218d2901d605fc35c86bb249e488c35492eb03ca10ec1498a3119c21514375865109220d843cb40bb803233cc6e182191bad025603185910c8a) (ReplayFast.packedGroup 6 0xb54668400798c207fc5a7400380021ff43cc87b10d1a145430c4001805200d44258001006e005c00f86d5002900060198003005e0002001c6810006006a000c003060a000431d863d0c5e01e2000c007004e0c14001800100ae014c31f817905f247ac8f787e101c2037c96c800304ba000c036803b006e1a8c8784001800e009c33b800b060a000c000800f1d2a05e40378305114a12342d24001800e009c00183050c7e011c8f591ef1f82103c403848d000205e4004858c804f0c14001804d001e015c31f805123d622940bc4007804e000e4258039060a05e401e80030992027404b8007009a01240674007800e003c023818a807b00f405080b10d2501be182842e80db0c1431f91eb004e0974026860b10c100e62818501007100be280802e80d70ebc2394067879201b2032c3c300d9018e2e6806c80c30ecc036405f87a201b202ec3a300d9016e267806c80b3174c036405789f20162029c4fb00b101462048058809b148402c40498a460162023c49d00b1010e33a8058805300a4287802e807f280456d8bf11712283c5fa403187e200c201ac0350a1a00ba000c00119a500f60008c588077000429840398002310201bc00114ad00d60008c64806700045df402f8002324a014c0011371007e0008cd88037000404f8c7319a5005e0008ab8802b0004591400f89ee0162003caa500b100160518084800308cc00d800102ce001400d85f300020e2c0db808d1caa003c032801701561f143e587270d6200cc01b81d50499000600d8005000e17cc0008ce9183a119c33a800b002a02ac3e586b10fcd0006003800f003600142f9801f0002005401786910016022c184806f01f602ec6cf87708003001c007800500ca196c00085e7005200d404480872362471c8638061108900a60078005003617cc32d80010bce06fc303800700ca362c3e6863500160a248b9854900520fd201ac65b002e0194002800f000202ac3e586b10066006c2f385630f9e1d5438b87c5240e1c9c303806d000e057c20b852f0dd200d40e781bb055a040c0378289222608948b9859700d62acc03e8bf68067029c5904007800a003c00d801700ca001c3e280ab0cbe192c0e540078e4e481c019850f153e001c0b24033a40e1c9c20b8065128226dc17289f11caa2d2c0b280510cc631447c6895b02aa25941138ded02dd003e00d800500ca212c04d801501561f2c358800f13e2126428782e5136d003e00d80050136003a00dc0050036000400d803301561f2c35887c50f4e019416e83ff0a1a323201bcab705ca2aca00dc0050132073c032801b169e2aac578401b8036001433a801505f602640e78065002e00e401b801f130219743e28727240e3b244ad814514dd00de00d80050cea005417d8099039e019401b801f130234545558b328073006c0028675002a0bec04c81cf002e2b0c5908511255a25343e280370e4e023a00dc059003600e400a8003131500e60028001017a00ce63182e518c1006e02c80330036140c5484033935a001404c80150d220c2401f803900661604060805e80730c2453b8d89085604dc2d34033935a001404c801500ca1c24005858500661374384800b00da014c09d8d8914b20af2019c30900b63f5450d4031857601b200dc017000a026405580590a0619840aa805d17a5001e0ea82ad02e20932002c005003618ca002c0050036001c00180311985001e00d8b1d19a200140328007009a29ac5db4031803626fa002c65b000a00c400a80ab0f9e1d543e2920700362fcc58e8337015a0c343098bb68063006c4c34017809225e400d8a4f046600cc05587c5240e005c184800314d6276c05780590cea1c8c15181cf25c227b200bc033002e0c2c42580990202005c4258099039e00cc05587c5240e27b497089da802f00cc0008017013200dc04c81cf006602ac3e292070062011a01bc30500b62caa00bc2330066005c2648305053a00ec01b8e5507161be423d8ce9007a362c01c8524807b17cc2c6856509d100e602c829d0cee1cf41a881ed264e15ec83582f70a02181c16180a523ba28941fa87ee806f00cc000865b0bce00cc00b83050992049c85886e9264e33e200bc0330156057c3e787550f961ac400b8a0713f2186419d8615066e460422580dd030a0102019c01504661a4403289db00661e3415181cf155615d2019c06d005e173c0e78aab13d500c605587cb0d62005c3128a5480370904019850100b202ac3e287990036005c01b80390ade12c40188571039e0a7c185837106f614343d392071b020c2c1218b9b18c62bc414e82a923d60a6411b806702f500e6286801b01561f14903861f0ab22e64287898926a2040c0b04037803600cc01b850d18c500de00d801701561f143cc8033240e4a7499d84b125da2bc2019c14d1601006e01b80330482005c2b580390e6228cc287801a8073172c0194037909600c2019c241002e02ac3e2879916424a741b78157039e1e9c01885590bf20592018c19d020e02ac3e28799002e00c46888fd080632adc0ce8107002e02ac3e2833f0f3234440ab401b9f4a2532003cb1d15621b545274003861203c40018007109600c405f801b0d4201ec0bc4031800e000c42583910d2203c429782430612057c19a80b90bd2432c72881a700ea1bf494f80311b123ee406a80910086))) (q (ReplayFast.packedGroup 6 0x400680151e0e021c0028f36801b00cc000c009000200340038051001e08cc00980910fd5004e00b800d000e014400480131565005e0008017001a00240574013801a000c0148001000e0144004901318c21cd4358802c8003003400b8233000e014400485f30036013400e800101120154009401d801a001c028800913e1004e1198007008e456403080b322aa004c77f401b801a001c0288009109627c2006c01d000e00a4023801b001a002c11985010a1a0214233801f008616d4001800b1dd6008c30c830d25da0aa415681df052245e44dd8011172d007e00380470466021423385b502064d4477580170115006e001801b005100760038047000600a4119802b0109006e0568c8a802b00fc0504013807e482a008c03f01010036319803f0466001c02380030052154c233801b03ba001c2da80aa801700a401f80070b6a00ec008806d0012003400e804f002602a40054013800e00ec036800d003a013c004850f00e1003601f80030076077400385b5002201b40048bd50aee1e7c39b800d009e00dc0548e4700e10036001803b0022001c2da81dd0aee1e7c39b801303ba01b452182ad020604246f3800c802700fc01d80070b6a000c0ee85770f3e1cdc3968bd50022105c036804d03de0ab40848013007202a402b4013800e01b41268097213a016c6724011807601b4009801d000600a40ee8015002201bc2878067000e16d42bb879f0e6e024c1564013800e01b4004804f003d003e00b800e80231434036400f80fa0392006c01700e5002600780170012256c0048029001e004c4db4009807e00340148017001200cc2c8830b042e00440ff80c324350046006884b002e272a004c017005200240588b74801b00a4006800303aa01340038031004d00360068941001f143c013400d802e00fc0148009000600340078a6f007a0ae453c8c730a39003e0148003000e01340ea87df00622d72006cab10fbe2dd2004c003001200a4879801716b9002600b800700f216442b5800d001208cc286845708f62d3a004c0030052155c2dd81dd013a06cc0ff81dd0b7612a42d880088007000c014400d8bc6001a001c0070006014458f80171586004c5904003963a001c2da8047001e00340278a67163e000c119400d804e00740078007008e16d42b5802f008a299c2cc805f0019003e0248007001e013c2da805316022c7c1d4879f0f321d543d891650dbe186430183370676037400887810a1a141c0354049801e0dbc580837915e208cc0e18164801f003c00e8b00801f15ac0b280171602003c0628b0a801f001c03c8047001e025404080a300aa3902007c007008e0e442c9808d0136457a006c063001e1fcc00640338092001a018c04700460ab425684b121da26cc8af40238466011c2da87350d6218642338084803f14340324007802e00a40038ac31642004c58f8075013e08ca003c007046500263898220800f027c03a805d0052007c04f8075000e017401480090162333a004c02900ba001c04f8075052607742e3912f0011001e02e802900f600c42fa800700ee027c011807f0c5a18bc0e7809100363b2439a8717006646b4086403380b2029c2868082800f00c401480330096001c28385c11919001e018804b16fa005c019821500f612544258c5b0052005c04784c3226a1424003408f8a123122025c03300ba00a46628013198d00ce2fa8017011d00c6119809f004601ec316803300520164018804b01071704630404b8a1a006a019c04d00f600a4711823300ee027c318862f010617cc018934d00fe012c90581ed00663c2a041c05d052600a428e809920d2119c1ea4031814e0b4c1c5863b0c5e020c018405d8466005c014809f00ea18bc02e8b75014a009202ecb7916c2272c053805c8163004c66840af8466008c057850d169902be119802316ad02b601280a5046502ae00e8598813b071476440338066027203ec07d013901e603c809c808f011c04e40a780920d2203dc07b046502962338098813b027411940a3947e014a01fc0770465002e005803e8003031c000402380460002050c1490001027e42d8000813b03d4000409b801602d204cc60d0001025e1aa800081231384000408f8ce60002046cae50001022e00589148113002c48e4087801647da042ce9d000101fe6df800080fb4b2c000407b89be000203cc667000101de346800080eb194c00040738016253a038c00b12d901be0058b8080db002c5f040678016259a032c00b17a1015e005893480ab002c196405380162b7a028c5d70001013e2ed8000809b002c14440498bba0002023c669000100f60058a848077002c5f94039801629c201bc00b171100d602a800080670004059806522de160c3328073060100a651980290a0e2922017c00b03de011414490ec8053337c00084df146625d4000800b0052276c82889eb0d1a281c01989f9049e0a240174033815231cc527402f80160cb465d915909564552014c001001641444f589db0d1a281c4bc860d0862109421980c7032227e41968cbb0102271c144873f1f3a19c2013c233003728cc00b8b0100022d7400d8c8b0046007e64680131921006e00082930b8e290c0ee80191a4e008439a87b1191a1e4430c8b6900ce15da00bc0d10001005600e8bd4801f018c926400b809e0002004ccaf19aa) (q (ReplayFast.packedGroup 2 0xa002c069000200d40048c8d021a00340058c8d000a052c0038047005e00442868c608017003466780050052003400181dd191a002c00385b500320094389874f0f62036c11083370676459414081850a82112c2878040800b000400284c1002a000c004800f801a00a40108cce800b01ec01480030042) (ReplayFast.packedGroup 0 0x200d40048005001e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37181 : (runProg 6 (evenMask 217) (s37181,get4 s37181 0) p37181).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1.H2 := by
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
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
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
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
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
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z612 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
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
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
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
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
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
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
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
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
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
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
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
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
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
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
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
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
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
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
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
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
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
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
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
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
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
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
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
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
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
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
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
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2685 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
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
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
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
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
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
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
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
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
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
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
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
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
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
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3935 := (m.poolC true [41] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z4051 := (m.poolC true [13, 19] [4] 0 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4078 := (m.poolC true [13, 37] [2] 1 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4152 := (m.poolC true [19, 41] [4] 0 1 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4156 := (m.poolC true [19, 42] [4] 0 1 (by decide))
  have Z4158 := (m.poolC true [19, 44] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4186 := (m.poolC true [19, 62] [2] 1 0 (by decide))
  have Z4188 := (m.poolC true [19, 62] [4] 0 1 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4194 := (m.poolC true [21, 26] [2] 1 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4250 := (m.poolC true [21, 62] [2] 1 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4471 := (m.poolC true [35, 37] [4] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4511 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4519 := (m.poolC true [37, 42] [4] 0 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4534 := (m.poolC true [37, 50] [2] 1 0 (by decide))
  have Z4536 := (m.poolC true [37, 50] [4] 0 1 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4574 := (m.poolC true [41, 52] [2] 1 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [4] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [2] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4718 := (m.poolC true [52, 62] [2] 1 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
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
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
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
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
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
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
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
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6140 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6624 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6676 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [39, 46] [57] 1 0 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6696 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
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
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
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
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 20, 43] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 46] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [36, 39, 54] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  intro h24 h28 h30 h35 h46 h56 h63 h64 h76 h77 h80 h84 h87 h90 h99 h106 h107 h117 h120 h127
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u35 := posOk (f:=f) (i:=35) ((cell (p:=z) (x:=34) (s:=0) (by decide) (by decide)).mpr h35)
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u77 := negOk (f:=f) (i:=77) (fun eq => h77 ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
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
  have u110 := (R u46 Z2348 46)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u54 := (R u62 (R u46 Z3191 46) 62)
  have u3 := (R u35 (R u7 (R u1 Z101 1) 7) 35)
  have good : Claims4 f s37181 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z4119 u63 63) u127 127),(R Z7127 u24 24),(R u1 Z4 1)⟩,⟨Z928,(R Z5122 u84 84),Z928,Z928⟩,⟨Z1893,Z5656,Z1893,Z1893⟩,⟨(R u56 Z2829 56),Z6480,(R u56 Z2829 56),(R u56 Z2829 56)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z4416,(R Z7323 u77 77),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u7 Z1148 7),Z5241,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2074,(R Z5769 u106 106),Z2074,Z2074⟩,⟨(R u126 Z3201 126),(R Z6721 u28 28),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R Z436 u77 77),Z4686,(R Z7568 u28 28),(R Z436 u77 77)⟩,⟨(R u126 Z1530 126),(R (R (R (R Z5381 u63 63) u90 90) u106 106) u127 127),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨(R u62 (R u46 Z2354 46) 62),Z6006,(R u62 (R u46 Z2354 46) 62),(R u62 (R u46 Z2354 46) 62)⟩,⟨Z3472,(R Z6831 u24 24),Z3472,Z3472⟩⟩,⟨⟨(R u7 Z707 7),Z5004,(R Z7756 u28 28),(R u7 Z707 7)⟩,⟨Z1736,Z5510,Z1736,Z1736⟩,⟨Z2599,(R Z6240 u77 77),Z2599,Z2599⟩,⟨Z3696,(R Z6944 u80 80),Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),(R Z4184 u84 84),(R Z7176 u77 77),(R u65 Z24 65)⟩,⟨(R (R Z992 u24 24) u28 28),(R Z5146 u84 84),(R (R Z992 u24 24) u28 28),(R (R Z992 u24 24) u28 28)⟩,⟨(R u46 Z1933 46),(R (R Z5686 u63 63) u127 127),(R u46 Z1933 46),(R u46 Z1933 46)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z6526 u24 24),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨Z293,(R (R Z4510 u63 63) u127 127),(R (R Z7412 u24 24) u80 80),Z293⟩,⟨(R u121 Z1277 121),(R (R (R Z5284 u63 63) u107 107) u127 127),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R (R Z2131 u106 106) u107 107),(R Z5797 u107 107),(R (R Z2131 u106 106) u107 107),(R (R Z2131 u106 106) u107 107)⟩,⟨Z3323,Z6746,Z3323,Z3323⟩⟩,⟨⟨(R Z519 u3 3),(R (R Z4731 u63 63) u127 127),(R Z7594 u28 28),(R Z519 u3 3)⟩,⟨(R Z1579 u63 63),(R (R (R (R Z5414 u63 63) u90 90) u117 117) u127 127),(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨Z2429,Z6052,Z2429,Z2429⟩,⟨Z3522,Z6858,Z3522,Z3522⟩⟩,⟨⟨Z778,(R Z5023 u107 107),Z7835,Z778⟩,⟨(R u35 Z1770 35),(R Z5544 u106 106),(R u35 Z1770 35),(R u35 Z1770 35)⟩,⟨Z2646,(R Z6304 u80 80),Z2646,Z2646⟩,⟨Z3784,(R Z6987 u24 24),Z3784,Z3784⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4250 u63 63) u127 127),(R Z7239 u24 24),(R u1 Z40 1)⟩,⟨(R (R Z1075 u87 87) u117 117),(R (R (R Z5171 u63 63) u84 84) u127 127),(R (R Z1075 u87 87) u117 117),(R (R Z1075 u87 87) u117 117)⟩,⟨(R Z1976 u110 110),(R Z5715 u106 106),(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨(R u121 Z2964 121),Z6588,(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨(R u71 Z320 71),(R (R Z4555 u106 106) u107 107),(R Z7456 u80 80),(R u71 Z320 71)⟩,⟨Z1373,(R (R Z5323 u90 90) u117 117),Z1373,Z1373⟩,⟨Z2242,Z5841,Z2242,Z2242⟩,⟨Z3357,(R (R Z6769 u28 28) u77 77),Z3357,Z3357⟩⟩,⟨⟨(R (R u76 Z594 76) u80 80),(R (R Z4936 u63 63) u127 127),(R Z7650 u28 28),(R (R u76 Z594 76) u80 80)⟩,⟨Z1637,Z5452,Z1637,Z1637⟩,⟨Z2472,Z6120,Z2472,Z2472⟩,⟨Z3591,(R Z6885 u77 77),Z3591,Z3591⟩⟩,⟨⟨(R u65 Z847 65),(R Z5066 u84 84),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u35 Z1827 35),Z5587,(R u35 Z1827 35),(R u35 Z1827 35)⟩,⟨(R u56 Z2673 56),Z6356,(R u56 Z2673 56),(R u56 Z2673 56)⟩,⟨Z3854,Z7028,Z3854,Z3854⟩⟩⟩,⟨⟨⟨Z87,Z4350,Z7270,Z87⟩,⟨Z1114,(R Z5201 u90 90),Z1114,Z1114⟩,⟨(R u71 Z2019 71),(R (R Z5746 u63 63) u127 127),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),Z6680,(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u71 Z363 71),(R Z4602 u107 107),(R Z7501 u24 24),(R u71 Z363 71)⟩,⟨(R u76 Z1426 76),(R (R Z5353 u90 90) u106 106),(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨(R u76 Z2288 76),Z5960,(R u76 Z2288 76),(R u76 Z2288 76)⟩,⟨Z3415,Z6801,Z3415,Z3415⟩⟩,⟨⟨Z653,(R Z4970 u107 107),(R Z7709 u24 24),Z653⟩,⟨(R u35 (R u1 Z1675 1) 35),(R (R (R Z5480 u63 63) u107 107) u127 127),(R u35 (R u1 Z1675 1) 35),(R u35 (R u1 Z1675 1) 35)⟩,⟨(R u121 Z2535 121),Z6188,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3642,(R Z6906 u24 24),Z3642,Z3642⟩⟩,⟨⟨Z881,(R (R Z5092 u84 84) u106 106),Z881,Z881⟩,⟨Z1860,(R (R (R Z5616 u63 63) u106 106) u127 127),Z1860,Z1860⟩,⟨(R (R Z2714 u84 84) u120 120),Z6418,(R (R Z2714 u84 84) u120 120),(R (R Z2714 u84 84) u120 120)⟩,⟨(R Z4051 u84 84),(R Z7081 u80 80),(R Z4051 u84 84),(R Z4051 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4130 u84 84),Z7149,(R u1 Z12 1)⟩,⟨(R Z941 u3 3),(R Z5127 u84 84),(R Z941 u3 3),(R Z941 u3 3)⟩,⟨Z1899,(R Z5664 u106 106),Z1899,Z1899⟩,⟨(R (R (R Z2874 u87 87) u117 117) u120 120),(R (R Z6496 u24 24) u28 28),(R (R (R Z2874 u87 87) u117 117) u120 120),(R (R (R Z2874 u87 87) u117 117) u120 120)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4464,(R Z7339 u77 77),(R u71 (R u65 Z232 65) 71)⟩,⟨(R (R (R Z1230 u84 84) u87 87) u120 120),Z5256,(R (R (R Z1230 u84 84) u87 87) u120 120),(R (R (R Z1230 u84 84) u87 87) u120 120)⟩,⟨(R Z2080 u120 120),(R Z5777 u106 106),(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨(R u126 Z3208 126),Z6728,(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨Z459,(R (R Z4692 u63 63) u127 127),(R (R Z7578 u24 24) u28 28),Z459⟩,⟨(R u126 Z1542 126),(R (R Z5388 u90 90) u107 107),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R u62 (R u46 Z2362 46) 62),Z6016,(R u62 (R u46 Z2362 46) 62),(R u62 (R u46 Z2362 46) 62)⟩,⟨Z3498,(R Z6836 u24 24),Z3498,Z3498⟩⟩,⟨⟨(R u7 Z716 7),(R Z5008 u117 117),(R Z7761 u28 28),(R u7 Z716 7)⟩,⟨Z1744,Z5516,Z1744,Z1744⟩,⟨Z2608,(R (R Z6256 u28 28) u77 77),Z2608,Z2608⟩,⟨Z3730,Z6957,Z3730,Z3730⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4194,(R Z7185 u77 77),(R u65 Z28 65)⟩,⟨Z1025,(R (R Z5150 u84 84) u106 106),Z1025,Z1025⟩,⟨Z1954,Z5696,Z1954,Z1954⟩,⟨(R u121 Z2952 121),(R Z6536 u28 28),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨Z297,(R Z4516 u106 106),(R (R Z7423 u24 24) u80 80),Z297⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R Z5291 u63 63) u127 127),(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨Z2145,(R (R (R Z5806 u63 63) u107 107) u127 127),Z2145,Z2145⟩,⟨Z3327,(R Z6753 u24 24),Z3327,Z3327⟩⟩,⟨⟨(R Z545 u107 107),(R (R Z4911 u84 84) u106 106),Z7602,(R Z545 u107 107)⟩,⟨Z1591,(R Z5421 u106 106),Z1591,Z1591⟩,⟨(R Z2451 u127 127),(R Z6064 u28 28),(R Z2451 u127 127),(R Z2451 u127 127)⟩,⟨Z3530,Z6871,Z3530,Z3530⟩⟩,⟨⟨(R Z783 u12 12),(R (R Z5035 u63 63) u127 127),Z7844,(R Z783 u12 12)⟩,⟨(R u35 (R Z1789 u3 3) 35),(R Z5551 u107 107),(R u35 (R Z1789 u3 3) 35),(R u35 (R Z1789 u3 3) 35)⟩,⟨(R Z2660 u99 99),(R Z6316 u80 80),(R Z2660 u99 99),(R Z2660 u99 99)⟩,⟨Z3805,(R Z6991 u24 24),Z3805,Z3805⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4260 u90 90),(R Z7245 u24 24),(R u1 Z44 1)⟩,⟨(R (R (R Z1100 u24 24) u30 30) u54 54),(R (R (R Z5177 u63 63) u84 84) u127 127),(R (R (R Z1100 u24 24) u30 30) u54 54),(R (R (R Z1100 u24 24) u30 30) u54 54)⟩,⟨(R u7 Z1986 7),(R (R (R Z5724 u63 63) u107 107) u127 127),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u57 Z3021 57),Z6612,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u71 Z327 71),(R Z4570 u106 106),(R Z7465 u80 80),(R u71 Z327 71)⟩,⟨Z1378,(R Z5333 u90 90),Z1378,Z1378⟩,⟨Z2247,(R (R Z5852 u63 63) u127 127),Z2247,Z2247⟩,⟨Z3375,(R Z6780 u80 80),Z3375,Z3375⟩⟩,⟨⟨(R (R u76 Z598 76) u80 80),(R Z4945 u90 90),(R (R Z7691 u24 24) u28 28),(R (R u76 Z598 76) u80 80)⟩,⟨(R Z1653 u80 80),Z5456,(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨Z2497,Z6136,Z2497,Z2497⟩,⟨Z3611,Z6889,Z3611,Z3611⟩⟩,⟨⟨(R u65 Z854 65),(R (R Z5075 u84 84) u90 90),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1831,(R (R Z5597 u63 63) u127 127),Z1831,Z1831⟩,⟨Z2680,Z6368,Z2680,Z2680⟩,⟨Z3861,(R Z7042 u24 24),Z3861,Z3861⟩⟩⟩,⟨⟨⟨Z141,(R (R Z4366 u63 63) u127 127),Z7283,Z141⟩,⟨Z1119,(R Z5212 u106 106),Z1119,Z1119⟩,⟨(R u56 Z2036 56),(R (R Z5754 u106 106) u107 107),(R u56 Z2036 56),(R u56 Z2036 56)⟩,⟨Z3117,Z6690,Z3117,Z3117⟩⟩,⟨⟨(R u71 Z370 71),Z4624,(R Z7516 u24 24),(R u71 Z370 71)⟩,⟨(R (R Z1442 u84 84) u90 90),(R (R (R Z5362 u63 63) u90 90) u127 127),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨(R u46 Z2299 46),(R Z5972 u80 80),(R u46 Z2299 46),(R u46 Z2299 46)⟩,⟨Z3425,Z6809,Z3425,Z3425⟩⟩,⟨⟨(R u46 Z659 46),(R Z4981 u106 106),(R Z7723 u24 24),(R u46 Z659 46)⟩,⟨(R u65 Z1703 65),Z5486,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u121 Z2548 121),Z6200,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3649,Z6915,Z3649,Z3649⟩⟩,⟨⟨Z897,(R Z5100 u84 84),Z897,Z897⟩,⟨Z1864,(R (R Z5631 u63 63) u127 127),Z1864,Z1864⟩,⟨(R (R Z2718 u84 84) u120 120),Z6434,(R (R Z2718 u84 84) u120 120),(R (R Z2718 u84 84) u120 120)⟩,⟨Z4074,(R Z7097 u28 28),Z4074,Z4074⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z4152 u84 84) u106 106),Z7163,(R u1 Z16 1)⟩,⟨(R (R Z964 u84 84) u87 87),(R Z5133 u84 84),(R (R Z964 u84 84) u87 87),(R (R Z964 u84 84) u87 87)⟩,⟨(R Z1921 u117 117),(R Z5670 u106 106),(R Z1921 u117 117),(R Z1921 u117 117)⟩,⟨(R u56 Z2884 56),(R Z6504 u24 24),(R u56 Z2884 56),(R u56 Z2884 56)⟩⟩,⟨⟨Z268,Z4470,(R (R Z7357 u28 28) u77 77),Z268⟩,⟨Z1235,(R (R Z5267 u63 63) u127 127),Z1235,Z1235⟩,⟨(R u57 Z2086 57),(R (R (R (R Z5785 u63 63) u106 106) u117 117) u127 127),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u126 Z3306 126),Z6735,(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R u76 Z477 76),(R (R Z4706 u63 63) u127 127),(R Z7584 u24 24),(R u76 Z477 76)⟩,⟨Z1555,(R (R (R Z5396 u63 63) u90 90) u127 127),Z1555,Z1555⟩,⟨(R u62 (R u46 Z2368 46) 62),Z6028,(R u62 (R u46 Z2368 46) 62),(R u62 (R u46 Z2368 46) 62)⟩,⟨Z3505,(R Z6840 u28 28),Z3505,Z3505⟩⟩,⟨⟨(R u7 Z723 7),(R Z5014 u106 106),Z7773,(R u7 Z723 7)⟩,⟨(R Z1759 u106 106),(R (R Z5531 u63 63) u127 127),(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨Z2613,(R Z6276 u77 77),Z2613,Z2613⟩,⟨Z3754,Z6966,Z3754,Z3754⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4211,(R Z7200 u80 80),(R u65 Z32 65)⟩,⟨Z1046,(R (R Z5155 u84 84) u106 106),Z1046,Z1046⟩,⟨Z1962,(R Z5703 u117 117),Z1962,Z1962⟩,⟨(R u121 Z2956 121),(R Z6560 u28 28),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u7 Z306 7),Z4530,(R (R Z7439 u24 24) u80 80),(R u7 Z306 7)⟩,⟨Z1355,(R (R Z5302 u63 63) u127 127),Z1355,Z1355⟩,⟨(R u46 Z2154 46),(R Z5819 u117 117),(R u46 Z2154 46),(R u46 Z2154 46)⟩,⟨Z3335,Z6759,Z3335,Z3335⟩⟩,⟨⟨(R u76 Z580 76),(R Z4916 u84 84),Z7623,(R u76 Z580 76)⟩,⟨(R (R Z1604 u87 87) u127 127),(R Z5427 u117 117),(R (R Z1604 u87 87) u127 127),(R (R Z1604 u87 87) u127 127)⟩,⟨(R u46 Z2456 46),Z6084,(R u46 Z2456 46),(R u46 Z2456 46)⟩,⟨Z3564,Z6876,Z3564,Z3564⟩⟩,⟨⟨(R u1 Z817 1),(R (R Z5046 u63 63) u127 127),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u35 Z1819 35),(R Z5562 u117 117),(R u35 Z1819 35),(R u35 Z1819 35)⟩,⟨(R Z2664 u99 99),(R Z6330 u80 80),(R Z2664 u99 99),(R Z2664 u99 99)⟩,⟨Z3827,(R Z6999 u28 28),Z3827,Z3827⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4306 u90 90),(R Z7251 u28 28),(R u65 Z64 65)⟩,⟨Z1104,(R Z5185 u84 84),Z1104,Z1104⟩,⟨(R u7 Z1993 7),Z5730,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u57 Z3034 57),Z6624,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z334,(R (R (R Z4586 u63 63) u106 106) u127 127),(R Z7480 u80 80),Z334⟩,⟨Z1386,(R Z5341 u90 90),Z1386,Z1386⟩,⟨Z2254,(R (R (R Z5859 u63 63) u117 117) u127 127),Z2254,Z2254⟩,⟨Z3382,(R Z6788 u80 80),Z3382,Z3382⟩⟩,⟨⟨Z612,Z4954,(R (R Z7695 u24 24) u28 28),Z612⟩,⟨(R Z1657 u80 80),(R Z5465 u106 106),(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨(R (R Z2504 u80 80) u110 110),Z6162,(R (R Z2504 u80 80) u110 110),(R (R Z2504 u80 80) u110 110)⟩,⟨Z3616,Z6893,Z3616,Z3616⟩⟩,⟨⟨Z868,(R (R (R Z5079 u84 84) u90 90) u107 107),Z868,Z868⟩,⟨Z1836,Z5603,Z1836,Z1836⟩,⟨(R u56 Z2684 56),Z6392,(R u56 Z2684 56),(R u56 Z2684 56)⟩,⟨Z3866,(R Z7056 u77 77),Z3866,Z3866⟩⟩⟩,⟨⟨⟨(R Z164 u3 3),Z4379,(R (R Z7295 u77 77) u80 80),(R Z164 u3 3)⟩,⟨Z1125,Z5222,Z1125,Z1125⟩,⟨(R u56 Z2049 56),(R (R (R (R Z5760 u63 63) u106 106) u107 107) u127 127),(R u56 Z2049 56),(R u56 Z2049 56)⟩,⟨Z3121,Z6702,Z3121,Z3121⟩⟩,⟨⟨(R u1 Z392 1),Z4644,(R Z7521 u24 24),(R u1 Z392 1)⟩,⟨(R (R Z1470 u30 30) u61 61),(R (R (R Z5372 u63 63) u90 90) u127 127),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨Z2306,Z5984,Z2306,Z2306⟩,⟨Z3441,Z6816,Z3441,Z3441⟩⟩,⟨⟨(R u46 Z670 46),Z4991,(R Z7729 u24 24),(R u46 Z670 46)⟩,⟨Z1720,Z5492,Z1720,Z1720⟩,⟨(R (R Z2582 u54 54) u58 58),Z6216,(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩,⟨Z3663,(R Z6924 u77 77),Z3663,Z3663⟩⟩,⟨⟨(R Z913 u84 84),(R (R Z5106 u84 84) u107 107),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R Z1868 u99 99),Z5638,(R Z1868 u99 99),(R Z1868 u99 99)⟩,⟨(R (R Z2744 u54 54) u61 61),Z6448,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,⟨(R Z4084 u106 106),(R Z7107 u24 24),(R Z4084 u106 106),(R Z4084 u106 106)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4162 u84 84),Z7168,(R u65 Z20 65)⟩,⟨Z973,(R (R Z5139 u84 84) u107 107),Z973,Z973⟩,⟨Z1925,(R Z5674 u107 107),Z1925,Z1925⟩,⟨(R (R u56 (R (R Z2904 u24 24) u54 54) 56) u64 64),(R Z6516 u24 24),(R (R u56 (R (R Z2904 u24 24) u54 54) 56) u64 64),(R (R u56 (R (R Z2904 u24 24) u54 54) 56) u64 64)⟩⟩,⟨⟨Z288,(R Z4478 u107 107),(R Z7383 u77 77),Z288⟩,⟨(R u57 Z1245 57),(R Z5272 u106 106),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u57 Z2099 57),(R (R Z5792 u107 107) u117 117),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨Z3319,Z6740,Z3319,Z3319⟩⟩,⟨⟨(R (R Z514 u3 3) u12 12),(R (R (R Z4718 u63 63) u117 117) u127 127),(R Z7589 u28 28),(R (R Z514 u3 3) u12 12)⟩,⟨Z1564,(R (R (R Z5402 u63 63) u90 90) u127 127),Z1564,Z1564⟩,⟨Z2423,(R Z6040 u77 77),Z2423,Z2423⟩,⟨Z3515,(R Z6845 u28 28),Z3515,Z3515⟩⟩,⟨⟨(R u71 Z751 71),(R Z5019 u106 106),Z7810,(R u71 Z751 71)⟩,⟨(R Z1763 u106 106),(R Z5538 u117 117),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨Z2635,(R Z6292 u77 77),Z2635,Z2635⟩,⟨Z3776,Z6976,Z3776,Z3776⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4231,(R Z7217 u28 28),(R u1 Z36 1)⟩,⟨(R Z1070 u87 87),(R (R Z5159 u84 84) u107 107),(R Z1070 u87 87),(R Z1070 u87 87)⟩,⟨(R Z1971 u110 110),(R Z5710 u106 106),(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨(R u121 Z2960 121),Z6572,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u7 Z316 7),(R Z4539 u117 117),(R (R Z7445 u28 28) u80 80),(R u7 Z316 7)⟩,⟨(R Z1363 u28 28),(R (R Z5312 u63 63) u127 127),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u35 Z2198 35),(R (R Z5831 u63 63) u127 127),(R u35 Z2198 35),(R u35 Z2198 35)⟩,⟨Z3351,(R (R Z6764 u77 77) u80 80),Z3351,Z3351⟩⟩,⟨⟨(R u76 Z587 76),(R Z4927 u106 106),(R Z7634 u24 24),(R u76 Z587 76)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z5436,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2463,(R Z6108 u77 77),Z2463,Z2463⟩,⟨Z3572,Z6881,Z3572,Z3572⟩⟩,⟨⟨(R u1 Z825 1),(R (R Z5056 u63 63) u127 127),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u35 Z1823 35),(R Z5577 u117 117),(R u35 Z1823 35),(R u35 Z1823 35)⟩,⟨Z2668,(R Z6340 u80 80),Z2668,Z2668⟩,⟨Z3832,Z7014,Z3832,Z3832⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4322,(R Z7256 u28 28),(R u65 Z68 65)⟩,⟨Z1108,(R Z5194 u90 90),Z1108,Z1108⟩,⟨(R u71 Z2007 71),Z5736,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R (R Z3069 u107 107) u127 127),Z6672,(R (R Z3069 u107 107) u127 127),(R (R Z3069 u107 107) u127 127)⟩⟩,⟨⟨(R u7 Z339 7),(R Z4592 u107 107),(R Z7485 u80 80),(R u7 Z339 7)⟩,⟨Z1390,(R Z5346 u90 90),Z1390,Z1390⟩,⟨(R Z2268 u12 12),(R (R (R Z5871 u63 63) u117 117) u127 127),(R Z2268 u12 12),(R Z2268 u12 12)⟩,⟨Z3388,Z6793,Z3388,Z3388⟩⟩,⟨⟨Z621,Z4961,(R Z7701 u24 24),Z621⟩,⟨(R u1 Z1666 1),(R (R Z5469 u106 106) u117 117),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u57 Z2512 57),(R Z6176 u80 80),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3632,Z6898,Z3632,Z3632⟩⟩,⟨⟨Z877,(R (R Z5086 u84 84) u90 90),Z877,Z877⟩,⟨Z1856,(R Z5610 u106 106),Z1856,Z1856⟩,⟨Z2695,(R Z6408 u24 24),Z2695,Z2695⟩,⟨Z3915,(R Z7070 u80 80),Z3915,Z3915⟩⟩⟩,⟨⟨⟨(R u76 Z185 76),Z4392,(R (R Z7309 u24 24) u77 77),(R u76 Z185 76)⟩,⟨(R u7 Z1141 7),(R (R Z5234 u63 63) u127 127),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2061,(R (R Z5764 u106 106) u117 117),Z2061,Z2061⟩,⟨(R u126 Z3195 126),Z6714,(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨(R u65 Z421 65),Z4656,Z7540,(R u65 Z421 65)⟩,⟨(R Z1496 u77 77),(R (R Z5376 u90 90) u106 106),(R Z1496 u77 77),(R Z1496 u77 77)⟩,⟨(R (R Z2345 u77 77) u110 110),(R Z5992 u28 28),(R (R Z2345 u77 77) u110 110),(R (R Z2345 u77 77) u110 110)⟩,⟨Z3449,Z6820,Z3449,Z3449⟩⟩,⟨⟨(R (R (R Z702 u77 77) u80 80) u110 110),Z4995,(R Z7743 u28 28),(R (R (R Z702 u77 77) u80 80) u110 110)⟩,⟨Z1729,(R (R Z5502 u63 63) u127 127),Z1729,Z1729⟩,⟨Z2589,Z6226,Z2589,Z2589⟩,⟨Z3689,(R (R Z6935 u24 24) u80 80),Z3689,Z3689⟩⟩,⟨⟨Z917,(R (R (R Z5114 u63 63) u84 84) u127 127),Z917,Z917⟩,⟨Z1876,(R Z5648 u117 117),Z1876,Z1876⟩,⟨(R (R Z2821 u117 117) u120 120),Z6460,(R (R Z2821 u117 117) u120 120),(R (R Z2821 u117 117) u120 120)⟩,⟨Z4100,(R Z7123 u24 24),Z4100,Z4100⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z4120 u63 63) u127 127),(R Z7132 u28 28),(R u1 Z5 1)⟩,⟨Z935,(R (R Z5123 u84 84) u117 117),Z935,Z935⟩,⟨Z1895,Z5661,Z1895,Z1895⟩,⟨(R u56 Z2831 56),Z6484,(R u56 Z2831 56),(R u56 Z2831 56)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z4419 u63 63) u127 127),(R Z7326 u77 77),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u7 Z1149 7),(R Z5243 u117 117),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R Z2077 u120 120),(R Z5772 u106 106),(R Z2077 u120 120),(R Z2077 u120 120)⟩,⟨(R u126 Z3203 126),Z6723,(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨Z440,Z4688,Z7569,Z440⟩,⟨(R u126 Z1535 126),(R (R Z5382 u90 90) u107 107),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R u62 (R u46 Z2356 46) 62),Z6008,(R u62 (R u46 Z2356 46) 62),(R u62 (R u46 Z2356 46) 62)⟩,⟨Z3475,(R Z6833 u24 24),Z3475,Z3475⟩⟩,⟨⟨(R u7 Z710 7),Z5005,(R Z7757 u28 28),(R u7 Z710 7)⟩,⟨Z1737,(R Z5511 u106 106),Z1737,Z1737⟩,⟨Z2602,(R Z6244 u77 77),Z2602,Z2602⟩,⟨Z3703,Z6946,Z3703,Z3703⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R (R (R Z4186 u63 63) u84 84) u127 127),(R (R Z7178 u28 28) u77 77),(R u65 Z25 65)⟩,⟨(R (R Z995 u24 24) u28 28),(R (R (R Z5147 u63 63) u84 84) u127 127),(R (R Z995 u24 24) u28 28),(R (R Z995 u24 24) u28 28)⟩,⟨Z1937,Z5691,Z1937,Z1937⟩,⟨(R u121 Z2949 121),(R Z6528 u24 24),(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨Z294,(R (R Z4511 u63 63) u127 127),(R (R Z7413 u28 28) u80 80),Z294⟩,⟨(R u121 Z1279 121),Z5287,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2140,(R Z5800 u107 107),Z2140,Z2140⟩,⟨Z3324,Z6747,Z3324,Z3324⟩⟩,⟨⟨(R u76 Z522 76),(R (R Z4732 u63 63) u127 127),(R Z7595 u28 28),(R u76 Z522 76)⟩,⟨Z1580,(R (R (R Z5417 u63 63) u90 90) u127 127),Z1580,Z1580⟩,⟨Z2431,Z6056,Z2431,Z2431⟩,⟨Z3524,Z6859,Z3524,Z3524⟩⟩,⟨⟨(R Z779 u12 12),(R (R (R Z5028 u63 63) u107 107) u127 127),Z7836,(R Z779 u12 12)⟩,⟨(R u35 Z1773 35),(R Z5545 u106 106),(R u35 Z1773 35),(R u35 Z1773 35)⟩,⟨Z2648,(R (R Z6306 u24 24) u80 80),Z2648,Z2648⟩,⟨Z3789,(R Z6988 u24 24),Z3789,Z3789⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4251 u63 63) u127 127),(R Z7240 u24 24),(R u1 Z41 1)⟩,⟨Z1076,(R Z5172 u84 84),Z1076,Z1076⟩,⟨Z1977,(R (R (R Z5716 u63 63) u106 106) u127 127),Z1977,Z1977⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6592,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u71 Z322 71),(R Z4560 u106 106),(R Z7457 u80 80),(R u71 Z322 71)⟩,⟨Z1374,(R (R (R Z5326 u63 63) u90 90) u127 127),Z1374,Z1374⟩,⟨Z2243,(R (R Z5842 u63 63) u127 127),Z2243,Z2243⟩,⟨Z3359,(R Z6771 u77 77),Z3359,Z3359⟩⟩,⟨⟨(R (R u76 Z595 76) u80 80),(R Z4940 u90 90),Z7673,(R (R u76 Z595 76) u80 80)⟩,⟨Z1639,(R (R Z5453 u63 63) u127 127),Z1639,Z1639⟩,⟨Z2485,Z6124,Z2485,Z2485⟩,⟨Z3594,(R Z6886 u80 80),Z3594,Z3594⟩⟩,⟨⟨(R u65 Z849 65),(R Z5067 u84 84),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u35 Z1828 35),(R Z5588 u106 106),(R u35 Z1828 35),(R u35 Z1828 35)⟩,⟨(R u56 Z2677 56),(R Z6358 u24 24),(R u56 Z2677 56),(R u56 Z2677 56)⟩,⟨Z3858,Z7029,Z3858,Z3858⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4354 u117 117),Z7278,(R u71 (R u65 Z115 65) 71)⟩,⟨Z1115,(R Z5202 u90 90),Z1115,Z1115⟩,⟨(R u71 Z2023 71),(R (R (R Z5749 u63 63) u117 117) u127 127),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R (R (R Z3097 u28 28) u58 58) u64 64),Z6682,(R (R (R Z3097 u28 28) u58 58) u64 64),(R (R (R Z3097 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u71 Z364 71),(R Z4614 u107 107),(R (R Z7512 u24 24) u28 28),(R u71 Z364 71)⟩,⟨Z1427,(R (R Z5354 u90 90) u107 107),Z1427,Z1427⟩,⟨(R (R Z2289 u106 106) u107 107),Z5962,(R (R Z2289 u106 106) u107 107),(R (R Z2289 u106 106) u107 107)⟩,⟨Z3417,Z6806,Z3417,Z3417⟩⟩,⟨⟨Z654,Z4971,(R Z7710 u24 24),Z654⟩,⟨(R u65 Z1692 65),Z5481,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u121 Z2541 121),(R Z6190 u24 24),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3644,Z6909,Z3644,Z3644⟩⟩,⟨⟨Z882,(R (R Z5093 u84 84) u107 107),Z882,Z882⟩,⟨Z1861,(R Z5618 u107 107),Z1861,Z1861⟩,⟨(R (R Z2715 u84 84) u120 120),Z6420,(R (R Z2715 u84 84) u120 120),(R (R Z2715 u84 84) u120 120)⟩,⟨(R Z4052 u84 84),(R Z7084 u24 24),(R Z4052 u84 84),(R Z4052 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4136 u84 84),Z7150,(R u1 Z13 1)⟩,⟨(R Z942 u3 3),(R (R Z5128 u84 84) u106 106),(R Z942 u3 3),(R Z942 u3 3)⟩,⟨Z1902,(R Z5665 u106 106),Z1902,Z1902⟩,⟨(R (R (R (R Z2875 u87 87) u117 117) u120 120) u127 127),(R Z6498 u24 24),(R (R (R (R Z2875 u87 87) u117 117) u120 120) u127 127),(R (R (R (R Z2875 u87 87) u117 117) u120 120) u127 127)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z4466 u63 63) u127 127),(R Z7342 u77 77),(R u71 (R u65 Z233 65) 71)⟩,⟨(R (R (R Z1231 u84 84) u87 87) u120 120),(R (R Z5257 u63 63) u127 127),(R (R (R Z1231 u84 84) u87 87) u120 120),(R (R (R Z1231 u84 84) u87 87) u120 120)⟩,⟨(R Z2081 u120 120),(R (R (R Z5778 u63 63) u106 106) u127 127),(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨(R u126 (R Z3210 u110 110) 126),Z6731,(R u126 (R Z3210 u110 110) 126),(R u126 (R Z3210 u110 110) 126)⟩⟩,⟨⟨(R Z461 u12 12),(R Z4696 u117 117),(R Z7579 u24 24),(R Z461 u12 12)⟩,⟨(R u126 Z1546 126),(R (R (R (R Z5389 u63 63) u90 90) u107 107) u127 127),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R u62 (R u46 Z2364 46) 62),Z6020,(R u62 (R u46 Z2364 46) 62),(R u62 (R u46 Z2364 46) 62)⟩,⟨Z3500,(R Z6837 u24 24),Z3500,Z3500⟩⟩,⟨⟨(R u7 Z719 7),(R (R Z5011 u63 63) u127 127),(R Z7764 u28 28),(R u7 Z719 7)⟩,⟨Z1750,(R Z5517 u117 117),Z1750,Z1750⟩,⟨Z2610,(R Z6260 u77 77),Z2610,Z2610⟩,⟨Z3732,(R Z6961 u28 28),Z3732,Z3732⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4195,(R (R Z7191 u24 24) u80 80),(R u65 Z29 65)⟩,⟨Z1032,(R (R Z5151 u84 84) u106 106),Z1032,Z1032⟩,⟨Z1956,(R (R Z5697 u63 63) u127 127),Z1956,Z1956⟩,⟨(R u121 Z2953 121),(R Z6548 u28 28),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨Z298,(R Z4518 u107 107),(R Z7430 u80 80),Z298⟩,⟨(R (R Z1312 u28 28) u58 58),Z5292,(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨(R u46 Z2147 46),(R (R (R Z5810 u63 63) u107 107) u127 127),(R u46 Z2147 46),(R u46 Z2147 46)⟩,⟨Z3328,(R Z6754 u28 28),Z3328,Z3328⟩⟩,⟨⟨(R u76 Z574 76),(R Z4913 u84 84),Z7607,(R u76 Z574 76)⟩,⟨(R Z1600 u87 87),Z5423,(R Z1600 u87 87),(R Z1600 u87 87)⟩,⟨(R (R Z2452 u107 107) u127 127),Z6068,(R (R Z2452 u107 107) u127 127),(R (R Z2452 u107 107) u127 127)⟩,⟨Z3531,Z6872,Z3531,Z3531⟩⟩,⟨⟨(R Z784 u12 12),Z5036,Z7845,(R Z784 u12 12)⟩,⟨(R u35 (R Z1790 u3 3) 35),(R (R (R Z5558 u63 63) u107 107) u127 127),(R u35 (R Z1790 u3 3) 35),(R u35 (R Z1790 u3 3) 35)⟩,⟨Z2661,(R Z6318 u80 80),Z2661,Z2661⟩,⟨Z3809,(R Z6996 u28 28),Z3809,Z3809⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4266 u90 90),(R Z7246 u24 24),(R u1 Z45 1)⟩,⟨(R (R Z1101 u30 30) u54 54),(R Z5178 u84 84),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R u7 Z1987 7),Z5725,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u57 Z3022 57),Z6614,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u71 Z329 71),(R (R Z4574 u106 106) u117 117),(R Z7466 u80 80),(R u71 Z329 71)⟩,⟨Z1379,(R Z5334 u90 90),Z1379,Z1379⟩,⟨Z2248,(R Z5853 u117 117),Z2248,Z2248⟩,⟨Z3376,(R (R Z6782 u24 24) u80 80),Z3376,Z3376⟩⟩,⟨⟨Z605,(R Z4950 u90 90),(R (R Z7692 u24 24) u28 28),Z605⟩,⟨Z1654,Z5457,Z1654,Z1654⟩,⟨(R Z2501 u110 110),Z6138,(R Z2501 u110 110),(R Z2501 u110 110)⟩,⟨Z3613,(R Z6890 u24 24),Z3613,Z3613⟩⟩,⟨⟨(R u65 Z856 65),(R (R Z5076 u84 84) u90 90),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1832,(R Z5598 u106 106),Z1832,Z1832⟩,⟨Z2681,Z6372,Z2681,Z2681⟩,⟨Z3862,Z7045,Z3862,Z3862⟩⟩⟩,⟨⟨⟨Z157,(R (R Z4368 u63 63) u127 127),Z7285,Z157⟩,⟨Z1121,Z5214,Z1121,Z1121⟩,⟨(R u56 Z2042 56),(R (R Z5755 u106 106) u107 107),(R u56 Z2042 56),(R u56 Z2042 56)⟩,⟨Z3118,Z6694,Z3118,Z3118⟩⟩,⟨⟨(R Z386 u80 80),Z4628,(R Z7517 u24 24),(R Z386 u80 80)⟩,⟨Z1447,(R (R Z5363 u90 90) u106 106),Z1447,Z1447⟩,⟨(R u46 Z2300 46),Z5976,(R u46 Z2300 46),(R u46 Z2300 46)⟩,⟨Z3427,Z6810,Z3427,Z3427⟩⟩,⟨⟨Z663,Z4983,(R Z7725 u24 24),Z663⟩,⟨(R u65 Z1704 65),(R (R Z5487 u63 63) u127 127),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2560,Z6202,Z2560,Z2560⟩,⟨Z3651,(R Z6919 u77 77),Z3651,Z3651⟩⟩,⟨⟨Z909,(R (R (R Z5101 u63 63) u84 84) u127 127),Z909,Z909⟩,⟨(R Z1865 u99 99),Z5632,(R Z1865 u99 99),(R Z1865 u99 99)⟩,⟨Z2735,Z6436,Z2735,Z2735⟩,⟨Z4078,Z7102,Z4078,Z4078⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z4154 u84 84) u107 107),Z7164,(R u1 Z17 1)⟩,⟨(R (R Z966 u84 84) u87 87),(R Z5136 u84 84),(R (R Z966 u84 84) u87 87),(R (R Z966 u84 84) u87 87)⟩,⟨(R Z1922 u117 117),(R (R (R Z5671 u63 63) u106 106) u127 127),(R Z1922 u117 117),(R Z1922 u117 117)⟩,⟨(R (R u56 (R Z2899 u54 54) 56) u64 64),(R Z6510 u24 24),(R (R u56 (R Z2899 u54 54) 56) u64 64),(R (R u56 (R Z2899 u54 54) 56) u64 64)⟩⟩,⟨⟨Z269,Z4471,(R (R Z7359 u28 28) u77 77),Z269⟩,⟨(R u57 Z1239 57),(R (R Z5268 u106 106) u107 107),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u57 Z2089 57),(R (R (R Z5788 u63 63) u106 106) u127 127),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R (R Z3315 u120 120) u127 127),(R Z6737 u24 24),(R (R Z3315 u120 120) u127 127),(R (R Z3315 u120 120) u127 127)⟩⟩,⟨⟨(R (R Z491 u90 90) u106 106),(R (R Z4707 u63 63) u127 127),(R Z7586 u24 24),(R (R Z491 u90 90) u106 106)⟩,⟨Z1556,(R Z5397 u90 90),Z1556,Z1556⟩,⟨(R u46 Z2370 46),Z6030,(R u46 Z2370 46),(R u46 Z2370 46)⟩,⟨Z3509,(R Z6842 u28 28),Z3509,Z3509⟩⟩,⟨⟨(R u7 Z725 7),(R Z5015 u106 106),Z7782,(R u7 Z725 7)⟩,⟨(R Z1760 u106 106),(R Z5532 u106 106),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u35 Z2619 35),(R Z6280 u77 77),(R u35 Z2619 35),(R u35 Z2619 35)⟩,⟨Z3756,Z6968,Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4215 u106 106),(R Z7204 u24 24),(R u65 Z33 65)⟩,⟨Z1047,(R (R (R (R Z5156 u63 63) u84 84) u106 106) u127 127),Z1047,Z1047⟩,⟨Z1963,(R (R (R Z5704 u63 63) u117 117) u127 127),Z1963,Z1963⟩,⟨(R u121 Z2957 121),(R Z6562 u28 28),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u7 Z309 7),Z4531,(R (R Z7440 u24 24) u80 80),(R u7 Z309 7)⟩,⟨Z1358,(R (R Z5306 u63 63) u127 127),Z1358,Z1358⟩,⟨(R Z2160 u58 58),(R (R Z5822 u63 63) u127 127),(R Z2160 u58 58),(R Z2160 u58 58)⟩,⟨Z3337,Z6760,Z3337,Z3337⟩⟩,⟨⟨(R u76 Z581 76),(R (R (R Z4920 u63 63) u84 84) u127 127),Z7625,(R u76 Z581 76)⟩,⟨(R (R Z1605 u87 87) u127 127),(R (R Z5430 u63 63) u127 127),(R (R Z1605 u87 87) u127 127),(R (R Z1605 u87 87) u127 127)⟩,⟨(R u46 Z2458 46),Z6092,(R u46 Z2458 46),(R u46 Z2458 46)⟩,⟨Z3566,Z6878,Z3566,Z3566⟩⟩,⟨⟨(R u1 Z819 1),(R Z5047 u117 117),(R u1 Z819 1),(R u1 Z819 1)⟩,⟨(R u35 Z1820 35),(R (R Z5565 u63 63) u127 127),(R u35 Z1820 35),(R u35 Z1820 35)⟩,⟨(R Z2665 u99 99),(R Z6332 u80 80),(R Z2665 u99 99),(R Z2665 u99 99)⟩,⟨Z3828,Z7006,Z3828,Z3828⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4308 u90 90),(R Z7252 u28 28),(R u65 Z65 65)⟩,⟨Z1105,(R (R (R Z5186 u63 63) u84 84) u127 127),Z1105,Z1105⟩,⟨(R u35 (R u7 Z1995 7) 35),(R (R Z5731 u63 63) u127 127),(R u35 (R u7 Z1995 7) 35),(R u35 (R u7 Z1995 7) 35)⟩,⟨(R u121 Z3046 121),Z6628,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u7 Z335 7),(R (R (R Z4587 u63 63) u106 106) u127 127),(R Z7481 u80 80),(R u7 Z335 7)⟩,⟨Z1387,(R (R Z5342 u90 90) u106 106),Z1387,Z1387⟩,⟨Z2256,(R (R Z5862 u63 63) u127 127),Z2256,Z2256⟩,⟨Z3384,(R Z6789 u80 80),Z3384,Z3384⟩⟩,⟨⟨Z615,Z4955,(R (R Z7696 u24 24) u28 28),Z615⟩,⟨(R Z1658 u80 80),(R Z5466 u106 106),(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨(R (R Z2506 u80 80) u110 110),Z6164,(R (R Z2506 u80 80) u110 110),(R (R Z2506 u80 80) u110 110)⟩,⟨Z3617,Z6895,Z3617,Z3617⟩⟩,⟨⟨Z873,(R (R Z5081 u84 84) u90 90),Z873,Z873⟩,⟨Z1837,(R (R Z5607 u63 63) u127 127),Z1837,Z1837⟩,⟨(R u56 Z2685 56),Z6400,(R u56 Z2685 56),(R u56 Z2685 56)⟩,⟨Z3868,(R Z7063 u77 77),Z3868,Z3868⟩⟩⟩,⟨⟨⟨(R (R Z165 u3 3) u12 12),(R Z4383 u106 106),(R (R Z7298 u77 77) u80 80),(R (R Z165 u3 3) u12 12)⟩,⟨Z1126,(R Z5225 u106 106),Z1126,Z1126⟩,⟨Z2052,(R Z5761 u106 106),Z2052,Z2052⟩,⟨Z3123,Z6708,Z3123,Z3123⟩⟩,⟨⟨(R u1 Z396 1),(R (R Z4646 u63 63) u127 127),(R Z7526 u28 28),(R u1 Z396 1)⟩,⟨(R (R Z1472 u30 30) u61 61),(R (R (R Z5373 u90 90) u106 106) u107 107),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨Z2310,(R Z5986 u24 24),Z2310,Z2310⟩,⟨Z3443,Z6817,Z3443,Z3443⟩⟩,⟨⟨Z695,(R Z4992 u106 106),(R Z7732 u24 24),Z695⟩,⟨Z1723,(R (R Z5493 u63 63) u127 127),Z1723,Z1723⟩,⟨(R Z2584 u58 58),Z6218,(R Z2584 u58 58),(R Z2584 u58 58)⟩,⟨Z3665,(R Z6926 u77 77),Z3665,Z3665⟩⟩,⟨⟨(R (R Z914 u84 84) u90 90),(R Z5107 u84 84),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R Z1869 u99 99),(R (R Z5642 u63 63) u127 127),(R Z1869 u99 99),(R Z1869 u99 99)⟩,⟨(R u126 Z2815 126),(R Z6450 u24 24),(R u126 Z2815 126),(R u126 Z2815 126)⟩,⟨(R Z4086 u107 107),(R Z7119 u24 24),(R Z4086 u107 107),(R Z4086 u107 107)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4166 u84 84),Z7170,(R u65 Z21 65)⟩,⟨Z974,(R Z5141 u84 84),Z974,Z974⟩,⟨(R u46 Z1926 46),(R (R Z5676 u107 107) u117 117),(R u46 Z1926 46),(R u46 Z1926 46)⟩,⟨(R u57 Z2939 57),(R Z6518 u24 24),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z289,Z4486,(R Z7393 u77 77),Z289⟩,⟨(R u57 Z1248 57),(R (R Z5273 u106 106) u117 117),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2105,(R Z5794 u107 107),Z2105,Z2105⟩,⟨Z3320,Z6742,Z3320,Z3320⟩⟩,⟨⟨(R (R Z515 u3 3) u12 12),(R (R (R Z4719 u63 63) u117 117) u127 127),(R Z7591 u28 28),(R (R Z515 u3 3) u12 12)⟩,⟨Z1574,(R Z5406 u90 90),Z1574,Z1574⟩,⟨(R Z2425 u63 63),(R Z6044 u80 80),(R Z2425 u63 63),(R Z2425 u63 63)⟩,⟨Z3517,(R Z6846 u28 28),Z3517,Z3517⟩⟩,⟨⟨(R (R Z754 u77 77) u80 80),(R (R (R Z5020 u63 63) u106 106) u127 127),Z7811,(R (R Z754 u77 77) u80 80)⟩,⟨(R Z1764 u106 106),(R (R Z5541 u63 63) u127 127),(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨Z2640,(R Z6294 u80 80),Z2640,Z2640⟩,⟨Z3778,(R (R Z6982 u24 24) u28 28),Z3778,Z3778⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4232,Z7218,(R u1 Z37 1)⟩,⟨(R (R Z1072 u87 87) u117 117),(R (R Z5163 u84 84) u107 107),(R (R Z1072 u87 87) u117 117),(R (R Z1072 u87 87) u117 117)⟩,⟨(R Z1972 u110 110),(R Z5711 u106 106),(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨(R u121 Z2961 121),Z6580,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u7 (R Z317 u3 3) 7),Z4548,(R (R Z7448 u28 28) u80 80),(R u7 (R Z317 u3 3) 7)⟩,⟨(R Z1364 u28 28),(R (R Z5317 u90 90) u106 106),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u35 Z2204 35),(R Z5833 u117 117),(R u35 Z2204 35),(R u35 Z2204 35)⟩,⟨Z3352,(R Z6765 u77 77),Z3352,Z3352⟩⟩,⟨⟨(R u76 Z588 76),Z4929,(R Z7637 u24 24),(R u76 Z588 76)⟩,⟨(R (R (R (R Z1632 u24 24) u28 28) u30 30) u64 64),(R (R Z5442 u63 63) u127 127),(R (R (R (R Z1632 u24 24) u28 28) u30 30) u64 64),(R (R (R (R Z1632 u24 24) u28 28) u30 30) u64 64)⟩,⟨(R u46 Z2465 46),(R Z6112 u80 80),(R u46 Z2465 46),(R u46 Z2465 46)⟩,⟨Z3574,Z6882,Z3574,Z3574⟩⟩,⟨⟨(R u65 Z840 65),(R Z5059 u84 84),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u35 Z1824 35),(R (R Z5580 u63 63) u127 127),(R u35 Z1824 35),(R u35 Z1824 35)⟩,⟨Z2670,(R Z6342 u80 80),Z2670,Z2670⟩,⟨Z3833,Z7015,Z3833,Z3833⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4340,Z7262,(R u65 Z69 65)⟩,⟨Z1109,(R Z5195 u90 90),Z1109,Z1109⟩,⟨(R u71 Z2012 71),(R (R Z5737 u63 63) u127 127),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨Z3071,Z6674,Z3071,Z3071⟩⟩,⟨⟨(R u7 Z341 7),(R Z4594 u107 107),(R Z7490 u24 24),(R u7 Z341 7)⟩,⟨Z1391,(R Z5347 u90 90),Z1391,Z1391⟩,⟨Z2285,Z5954,Z2285,Z2285⟩,⟨Z3390,Z6794,Z3390,Z3390⟩⟩,⟨⟨Z623,(R (R Z4965 u63 63) u127 127),(R Z7703 u24 24),Z623⟩,⟨(R u1 Z1668 1),(R Z5471 u106 106),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R u57 Z2518 57),Z6178,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3633,Z6899,Z3633,Z3633⟩⟩,⟨⟨Z878,(R (R (R (R Z5087 u63 63) u84 84) u90 90) u127 127),Z878,Z878⟩,⟨Z1857,(R Z5611 u106 106),Z1857,Z1857⟩,⟨Z2700,(R Z6410 u28 28),Z2700,Z2700⟩,⟨Z3931,(R Z7077 u80 80),Z3931,Z3931⟩⟩⟩,⟨⟨⟨(R Z190 u84 84),Z4399,(R Z7312 u77 77),(R Z190 u84 84)⟩,⟨(R u7 Z1143 7),(R Z5237 u106 106),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2067,(R Z5766 u106 106),Z2067,Z2067⟩,⟨(R u126 Z3197 126),(R Z6715 u77 77),(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4670 u63 63) u127 127),Z7544,(R u65 Z422 65)⟩,⟨(R Z1497 u77 77),(R (R Z5377 u90 90) u106 106),(R Z1497 u77 77),(R Z1497 u77 77)⟩,⟨(R (R Z2346 u77 77) u110 110),Z5996,(R (R Z2346 u77 77) u110 110),(R (R Z2346 u77 77) u110 110)⟩,⟨Z3469,Z6826,Z3469,Z3469⟩⟩,⟨⟨(R (R Z703 u77 77) u110 110),Z5000,(R Z7744 u28 28),(R (R Z703 u77 77) u110 110)⟩,⟨Z1732,(R (R (R Z5505 u63 63) u117 117) u127 127),Z1732,Z1732⟩,⟨Z2590,Z6228,Z2590,Z2590⟩,⟨Z3690,(R Z6938 u80 80),Z3690,Z3690⟩⟩,⟨⟨Z919,(R (R Z5117 u84 84) u106 106),Z919,Z919⟩,⟨Z1879,(R (R (R Z5649 u63 63) u117 117) u127 127),Z1879,Z1879⟩,⟨Z2825,Z6464,Z2825,Z2825⟩,⟨Z4104,(R Z7124 u24 24),Z4104,Z4104⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4124 u84 84),(R Z7135 u28 28),(R u1 Z6 1)⟩,⟨(R Z938 u3 3),(R Z5125 u84 84),(R Z938 u3 3),(R Z938 u3 3)⟩,⟨Z1897,(R (R Z5662 u63 63) u127 127),Z1897,Z1897⟩,⟨(R u56 Z2832 56),Z6492,(R u56 Z2832 56),(R u56 Z2832 56)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z4420 u63 63) u127 127),(R Z7329 u77 77),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1222,(R (R Z5246 u63 63) u127 127),Z1222,Z1222⟩,⟨Z2078,(R (R (R Z5773 u63 63) u106 106) u127 127),Z2078,Z2078⟩,⟨(R u126 Z3204 126),Z6725,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨Z446,(R (R Z4690 u63 63) u127 127),Z7572,Z446⟩,⟨(R u126 Z1536 126),(R (R Z5383 u90 90) u107 107),(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨(R u62 (R u46 Z2358 46) 62),Z6012,(R u62 (R u46 Z2358 46) 62),(R u62 (R u46 Z2358 46) 62)⟩,⟨Z3489,(R Z6834 u24 24),Z3489,Z3489⟩⟩,⟨⟨(R u7 Z713 7),Z5006,(R Z7759 u28 28),(R u7 Z713 7)⟩,⟨Z1739,Z5513,Z1739,Z1739⟩,⟨Z2605,(R Z6248 u77 77),Z2605,Z2605⟩,⟨Z3713,(R Z6948 u24 24),Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R (R Z4188 u63 63) u84 84) u127 127),(R Z7179 u77 77),(R u65 Z26 65)⟩,⟨(R (R Z996 u24 24) u28 28),(R (R (R Z5148 u84 84) u106 106) u107 107),(R (R Z996 u24 24) u28 28),(R (R Z996 u24 24) u28 28)⟩,⟨Z1951,(R (R Z5692 u63 63) u127 127),Z1951,Z1951⟩,⟨(R u121 Z2950 121),(R Z6530 u24 24),(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨Z295,(R Z4514 u106 106),(R Z7415 u80 80),Z295⟩,⟨(R u121 Z1280 121),(R Z5288 u117 117),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u46 Z2141 46),(R (R (R Z5801 u63 63) u107 107) u127 127),(R u46 Z2141 46),(R u46 Z2141 46)⟩,⟨Z3325,(R Z6748 u77 77),Z3325,Z3325⟩⟩,⟨⟨(R u76 Z525 76),(R Z4909 u84 84),(R Z7596 u28 28),(R u76 Z525 76)⟩,⟨Z1582,Z5419,Z1582,Z1582⟩,⟨(R (R Z2448 u107 107) u127 127),(R Z6058 u24 24),(R (R Z2448 u107 107) u127 127),(R (R Z2448 u107 107) u127 127)⟩,⟨Z3527,Z6861,Z3527,Z3527⟩⟩,⟨⟨(R Z780 u12 12),Z5029,Z7838,(R Z780 u12 12)⟩,⟨(R u35 (R Z1787 u3 3) 35),(R Z5546 u106 106),(R u35 (R Z1787 u3 3) 35),(R u35 (R Z1787 u3 3) 35)⟩,⟨Z2652,(R (R Z6308 u24 24) u80 80),Z2652,Z2652⟩,⟨Z3801,(R Z6989 u24 24),Z3801,Z3801⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4252 u63 63) u127 127),(R Z7243 u24 24),(R u1 Z42 1)⟩,⟨Z1082,(R Z5173 u84 84),Z1082,Z1082⟩,⟨(R u7 Z1981 7),(R Z5717 u107 107),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6600,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u71 Z324 71),(R Z4566 u106 106),(R Z7463 u80 80),(R u71 Z324 71)⟩,⟨Z1375,(R Z5327 u90 90),Z1375,Z1375⟩,⟨Z2244,(R (R Z5846 u63 63) u127 127),Z2244,Z2244⟩,⟨Z3372,(R Z6773 u77 77),Z3372,Z3372⟩⟩,⟨⟨(R u76 Z596 76),(R Z4941 u90 90),(R (R Z7688 u24 24) u28 28),(R u76 Z596 76)⟩,⟨Z1643,(R Z5454 u106 106),Z1643,Z1643⟩,⟨Z2486,(R Z6126 u24 24),Z2486,Z2486⟩,⟨Z3609,Z6887,Z3609,Z3609⟩⟩,⟨⟨(R u65 Z851 65),(R Z5071 u84 84),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1829,(R Z5589 u107 107),Z1829,Z1829⟩,⟨(R u56 Z2678 56),(R Z6360 u24 24),(R u56 Z2678 56),(R u56 Z2678 56)⟩,⟨Z3859,Z7030,Z3859,Z3859⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4362,Z7279,(R u71 (R u65 Z125 65) 71)⟩,⟨Z1116,(R Z5206 u90 90),Z1116,Z1116⟩,⟨(R Z2024 u99 99),(R (R Z5752 u63 63) u127 127),(R Z2024 u99 99),(R Z2024 u99 99)⟩,⟨Z3106,Z6684,Z3106,Z3106⟩⟩,⟨⟨(R u71 Z366 71),(R (R (R Z4618 u63 63) u107 107) u127 127),(R Z7513 u24 24),(R u71 Z366 71)⟩,⟨(R u76 Z1430 76),(R Z5355 u90 90),(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨Z2295,Z5964,Z2295,Z2295⟩,⟨Z3422,(R Z6807 u24 24),Z3422,Z3422⟩⟩,⟨⟨(R u46 Z656 46),(R (R Z4978 u63 63) u127 127),(R Z7718 u24 24),(R u46 Z656 46)⟩,⟨(R u65 Z1694 65),Z5483,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u121 Z2542 121),(R Z6192 u24 24),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3645,Z6911,Z3645,Z3645⟩⟩,⟨⟨Z885,(R Z5095 u84 84),Z885,Z885⟩,⟨Z1862,(R Z5619 u107 107),Z1862,Z1862⟩,⟨(R Z2716 u84 84),Z6428,(R Z2716 u84 84),(R Z2716 u84 84)⟩,⟨Z4055,Z7090,Z4055,Z4055⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4146 u84 84),Z7151,(R u1 Z14 1)⟩,⟨(R Z943 u3 3),(R (R Z5129 u84 84) u107 107),(R Z943 u3 3),(R Z943 u3 3)⟩,⟨Z1919,(R Z5666 u106 106),Z1919,Z1919⟩,⟨(R (R (R Z2876 u87 87) u120 120) u127 127),(R Z6500 u24 24),(R (R (R Z2876 u87 87) u120 120) u127 127),(R (R (R Z2876 u87 87) u120 120) u127 127)⟩⟩,⟨⟨Z247,(R (R Z4467 u63 63) u127 127),(R (R (R Z7343 u24 24) u28 28) u77 77),Z247⟩,⟨(R (R Z1232 u87 87) u120 120),(R Z5258 u106 106),(R (R Z1232 u87 87) u120 120),(R (R Z1232 u87 87) u120 120)⟩,⟨(R Z2082 u120 120),(R (R (R Z5782 u63 63) u106 106) u127 127),(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨(R u126 Z3302 126),(R Z6733 u80 80),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R Z462 u12 12),Z4702,(R Z7580 u24 24),(R Z462 u12 12)⟩,⟨Z1553,(R (R Z5393 u90 90) u117 117),Z1553,Z1553⟩,⟨(R u62 (R u46 Z2365 46) 62),Z6022,(R u62 (R u46 Z2365 46) 62),(R u62 (R u46 Z2365 46) 62)⟩,⟨Z3501,(R Z6838 u24 24),Z3501,Z3501⟩⟩,⟨⟨(R u7 Z720 7),(R (R Z5012 u106 106) u107 107),(R Z7765 u28 28),(R u7 Z720 7)⟩,⟨Z1754,(R (R Z5520 u63 63) u127 127),Z1754,Z1754⟩,⟨Z2611,(R Z6264 u77 77),Z2611,Z2611⟩,⟨Z3742,Z6963,Z3742,Z3742⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4199,(R Z7193 u80 80),(R u65 Z30 65)⟩,⟨Z1038,(R (R Z5152 u84 84) u106 106),Z1038,Z1038⟩,⟨Z1957,Z5700,Z1957,Z1957⟩,⟨(R u121 Z2954 121),(R Z6552 u28 28),(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R u7 Z304 7),(R Z4519 u107 107),(R (R Z7435 u24 24) u80 80),(R u7 Z304 7)⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R Z5297 u63 63) u127 127),(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨(R u46 Z2149 46),(R (R Z5812 u107 107) u117 117),(R u46 Z2149 46),(R u46 Z2149 46)⟩,⟨Z3331,Z6756,Z3331,Z3331⟩⟩,⟨⟨(R u76 Z575 76),(R Z4914 u84 84),Z7609,(R u76 Z575 76)⟩,⟨(R (R Z1601 u87 87) u127 127),Z5424,(R (R Z1601 u87 87) u127 127),(R (R Z1601 u87 87) u127 127)⟩,⟨(R (R Z2453 u107 107) u127 127),Z6072,(R (R Z2453 u107 107) u127 127),(R (R Z2453 u107 107) u127 127)⟩,⟨Z3534,Z6874,Z3534,Z3534⟩⟩,⟨⟨Z811,Z5037,Z811,Z811⟩,⟨(R u35 (R Z1791 u3 3) 35),Z5559,(R u35 (R Z1791 u3 3) 35),(R u35 (R Z1791 u3 3) 35)⟩,⟨(R Z2662 u99 99),(R Z6320 u80 80),(R Z2662 u99 99),(R Z2662 u99 99)⟩,⟨Z3823,(R Z6997 u28 28),Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4278 u90 90) u107 107),(R Z7247 u24 24),(R u65 Z62 65)⟩,⟨(R (R (R Z1102 u24 24) u30 30) u54 54),(R Z5181 u84 84),(R (R (R Z1102 u24 24) u30 30) u54 54),(R (R (R Z1102 u24 24) u30 30) u54 54)⟩,⟨(R u35 (R u7 Z1990 7) 35),Z5726,(R u35 (R u7 Z1990 7) 35),(R u35 (R u7 Z1990 7) 35)⟩,⟨(R u57 Z3032 57),Z6620,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u71 Z331 71),(R (R Z4576 u106 106) u117 117),(R Z7467 u80 80),(R u71 Z331 71)⟩,⟨Z1381,(R Z5338 u90 90),Z1381,Z1381⟩,⟨Z2250,Z5855,Z2250,Z2250⟩,⟨Z3378,(R (R Z6783 u28 28) u80 80),Z3378,Z3378⟩⟩,⟨⟨Z606,(R (R (R Z4951 u63 63) u90 90) u127 127),(R (R Z7693 u24 24) u28 28),Z606⟩,⟨(R Z1655 u80 80),Z5459,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R (R Z2502 u80 80) u110 110),Z6140,(R (R Z2502 u80 80) u110 110),(R (R Z2502 u80 80) u110 110)⟩,⟨Z3614,(R Z6891 u28 28),Z3614,Z3614⟩⟩,⟨⟨Z859,(R (R Z5077 u84 84) u90 90),Z859,Z859⟩,⟨Z1833,Z5601,Z1833,Z1833⟩,⟨Z2682,Z6380,Z2682,Z2682⟩,⟨Z3863,Z7048,Z3863,Z3863⟩⟩⟩,⟨⟨⟨(R (R Z162 u3 3) u12 12),Z4374,Z7286,(R (R Z162 u3 3) u12 12)⟩,⟨Z1123,Z5215,Z1123,Z1123⟩,⟨(R u56 Z2044 56),(R (R (R Z5757 u106 106) u107 107) u117 117),(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨Z3119,Z6696,Z3119,Z3119⟩⟩,⟨⟨Z387,Z4632,(R Z7518 u24 24),Z387⟩,⟨Z1461,(R Z5366 u90 90),Z1461,Z1461⟩,⟨(R u46 Z2302 46),Z5978,(R u46 Z2302 46),(R u46 Z2302 46)⟩,⟨Z3428,Z6812,Z3428,Z3428⟩⟩,⟨⟨(R u46 Z665 46),Z4986,(R Z7727 u24 24),(R u46 Z665 46)⟩,⟨(R Z1706 u99 99),Z5488,(R Z1706 u99 99),(R Z1706 u99 99)⟩,⟨Z2576,Z6204,Z2576,Z2576⟩,⟨Z3656,(R Z6920 u77 77),Z3656,Z3656⟩⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R Z5104 u84 84),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R Z1866 u99 99),Z5633,(R Z1866 u99 99),(R Z1866 u99 99)⟩,⟨(R (R Z2740 u54 54) u61 61),Z6440,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,⟨(R Z4082 u106 106),Z7104,(R Z4082 u106 106),(R Z4082 u106 106)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u3 3),(R (R Z4156 u84 84) u107 107),Z7165,(R (R u1 Z18 1) u3 3)⟩,⟨(R Z967 u84 84),(R (R (R Z5137 u63 63) u84 84) u127 127),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R Z1923 u117 117),(R Z5672 u107 107),(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨(R (R u56 (R (R Z2900 u24 24) u54 54) 56) u64 64),(R Z6512 u24 24),(R (R u56 (R (R Z2900 u24 24) u54 54) 56) u64 64),(R (R u56 (R (R Z2900 u24 24) u54 54) 56) u64 64)⟩⟩,⟨⟨Z270,(R Z4474 u106 106),(R (R Z7360 u28 28) u77 77),Z270⟩,⟨(R u57 Z1242 57),(R Z5269 u106 106),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u57 Z2095 57),(R Z5789 u107 107),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3317,(R Z6738 u28 28),Z3317,Z3317⟩⟩,⟨⟨Z493,(R (R Z4708 u63 63) u127 127),(R Z7587 u24 24),Z493⟩,⟨Z1558,(R Z5398 u90 90),Z1558,Z1558⟩,⟨Z2401,Z6032,Z2401,Z2401⟩,⟨Z3510,(R Z6843 u28 28),Z3510,Z3510⟩⟩,⟨⟨(R u71 Z748 71),(R Z5016 u106 106),Z7787,(R u71 Z748 71)⟩,⟨Z1761,Z5534,Z1761,Z1761⟩,⟨(R u35 Z2623 35),(R Z6284 u77 77),(R u35 Z2623 35),(R u35 Z2623 35)⟩,⟨Z3757,Z6969,Z3757,Z3757⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4216 u106 106),(R Z7205 u28 28),(R u65 Z34 65)⟩,⟨Z1049,(R (R Z5157 u84 84) u107 107),Z1049,Z1049⟩,⟨Z1966,(R (R Z5707 u63 63) u127 127),Z1966,Z1966⟩,⟨(R u121 Z2958 121),(R Z6564 u28 28),(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u7 Z314 7),Z4534,(R (R Z7442 u24 24) u80 80),(R u7 Z314 7)⟩,⟨Z1360,(R Z5308 u117 117),Z1360,Z1360⟩,⟨(R u35 Z2194 35),(R (R Z5827 u63 63) u127 127),(R u35 Z2194 35),(R u35 Z2194 35)⟩,⟨Z3339,Z6761,Z3339,Z3339⟩⟩,⟨⟨(R u76 Z582 76),Z4924,Z7628,(R u76 Z582 76)⟩,⟨Z1606,Z5431,Z1606,Z1606⟩,⟨Z2459,Z6094,Z2459,Z2459⟩,⟨Z3568,Z6879,Z3568,Z3568⟩⟩,⟨⟨(R u1 Z821 1),(R (R Z5050 u63 63) u127 127),(R u1 Z821 1),(R u1 Z821 1)⟩,⟨(R u35 Z1821 35),(R (R Z5571 u63 63) u127 127),(R u35 Z1821 35),(R u35 Z1821 35)⟩,⟨Z2666,(R Z6334 u80 80),Z2666,Z2666⟩,⟨Z3829,Z7010,Z3829,Z3829⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R (R Z4311 u63 63) u90 90) u127 127),(R Z7254 u28 28),(R u65 Z66 65)⟩,⟨Z1106,(R (R (R (R Z5189 u63 63) u84 84) u117 117) u127 127),Z1106,Z1106⟩,⟨(R u35 (R u7 Z1996 7) 35),Z5732,(R u35 (R u7 Z1996 7) 35),(R u35 (R u7 Z1996 7) 35)⟩,⟨(R u121 Z3048 121),Z6656,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u7 Z336 7),(R (R (R Z4588 u63 63) u106 106) u127 127),(R Z7482 u80 80),(R u7 Z336 7)⟩,⟨Z1388,(R (R Z5343 u90 90) u107 107),Z1388,Z1388⟩,⟨Z2259,(R (R (R Z5865 u63 63) u117 117) u127 127),Z2259,Z2259⟩,⟨Z3385,(R Z6790 u80 80),Z3385,Z3385⟩⟩,⟨⟨Z618,(R Z4956 u106 106),(R Z7697 u24 24),Z618⟩,⟨Z1659,(R Z5467 u106 106),Z1659,Z1659⟩,⟨Z2507,Z6168,Z2507,Z2507⟩,⟨Z3619,Z6896,Z3619,Z3619⟩⟩,⟨⟨Z875,(R (R Z5082 u84 84) u90 90),Z875,Z875⟩,⟨Z1844,(R (R Z5608 u106 106) u107 107),Z1844,Z1844⟩,⟨Z2686,Z6404,Z2686,Z2686⟩,⟨Z3875,(R Z7065 u77 77),Z3875,Z3875⟩⟩⟩,⟨⟨⟨(R (R Z166 u3 3) u12 12),(R Z4384 u106 106),(R (R Z7302 u77 77) u80 80),(R (R Z166 u3 3) u12 12)⟩,⟨Z1127,Z5227,Z1127,Z1127⟩,⟨Z2057,(R Z5762 u106 106),Z2057,Z2057⟩,⟨(R u126 (R u121 Z3156 121) 126),Z6712,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4648 u63 63) u127 127),(R Z7527 u28 28),(R u1 Z398 1)⟩,⟨Z1475,(R (R Z5374 u90 90) u106 106),Z1475,Z1475⟩,⟨Z2332,(R Z5988 u24 24),Z2332,Z2332⟩,⟨Z3445,(R Z6818 u24 24),Z3445,Z3445⟩⟩,⟨⟨(R (R (R Z700 u77 77) u80 80) u110 110),(R Z4993 u107 107),(R Z7737 u28 28),(R (R (R Z700 u77 77) u80 80) u110 110)⟩,⟨Z1724,(R (R Z5498 u63 63) u127 127),Z1724,Z1724⟩,⟨(R (R Z2585 u54 54) u58 58),Z6222,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,⟨Z3666,(R Z6931 u77 77),Z3666,Z3666⟩⟩,⟨⟨(R Z915 u90 90),(R Z5109 u84 84),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z1870,(R Z5643 u117 117),Z1870,Z1870⟩,⟨(R u126 Z2816 126),(R Z6452 u24 24),(R u126 Z2816 126),(R u126 Z2816 126)⟩,⟨Z4092,(R Z7120 u24 24),Z4092,Z4092⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4168 u84 84),(R (R Z7173 u77 77) u80 80),(R u65 Z22 65)⟩,⟨Z980,(R Z5142 u84 84),Z980,Z980⟩,⟨Z1928,(R Z5678 u107 107),Z1928,Z1928⟩,⟨(R u57 Z2941 57),(R Z6520 u24 24),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z290,Z4490,(R (R Z7400 u24 24) u80 80),Z290⟩,⟨(R u121 Z1274 121),(R Z5275 u106 106),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u121 Z2126 121),(R (R (R Z5795 u63 63) u107 107) u127 127),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3321,Z6743,Z3321,Z3321⟩⟩,⟨⟨(R (R Z517 u3 3) u12 12),(R (R (R Z4720 u63 63) u117 117) u127 127),(R Z7592 u28 28),(R (R Z517 u3 3) u12 12)⟩,⟨(R Z1577 u63 63),(R (R (R Z5407 u63 63) u90 90) u127 127),(R Z1577 u63 63),(R Z1577 u63 63)⟩,⟨(R Z2426 u63 63),Z6046,(R Z2426 u63 63),(R Z2426 u63 63)⟩,⟨Z3519,(R Z6847 u28 28),Z3519,Z3519⟩⟩,⟨⟨Z773,(R Z5021 u107 107),Z7812,Z773⟩,⟨(R u35 Z1767 35),(R (R Z5542 u106 106) u107 107),(R u35 Z1767 35),(R u35 Z1767 35)⟩,⟨Z2643,(R Z6296 u80 80),Z2643,Z2643⟩,⟨Z3780,(R Z6983 u24 24),Z3780,Z3780⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4246,(R Z7227 u24 24),(R u1 Z38 1)⟩,⟨(R (R Z1073 u87 87) u117 117),(R (R (R (R Z5164 u63 63) u84 84) u107 107) u127 127),(R (R Z1073 u87 87) u117 117),(R (R Z1073 u87 87) u117 117)⟩,⟨(R Z1974 u110 110),(R Z5712 u106 106),(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨(R u121 Z2962 121),Z6584,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u71 Z318 71),(R (R Z4551 u63 63) u127 127),(R (R Z7450 u28 28) u80 80),(R u71 Z318 71)⟩,⟨Z1369,(R Z5319 u90 90),Z1369,Z1369⟩,⟨(R u35 Z2207 35),(R (R (R Z5834 u63 63) u117 117) u127 127),(R u35 Z2207 35),(R u35 Z2207 35)⟩,⟨Z3353,(R Z6767 u77 77),Z3353,Z3353⟩⟩,⟨⟨(R u76 Z592 76),(R Z4933 u117 117),(R Z7639 u24 24),(R u76 Z592 76)⟩,⟨Z1633,(R Z5444 u106 106),Z1633,Z1633⟩,⟨(R u46 Z2467 46),Z6114,(R u46 Z2467 46),(R u46 Z2467 46)⟩,⟨Z3579,Z6883,Z3579,Z3579⟩⟩,⟨⟨(R u65 Z843 65),(R Z5060 u84 84),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u35 Z1825 35),(R (R (R Z5583 u63 63) u117 117) u127 127),(R u35 Z1825 35),(R u35 Z1825 35)⟩,⟨(R u56 Z2671 56),(R Z6348 u80 80),(R u56 Z2671 56),(R u56 Z2671 56)⟩,⟨Z3835,Z7023,Z3835,Z3835⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4343,Z7266,(R u65 Z70 65)⟩,⟨Z1110,(R (R Z5198 u90 90) u106 106),Z1110,Z1110⟩,⟨(R u71 Z2013 71),Z5741,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R (R Z3092 u58 58) u64 64),Z6676,(R (R Z3092 u58 58) u64 64),(R (R Z3092 u58 58) u64 64)⟩⟩,⟨⟨(R u7 Z343 7),(R Z4598 u107 107),(R Z7491 u28 28),(R u7 Z343 7)⟩,⟨Z1392,(R Z5350 u90 90),Z1392,Z1392⟩,⟨(R u76 Z2286 76),Z5956,(R u76 Z2286 76),(R u76 Z2286 76)⟩,⟨Z3412,(R Z6795 u24 24),Z3412,Z3412⟩⟩,⟨⟨Z625,Z4968,(R Z7707 u24 24),Z625⟩,⟨(R u35 (R u1 Z1672 1) 35),(R (R (R Z5472 u63 63) u106 106) u127 127),(R u35 (R u1 Z1672 1) 35),(R u35 (R u1 Z1672 1) 35)⟩,⟨(R u57 Z2524 57),Z6180,(R u57 Z2524 57),(R u57 Z2524 57)⟩,⟨Z3635,Z6900,Z3635,Z3635⟩⟩,⟨⟨Z879,(R Z5090 u84 84),Z879,Z879⟩,⟨Z1858,(R Z5612 u106 106),Z1858,Z1858⟩,⟨Z2706,(R Z6412 u28 28),Z2706,Z2706⟩,⟨(R Z3935 u106 106),(R Z7079 u80 80),(R Z3935 u106 106),(R Z3935 u106 106)⟩⟩⟩,⟨⟨⟨Z194,Z4400,(R Z7320 u77 77),Z194⟩,⟨(R u7 Z1145 7),(R Z5238 u107 107),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2069,(R (R (R Z5767 u63 63) u106 106) u127 127),Z2069,Z2069⟩,⟨(R u126 Z3199 126),(R Z6716 u80 80),(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4671 u63 63) u127 127),Z7559,(R u65 Z427 65)⟩,⟨(R Z1498 u77 77),(R (R (R Z5378 u90 90) u106 106) u117 117),(R Z1498 u77 77),(R Z1498 u77 77)⟩,⟨(R Z2347 u77 77),Z5998,(R Z2347 u77 77),(R Z2347 u77 77)⟩,⟨Z3470,(R (R Z6829 u24 24) u28 28),Z3470,Z3470⟩⟩,⟨⟨(R (R Z704 u80 80) u110 110),(R (R Z5001 u63 63) u127 127),(R Z7745 u28 28),(R (R Z704 u80 80) u110 110)⟩,⟨Z1734,(R (R Z5508 u63 63) u127 127),Z1734,Z1734⟩,⟨Z2596,Z6232,Z2596,Z2596⟩,⟨Z3691,(R Z6941 u80 80),Z3691,Z3691⟩⟩,⟨⟨Z922,(R Z5120 u84 84),Z922,Z922⟩,⟨Z1885,(R (R Z5652 u63 63) u127 127),Z1885,Z1885⟩,⟨(R u56 Z2826 56),Z6472,(R u56 Z2826 56),(R u56 Z2826 56)⟩,⟨Z4114,(R Z7125 u24 24),Z4114,Z4114⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z4126 u84 84) u90 90),Z7147,(R u1 Z7 1)⟩,⟨(R Z940 u3 3),(R (R (R Z5126 u63 63) u84 84) u127 127),(R Z940 u3 3),(R Z940 u3 3)⟩,⟨Z1898,(R (R Z5663 u106 106) u107 107),Z1898,Z1898⟩,⟨(R (R (R (R Z2873 u87 87) u117 117) u120 120) u127 127),(R (R Z6494 u24 24) u28 28),(R (R (R (R Z2873 u87 87) u117 117) u120 120) u127 127),(R (R (R (R Z2873 u87 87) u117 117) u120 120) u127 127)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z4440,(R Z7337 u77 77),(R u71 (R u65 Z221 65) 71)⟩,⟨(R (R Z1229 u84 84) u87 87),(R Z5248 u106 106),(R (R Z1229 u84 84) u87 87),(R (R Z1229 u84 84) u87 87)⟩,⟨(R Z2079 u120 120),(R (R Z5775 u106 106) u117 117),(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨(R u126 Z3206 126),Z6726,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨Z450,(R (R Z4691 u63 63) u127 127),Z7575,Z450⟩,⟨(R u126 Z1541 126),(R (R Z5384 u90 90) u107 107),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R u62 (R u46 Z2360 46) 62),Z6014,(R u62 (R u46 Z2360 46) 62),(R u62 (R u46 Z2360 46) 62)⟩,⟨Z3495,(R Z6835 u24 24),Z3495,Z3495⟩⟩,⟨⟨(R u7 Z714 7),Z5007,(R Z7760 u28 28),(R u7 Z714 7)⟩,⟨Z1741,Z5514,Z1741,Z1741⟩,⟨Z2607,(R (R Z6252 u24 24) u77 77),Z2607,Z2607⟩,⟨Z3725,Z6954,Z3725,Z3725⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4191 u90 90),(R Z7183 u77 77),(R u65 Z27 65)⟩,⟨Z1023,(R (R Z5149 u84 84) u106 106),Z1023,Z1023⟩,⟨Z1953,Z5693,Z1953,Z1953⟩,⟨(R u121 Z2951 121),(R Z6532 u24 24),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨Z296,(R Z4515 u106 106),(R Z7418 u80 80),Z296⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),Z5290,(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨(R u46 Z2143 46),(R Z5805 u107 107),(R u46 Z2143 46),(R u46 Z2143 46)⟩,⟨Z3326,(R Z6749 u80 80),Z3326,Z3326⟩⟩,⟨⟨Z531,(R Z4910 u84 84),Z7599,Z531⟩,⟨Z1585,Z5420,Z1585,Z1585⟩,⟨(R (R Z2450 u107 107) u127 127),(R Z6060 u24 24),(R (R Z2450 u107 107) u127 127),(R (R Z2450 u107 107) u127 127)⟩,⟨Z3528,Z6869,Z3528,Z3528⟩⟩,⟨⟨(R Z781 u12 12),Z5031,Z7843,(R Z781 u12 12)⟩,⟨(R u35 (R Z1788 u3 3) 35),(R (R (R Z5550 u63 63) u106 106) u127 127),(R u35 (R Z1788 u3 3) 35),(R u35 (R Z1788 u3 3) 35)⟩,⟨Z2657,(R (R Z6312 u28 28) u80 80),Z2657,Z2657⟩,⟨Z3803,(R Z6990 u24 24),Z3803,Z3803⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4254 u90 90),(R Z7244 u24 24),(R u1 Z43 1)⟩,⟨(R (R (R Z1098 u24 24) u30 30) u54 54),(R Z5176 u84 84),(R (R (R Z1098 u24 24) u30 30) u54 54),(R (R (R Z1098 u24 24) u30 30) u54 54)⟩,⟨(R u35 (R u7 Z1984 7) 35),(R Z5718 u107 107),(R u35 (R u7 Z1984 7) 35),(R u35 (R u7 Z1984 7) 35)⟩,⟨(R u57 Z3020 57),Z6610,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u71 Z326 71),(R Z4567 u106 106),(R Z7464 u80 80),(R u71 Z326 71)⟩,⟨Z1376,(R (R Z5330 u90 90) u106 106),Z1376,Z1376⟩,⟨Z2245,(R (R (R Z5849 u63 63) u117 117) u127 127),Z2245,Z2245⟩,⟨Z3373,(R Z6778 u77 77),Z3373,Z3373⟩⟩,⟨⟨(R (R u76 Z597 76) u80 80),(R (R Z4942 u90 90) u106 106),(R (R Z7689 u24 24) u28 28),(R (R u76 Z597 76) u80 80)⟩,⟨Z1650,(R Z5455 u107 107),Z1650,Z1650⟩,⟨Z2488,(R Z6128 u24 24),Z2488,Z2488⟩,⟨Z3610,Z6888,Z3610,Z3610⟩⟩,⟨⟨(R u65 Z853 65),(R (R (R Z5072 u63 63) u84 84) u127 127),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1830,Z5596,Z1830,Z1830⟩,⟨(R u56 Z2679 56),(R Z6364 u28 28),(R u56 Z2679 56),(R u56 Z2679 56)⟩,⟨Z3860,Z7032,Z3860,Z3860⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4364,Z7280,(R u71 (R u65 Z126 65) 71)⟩,⟨Z1118,(R (R (R Z5207 u63 63) u90 90) u127 127),Z1118,Z1118⟩,⟨Z2030,(R (R Z5753 u106 106) u107 107),Z2030,Z2030⟩,⟨Z3115,Z6688,Z3115,Z3115⟩⟩,⟨⟨(R u71 Z367 71),(R (R (R Z4619 u63 63) u107 107) u127 127),(R Z7514 u24 24),(R u71 Z367 71)⟩,⟨(R u76 Z1439 76),(R Z5361 u90 90),(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨(R u46 Z2297 46),(R Z5968 u77 77),(R u46 Z2297 46),(R u46 Z2297 46)⟩,⟨Z3424,(R Z6808 u28 28),Z3424,Z3424⟩⟩,⟨⟨Z657,Z4980,(R Z7719 u24 24),Z657⟩,⟨(R u65 Z1695 65),(R Z5484 u117 117),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u121 Z2547 121),(R Z6196 u28 28),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3647,Z6912,Z3647,Z3647⟩⟩,⟨⟨Z887,(R Z5097 u84 84),Z887,Z887⟩,⟨Z1863,(R (R (R Z5624 u63 63) u107 107) u127 127),Z1863,Z1863⟩,⟨(R (R Z2717 u84 84) u120 120),Z6432,(R (R Z2717 u84 84) u120 120),(R (R Z2717 u84 84) u120 120)⟩,⟨Z4062,(R Z7096 u24 24),Z4062,Z4062⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4150 u84 84) u106 106),Z7160,(R u1 Z15 1)⟩,⟨Z958,(R Z5132 u84 84),Z958,Z958⟩,⟨(R Z1920 u117 117),(R (R Z5668 u106 106) u117 117),(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R (R (R Z2877 u87 87) u117 117) u127 127),(R Z6502 u24 24),(R (R (R Z2877 u87 87) u117 117) u127 127),(R (R (R Z2877 u87 87) u117 117) u127 127)⟩⟩,⟨⟨Z267,(R (R Z4468 u63 63) u127 127),(R (R Z7349 u24 24) u77 77),Z267⟩,⟨(R (R (R Z1233 u84 84) u87 87) u120 120),Z5262,(R (R (R Z1233 u84 84) u87 87) u120 120),(R (R (R Z1233 u84 84) u87 87) u120 120)⟩,⟨Z2083,(R (R Z5784 u106 106) u117 117),Z2083,Z2083⟩,⟨(R u126 Z3303 126),Z6734,(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R u76 Z467 76),Z4704,(R Z7583 u24 24),(R u76 Z467 76)⟩,⟨Z1554,(R Z5395 u90 90),Z1554,Z1554⟩,⟨(R u62 (R u46 Z2367 46) 62),Z6024,(R u62 (R u46 Z2367 46) 62),(R u62 (R u46 Z2367 46) 62)⟩,⟨Z3503,(R Z6839 u28 28),Z3503,Z3503⟩⟩,⟨⟨(R u7 Z722 7),(R Z5013 u106 106),(R Z7767 u28 28),(R u7 Z722 7)⟩,⟨Z1757,(R Z5522 u106 106),Z1757,Z1757⟩,⟨Z2612,(R Z6272 u77 77),Z2612,Z2612⟩,⟨Z3752,Z6965,Z3752,Z3752⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4206,(R Z7197 u80 80),(R u65 Z31 65)⟩,⟨Z1044,(R (R (R Z5153 u84 84) u106 106) u117 117),Z1044,Z1044⟩,⟨Z1960,(R (R Z5701 u63 63) u127 127),Z1960,Z1960⟩,⟨(R u121 Z2955 121),(R Z6556 u28 28),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u7 Z305 7),Z4524,(R (R Z7436 u24 24) u80 80),(R u7 Z305 7)⟩,⟨Z1341,Z5301,Z1341,Z1341⟩,⟨Z2151,(R (R (R (R Z5813 u63 63) u107 107) u117 117) u127 127),Z2151,Z2151⟩,⟨Z3333,Z6758,Z3333,Z3333⟩⟩,⟨⟨(R u76 Z576 76),(R Z4915 u84 84),Z7610,(R u76 Z576 76)⟩,⟨(R (R Z1603 u87 87) u127 127),Z5426,(R (R Z1603 u87 87) u127 127),(R (R Z1603 u87 87) u127 127)⟩,⟨Z2454,Z6080,Z2454,Z2454⟩,⟨Z3563,Z6875,Z3563,Z3563⟩⟩,⟨⟨(R u1 Z814 1),(R (R Z5041 u63 63) u127 127),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1818,Z5561,Z1818,Z1818⟩,⟨(R Z2663 u99 99),(R Z6328 u80 80),(R Z2663 u99 99),(R Z2663 u99 99)⟩,⟨Z3826,(R Z6998 u28 28),Z3826,Z3826⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4291 u90 90),(R Z7249 u28 28),(R u65 Z63 65)⟩,⟨Z1103,(R (R (R Z5182 u63 63) u84 84) u127 127),Z1103,Z1103⟩,⟨(R u7 Z1992 7),Z5727,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u57 Z3033 57),Z6622,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R (R u71 Z333 71) u87 87),(R Z4584 u106 106),(R Z7479 u80 80),(R (R u71 Z333 71) u87 87)⟩,⟨Z1384,(R (R (R Z5339 u63 63) u90 90) u127 127),Z1384,Z1384⟩,⟨Z2253,(R (R Z5856 u63 63) u127 127),Z2253,Z2253⟩,⟨Z3380,(R Z6785 u80 80),Z3380,Z3380⟩⟩,⟨⟨Z609,Z4953,(R (R Z7694 u24 24) u28 28),Z609⟩,⟨(R Z1656 u80 80),(R (R Z5463 u63 63) u127 127),(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨(R (R Z2503 u80 80) u110 110),Z6154,(R (R Z2503 u80 80) u110 110),(R (R Z2503 u80 80) u110 110)⟩,⟨Z3615,Z6892,Z3615,Z3615⟩⟩,⟨⟨Z864,(R (R (R Z5078 u84 84) u90 90) u106 106),Z864,Z864⟩,⟨Z1834,Z5602,Z1834,Z1834⟩,⟨(R u56 Z2683 56),Z6386,(R u56 Z2683 56),(R u56 Z2683 56)⟩,⟨Z3864,Z7050,Z3864,Z3864⟩⟩⟩,⟨⟨⟨(R (R Z163 u3 3) u12 12),Z4375,Z7290,(R (R Z163 u3 3) u12 12)⟩,⟨Z1124,(R (R Z5221 u63 63) u127 127),Z1124,Z1124⟩,⟨(R u56 Z2047 56),(R (R Z5759 u106 106) u107 107),(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨Z3120,Z6700,Z3120,Z3120⟩⟩,⟨⟨(R u1 Z389 1),(R Z4636 u117 117),(R Z7520 u24 24),(R u1 Z389 1)⟩,⟨(R (R Z1469 u30 30) u61 61),(R Z5371 u90 90),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R u46 Z2304 46),Z5980,(R u46 Z2304 46),(R u46 Z2304 46)⟩,⟨Z3430,Z6813,Z3430,Z3430⟩⟩,⟨⟨(R u46 Z667 46),(R (R Z4990 u63 63) u127 127),(R Z7728 u24 24),(R u46 Z667 46)⟩,⟨Z1712,Z5489,Z1712,Z1712⟩,⟨(R (R Z2581 u54 54) u58 58),Z6212,(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩,⟨Z3661,(R (R Z6921 u24 24) u77 77),Z3661,Z3661⟩⟩,⟨⟨(R (R Z912 u84 84) u90 90),(R (R Z5105 u84 84) u106 106),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R Z1867 u99 99),(R (R Z5637 u63 63) u127 127),(R Z1867 u99 99),(R Z1867 u99 99)⟩,⟨(R (R Z2741 u54 54) u61 61),Z6444,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,⟨(R Z4083 u106 106),Z7105,(R Z4083 u106 106),(R Z4083 u106 106)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4158 u84 84),Z7166,(R u65 Z19 65)⟩,⟨(R (R Z968 u84 84) u87 87),(R (R Z5138 u84 84) u106 106),(R (R Z968 u84 84) u87 87),(R (R Z968 u84 84) u87 87)⟩,⟨Z1924,(R Z5673 u107 107),Z1924,Z1924⟩,⟨(R (R u56 (R Z2903 u24 24) 56) u64 64),(R Z6514 u24 24),(R (R u56 (R Z2903 u24 24) 56) u64 64),(R (R u56 (R Z2903 u24 24) 56) u64 64)⟩⟩,⟨⟨Z287,(R Z4475 u106 106),(R Z7367 u77 77),Z287⟩,⟨(R u57 Z1244 57),(R Z5271 u106 106),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R u57 Z2097 57),(R Z5790 u107 107),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨Z3318,Z6739,Z3318,Z3318⟩⟩,⟨⟨Z512,(R Z4716 u117 117),(R Z7588 u28 28),Z512⟩,⟨Z1559,(R Z5401 u90 90),Z1559,Z1559⟩,⟨Z2402,Z6036,Z2402,Z2402⟩,⟨Z3512,(R Z6844 u28 28),Z3512,Z3512⟩⟩,⟨⟨(R u71 Z749 71),(R (R Z5017 u106 106) u117 117),Z7808,(R u71 Z749 71)⟩,⟨(R Z1762 u106 106),Z5536,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u35 Z2632 35),(R Z6288 u77 77),(R u35 Z2632 35),(R u35 Z2632 35)⟩,⟨Z3775,(R Z6971 u24 24),Z3775,Z3775⟩⟩⟩,⟨⟨⟨Z35,Z4223,(R Z7216 u24 24),Z35⟩,⟨Z1054,(R (R Z5158 u84 84) u107 107),Z1054,Z1054⟩,⟨Z1969,(R Z5709 u106 106),Z1969,Z1969⟩,⟨(R u121 Z2959 121),(R Z6568 u28 28),(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u7 Z315 7),Z4536,(R (R Z7443 u24 24) u80 80),(R u7 Z315 7)⟩,⟨Z1361,(R (R (R Z5309 u63 63) u117 117) u127 127),Z1361,Z1361⟩,⟨Z2196,(R Z5828 u117 117),Z2196,Z2196⟩,⟨Z3341,Z6762,Z3341,Z3341⟩⟩,⟨⟨(R u76 Z586 76),Z4926,Z7630,(R u76 Z586 76)⟩,⟨(R (R (R (R Z1628 u24 24) u28 28) u30 30) u64 64),(R Z5433 u106 106),(R (R (R (R Z1628 u24 24) u28 28) u30 30) u64 64),(R (R (R (R Z1628 u24 24) u28 28) u30 30) u64 64)⟩,⟨Z2461,Z6100,Z2461,Z2461⟩,⟨Z3570,Z6880,Z3570,Z3570⟩⟩,⟨⟨(R u1 Z823 1),(R (R (R Z5053 u63 63) u117 117) u127 127),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u35 Z1822 35),(R (R Z5576 u63 63) u127 127),(R u35 Z1822 35),(R u35 Z1822 35)⟩,⟨(R u56 Z2667 56),(R Z6338 u80 80),(R u56 Z2667 56),(R u56 Z2667 56)⟩,⟨Z3830,Z7011,Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R (R Z4312 u63 63) u90 90) u127 127),(R Z7255 u28 28),(R u65 Z67 65)⟩,⟨Z1107,(R (R (R Z5192 u63 63) u84 84) u127 127),Z1107,Z1107⟩,⟨(R u7 Z1997 7),Z5733,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u121 Z3059 121),Z6664,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u7 Z338 7),(R Z4590 u107 107),(R Z7484 u80 80),(R u7 Z338 7)⟩,⟨Z1389,(R Z5345 u90 90),Z1389,Z1389⟩,⟨(R Z2264 u12 12),(R (R Z5868 u63 63) u127 127),(R Z2264 u12 12),(R Z2264 u12 12)⟩,⟨Z3386,(R Z6791 u80 80),Z3386,Z3386⟩⟩,⟨⟨Z620,Z4959,(R Z7700 u24 24),Z620⟩,⟨(R u35 (R u1 Z1663 1) 35),(R Z5468 u106 106),(R u35 (R u1 Z1663 1) 35),(R u35 (R u1 Z1663 1) 35)⟩,⟨(R u57 Z2509 57),(R Z6172 u77 77),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3620,Z6897,Z3620,Z3620⟩⟩,⟨⟨Z876,(R (R Z5083 u84 84) u90 90),Z876,Z876⟩,⟨Z1855,(R Z5609 u106 106),Z1855,Z1855⟩,⟨Z2694,(R Z6406 u24 24),Z2694,Z2694⟩,⟨Z3881,(R Z7066 u77 77),Z3881,Z3881⟩⟩⟩,⟨⟨⟨(R u76 Z182 76),(R Z4387 u107 107),(R (R Z7303 u77 77) u80 80),(R u76 Z182 76)⟩,⟨Z1128,Z5229,Z1128,Z1128⟩,⟨Z2058,(R Z5763 u106 106),Z2058,Z2058⟩,⟨(R u126 (R u121 Z3157 121) 126),Z6713,(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨(R u65 Z415 65),Z4652,(R Z7529 u28 28),(R u65 Z415 65)⟩,⟨Z1495,(R (R Z5375 u90 90) u106 106),Z1495,Z1495⟩,⟨(R (R Z2344 u77 77) u110 110),(R Z5990 u28 28),(R (R Z2344 u77 77) u110 110),(R (R Z2344 u77 77) u110 110)⟩,⟨Z3446,(R Z6819 u28 28),Z3446,Z3446⟩⟩,⟨⟨(R (R (R Z701 u77 77) u80 80) u110 110),Z4994,(R Z7739 u28 28),(R (R (R Z701 u77 77) u80 80) u110 110)⟩,⟨Z1726,(R Z5499 u117 117),Z1726,Z1726⟩,⟨(R (R Z2586 u54 54) u58 58),Z6224,(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩,⟨Z3670,(R Z6934 u80 80),Z3670,Z3670⟩⟩,⟨⟨(R (R Z916 u84 84) u90 90),(R Z5110 u84 84),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z1871,(R (R Z5646 u63 63) u127 127),Z1871,Z1871⟩,⟨(R u126 Z2818 126),(R Z6456 u28 28),(R u126 Z2818 126),(R u126 Z2818 126)⟩,⟨Z4095,(R Z7122 u24 24),Z4095,Z4095⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4176 u84 84) u117 117),(R Z7175 u77 77),(R u65 Z23 65)⟩,⟨Z986,(R Z5143 u84 84),Z986,Z986⟩,⟨Z1931,(R (R (R Z5679 u63 63) u107 107) u127 127),Z1931,Z1931⟩,⟨(R u57 Z2946 57),(R Z6524 u24 24),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z291,Z4506,(R Z7406 u80 80),Z291⟩,⟨(R u121 Z1276 121),(R (R (R Z5276 u63 63) u106 106) u127 127),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u121 Z2128 121),(R Z5796 u107 107),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3322,Z6745,Z3322,Z3322⟩⟩,⟨⟨(R (R Z518 u3 3) u12 12),(R (R Z4730 u63 63) u127 127),(R Z7593 u28 28),(R (R Z518 u3 3) u12 12)⟩,⟨(R Z1578 u63 63),(R (R (R Z5411 u63 63) u90 90) u127 127),(R Z1578 u63 63),(R Z1578 u63 63)⟩,⟨(R Z2427 u63 63),Z6048,(R Z2427 u63 63),(R Z2427 u63 63)⟩,⟨Z3521,Z6857,Z3521,Z3521⟩⟩,⟨⟨Z774,(R Z5022 u107 107),Z7813,Z774⟩,⟨(R u35 Z1768 35),(R Z5543 u106 106),(R u35 Z1768 35),(R u35 Z1768 35)⟩,⟨Z2644,(R Z6300 u80 80),Z2644,Z2644⟩,⟨Z3783,(R Z6984 u24 24),Z3783,Z3783⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4248,(R (R Z7238 u24 24) u28 28),(R u1 Z39 1)⟩,⟨(R Z1074 u117 117),(R Z5167 u84 84),(R Z1074 u117 117),(R Z1074 u117 117)⟩,⟨(R Z1975 u110 110),(R (R Z5713 u106 106) u117 117),(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R u121 Z2963 121),Z6586,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u71 Z319 71),(R (R Z4554 u106 106) u107 107),(R (R Z7451 u28 28) u80 80),(R u71 Z319 71)⟩,⟨Z1372,(R Z5320 u90 90),Z1372,Z1372⟩,⟨(R u35 Z2209 35),(R (R Z5837 u63 63) u127 127),(R u35 Z2209 35),(R u35 Z2209 35)⟩,⟨Z3355,(R (R Z6768 u24 24) u77 77),Z3355,Z3355⟩⟩,⟨⟨(R (R u76 Z593 76) u80 80),Z4935,(R Z7641 u24 24),(R (R u76 Z593 76) u80 80)⟩,⟨Z1634,Z5447,Z1634,Z1634⟩,⟨(R u46 Z2469 46),Z6116,(R u46 Z2469 46),(R u46 Z2469 46)⟩,⟨Z3589,Z6884,Z3589,Z3589⟩⟩,⟨⟨(R u65 Z845 65),(R (R Z5063 u84 84) u106 106),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u35 Z1826 35),(R (R Z5586 u63 63) u127 127),(R u35 Z1826 35),(R u35 Z1826 35)⟩,⟨(R u56 Z2672 56),Z6352,(R u56 Z2672 56),(R u56 Z2672 56)⟩,⟨Z3837,Z7027,Z3837,Z3837⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4346,Z7267,(R u65 Z71 65)⟩,⟨Z1112,(R (R Z5199 u90 90) u107 107),Z1112,Z1112⟩,⟨(R u71 Z2018 71),(R (R Z5742 u63 63) u127 127),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R (R (R Z3093 u28 28) u58 58) u64 64),Z6678,(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u71 Z361 71),(R Z4600 u107 107),Z7496,(R u71 Z361 71)⟩,⟨Z1393,(R (R (R Z5351 u63 63) u90 90) u127 127),Z1393,Z1393⟩,⟨(R u76 Z2287 76),Z5958,(R u76 Z2287 76),(R u76 Z2287 76)⟩,⟨Z3413,(R Z6796 u28 28),Z3413,Z3413⟩⟩,⟨⟨Z652,(R Z4969 u106 106),(R Z7708 u24 24),Z652⟩,⟨(R u35 (R u1 Z1674 1) 35),(R Z5473 u107 107),(R u35 (R u1 Z1674 1) 35),(R u35 (R u1 Z1674 1) 35)⟩,⟨(R u57 Z2525 57),Z6184,(R u57 Z2525 57),(R u57 Z2525 57)⟩,⟨Z3641,(R Z6902 u80 80),Z3641,Z3641⟩⟩,⟨⟨Z880,(R Z5091 u84 84),Z880,Z880⟩,⟨Z1859,(R (R Z5613 u106 106) u117 117),Z1859,Z1859⟩,⟨(R Z2713 u120 120),Z6416,(R Z2713 u120 120),(R Z2713 u120 120)⟩,⟨(R Z3939 u107 107),(R Z7080 u80 80),(R Z3939 u107 107),(R Z3939 u107 107)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4408 u117 117),(R (R Z7322 u28 28) u77 77),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u7 Z1146 7),Z5240,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2071,(R Z5768 u106 106),Z2071,Z2071⟩,⟨(R u126 Z3200 126),(R Z6720 u24 24),(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4680 u117 117),(R Z7567 u24 24),(R u65 Z428 65)⟩,⟨(R Z1499 u77 77),(R (R Z5380 u90 90) u106 106),(R Z1499 u77 77),(R Z1499 u77 77)⟩,⟨(R u62 (R u46 Z2351 46) 62),Z6000,(R u62 (R u46 Z2351 46) 62),(R u62 (R u46 Z2351 46) 62)⟩,⟨Z3471,(R Z6830 u24 24),Z3471,Z3471⟩⟩,⟨⟨Z705,(R Z5002 u106 106),(R Z7746 u28 28),Z705⟩,⟨Z1735,Z5509,Z1735,Z1735⟩,⟨Z2598,(R (R Z6236 u77 77) u80 80),Z2598,Z2598⟩,⟨Z3692,(R Z6943 u80 80),Z3692,Z3692⟩⟩,⟨⟨Z926,(R Z5121 u84 84),Z926,Z926⟩,⟨Z1888,(R Z5653 u106 106),Z1888,Z1888⟩,⟨(R u56 Z2828 56),Z6476,(R u56 Z2828 56),(R u56 Z2828 56)⟩,⟨Z4116,(R Z7126 u24 24),Z4116,Z4116⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37181 ok37181)
