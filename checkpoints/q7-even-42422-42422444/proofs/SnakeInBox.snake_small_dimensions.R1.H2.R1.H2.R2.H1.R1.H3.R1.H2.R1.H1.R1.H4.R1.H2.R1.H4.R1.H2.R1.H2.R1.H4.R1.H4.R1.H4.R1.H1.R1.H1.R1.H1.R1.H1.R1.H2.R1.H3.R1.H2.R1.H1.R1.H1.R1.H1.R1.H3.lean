import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1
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
private def s33352 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 425995) (lf 155653) (lf 155653)) (node (lf 1026915284114751620) (lf 8265006130714777223212) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 99740291233317385788735498) (lf 1117015860944126048) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 2023635) (lf 7453178237092054122508) (lf 2023635) (lf 2023635))) (node (node (lf 81000834017453136398098442) (lf 1116978477548240924) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 8707709976289488486564) (lf 109956934729780) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 103367511432038939215151174) (lf 1130534358286712852) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 3326211) (lf 114361558581274) (lf 3326211) (lf 3326211))) (node (node (lf 1499283) (lf 85769021243420) (lf 1499283) (lf 1499283)) (node (lf 34638576050203) (lf 125356540198966) (lf 34638576050203) (lf 34638576050203)) (node (lf 1153045214564843680) (lf 114360618803242) (lf 1153045214564843680) (lf 1153045214564843680)) (node (lf 3506485) (lf 7969786164642314584102) (lf 3506485) (lf 3506485))) (node (node (lf 4228128799) (lf 1035937872303685672) (lf 4228128799) (lf 4228128799)) (node (lf 15235342531) (lf 8412634141893413404744) (lf 15235342531) (lf 15235342531)) (node (lf 57731139051561) (lf 6493884492663606050824) (lf 57731139051561) (lf 57731139051561)) (node (lf 3424615) (lf 1071965575314260038) (lf 3424615) (lf 3424615)))) (node (node (node (lf 1597587) (lf 109960491647048) (lf 1597587) (lf 1597587)) (node (lf 15436529831) (lf 918828889097732140) (lf 15436529831) (lf 15436529831)) (node (lf 1062963875027697804) (lf 138003608412254) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 7986798647) (lf 7305703363693911605260) (lf 7986798647) (lf 7986798647))) (node (node (lf 385031) (lf 85767678754844) (lf 385031) (lf 385031)) (node (lf 4362477615) (lf 136347495612468) (lf 4362477615) (lf 4362477615)) (node (lf 136904298930377) (lf 1130494776672829472) (lf 136904298930377) (lf 136904298930377)) (node (lf 3162383) (lf 7453277327278972731424) (lf 3162383) (lf 3162383))) (node (node (lf 12416360585) (lf 819749693805658152) (lf 12416360585) (lf 12416360585)) (node (lf 12684992669) (lf 9150503897146556252218) (lf 12684992669) (lf 12684992669)) (node (lf 57731139018789) (lf 1130525564072607792) (lf 57731139018789) (lf 57731139018789)) (node (lf 3408193) (lf 7969903258232626429990) (lf 3408193) (lf 3408193))) (node (node (lf 35736342749213) (lf 125351037190184) (lf 35736342749213) (lf 35736342749213)) (node (lf 47834058006599) (lf 126457259802696) (lf 47834058006599) (lf 47834058006599)) (node (lf 61030076801099) (lf 828753600028393480) (lf 61030076801099) (lf 61030076801099)) (node (lf 3424627) (lf 7453376422963449479230) (lf 3424627) (lf 3424627)))) (node (node (node (lf 10000375941) (lf 136348770959450) (lf 10000375941) (lf 10000375941)) (node (lf 58827831861283) (lf 123156845821996) (lf 58827831861283) (lf 58827831861283)) (node (lf 16040714443) (lf 114358337101832) (lf 16040714443) (lf 16040714443)) (node (lf 1153058410315186392) (lf 8781623033578455236620) (lf 1153058410315186392) (lf 1153058410315186392))) (node (node (lf 3288604689) (lf 8264979100320919928860) (lf 3288604689) (lf 3288604689)) (node (lf 3691421747) (lf 7527109351664846848054) (lf 3691421747) (lf 3691421747)) (node (lf 6241869853) (lf 792723702625468452) (lf 6241869853) (lf 6241869853)) (node (lf 3490077) (lf 7453250307880231714852) (lf 3490077) (lf 3490077))) (node (node (lf 85232590831888008332066826) (lf 6040223784) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 105565935583390) (lf 126456320278586) (lf 105565935583390) (lf 105565935583390)) (node (lf 61029808365607) (lf 1130512370872401982) (lf 61029808365607) (lf 61029808365607)) (node (lf 3162443) (lf 972878686393663536) (lf 3162443) (lf 3162443))) (node (node (lf 2617548835) (lf 868392) (lf 2617548835) (lf 2617548835)) (node (lf 1646665) (lf 125358016593996) (lf 1646665) (lf 1646665)) (node (lf 7315497005) (lf 8560081958509419560968) (lf 7315497005) (lf 7315497005)) (node (lf 3506557) (lf 972891882009591878) (lf 3506557) (lf 3506557)))) (node (node (node (lf 1138699) (lf 868363) (lf 1138699) (lf 1138699)) (node (lf 59926672416805) (lf 1026920777309929524) (lf 59926672416805) (lf 59926672416805)) (node (lf 1008921229187940496) (lf 1130512367516958732) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 2056381) (lf 909808493555908628) (lf 2056381) (lf 2056381))) (node (node (lf 10403094675) (lf 900805694495195164) (lf 10403094675) (lf 10403094675)) (node (lf 11437512784544503578662) (lf 918834385582129206) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 14966964382) (lf 1130512369261789222) (lf 14966964382) (lf 14966964382)) (node (lf 3244331) (lf 1044936279626416164) (lf 3244331) (lf 3244331))) (node (node (lf 10478164982626875818004) (lf 102260353220648) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 106115288670369) (lf 1008911876090445888) (lf 106115288670369) (lf 106115288670369)) (node (lf 9076843046387410583718) (lf 138002669584458) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3490139) (lf 8781695110963702595632) (lf 3490139) (lf 3490139))) (node (node (lf 55528894275619) (lf 7527091331768779194412) (lf 55528894275619) (lf 55528894275619)) (node (lf 128107668971721) (lf 16643981398) (lf 128107668971721) (lf 128107668971721)) (node (lf 202317522370664) (lf 1044909887320522760) (lf 202317522370664) (lf 202317522370664)) (node (lf 7113867275) (lf 8560289168072744091736) (lf 7113867275) (lf 7113867275))))) (node (node (node (node (lf 286739) (lf 918836587893719098) (lf 286739) (lf 286739)) (node (lf 1368103) (lf 9150449846254446313516) (lf 1368103) (lf 1368103)) (node (lf 113263389532298) (lf 9150621013826612281444) (lf 113263389532298) (lf 113263389532298)) (node (lf 2056371) (lf 936838891842076684) (lf 2056371) (lf 2056371))) (node (node (lf 112710479093893) (lf 7379472334386467536924) (lf 112710479093893) (lf 112710479093893)) (node (lf 8707709976289488437388) (lf 1035937872303685684) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 66526963769431) (lf 1130496975293464602) (lf 66526963769431) (lf 66526963769431)) (node (lf 3383707) (lf 909811792090791962) (lf 3383707) (lf 3383707))) (node (node (lf 1220745) (lf 8486511165991677591580) (lf 1220745) (lf 1220745)) (node (lf 11585104749883086422042) (lf 864793389076840506) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 7181475939) (lf 1130531061228175402) (lf 7181475939) (lf 7181475939)) (node (lf 3424567) (lf 891813892429758502) (lf 3424567) (lf 3424567))) (node (node (lf 6375858207) (lf 112156226453544) (lf 6375858207) (lf 6375858207)) (node (lf 42336097181763) (lf 1026930672914841672) (lf 42336097181763) (lf 42336097181763)) (node (lf 66527500509225) (lf 936830095480487944) (lf 66527500509225) (lf 66527500509225)) (node (lf 3441003) (lf 118761215950936) (lf 3441003) (lf 3441003)))) (node (node (node (lf 1409359877) (lf 112159515033676) (lf 1409359877) (lf 1409359877)) (node (lf 26940786663433) (lf 1008900880974135340) (lf 26940786663433) (lf 26940786663433)) (node (lf 5302214727) (lf 1130493675550572552) (lf 5302214727) (lf 5302214727)) (node (lf 16577781943) (lf 8781442889593360089100) (lf 16577781943) (lf 16577781943))) (node (node (lf 1302673) (lf 1116978477548339228) (lf 1302673) (lf 1302673)) (node (lf 4362477609) (lf 136347495645236) (lf 4362477609) (lf 4362477609)) (node (lf 52233044189259) (lf 1130507970812559392) (lf 52233044189259) (lf 52233044189259)) (node (lf 3293455) (lf 936853186835628064) (lf 3293455) (lf 3293455))) (node (node (lf 14563942537) (lf 1008900880973791272) (lf 14563942537) (lf 14563942537)) (node (lf 35738356244511) (lf 1026922976333447226) (lf 35738356244511) (lf 35738356244511)) (node (lf 107598678076773038304034852) (lf 138001461477438) (lf 107598678076773038304034852) (lf 107598678076773038304034852)) (node (lf 3522881) (lf 7969786166841337839658) (lf 3522881) (lf 3522881))) (node (node (lf 10625756950164884652048) (lf 737320) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 56630687883331) (lf 1008918473160179788) (lf 56630687883331) (lf 56630687883331)) (node (lf 109412288176133265261609002) (lf 8781397851398063046664) (lf 109412288176133265261609002) (lf 109412288176133265261609002)) (node (lf 3424633) (lf 999913479236993086) (lf 3424633) (lf 3424633)))) (node (node (node (lf 319495) (lf 1117015862219309152) (lf 319495) (lf 319495)) (node (lf 90068884532267569981440010) (lf 1035922479409578028) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 114912858317001) (lf 1130531058946473992) (lf 114912858317001) (lf 114912858317001)) (node (lf 1153058409375531192) (lf 7453205263087864905748) (lf 1153058409375531192) (lf 1153058409375531192))) (node (node (lf 14026940557) (lf 7379562406379015110684) (lf 14026940557) (lf 14026940557)) (node (lf 12550856883) (lf 837769593363054646) (lf 12550856883) (lf 12550856883)) (node (lf 1826911) (lf 1130512369127571492) (lf 1826911) (lf 1826911)) (node (lf 3244321) (lf 7010555471708161441828) (lf 3244321) (lf 3244321))) (node (node (lf 711654513434574986) (lf 136347495333928) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 35738356162593) (lf 900825484362317888) (lf 35738356162593) (lf 35738356162593)) (node (lf 108203214782563847118798886) (lf 1130525565012131902) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3391821) (lf 7453340386469849055280) (lf 3391821) (lf 3391821))) (node (node (lf 6644097059) (lf 864785690750517292) (lf 6644097059) (lf 6644097059)) (node (lf 57730333745223) (lf 13691076684) (lf 57730333745223) (lf 57730333745223)) (node (lf 1957999) (lf 114361558433800) (lf 1957999) (lf 1957999)) (node (lf 900805696709787676) (lf 8560262136579375169606) (lf 900805696709787676) (lf 900805696709787676)))) (node (node (node (lf 614411) (lf 774704900767809564) (lf 614411) (lf 614411)) (node (lf 11068532857727317475340) (lf 1035930175722176564) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 6107586579) (lf 1044912087619141644) (lf 6107586579) (lf 6107586579)) (node (lf 140754267504828) (lf 972891878654148628) (lf 140754267504828) (lf 140754267504828))) (node (node (lf 1728659) (lf 918820091930968092) (lf 1728659) (lf 1728659)) (node (lf 12819308727) (lf 112162400469046) (lf 12819308727) (lf 12819308727)) (node (lf 1585320401457348696) (lf 1130522264866586662) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 3391789) (lf 8781541981979301953572) (lf 3391789) (lf 3391789))) (node (node (lf 88521223397525) (lf 12482723880) (lf 88521223397525) (lf 88521223397525)) (node (lf 9445602264933595545776) (lf 8412724209487914467392) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 7047274597) (lf 118761215451224) (lf 7047274597) (lf 7047274597)) (node (lf 3318163) (lf 999903583229689918) (lf 3318163) (lf 3318163))) (node (node (lf 29139809902597) (lf 819749697295401004) (lf 29139809902597) (lf 29139809902597)) (node (lf 1044953874766045382) (lf 1117015860944044122) (lf 1044953874766045382) (lf 1044953874766045382)) (node (lf 1007735) (lf 8781541966586139164680) (lf 1007735) (lf 1007735)) (lf 327691)))) (node (node (node (node (lf 1138821) (lf 12482723851) (lf 1138821) (lf 1138821)) (node (lf 88859811084653856798556166) (lf 900814489514475564) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 42336231399437) (lf 136354743648356) (lf 42336231399437) (lf 42336231399437)) (node (lf 1126035161941164210) (lf 8781388846397831544844) (lf 1126035161941164210) (lf 1126035161941164210))) (node (node (lf 7526974222789667537028) (lf 8412490002516081475612) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 7449485359) (lf 1008918473160097844) (lf 7449485359) (lf 7449485359)) (node (lf 1549304248486510664) (lf 137999044608026) (lf 1549304248486510664) (lf 1549304248486510664)) (node (lf 3260681) (lf 999913476821073946) (lf 3260681) (lf 3260681))) (node (node (lf 1515681) (lf 1026906484061798428) (lf 1515681) (lf 1515681)) (node (lf 9224227824150619963546) (lf 900822186095870010) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 15504023779) (lf 138000521003056) (lf 15504023779) (lf 15504023779)) (node (lf 3473723) (lf 999900283486847014) (lf 3473723) (lf 3473723))) (node (node (lf 14966595743) (lf 112157300195368) (lf 14966595743) (lf 14966595743)) (node (lf 11953832472922519257092) (lf 109958277054536) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 136904835899593) (lf 6272631650169745866760) (lf 136904835899593) (lf 136904835899593)) (node (lf 3375473) (lf 1044953873154637912) (lf 3375473) (lf 3375473)))) (node (node (node (lf 2483134469) (lf 123154631229526) (lf 2483134469) (lf 2483134469)) (node (lf 57727112224777) (lf 11543429164) (lf 57727112224777) (lf 57727112224777)) (node (lf 7449731143) (lf 101164197568520) (lf 7449731143) (lf 7449731143)) (node (lf 1693419988264583272) (lf 7453340366678639755276) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 1695903) (lf 819740900128636956) (lf 1695903) (lf 1695903)) (node (lf 106114751766673) (lf 1117015860944044084) (lf 106114751766673) (lf 106114751766673)) (node (lf 52232909840411) (lf 909815093914058784) (lf 52232909840411) (lf 52232909840411)) (node (lf 3277077) (lf 8560199065293870940192) (lf 3277077) (lf 3277077))) (node (node (lf 1269787) (lf 1116987273641295912) (lf 1269787) (lf 1269787)) (node (lf 11732417495893935505438) (lf 1035930175722438714) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 1062977070778040484) (lf 138002266783818) (lf 1062977070778040484) (lf 1062977070778040484)) (node (lf 3227973) (lf 1044936280029069354) (lf 3227973) (lf 3227973))) (node (node (lf 12953329823) (lf 15033172008) (lf 12953329823) (lf 12953329823)) (node (lf 113812943986883) (lf 112157300310092) (lf 113812943986883) (lf 113812943986883)) (node (lf 7315742821) (lf 7453250292487068925960) (lf 7315742821) (lf 7315742821)) (node (lf 3539321) (lf 118761215164484) (lf 3539321) (lf 3539321)))) (node (node (node (lf 40134926016521) (lf 125353654567012) (lf 40134926016521) (lf 40134926016521)) (node (lf 837764100167843978) (lf 136350985551916) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 114912724066449) (lf 1130491476795719692) (lf 114912724066449) (lf 114912724066449)) (node (lf 1007675) (lf 828753600833699860) (lf 1007675) (lf 1007675))) (node (node (lf 11879587985) (lf 8265006121918684200988) (lf 11879587985) (lf 11879587985)) (node (lf 12550824083) (lf 105565330604086) (lf 12550824083) (lf 12550824083)) (node (lf 105784551419033653416149022) (lf 1044925281758674980) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3162407) (lf 936845490522554404) (lf 3162407) (lf 3162407))) (node (node (lf 1286173) (lf 100061329932328) (lf 1286173) (lf 1286173)) (node (lf 175926222913568) (lf 918839882871832640) (lf 175926222913568) (lf 175926222913568)) (node (lf 131407277777063) (lf 138003608223812) (lf 131407277777063) (lf 131407277777063)) (node (lf 3359063) (lf 972874282441408560) (lf 3359063) (lf 3359063))) (node (node (lf 15235063971) (lf 94564040212524) (lf 15235063971) (lf 15235063971)) (node (lf 48933166948361) (lf 737366) (lf 48933166948361) (lf 48933166948361)) (node (lf 16040902862) (lf 1071957875511640072) (lf 16040902862) (lf 16040902862)) (node (lf 1116978478823964700) (lf 8560262138778398425162) (lf 1116978478823964700) (lf 1116978478823964700)))) (node (node (node (lf 1663115) (lf 864776894657396764) (lf 1663115) (lf 1663115)) (node (lf 130304007577771) (lf 918839882200645684) (lf 130304007577771) (lf 130304007577771)) (node (lf 1769682) (lf 1130491477332590612) (lf 1769682) (lf 1769682)) (node (lf 141303889002688) (lf 7453223280784909303834) (lf 141303889002688) (lf 141303889002688))) (node (node (lf 29139004465157) (lf 918820093004709916) (lf 29139004465157) (lf 29139004465157)) (node (lf 9076653869361651925158) (lf 1008906378532306998) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 123710025179345) (lf 1130500274902138922) (lf 123710025179345) (lf 123710025179345)) (node (lf 3178801) (lf 8781695104366632828964) (lf 3178801) (lf 3178801))) (node (node (lf 103914654638221) (lf 1008911876090232872) (lf 103914654638221) (lf 103914654638221)) (node (lf 9445602263833815416992) (lf 9150611986836148224064) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 7047274569) (lf 127557308473448) (lf 7047274569) (lf 7047274569)) (node (lf 3514795) (lf 118759604551748) (lf 3514795) (lf 3514795))) (node (node (lf 55528894341157) (lf 7527109346167288709164) (lf 55528894341157) (lf 55528894341157)) (node (lf 1044953874766045320) (lf 15301640282) (lf 1044953874766045320) (lf 1044953874766045320)) (node (lf 1007699) (lf 972891877848842248) (lf 1007699) (lf 1007699)) (lf 900814492802809900)))) (node (node (node (node (lf 1204363) (lf 105560230330379) (lf 1204363) (lf 1204363)) (node (lf 127005875298467) (lf 109962706092076) (lf 127005875298467) (lf 127005875298467)) (node (lf 114912724082829) (lf 137999850315814) (lf 114912724082829) (lf 114912724082829)) (node (lf 8121147495) (lf 7453250294686092181516) (lf 8121147495) (lf 8121147495))) (node (node (lf 139275) (lf 837755296490618908) (lf 139275) (lf 139275)) (node (lf 4228243495) (lf 13690830900) (lf 4228243495) (lf 4228243495)) (node (lf 1843417) (lf 1130525562596212762) (lf 1843417) (lf 1843417)) (node (lf 3195149) (lf 7453223284083444187168) (lf 3195149) (lf 3195149))) (node (node (lf 1777849) (lf 126454307012636) (lf 1777849) (lf 1777849)) (node (lf 12685107373) (lf 918836584336949306) (lf 12685107373) (lf 12685107373)) (node (lf 15504007331) (lf 1130514568956166192) (lf 15504007331) (lf 15504007331)) (node (lf 3277119) (lf 909818389160558630) (lf 3277119) (lf 3277119))) (node (node (lf 1564831) (lf 125351037157416) (lf 1564831) (lf 1564831)) (node (lf 1630279) (lf 123158724870216) (lf 1630279) (lf 1630279)) (node (lf 136355080093896) (lf 7305649318299359805448) (lf 136355080093896) (lf 136355080093896)) (node (lf 3482023) (lf 1071984267011932264) (lf 3482023) (lf 3482023)))) (node (node (node (lf 4630814725) (lf 1138774) (lf 4630814725) (lf 4630814725)) (node (lf 10920940892388331913224) (lf 11543461932) (lf 10920940892388331913224) (lf 10920940892388331913224)) (node (lf 14966989007) (lf 1130512367248523272) (lf 14966989007) (lf 14966989007)) (node (lf 141303956185305) (lf 936859782563315724) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 2214731789) (lf 100066027552796) (lf 2214731789) (lf 2214731789)) (node (lf 105564995944592) (lf 15301640244) (lf 105564995944592) (lf 105564995944592)) (node (lf 104576584825608357357895706) (lf 1130534359092019232) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3277083) (lf 7305658340891777351716) (lf 3277083) (lf 3277083))) (node (node (lf 32437673615379) (lf 105557411659816) (lf 32437673615379) (lf 32437673615379)) (node (lf 106115691405471) (lf 123157785346106) (lf 106115691405471) (lf 106115691405471)) (node (lf 1892455) (lf 138003206307928) (lf 1892455) (lf 1892455)) (node (lf 3227975) (lf 101166881472560) (lf 3227975) (lf 3227975))) (node (node (lf 15101075617) (lf 15301640232) (lf 15101075617) (lf 15101075617)) (node (lf 1035941177416278210) (lf 9150593979034708475980) (lf 1035941177416278210) (lf 1035941177416278210)) (node (lf 893005) (lf 7305703361494888349704) (lf 893005) (lf 893005)) (node (lf 3391869) (lf 1044953867785797700) (lf 3391869) (lf 3391869)))) (node (node (node (lf 9740205152082650513412) (lf 1117019160754192486) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 26941055131661) (lf 918834384642424884) (lf 26941055131661) (lf 26941055131661)) (node (lf 8265082710607389065360) (lf 1130500272888872972) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 893021) (lf 909828289731313684) (lf 893021) (lf 893021))) (node (node (lf 1812111379) (lf 7527172387765978988572) (lf 1812111379) (lf 1812111379)) (node (lf 1387172460461588500) (lf 8486403093894271664182) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 123160269275294) (lf 1130500274633703462) (lf 123160269275294) (lf 123160269275294)) (node (lf 3408169) (lf 909828290805055524) (lf 3408169) (lf 3408169))) (node (node (lf 18143888187405) (lf 100062672109608) (lf 18143888187405) (lf 18143888187405)) (node (lf 106115691323553) (lf 112163071557696) (lf 106115691323553) (lf 106115691323553)) (node (lf 131407143297191) (lf 1130522267014070342) (lf 131407143297191) (lf 131407143297191)) (node (lf 3359067) (lf 8560181059691454447664) (lf 3359067) (lf 3359067))) (node (node (lf 8338730055520019054755) (lf 1116987273641361452) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 128107132035271) (lf 125351439925334) (lf 128107132035271) (lf 128107132035271)) (node (lf 16040902862) (lf 7969849198544423469064) (lf 16040902862) (lf 16040902862)) (node (lf 112159514787880) (lf 1044953874765250648) (lf 112159514787880) (lf 112159514787880)))) (node (node (node (lf 42334217805837) (lf 1008892084880736284) (lf 42334217805837) (lf 42334217805837)) (node (lf 130304007577765) (lf 1026926274868150324) (lf 130304007577765) (lf 130304007577765)) (node (lf 1769620) (lf 1130507970007253012) (lf 1769620) (lf 1769620)) (node (lf 3227907) (lf 7453250302382673575962) (lf 3227907) (lf 3227907))) (node (node (lf 10537312403) (lf 85769021210652) (lf 10537312403) (lf 10537312403)) (node (lf 16711688377) (lf 8412724203990356328502) (lf 16711688377) (lf 16711688377)) (node (lf 141302345375905) (lf 1130512369530224682) (lf 141302345375905) (lf 141302345375905)) (node (lf 3375413) (lf 792724798446108710) (lf 3375413) (lf 3375413))) (node (node (lf 846763051944411276) (lf 12885426216) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 5570601027) (lf 136352327729216) (lf 5570601027) (lf 5570601027)) (node (lf 7047258185) (lf 1071984262515638376) (lf 7047258185) (lf 7047258185)) (node (lf 3457381) (lf 114362498351174) (lf 3457381) (lf 3457381))) (node (node (lf 125905692565667) (lf 9150422824656682041388) (lf 125905692565667) (lf 125905692565667)) (node (lf 58829979623499) (lf 16643981402) (lf 58829979623499) (lf 58829979623499)) (node (lf 679987) (lf 8560262102494514708488) (lf 679987) (lf 679987)) (lf 1116987274916986924))))) (node (node (node (node (node (lf 286725) (lf 1138740) (lf 286725) (lf 286725)) (node (lf 125355399856260) (lf 8412580083304722071596) (lf 125355399856260) (lf 125355399856260)) (node (lf 113813212455107) (lf 15033253984) (lf 113813212455107) (lf 113813212455107)) (node (lf 2023603) (lf 7453205258689818394636) (lf 2023603) (lf 2023603))) (node (node (lf 112710479126669) (lf 10469310492) (lf 112710479126669) (lf 112710479126669)) (node (lf 8707655931444491223180) (lf 109957203165236) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 12618104419557713788998) (lf 1130491477735243802) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 3416479) (lf 999900282681540634) (lf 3416479) (lf 3416479))) (node (node (lf 1499295) (lf 1116978477548650524) (lf 1499295) (lf 1499295)) (node (lf 32439015923739) (lf 126456051843126) (lf 32439015923739) (lf 32439015923739)) (node (lf 1153045214162190496) (lf 138002669322282) (lf 1153045214162190496) (lf 1153045214162190496)) (node (lf 3522869) (lf 8560081975002093977638) (lf 3522869) (lf 3522869))) (node (node (lf 6375612447) (lf 1117002666804314152) (lf 6375612447) (lf 6375612447)) (node (lf 14161633475) (lf 8486421118188385828936) (lf 14161633475) (lf 14161633475)) (node (lf 8121032777) (lf 7453115184498247565320) (lf 8121032777) (lf 8121032777)) (node (lf 3457383) (lf 114362766786634) (lf 3457383) (lf 3457383)))) (node (node (node (lf 1597603) (lf 109960491778120) (lf 1597603) (lf 1597603)) (node (lf 26940786663461) (lf 9150503889449974857772) (lf 26940786663461) (lf 26940786663461)) (node (lf 129756131049612) (lf 1130480481410842632) (lf 129756131049612) (lf 129756131049612)) (node (lf 7986667575) (lf 7453277316283856453644) (lf 7986667575) (lf 7986667575))) (node (node (lf 385055) (lf 85767947190300) (lf 385055) (lf 385055)) (node (lf 35737416605737) (lf 704564) (lf 35737416605737) (lf 35737416605737)) (node (lf 15101272265) (lf 1130496975696117792) (lf 15101272265) (lf 15101272265)) (node (lf 3211535) (lf 909828290536620064) (lf 3211535) (lf 3211535))) (node (node (lf 14563844233) (lf 864785690750451752) (lf 14563844233) (lf 14563844233)) (node (lf 1564735) (lf 112162668904506) (lf 1564735) (lf 1564735)) (node (lf 107598678076773038304280644) (lf 1130531061630828592) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3440961) (lf 828759099868315690) (lf 3440961) (lf 3440961))) (node (node (lf 35736342732817) (lf 126450683035688) (lf 35736342732817) (lf 35736342732817)) (node (lf 56630151028807) (lf 13422641224) (lf 56630151028807) (lf 56630151028807)) (node (lf 61030076801067) (lf 7305658325498614562824) (lf 61030076801067) (lf 61030076801067)) (node (lf 3252619) (lf 7969885257028256448574) (lf 3252619) (lf 3252619)))) (node (node (node (lf 11074117765) (lf 737287) (lf 11074117765) (lf 11074117765)) (node (lf 90067113590792198824411146) (lf 1026915280154820652) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 14966972615) (lf 138002669043720) (lf 14966972615) (lf 14966972615)) (node (lf 1153058410315186360) (lf 8781650055176219508748) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 9731940489) (lf 837755299711893532) (lf 9731940489) (lf 9731940489)) (node (lf 3959857203) (lf 837769592289312822) (lf 3959857203) (lf 3959857203)) (node (lf 6510321741) (lf 1130500274499485732) (lf 6510321741) (lf 6510321741)) (node (lf 3522845) (lf 7969759141945038684196) (lf 3522845) (lf 3522845))) (node (node (lf 85232590957989897477251082) (lf 123151745187880) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 105565935550622) (lf 12483117114) (lf 105565935550622) (lf 105565935550622)) (node (lf 65428391780391) (lf 1130514569895690302) (lf 65428391780391) (lf 65428391780391)) (node (lf 3195211) (lf 999900284157935664) (lf 3195211) (lf 3195211))) (node (node (lf 2885984291) (lf 16643981352) (lf 2885984291) (lf 2885984291)) (node (lf 48933166964805) (lf 1035940071595622476) (lf 48933166964805) (lf 48933166964805)) (node (lf 15906676941) (lf 101164197117960) (lf 15906676941) (lf 15906676941)) (node (lf 3539325) (lf 999913479773864006) (lf 3539325) (lf 3539325)))) (node (node (node (lf 106507) (lf 16643981319) (lf 106507) (lf 106507)) (node (lf 59926672416781) (lf 12214255668) (lf 59926672416781) (lf 59926672416781)) (node (lf 1728595) (lf 1130514566540247052) (lf 1728595) (lf 1728595)) (node (lf 2105581) (lf 114359141957652) (lf 2105581) (lf 2105581))) (node (node (lf 12013707411) (lf 9150485866255372320796) (lf 12013707411) (lf 12013707411)) (node (lf 1396180759832092722) (lf 8265060179407863906358) (lf 1396180759832092722) (lf 1396180759832092722)) (node (lf 1843297) (lf 1130514568285077542) (lf 1843297) (lf 1843297)) (node (lf 3260715) (lf 7453340379872779288612) (lf 3260715) (lf 3260715))) (node (node (lf 10478164982626875817996) (lf 102260621656104) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 141300197695665) (lf 1026926274868363328) (lf 141300197695665) (lf 141300197695665)) (node (lf 9076870068535266164902) (lf 1130525565817438282) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3539291) (lf 909831590682116158) (lf 3539291) (lf 3539291))) (node (node (lf 29140078370853) (lf 819749695953223724) (lf 29140078370853) (lf 29140078370853)) (node (lf 119311039013001) (lf 1026943867054456922) (lf 119311039013001) (lf 119311039013001)) (node (lf 1657385143260479536) (lf 936857583271591944) (lf 1657385143260479536) (lf 1657385143260479536)) (lf 9329000488)))) (node (node (node (node (lf 548883) (lf 102263910252602) (lf 548883) (lf 548883)) (node (lf 56628003282983) (lf 105564659515436) (lf 56628003282983) (lf 56628003282983)) (node (lf 112163810721930) (lf 126459138850916) (lf 112163810721930) (lf 112163810721930)) (node (lf 1859795) (lf 7969732107153134878732) (lf 1859795) (lf 1859795))) (node (node (lf 112711552835717) (lf 7527046286976412385308) (lf 112711552835717) (lf 112711552835717)) (node (lf 3288719403) (lf 13422362676) (lf 3288719403) (lf 3288719403)) (node (lf 66526426882121) (lf 1130500273828397082) (lf 66526426882121) (lf 66526426882121)) (node (lf 3178761) (lf 936859783502839834) (lf 3178761) (lf 3178761))) (node (node (lf 1515669) (lf 1008892085552283676) (lf 1515669) (lf 1515669)) (node (lf 105015911211163) (lf 864793390150582330) (lf 105015911211163) (lf 105015911211163)) (node (lf 6778806339) (lf 1130534359763107882) (lf 6778806339) (lf 6778806339)) (node (lf 3359035) (lf 909828290939273254) (lf 3359035) (lf 3359035))) (node (node (lf 10805829787) (lf 1008918473160097832) (lf 10805829787) (lf 10805829787)) (node (lf 55530505150531) (lf 109958277021768) (lf 55530505150531) (lf 55530505150531)) (node (lf 136904835916005) (lf 6051225685288554807304) (lf 136904835916005) (lf 136904835916005)) (node (lf 3457387) (lf 122059750834270) (lf 3457387) (lf 3457387)))) (node (node (node (lf 2483101701) (lf 1117004867103031372) (lf 2483101701) (lf 2483101701)) (node (lf 57727649128487) (lf 1026915279752052780) (lf 57727649128487) (lf 57727649128487)) (node (lf 6375989323) (lf 1130494775062216712) (lf 6375989323) (lf 6375989323)) (node (lf 136356019617974) (lf 909828289194442764) (lf 136356019617974) (lf 136356019617974))) (node (node (lf 1695889) (lf 10469408796) (lf 1695889) (lf 1695889)) (node (lf 3288670225) (lf 737332) (lf 3288670225) (lf 3288670225)) (node (lf 52233044189211) (lf 137999447261216) (lf 52233044189211) (lf 52233044189211)) (node (lf 3178773) (lf 7453376406470775062560) (lf 3178773) (lf 3178773))) (node (node (lf 14564139169) (lf 1026915279751708712) (lf 14564139169) (lf 14564139169)) (node (lf 35738356211743) (lf 102261695627322) (lf 35738356211743) (lf 35738356211743)) (node (lf 130307497681061) (lf 12349038660) (lf 130307497681061) (lf 130307497681061)) (node (lf 3547567) (lf 8560081977201117233194) (lf 3547567) (lf 3547567))) (node (node (lf 10625756967207516225564) (lf 1026943867054456872) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 98530627489893313900199942) (lf 112157300277324) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 109412288167125515646877738) (lf 6494019600652427411464) (lf 109412288167125515646877738) (lf 109412288167125515646877738)) (node (lf 3449251) (lf 114362497417284) (lf 3449251) (lf 3449251)))) (node (node (node (lf 581639) (lf 15033171979) (lf 581639) (lf 581639)) (node (lf 102815948431523) (lf 126455380754476) (lf 102815948431523) (lf 102815948431523)) (node (lf 123709085573325) (lf 1130534357481406472) (lf 123709085573325) (lf 123709085573325)) (node (lf 2056315) (lf 6493992585651732906004) (lf 2056315) (lf 2056315))) (node (node (lf 10805715081) (lf 7527136358968959959068) (lf 10805715081) (lf 10805715081)) (node (lf 12282388643) (lf 7527136373262611120182) (lf 12282388643) (lf 12282388643)) (node (lf 53332690034775) (lf 1130514568150859812) (lf 53332690034775) (lf 53332690034775)) (node (lf 3277089) (lf 792723698934480932) (lf 3277089) (lf 3277089))) (node (node (lf 837756402579759242) (lf 426024) (lf 837756402579759242) (lf 837756402579759242)) (node (lf 175926223028272) (lf 8265042170506912530496) (lf 175926223028272) (lf 175926223028272)) (node (lf 128108608643271) (lf 1130531062570352702) (lf 128108608643271) (lf 128108608643271)) (node (lf 3457357) (lf 8560145030894435418160) (lf 3457357) (lf 3457357))) (node (node (lf 11208532131) (lf 900814488306352172) (lf 11208532131) (lf 11208532131)) (node (lf 48933166964745) (lf 136353133035596) (lf 48933166964745) (lf 48933166964745)) (node (lf 7449960551) (lf 972878683709308936) (lf 7449960551) (lf 7449960551)) (node (lf 85771235835932) (lf 8781695123058330501190) (lf 85771235835932) (lf 85771235835932)))) (node (node (node (lf 1155211) (lf 85765396955164) (lf 1155211) (lf 1155211)) (node (lf 11068532859376786243596) (lf 1116994970222805044) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 12470404365078690807826) (lf 1071933684980760588) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 17249018081) (lf 1044949472692207636) (lf 17249018081) (lf 17249018081))) (node (node (lf 14161240211) (lf 8265060165114212745244) (lf 14161240211) (lf 14161240211)) (node (lf 12416639143) (lf 1008906378532274230) (lf 12416639143) (lf 12416639143)) (node (lf 12986944728738600517664) (lf 1130525563401519142) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 3440941) (lf 936859784173928484) (lf 3440941) (lf 3440941))) (node (node (lf 88521223397517) (lf 918839882200645672) (lf 88521223397517) (lf 88521223397517)) (node (lf 9445602264933595545760) (lf 1008911876761583680) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 66527500755045) (lf 138003206504536) (lf 66527500755045) (lf 66527500755045)) (node (lf 3408225) (lf 108863999754308) (lf 3408225) (lf 3408225))) (node (node (lf 55528894308389) (lf 9150404810258172526636) (lf 55528894308389) (lf 55528894308389)) (node (lf 972891882211819656) (lf 15033172058) (lf 972891882211819656) (lf 972891882211819656)) (node (lf 974947) (lf 936859782294880264) (lf 974947) (lf 974947)) (lf 1138728)))) (node (node (node (node (lf 1204357) (lf 12483387450) (lf 1204357) (lf 1204357)) (node (lf 88859811120682653817520134) (lf 8265042159511796252716) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 51132458639373) (lf 15435907174) (lf 51132458639373) (lf 51132458639373)) (node (lf 991349) (lf 828753600296828940) (lf 991349) (lf 991349))) (node (node (lf 7527046280383705464964) (lf 774704904928591900) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 3154468903) (lf 1035940071326974004) (lf 3154468903) (lf 3154468903)) (node (lf 1549304248956297288) (lf 1130512368456482842) (lf 1549304248956297288) (lf 1549304248956297288)) (node (lf 3293449) (lf 8191327230915257237530) (lf 3293449) (lf 3293449))) (node (node (lf 1777825) (lf 9150611967044938924060) (lf 1777825) (lf 1777825)) (node (lf 9224218816401005428890) (lf 8265042167208377647162) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 15369789635) (lf 1130512369932877872) (lf 15369789635) (lf 15369789635)) (node (lf 3522875) (lf 1044936279760633894) (lf 3522875) (lf 3522875))) (node (node (lf 1302683) (lf 1117004865827602472) (lf 1302683) (lf 1302683)) (node (lf 97926681079912863791333380) (lf 13422510152) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1117020816129425608) (lf 6493992579054663139336) (lf 1117020816129425608) (lf 1117020816129425608)) (node (lf 3408241) (lf 1071975470918910040) (lf 3408241) (lf 3408241)))) (node (node (node (lf 4630618117) (lf 136348770959446) (lf 4630618117) (lf 4630618117)) (node (lf 57727649128457) (lf 1008900880974168108) (lf 57727649128457) (lf 57727649128457)) (node (lf 7449862223) (lf 138001058430984) (lf 7449862223) (lf 7449862223)) (node (lf 1693419988264583256) (lf 909804095509397516) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 113260302041226) (lf 8264961085922410414108) (lf 113260302041226) (lf 113260302041226)) (node (lf 105564995944592) (lf 15033172020) (lf 105564995944592) (lf 105564995944592)) (node (lf 50033349713947) (lf 1130514567882424352) (lf 50033349713947) (lf 50033349713947)) (node (lf 3162395) (lf 8191327234213792120864) (lf 3162395) (lf 3162395))) (node (node (lf 32437673631771) (lf 11543085096) (lf 32437673631771) (lf 32437673631771)) (node (lf 11732417495893667069982) (lf 102261695660090) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 127558718603428) (lf 13960151157) (lf 127558718603428) (lf 127558718603428)) (node (lf 3342661) (lf 7453340383171314171946) (lf 3342661) (lf 3342661))) (node (node (lf 12953329821) (lf 1035953265466703912) (lf 12953329821) (lf 12953329821)) (node (lf 127007486189767) (lf 13690945612) (lf 127007486189767) (lf 127007486189767)) (node (lf 7315742797) (lf 828759097586614280) (lf 7315742797) (lf 7315742797)) (node (lf 3187075) (lf 122059750096964) (lf 3187075) (lf 3187075)))) (node (node (node (lf 9740061023700435124228) (lf 1117018061242564708) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 102266058326154) (lf 837769590141796404) (lf 102266058326154) (lf 102266058326154)) (node (lf 123709085556881) (lf 1130493675819008012) (lf 123709085556881) (lf 123709085556881)) (node (lf 2056379) (lf 7453232284685629177876) (lf 2056379) (lf 2056379))) (node (node (lf 14027071633) (lf 864776897476165660) (lf 14027071633) (lf 14027071633)) (node (lf 1387172460461703204) (lf 7527172402059630149686) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 12913153249393756454942) (lf 1071946879120293924) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3211559) (lf 7969786163542802956324) (lf 3211559) (lf 3211559))) (node (node (lf 18143888236565) (lf 1008906378532012072) (lf 18143888236565) (lf 18143888236565)) (node (lf 106115691421873) (lf 918839883140268096) (lf 106115691421873) (lf 106115691421873)) (node (lf 135805324288199) (lf 138004682096708) (lf 135805324288199) (lf 135805324288199)) (node (lf 3178841) (lf 7453376415266868084784) (lf 3178841) (lf 3178841))) (node (node (lf 11476983971) (lf 1008900880973856812) (lf 11476983971) (lf 11476983971)) (node (lf 57729259970569) (lf 1026943867054456918) (lf 57729259970569) (lf 57729259970569)) (node (lf 1958118) (lf 855758700554993672) (lf 1958118) (lf 1958118)) (node (lf 10469212171) (lf 8781650089261079969866) (lf 10469212171) (lf 10469212171)))) (node (node (node (lf 1155085) (lf 918820090991149084) (lf 1155085) (lf 1155085)) (node (lf 95119232770189) (lf 105558888153140) (lf 95119232770189) (lf 95119232770189)) (node (lf 14497235092) (lf 1130494775867523092) (lf 14497235092) (lf 14497235092)) (node (lf 3162371) (lf 8191093043734633545754) (lf 3162371) (lf 3162371))) (node (node (lf 10182836931262867980292) (lf 112160655638556) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 12953526455) (lf 1026920777310224438) (lf 12953526455) (lf 12953526455)) (node (lf 123710025113761) (lf 138001058709546) (lf 123710025113761) (lf 123710025113761)) (node (lf 3211569) (lf 828755801064947750) (lf 3211569) (lf 3211569))) (node (node (lf 720662262378037388) (lf 1026926274868150312) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 1597507) (lf 125357211287616) (lf 1597507) (lf 1597507)) (node (lf 7047274537) (lf 138004682899566) (lf 7047274537) (lf 7047274537)) (node (lf 3539297) (lf 122058139484228) (lf 3539297) (lf 3539297))) (node (node (lf 55528894275589) (lf 837764094731173932) (lf 55528894275589) (lf 55528894275589)) (node (lf 1663051) (lf 126450951569498) (lf 1663051) (lf 1663051)) (node (lf 1007667) (lf 999913475613114376) (lf 1007667) (lf 1007667)) (lf 1026915279751708683)))) (node (node (node (node (lf 1335435) (lf 105562445267008) (lf 1335435) (lf 1335435)) (node (lf 12215181474) (lf 918828888023990316) (lf 12215181474) (lf 12215181474)) (node (lf 130306155323533) (lf 138000118751274) (lf 130306155323533) (lf 130306155323533)) (node (lf 8121147479) (lf 7969759128750899150860) (lf 8121147479) (lf 8121147479))) (node (node (lf 253969) (lf 864776894657495068) (lf 253969) (lf 253969)) (node (lf 7449468967) (lf 6040502324) (lf 7449468967) (lf 7449468967)) (node (lf 16711885001) (lf 1130531060154433562) (lf 16711885001) (lf 16711885001)) (node (lf 3244301) (lf 828753601639006240) (lf 3244301) (lf 3244301))) (node (node (lf 10805747849) (lf 10469851164) (lf 10805747849) (lf 10805747849)) (node (lf 12685107357) (lf 918836584605384762) (lf 12685107357) (lf 12685107357)) (node (lf 1876069) (lf 114361021456432) (lf 1876069) (lf 1876069)) (node (lf 3309887) (lf 936857585284857894) (lf 3309887) (lf 3309887))) (node (node (lf 1826975) (lf 7114244136) (lf 1826975) (lf 1826975)) (node (lf 43435608825923) (lf 1026930673317609544) (lf 43435608825923) (lf 43435608825923)) (node (lf 136355080077512) (lf 7453223270889304653832) (lf 136355080077512) (lf 136355080077512)) (node (lf 3539313) (lf 891817184522174526) (lf 3539313) (lf 3539313)))) (node (node (node (lf 9463472261) (lf 123154631229530) (lf 9463472261) (lf 9463472261)) (node (lf 1400875) (lf 8412724198492798189612) (lf 1400875) (lf 1400875)) (node (lf 16040730831) (lf 909801899371872264) (lf 16040730831) (lf 16040730831)) (node (lf 141303956185273) (lf 8781559983183671934988) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 3288473613) (lf 7379535384781250838556) (lf 3288473613) (lf 3288473613)) (node (lf 12886352016) (lf 15435874356) (lf 12886352016) (lf 12886352016)) (node (lf 104576584816600607743361050) (lf 1130494776941264932) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 3293467) (lf 7453232293481722200100) (lf 3293467) (lf 3293467))) (node (node (lf 50031738740763) (lf 109955995041832) (lf 50031738740763) (lf 50031738740763)) (node (lf 106115691372703) (lf 9150611983537613340730) (lf 106115691372703) (lf 106115691372703)) (node (lf 61029942616135) (lf 138003608961118) (lf 61029942616135) (lf 61029942616135)) (node (lf 3260743) (lf 891813893100847152) (lf 3260743) (lf 3260743))) (node (node (lf 123708011454609) (lf 126450951569448) (lf 123708011454609) (lf 123708011454609)) (node (lf 126457260597442) (lf 123158993305676) (lf 126457260597442) (lf 126457260597442)) (node (lf 892973) (lf 7453277314084833198088) (lf 892973) (lf 892973)) (node (lf 3416479) (lf 1071984262045827140) (lf 3416479) (lf 3416479)))) (node (node (node (lf 9740205152083120300038) (lf 15435874315) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 24741897609229) (lf 100061329932340) (lf 24741897609229) (lf 24741897609229)) (node (lf 941365585509941392) (lf 138001058463756) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 1711434936395595868) (lf 114361558532116) (lf 1711434936395595868) (lf 1711434936395595868))) (node (node (lf 5570207763) (lf 900805693421453340) (lf 5570207763) (lf 5570207763)) (node (lf 1499191) (lf 900819988146356278) (lf 1499191) (lf 1499191)) (node (lf 15034212510) (lf 138001058676774) (lf 15034212510) (lf 15034212510)) (node (lf 3457321) (lf 114361558663204) (lf 3457321) (lf 3457321))) (node (node (lf 51129505521685) (lf 1116992771199516712) (lf 51129505521685) (lf 51129505521685)) (node (lf 141300197744817) (lf 1008911876090413120) (lf 141300197744817) (lf 141300197744817)) (node (lf 9076870068535266394310) (lf 1130525565549002822) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3391835) (lf 936859784979234864) (lf 3391835) (lf 3391835))) (node (node (lf 1351717) (lf 11543150636) (lf 1351717) (lf 1351717)) (node (lf 114912455614601) (lf 15301640278) (lf 114912455614601) (lf 114912455614601)) (node (lf 16040902862) (lf 891787497708224520) (lf 16040902862) (lf 16040902862)) (node (lf 125353654517800) (lf 1044957173300133982) (lf 125353654517800) (lf 125353654517800)))) (node (node (node (lf 80999653353768227677749252) (lf 1026906483658653724) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 130304007577741) (lf 1116998268757737524) (lf 130304007577741) (lf 130304007577741)) (node (lf 52232775721031) (lf 137998641954836) (lf 52232775721031) (lf 52232775721031)) (node (lf 3252619) (lf 828759098794573850) (lf 3252619) (lf 3252619))) (node (node (lf 1286293) (lf 10469687324) (lf 1286293) (lf 1286293)) (node (lf 136352328261814) (lf 123157516910646) (lf 136352328261814) (lf 136352328261814)) (node (lf 1153045214564909264) (lf 909820591069544490) (lf 1153045214564909264) (lf 1153045214564909264)) (node (lf 3391797) (lf 7305703377987562766374) (lf 3391797) (lf 3391797))) (node (node (lf 846764701413179532) (lf 109956934729768) (lf 846764701413179532) (lf 846764701413179532)) (node (lf 5033746499) (lf 918844280918343752) (lf 5033746499) (lf 5033746499)) (node (lf 7047258153) (lf 1130534363923857512) (lf 7047258153) (lf 7047258153)) (node (lf 3539301) (lf 972886383511928902) (lf 3539301) (lf 3539301))) (node (node (lf 125905692565637) (lf 102266124582956) (lf 125905692565637) (lf 125905692565637)) (node (lf 58829979607107) (lf 1026943867457142880) (lf 58829979607107) (lf 58829979607107)) (node (lf 111830139851395718072385586) (lf 7453151215494289850380) (lf 111830139851395718072385586) (lf 111830139851395718072385586)) (lf 11543085067))))) (node (node (node (node (node (lf 548869) (lf 100062672109579) (lf 548869) (lf 548869)) (node (lf 1026915284114751620) (lf 8486367059599694495788) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 927853687049044106) (lf 136354475212896) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 2056419) (lf 6493992581253686394892) (lf 2056419) (lf 2056419))) (node (node (lf 112711552868493) (lf 774704901304713244) (lf 112711552868493) (lf 112711552868493)) (node (lf 8707709976289488486540) (lf 1008916274136809524) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 1777753) (lf 1130493676758532122) (lf 1777753) (lf 1777753)) (node (lf 3449251) (lf 1044936278955327514) (lf 3449251) (lf 3449251))) (node (node (lf 12215107730) (lf 10469720092) (lf 12215107730) (lf 12215107730)) (node (lf 11585104751532957909034) (lf 12214681654) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 1859683) (lf 1130522265135022122) (lf 1859683) (lf 1859683)) (node (lf 3359031) (lf 855785095410728998) (lf 3359031) (lf 3359031))) (node (node (lf 4228112411) (lf 13422362664) (lf 4228112411) (lf 4228112411)) (node (lf 15235375299) (lf 918844282260521032) (lf 15235375299) (lf 15235375299)) (node (lf 8121032745) (lf 6493920521460625080328) (lf 8121032745) (lf 8121032745)) (node (lf 3359083) (lf 999910180299456586) (lf 3359083) (lf 3359083)))) (node (node (node (lf 873787397950750852) (lf 112159514902604) (lf 873787397950750852) (lf 873787397950750852)) (node (lf 22542605918217) (lf 112161729380396) (lf 22542605918217) (lf 22542605918217)) (node (lf 129756332400780) (lf 1130488177992351752) (lf 129756332400780) (lf 129756332400780)) (node (lf 16712130791) (lf 7969786150348663422988) (lf 16712130791) (lf 16712130791))) (node (node (lf 81605370723245044590002182) (lf 1008892084880834588) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 3288703017) (lf 123151745499188) (lf 3288703017) (lf 3288703017)) (node (lf 16711950553) (lf 1130500274231050272) (lf 16711950553) (lf 16711950553)) (node (lf 3244303) (lf 1044936279357980704) (lf 3244303) (lf 3244303))) (node (node (lf 14564139157) (lf 918828887084204072) (lf 14564139157) (lf 14564139157)) (node (lf 35738356244535) (lf 102260621885498) (lf 35738356244535) (lf 35738356244535)) (node (lf 107598678076773038304280612) (lf 1071953476190060592) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3473729) (lf 7305703380186586021930) (lf 3473729) (lf 3473729))) (node (node (lf 53330676293661) (lf 7114276904) (lf 53330676293661) (lf 53330676293661)) (node (lf 56630687899719) (lf 136352864600136) (lf 56630687899719) (lf 56630687899719)) (node (lf 61030076604459) (lf 7453232278088559411208) (lf 61030076604459) (lf 61030076604459)) (node (lf 3375481) (lf 936859785918758974) (lf 3375481) (lf 3375481)))) (node (node (node (lf 11074183301) (lf 737291) (lf 11074183301) (lf 11074183301)) (node (lf 90068884478223274941366282) (lf 9150611975841031946284) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 16040714439) (lf 1130522262853320712) (lf 16040714439) (lf 16040714439)) (node (lf 1153058410315055288) (lf 8781695091172493295628) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 10805715085) (lf 9150422815860589019164) (lf 10805715085) (lf 10805715085)) (node (lf 3557187603) (lf 8264979114614571089974) (lf 3557187603) (lf 3557187603)) (node (lf 6510321693) (lf 138001058660388) (lf 6510321693) (lf 6510321693)) (node (lf 3178785) (lf 8560054952304818077732) (lf 3178785) (lf 3178785))) (node (node (lf 85232590957989897410068490) (lf 125351036878888) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 105015844192414) (lf 136351925076026) (lf 105015844192414) (lf 105015844192414)) (node (lf 61029808136231) (lf 138002669486142) (lf 61029808136231) (lf 61029808136231)) (node (lf 3244363) (lf 1044936280431722544) (lf 3244363) (lf 3244363))) (node (node (lf 2886000675) (lf 819749693805723692) (lf 2886000675) (lf 2886000675)) (node (lf 57729259987013) (lf 126457528238156) (lf 57729259987013) (lf 57729259987013)) (node (lf 15906676909) (lf 891813890416492552) (lf 15906676909) (lf 15906676909)) (node (lf 3383707) (lf 1044949476047650886) (lf 3383707) (lf 3383707)))) (node (node (node (lf 221195) (lf 16643981323) (lf 221195) (lf 221195)) (node (lf 11068532859376786292772) (lf 102260621656116) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 6107619411) (lf 138002669076492) (lf 6107619411) (lf 6107619411)) (node (lf 2105533) (lf 8560181044298291658772) (lf 2105533) (lf 2105533))) (node (node (lf 14161191059) (lf 109961632350236) (lf 14161191059) (lf 14161191059)) (node (lf 1396180759362289702) (lf 918834386655871030) (lf 1396180759362289702) (lf 1396180759362289702)) (node (lf 53332690051105) (lf 114360350367782) (lf 53332690051105) (lf 53332690051105)) (node (lf 3309867) (lf 909817289648930852) (lf 3309867) (lf 3309867))) (node (node (lf 10478164980977407000588) (lf 102261695397928) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 141300197630113) (lf 105560230543424) (lf 141300197630113) (lf 141300197630113)) (node (lf 9076870067985174806694) (lf 1130534361910591562) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3211615) (lf 114361961480254) (lf 3211615) (lf 3211615))) (node (node (lf 24741763391493) (lf 8264961094718503436332) (lf 24741763391493) (lf 24741763391493)) (node (lf 128107132035209) (lf 1035951066443415642) (lf 128107132035209) (lf 128107132035209)) (node (lf 202317522370608) (lf 7969885227341442498568) (lf 202317522370608) (lf 202317522370608)) (lf 136348770959400)))) (node (node (node (node (lf 548899) (lf 1026922978950807610) (lf 548899) (lf 548899)) (node (lf 56628540153895) (lf 7527172396562072010796) (lf 56628540153895) (lf 56628540153895)) (node (lf 113263322349706) (lf 1117018059967381604) (lf 113263322349706) (lf 113263322349706)) (node (lf 1859763) (lf 8191093036038052151308) (lf 1859763) (lf 1859763))) (node (node (lf 112711552966797) (lf 774704903854850076) (lf 112711552966797) (lf 112711552966797)) (node (lf 3288719399) (lf 112155958018100) (lf 3288719399) (lf 3288719399)) (node (lf 66526963769417) (lf 138001058578458) (lf 66526963769417) (lf 66526963769417)) (node (lf 3211529) (lf 7969903251635556663322) (lf 3211529) (lf 3211529))) (node (node (lf 1777813) (lf 9150593952646429409308) (lf 1777813) (lf 1777813)) (node (lf 9224227824150620029098) (lf 105565599039546) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 7181492323) (lf 101166881923120) (lf 7181492323) (lf 7181492323)) (node (lf 3391803) (lf 114361558679590) (lf 3391803) (lf 3391803))) (node (node (lf 1319071) (lf 1026932871938015272) (lf 1319071) (lf 1319071)) (node (lf 55530505183301) (lf 13422477384) (lf 55530505183301) (lf 55530505183301)) (node (lf 128108608659657) (lf 7453178234893030866952) (lf 128108608659657) (lf 128108608659657)) (node (lf 3539307) (lf 127557308973160) (lf 3539307) (lf 3539307)))) (node (node (node (lf 4630585349) (lf 13690830855) (lf 4630585349) (lf 4630585349)) (node (lf 57727112241161) (lf 94565114232876) (lf 57727112241161) (lf 57727112241161)) (node (lf 7449731147) (lf 1130496974085505032) (lf 7449731147) (lf 7449731147)) (node (lf 2039929) (lf 114361558466572) (lf 2039929) (lf 2039929))) (node (node (lf 1302667) (lf 7084369465202851627036) (lf 1302667) (lf 1302667)) (node (lf 4362477585) (lf 1026943867054456884) (lf 4362477585) (lf 4362477585)) (node (lf 51133398212635) (lf 1130512368859136032) (lf 51133398212635) (lf 51133398212635)) (node (lf 3195157) (lf 936859783905493024) (lf 3195157) (lf 3195157))) (node (node (lf 14564139145) (lf 1035922479140667432) (lf 14564139145) (lf 14564139145)) (node (lf 34638576148511) (lf 12482953274) (lf 34638576148511) (lf 34638576148511)) (node (lf 130307766132901) (lf 108864000188486) (lf 130307766132901) (lf 130307766132901)) (node (lf 3178821) (lf 909828291207708714) (lf 3178821) (lf 3178821))) (node (node (lf 10625756967207516225552) (lf 123152416636968) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 98531217785703672605851654) (lf 13690912844) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1941613) (lf 828755799051681800) (lf 1941613) (lf 1941613)) (node (lf 3473785) (lf 972886377069330500) (lf 3473785) (lf 3473785)))) (node (node (node (lf 1122313) (lf 15033524320) (lf 1122313) (lf 1122313)) (node (lf 94569476931722) (lf 1116987273641803820) (lf 94569476931722) (lf 94569476931722)) (node (lf 123709085573321) (lf 1130484879725854732) (lf 123709085573321) (lf 123709085573321)) (node (lf 1007723) (lf 7453223277486374420500) (lf 1007723) (lf 1007723))) (node (node (lf 11879456905) (lf 864776896133988380) (lf 11879456905) (lf 11879456905)) (node (lf 12282388627) (lf 8265006136212335362102) (lf 12282388627) (lf 12282388627)) (node (lf 53332690034767) (lf 138002669273124) (lf 53332690034767) (lf 53332690034767)) (node (lf 3178789) (lf 7305703376888051138596) (lf 3178789) (lf 3178789))) (node (node (lf 837755303000948874) (lf 900819985864507432) (lf 837755303000948874) (lf 837755303000948874)) (node (lf 175926223028256) (lf 8486403099391829803072) (lf 175926223028256) (lf 175926223028256)) (node (lf 128108608643239) (lf 1130534361105285182) (lf 128108608643239) (lf 128108608643239)) (node (lf 3490125) (lf 891809487940780080) (lf 3490125) (lf 3490125))) (node (node (lf 11476967587) (lf 918828887084269612) (lf 11476967587) (lf 11476967587)) (node (lf 57729259986953) (lf 125351037190230) (lf 57729259986953) (lf 57729259986953)) (node (lf 7449960527) (lf 999900281473581064) (lf 7449960527) (lf 7449960527)) (node (lf 1035913685531148316) (lf 999913480042299466) (lf 1035913685531148316) (lf 1035913685531148316)))) (node (node (node (lf 1269899) (lf 819740897712603164) (lf 1269899) (lf 1269899)) (node (lf 97318390292645) (lf 12482723892) (lf 97318390292645) (lf 97318390292645)) (node (lf 1728707) (lf 1130534357749841932) (lf 1728707) (lf 1728707)) (node (lf 17249018049) (lf 7453205266386399789082) (lf 17249018049) (lf 17249018049))) (node (node (lf 1220629) (lf 8412634117704157593628) (lf 1220629) (lf 1220629)) (node (lf 12819292327) (lf 1026920777310191670) (lf 12819292327) (lf 12819292327)) (node (lf 1585320401457348640) (lf 1130531060959739942) (lf 1585320401457348640) (lf 1585320401457348640)) (node (lf 3457325) (lf 8781623046772594769956) (lf 3457325) (lf 3457325))) (node (node (lf 86322065875085) (lf 105558888153128) (lf 86322065875085) (lf 86322065875085)) (node (lf 9445602264933595480224) (lf 123158187999296) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 57731273498665) (lf 122059750285406) (lf 57731273498665) (lf 57731273498665)) (node (lf 3440993) (lf 111063023042628) (lf 3440993) (lf 3440993))) (node (node (lf 55528088969221) (lf 100067101294636) (lf 55528088969221) (lf 55528088969221)) (node (lf 1044949476249747592) (lf 125351439925338) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 974899) (lf 8191264170624869285896) (lf 974899) (lf 974899)) (lf 94561490010123)))) (node (node (node (node (lf 1335429) (lf 1035933476740448320) (lf 1335429) (lf 1335429)) (node (lf 88859811120685952419553286) (lf 8486403088396713525292) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 12249124504285601153092) (lf 136354877866086) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 958565) (lf 7453232280287582666764) (lf 958565) (lf 958565))) (node (node (lf 7527046286980976582794) (lf 94568469331996) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 4228243499) (lf 112157300195380) (lf 4228243499) (lf 4228243499)) (node (lf 15101272265) (lf 1130514567479771162) (lf 15101272265) (lf 15101272265)) (node (lf 3326217) (lf 8781650062872800903194) (lf 3326217) (lf 3326217))) (node (node (lf 1515657) (lf 125354795368476) (lf 1515657) (lf 1515657)) (node (lf 9224227823600260169882) (lf 8486403096093294919738) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 15369789603) (lf 909823889604427824) (lf 15369789603) (lf 15369789603)) (node (lf 3211583) (lf 1071957877524906022) (lf 3211583) (lf 3211583))) (node (node (lf 12819095707) (lf 13690830888) (lf 12819095707) (lf 12819095707)) (node (lf 11953940559313576148996) (lf 1008916274808094792) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 136355080093924) (lf 828752500516749320) (lf 136355080093924) (lf 136355080093924)) (node (lf 3441009) (lf 1044957171689521246) (lf 3441009) (lf 3441009)))) (node (node (node (lf 2483200005) (lf 704519) (lf 2483200005) (lf 2483200005)) (node (lf 10920940892388331929636) (lf 1035922479141044268) (lf 10920940892388331929636) (lf 10920940892388331929636)) (node (lf 14027448523) (lf 1130507969201946632) (lf 14027448523) (lf 14027448523)) (node (lf 1693419988130267224) (lf 1071933684510654476) (lf 1693419988130267224) (lf 1693419988130267224))) (node (node (lf 1187857) (lf 8412535038512355262492) (lf 1187857) (lf 1187857)) (node (lf 12886352044) (lf 125351439925300) (lf 12886352044) (lf 12886352044)) (node (lf 104576584825608357357961290) (lf 138002669240352) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 3195163) (lf 6494001601647080685604) (lf 3195163) (lf 3195163))) (node (node (lf 50029725442067) (lf 100059182432296) (lf 50029725442067) (lf 50029725442067)) (node (lf 11732412989545260630046) (lf 12482986042) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 129757741858980) (lf 13960151163) (lf 129757741858980) (lf 129757741858980)) (node (lf 3162439) (lf 936859784576581674) (lf 3162439) (lf 3162439))) (node (node (lf 15100813469) (lf 125351439925288) (lf 15100813469) (lf 15100813469)) (node (lf 127007486173379) (lf 8412724216084984234060) (lf 127007486173379) (lf 127007486173379)) (node (lf 7315742765) (lf 7010555456314998652936) (lf 7315742765) (lf 7315742765)) (node (lf 3219847) (lf 127557308317764) (lf 3219847) (lf 3219847)))) (node (node (node (lf 9740205138888510980100) (lf 15301640203) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 1417261) (lf 864791188308672564) (lf 1417261) (lf 1417261)) (node (lf 123709085524113) (lf 1130494775330652172) (lf 123709085524113) (lf 123709085524113)) (node (lf 1007725) (lf 7453250299084138692628) (lf 1007725) (lf 1007725))) (node (node (lf 14027202705) (lf 9150449837458353291292) (lf 14027202705) (lf 14027202705)) (node (lf 1387172460461703188) (lf 900819986804178998) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 12913148743045081579550) (lf 1130534359360454692) (lf 12913148743045081579550) (lf 12913148743045081579550)) (node (lf 3227943) (lf 8560081973902582349860) (lf 3227943) (lf 3227943))) (node (node (lf 18143888236557) (lf 1026920777309929512) (lf 18143888236557) (lf 18143888236557)) (node (lf 106115691389105) (lf 8265060184905422045248) (lf 106115691389105) (lf 106115691389105)) (node (lf 128108608413863) (lf 1130514570432561222) (lf 128108608413863) (lf 128108608413863)) (node (lf 3277145) (lf 936857585955946544) (lf 3277145) (lf 3277145))) (node (node (lf 12013854883) (lf 1026915279751774252) (lf 12013854883) (lf 12013854883)) (node (lf 57730333745161) (lf 123152416637014) (lf 57730333745161) (lf 57730333745161)) (node (lf 16040902862) (lf 7305766411889671651336) (lf 16040902862) (lf 16040902862)) (node (lf 94567328481320) (lf 8781695125257353756746) (lf 94567328481320) (lf 94567328481320)))) (node (node (node (lf 42333143965709) (lf 85767678656540) (lf 42333143965709) (lf 42333143965709)) (node (lf 130303739125925) (lf 105559156588596) (lf 130303739125925) (lf 130303739125925)) (node (lf 14497235092) (lf 1130496974890811412) (lf 14497235092) (lf 14497235092)) (node (lf 3187075) (lf 828753601236353050) (lf 3187075) (lf 3187075))) (node (node (lf 1243008891726479364) (lf 85767947468828) (lf 1243008891726479364) (lf 1243008891726479364)) (node (lf 136902151184567) (lf 100062672404534) (lf 136902151184567) (lf 136902151184567)) (node (lf 141302345441489) (lf 1130507971483648042) (lf 141302345441489) (lf 141302345441489)) (node (lf 3244337) (lf 7453250308979743342630) (lf 3244337) (lf 3244337))) (node (node (lf 846764701413228692) (lf 105560230330408) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 4765294659) (lf 126456722931776) (lf 4765294659) (lf 4765294659)) (node (lf 57731273269289) (lf 1130534362850115672) (lf 57731273269289) (lf 57731273269289)) (node (lf 3391845) (lf 127555697705028) (lf 3391845) (lf 3391845))) (node (node (lf 88253503491431971867082756) (lf 8412553061706957799468) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 50033081294923) (lf 15435874394) (lf 50033081294923) (lf 50033081294923)) (node (lf 811091) (lf 1044949471886901256) (lf 811091) (lf 811091)) (lf 1026915282369413164)))) (node (node (node (node (lf 1597579) (lf 12885426187) (lf 1597579) (lf 1597579)) (node (lf 15436406946) (lf 8265060173910305767468) (lf 15436406946) (lf 15436406946)) (node (lf 129756332400842) (lf 138001997799494) (lf 129756332400842) (lf 129756332400842)) (node (lf 8121147447) (lf 8560054939110678544396) (lf 8121147447) (lf 8121147447))) (node (node (lf 385041) (lf 900805692213329948) (lf 385041) (lf 385041)) (node (lf 7449600047) (lf 123151745466420) (lf 7449600047) (lf 7449600047)) (node (lf 1777865) (lf 1130534358689366042) (lf 1777865) (lf 1777865)) (node (lf 3260685) (lf 7453232291282698944544) (lf 3260685) (lf 3260685))) (node (node (lf 12416458901) (lf 136349911810076) (lf 12416458901) (lf 12416458901)) (node (lf 12953559213) (lf 8265060181606887161914) (lf 12953559213) (lf 12953559213)) (node (lf 57731139264549) (lf 138002669371440) (lf 57731139264549) (lf 57731139264549)) (node (lf 3350935) (lf 8560181054193896308774) (lf 3350935) (lf 3350935))) (node (node (lf 14966841503) (lf 704552) (lf 14966841503) (lf 14966841503)) (node (lf 47833655337027) (lf 9150611991234194735176) (lf 47833655337027) (lf 47833655337027)) (node (lf 61030211084363) (lf 7969732104954111623176) (lf 61030211084363) (lf 61030211084363)) (node (lf 3359091) (lf 909831583300091966) (lf 3359091) (lf 3359091)))) (node (node (node (lf 10000343173) (lf 126453166162010) (lf 10000343173) (lf 10000343173)) (node (lf 58827831877675) (lf 1008900881645305900) (lf 58827831877675) (lf 58827831877675)) (node (lf 13893198023) (lf 909801899774525448) (lf 13893198023) (lf 13893198023)) (node (lf 141303956054201) (lf 999913475881549836) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 2214731785) (lf 7527109337371195686940) (lf 2214731785) (lf 2214731785)) (node (lf 105564995944592) (lf 868404) (lf 105564995944592) (lf 105564995944592)) (node (lf 6510321755) (lf 1130496975964553252) (lf 6510321755) (lf 6510321755)) (node (lf 3375389) (lf 7969741127546529169444) (lf 3375389) (lf 3375389))) (node (node (lf 50031738707987) (lf 112155286732840) (lf 50031738707987) (lf 50031738707987)) (node (lf 864796144299327646) (lf 125356808634426) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 61029942616103) (lf 138004682702958) (lf 61029942616103) (lf 61029942616103)) (node (lf 3293511) (lf 909828291610361904) (lf 3293511) (lf 3293511))) (node (node (lf 8265006124671624773776) (lf 1117019159478976552) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 126457663258823) (lf 1026932872340865100) (lf 126457663258823) (lf 126457663258823)) (node (lf 7315693645) (lf 936845488643506184) (lf 7315693645) (lf 7315693645)) (node (lf 3441021) (lf 936859786455629894) (lf 3441021) (lf 3441021)))) (node (node (node (lf 13490004101) (lf 15436177510) (lf 13490004101) (lf 13490004101)) (node (lf 59926403964941) (lf 100061598367796) (lf 59926403964941) (lf 59926403964941)) (node (lf 1008921229322190992) (lf 1130507969470382092) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 2105595) (lf 1044936278552674324) (lf 2105595) (lf 2105595))) (node (node (lf 5570256915) (lf 8265042150715703230492) (lf 5570256915) (lf 5570256915)) (node (lf 34638307680295) (lf 109963377180726) (lf 34638307680295) (lf 34638307680295)) (node (lf 123160269275294) (lf 1130507971215212582) (lf 123160269275294) (lf 123160269275294)) (node (lf 3162411) (lf 972878685588357156) (lf 3162411) (lf 3162411))) (node (node (lf 51129505521677) (lf 12214255656) (lf 51129505521677) (lf 51129505521677)) (node (lf 106115557171377) (lf 105560230510656) (lf 106115557171377) (lf 106115557171377)) (node (lf 9076870068535266394278) (lf 1130531063107223622) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3440987) (lf 972891880533196848) (lf 3440987) (lf 3440987))) (node (node (lf 29139809902627) (lf 6863008545114027376684) (lf 29139809902627) (lf 29139809902627)) (node (lf 128107668906183) (lf 15435874390) (lf 128107668906183) (lf 128107668906183)) (node (lf 7449976881) (lf 114358336651272) (lf 7449976881) (lf 7449976881)) (node (lf 126450682626059) (lf 1071978771064406110) (lf 126450682626059) (lf 126450682626059)))) (node (node (node (lf 81000833945388945089052676) (lf 1035913683047612444) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 103915460010125) (lf 12885426228) (lf 103915460010125) (lf 103915460010125)) (node (lf 52232641470535) (lf 138002669142036) (lf 52232641470535) (lf 52232641470535)) (node (lf 3260675) (lf 7453277323980437848090) (lf 3260675) (lf 3260675))) (node (node (lf 1220741) (lf 1026906483659063324) (lf 1220741) (lf 1220741)) (node (lf 1531963) (lf 1026920777712959542) (lf 1531963) (lf 1531963)) (node (lf 1013431976446263456) (lf 909820591472197674) (lf 1013431976446263456) (lf 1013431976446263456)) (node (lf 3424565) (lf 7453277330577507614758) (lf 3424565) (lf 3424565))) (node (node (lf 1302559) (lf 1008916274136809512) (lf 1302559) (lf 1302559)) (node (lf 13624729795) (lf 918844281186779208) (lf 13624729795) (lf 13624729795)) (node (lf 66527500738633) (lf 6051162634893771505672) (lf 66527500738633) (lf 66527500738633)) (node (lf 3359079) (lf 999907981276201030) (lf 3359079) (lf 3359079))) (node (node (lf 94569074278532) (lf 864785692227010604) (lf 94569074278532) (lf 94569074278532)) (node (lf 99739700883462732043010058) (lf 125359358771296) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 2056439) (lf 6125012663782550487052) (lf 2056439) (lf 2056439)) (lf 136348770959412))))) (node (node (node (node (node (lf 286731) (lf 900822189384204346) (lf 286731) (lf 286731)) (node (lf 125355869642884) (lf 864785693569187884) (lf 125355869642884) (lf 125355869642884)) (node (lf 927853687049044106) (lf 1035953265735155812) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 2056403) (lf 7305649320498383061004) (lf 2056403) (lf 2056403))) (node (node (lf 95118293049477) (lf 6715389547731715719196) (lf 95118293049477) (lf 95118293049477)) (node (lf 8707709974640019669132) (lf 1026930672914726964) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 53332287348809) (lf 1130494776270176282) (lf 53332287348809) (lf 53332287348809)) (node (lf 3482023) (lf 7453340374375221149722) (lf 3482023) (lf 3482023))) (node (node (lf 1319061) (lf 8412724189696705167388) (lf 1319061) (lf 1319061)) (node (lf 11585104751532957909018) (lf 136351656640566) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 6913040483) (lf 1130525563669954602) (lf 6913040483) (lf 6913040483)) (node (lf 3408183) (lf 101166210383910) (lf 3408183) (lf 3408183))) (node (node (lf 6375596059) (lf 112155958018088) (lf 6375596059) (lf 6375596059)) (node (lf 1017928978064261315) (lf 112163608428616) (lf 1017928978064261315) (lf 1017928978064261315)) (node (lf 7047028777) (lf 7453151213295266594824) (lf 7047028777) (lf 7047028777)) (node (lf 3391851) (lf 1044946176573243466) (lf 3391851) (lf 3391851)))) (node (node (node (lf 872488965) (lf 1008918476045942860) (lf 872488965) (lf 872488965)) (node (lf 57727112241189) (lf 94564040491052) (lf 57727112241189) (lf 57727112241189)) (node (lf 1695823) (lf 1130491476527284232) (lf 1695823) (lf 1695823)) (node (lf 16712130743) (lf 8560081960708442816524) (lf 16712130743) (lf 16712130743))) (node (node (lf 1187979) (lf 1026906483658752028) (lf 1187979) (lf 1187979)) (node (lf 4362477613) (lf 125351037190196) (lf 4362477613) (lf 4362477613)) (node (lf 16711885001) (lf 138001058627616) (lf 16711885001) (lf 16711885001)) (node (lf 3260687) (lf 7453340377673756033056) (lf 3260687) (lf 3260687))) (node (node (lf 12416458889) (lf 94563771711528) (lf 12416458889) (lf 12416458889)) (node (lf 35738356244527) (lf 1008908577555529786) (lf 35738356244527) (lf 35738356244527)) (node (lf 107598678076771388835266596) (lf 1130534360165761072) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3506497) (lf 7453277332776530870314) (lf 3506497) (lf 3506497))) (node (node (lf 10625612834976808796176) (lf 136347495645224) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 56630151012419) (lf 112156226535500) (lf 56630151012419) (lf 56630151012419)) (node (lf 109412288176133265261609034) (lf 7969741112153366380552) (lf 109412288176133265261609034) (lf 109412288176133265261609034)) (node (lf 3408249) (lf 972891881472720958) (lf 3408249) (lf 3408249)))) (node (node (node (lf 73735) (lf 1138778) (lf 73735) (lf 73735)) (node (lf 90068884532267570048622602) (lf 125355869110316) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 16040845519) (lf 1130525561388253192) (lf 16040845519) (lf 16040845519)) (node (lf 1121531562716496056) (lf 7453178241490100633620) (lf 1121531562716496056) (lf 1121531562716496056))) (node (node (lf 11879456909) (lf 102265050841116) (lf 11879456909) (lf 11879456909)) (node (lf 3959873587) (lf 8412553067204515938358) (lf 3959873587) (lf 3959873587)) (node (lf 6241755165) (lf 1130507971080994852) (lf 6241755165) (lf 6241755165)) (node (lf 3211553) (lf 828759099465662500) (lf 3211553) (lf 3211553))) (node (node (lf 6862900449933387776138) (lf 126450682724392) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 1581121) (lf 7527172407557188288576) (lf 1581121) (lf 1581121)) (node (lf 108203214782563847118798918) (lf 1130522266477199422) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3293515) (lf 1071957878195994672) (lf 3293515) (lf 3293515))) (node (node (lf 3422871587) (lf 837764092583641132) (lf 3422871587) (lf 3422871587)) (node (lf 40136939708425) (lf 1117004865827848268) (lf 40136939708425) (lf 40136939708425)) (node (lf 15906480301) (lf 909828288926007304) (lf 15906480301) (lf 15906480301)) (node (lf 837755301926486044) (lf 8191327255104513048646) (lf 837755301926486044) (lf 837755301926486044)))) (node (node (node (lf 352267) (lf 16644137080) (lf 352267) (lf 352267)) (node (lf 11068532859376786292748) (lf 1008908577555300404) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 6107586627) (lf 1130525561656688652) (lf 6107586627) (lf 6107586627)) (node (lf 1941693) (lf 936859783100186644) (lf 1941693) (lf 1941693))) (node (node (lf 1269907) (lf 918820091662532636) (lf 1269907) (lf 1269907)) (node (lf 105015777091751) (lf 9150503894947532996662) (lf 105015777091751) (lf 105015777091751)) (node (lf 53332690018337) (lf 138002669289510) (lf 53332690018337) (lf 53332690018337)) (node (lf 3375405) (lf 1071946878650187812) (lf 3375405) (lf 3375405))) (node (node (lf 10478164982626875768844) (lf 1116994970222805032) (lf 10478164982626875768844) (lf 10478164982626875768844)) (node (lf 7121298999747529801888) (lf 12885639232) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 1908841) (lf 118761215402072) (lf 1908841) (lf 1908841)) (node (lf 3277151) (lf 972881985465417790) (lf 3277151) (lf 3277151))) (node (node (lf 55528357437477) (lf 8412535047308448284716) (lf 55528357437477) (lf 55528357437477)) (node (lf 128107668906121) (lf 123152416637018) (lf 128107668906121) (lf 128107668906121)) (node (lf 202317388120112) (lf 8560181037701221892104) (lf 202317388120112) (lf 202317388120112)) (lf 327687)))) (node (node (node (node (lf 77978150488493595035746308) (lf 102263910383674) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 88858040197222780681601030) (lf 900814489246040108) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 1679437) (lf 15301689444) (lf 1679437) (lf 1679437)) (node (lf 1728691) (lf 8560027917512914272268) (lf 1728691) (lf 1728691))) (node (node (lf 6346382602072256233604) (lf 8264916049926136627228) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 4228259887) (lf 112156226453556) (lf 4228259887) (lf 4228259887)) (node (lf 1549291054346977352) (lf 1130507970409906202) (lf 1549291054346977352) (lf 1549291054346977352)) (node (lf 3227913) (lf 8781559990880253329434) (lf 3227913) (lf 3227913))) (node (node (lf 1319049) (lf 123155772080156) (lf 1319049) (lf 1319049)) (node (lf 9224227824150620029082) (lf 7527172404258653405242) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 6913024067) (lf 1130507971886301232) (lf 6913024067) (lf 6913024067)) (node (lf 3440955) (lf 972878685722574886) (lf 3440955) (lf 3440955))) (node (node (lf 12819112095) (lf 1035940071326973992) (lf 12819112095) (lf 12819112095)) (node (lf 42336097181701) (lf 1008916274136957000) (lf 42336097181701) (lf 42336097181701)) (node (lf 136904835915977) (lf 7453205256490795139080) (lf 136904835915977) (lf 136904835915977)) (node (lf 3285391) (lf 130855843856494) (lf 3285391) (lf 3285391)))) (node (node (node (lf 1409392645) (lf 13690830859) (lf 1409392645) (lf 1409392645)) (node (lf 26940786647049) (lf 1116987273641639980) (lf 26940786647049) (lf 26940786647049)) (node (lf 6375989319) (lf 1130500272620437512) (lf 6375989319) (lf 6375989319)) (node (lf 13872496543863466164312) (lf 1044936278015803404) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 1695883) (lf 7527091322972686172188) (lf 1695883) (lf 1695883)) (node (lf 91880723694654925561987088) (lf 123152416636980) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 52232909905947) (lf 909815093511405600) (lf 52232909905947) (lf 52232909905947)) (node (lf 3227925) (lf 8191264183819008819232) (lf 3227925) (lf 3227925))) (node (node (lf 972878685320413320) (lf 94565113888808) (lf 972878685320413320) (lf 972878685320413320)) (node (lf 96111964126363120197550110) (lf 1008908577555562554) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 129757943210210) (lf 138001998348358) (lf 129757943210210) (lf 129757943210210)) (node (lf 3195205) (lf 114361558712362) (lf 3195205) (lf 3195205))) (node (node (lf 10805829789) (lf 1117015860944044072) (lf 10805829789) (lf 10805829789)) (node (lf 98531217821735768226848774) (lf 1008918473160212556) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 893035) (lf 7010528434717234380808) (lf 893035) (lf 893035)) (node (lf 3506553) (lf 1044943972181000260) (lf 3506553) (lf 3506553)))) (node (node (node (lf 40134925950981) (lf 125351439925259) (lf 40134925950981) (lf 40134925950981)) (node (lf 102266125508746) (lf 11543593004) (lf 102266125508746) (lf 102266125508746)) (node (lf 123709085556937) (lf 1130488178260787212) (lf 123709085556937) (lf 123709085556937)) (node (lf 1007707) (lf 6494001592850987663380) (lf 1007707) (lf 1007707))) (node (node (lf 14026940553) (lf 864776896402423836) (lf 14026940553) (lf 14026940553)) (node (lf 12550824099) (lf 8412580088802280210486) (lf 12550824099) (lf 12550824099)) (node (lf 53332690001999) (lf 1130525563267301412) (lf 53332690001999) (lf 53332690001999)) (node (lf 3195173) (lf 7453277329477995986980) (lf 3195173) (lf 3195173))) (node (node (lf 837756402512576650) (lf 918834384642424872) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 1441187619047604256) (lf 109964048269376) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 131407277777095) (lf 138001997414468) (lf 131407277777095) (lf 131407277777095)) (node (lf 3277139) (lf 909823886718697520) (lf 3277139) (lf 3277139))) (node (node (lf 12013838499) (lf 94563771777068) (lf 12013838499) (lf 12013838499)) (node (lf 57730333745221) (lf 7114276950) (lf 57730333745221) (lf 57730333745221)) (node (lf 7449927727) (lf 1044936277747367944) (lf 7449927727) (lf 7449927727)) (node (lf 85771235967004) (lf 1044949476316086346) (lf 85771235967004) (lf 85771235967004)))) (node (node (node (lf 1400971) (lf 837755296490520604) (lf 1400971) (lf 1400971)) (node (lf 97318390292621) (lf 900825483422728244) (lf 97318390292621) (lf 97318390292621)) (node (lf 1728659) (lf 1130488178797658132) (lf 1728659) (lf 1728659)) (node (lf 17248821441) (lf 6493992588950267789338) (lf 17248821441) (lf 17248821441))) (node (node (lf 29139004465171) (lf 8486421093999130017820) (lf 29139004465171) (lf 29139004465171)) (node (lf 135802505322663) (lf 12214517814) (lf 135802505322663) (lf 135802505322663)) (node (lf 1585320401323098144) (lf 1130534359494672422) (lf 1585320401323098144) (lf 1585320401323098144)) (node (lf 3522861) (lf 8781650068370359042084) (lf 3522861) (lf 3522861))) (node (node (lf 88521223348365) (lf 105559156588584) (lf 88521223348365) (lf 88521223348365)) (node (lf 9445602264933327044768) (lf 1026926275271098432) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 8121032807) (lf 138003609157726) (lf 8121032807) (lf 8121032807)) (node (lf 3490145) (lf 13960151108) (lf 3490145) (lf 3490145))) (node (node (lf 29140078338053) (lf 7084387488397454164012) (lf 29140078338053) (lf 29140078338053)) (node (lf 1044953874296258696) (lf 1117018059967332442) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 1007715) (lf 8781559980984648679432) (lf 1007715) (lf 1007715)) (lf 819749693805658123)))) (node (node (node (node (lf 1597573) (lf 105560230330375) (lf 1597573) (lf 1597573)) (node (lf 88859811120685952352403462) (lf 900814490588217388) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 12249124504285601153036) (lf 16643981418) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 958517) (lf 7305676342096147333132) (lf 958517) (lf 958517))) (node (node (lf 7527046286980775231620) (lf 819740897712701468) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 7449468971) (lf 1117004865827602484) (lf 7449468971) (lf 7449468971)) (node (lf 16711950553) (lf 138002669191194) (lf 16711950553) (lf 16711950553)) (node (lf 3178765) (lf 6493992592248802672672) (lf 3178765) (lf 3178765))) (node (node (lf 1777801) (lf 1035913683316555804) (lf 1777801) (lf 1777801)) (node (lf 12953559227) (lf 109963645616186) (lf 12953559227) (lf 12953559227)) (node (lf 15504007363) (lf 909823890007081008) (lf 15504007363) (lf 15504007363)) (node (lf 3244351) (lf 7453340380972290916390) (lf 3244351) (lf 3244351))) (node (node (lf 14966579355) (lf 6040502312) (lf 14966579355) (lf 14966579355)) (node (lf 11953940561512800755716) (lf 9150593976835685220424) (lf 11953940561512800755716) (lf 11953940561512800755716)) (node (lf 128108541542600) (lf 738665110243147784) (lf 128108541542600) (lf 128108541542600)) (node (lf 3457393) (lf 1071978769453793374) (lf 3457393) (lf 3457393)))) (node (node (node (lf 4630683653) (lf 704523) (lf 4630683653) (lf 4630683653)) (node (lf 10920940888539839889416) (lf 94565114265644) (lf 10920940888539839889416) (lf 10920940888539839889416)) (node (lf 14027448519) (lf 137997836648456) (lf 14027448519) (lf 14027448519)) (node (lf 136905775456441) (lf 8781541968785162420236) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 1140957193) (lf 819740901202378780) (lf 1140957193) (lf 1140957193)) (node (lf 11879678096) (lf 1117018059967332404) (lf 11879678096) (lf 11879678096)) (node (lf 104576584825608357357961242) (lf 1130525562998865952) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3244315) (lf 828753601907441700) (lf 3244315) (lf 3244315))) (node (node (lf 50031738724379) (lf 102258474123304) (lf 50031738724379) (lf 50031738724379)) (node (lf 106115691405495) (lf 1008908578226700346) (lf 106115691405495) (lf 106115691405495)) (node (lf 129757943210148) (lf 16846028984) (lf 129757943210148) (lf 129757943210148)) (node (lf 3211591) (lf 8781695107665167712298) (lf 3211591) (lf 3211591))) (node (node (lf 123708011454621) (lf 1117018059967332392) (lf 123708011454621) (lf 123708011454621)) (node (lf 113263121064130) (lf 1008918473831350348) (lf 113263121064130) (lf 113263121064130)) (node (lf 893029) (lf 792708305771692040) (lf 893029) (lf 893029)) (node (lf 3375485) (lf 999917870841004100) (lf 3375485) (lf 3375485)))) (node (node (node (lf 79791760605864921497911300) (lf 15301959780) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 26941055131685) (lf 900819985864507444) (lf 26941055131685) (lf 26941055131685)) (node (lf 1008921229322191048) (lf 1130496974353940492) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 1007709) (lf 7453277320681902964756) (lf 1007709) (lf 1007709))) (node (node (lf 1204243) (lf 105563585773596) (lf 1204243) (lf 1204243)) (node (lf 11363716796102272647188) (lf 8265042165009354391606) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 15034212558) (lf 1130496976098770982) (lf 15034212558) (lf 15034212558)) (node (lf 3309863) (lf 8781442902787499622436) (lf 3309863) (lf 3309863))) (node (node (lf 15944730714125) (lf 1035927976698888232) (lf 15944730714125) (lf 15944730714125)) (node (lf 106115691389089) (lf 918839884214009920) (lf 106115691389089) (lf 106115691389089)) (node (lf 135805726941383) (lf 138002669551686) (lf 135805726941383) (lf 135805726941383)) (node (lf 3293529) (lf 7969885249331675054128) (lf 3293529) (lf 3293529))) (node (node (lf 15235080355) (lf 94565113954348) (lf 15235080355) (lf 15235080355)) (node (lf 119311039013063) (lf 15033172054) (lf 119311039013063) (lf 119311039013063)) (node (lf 1958094) (lf 7453340364479616499720) (lf 1958094) (lf 1958094)) (node (lf 102263909990440) (lf 999917878491463768) (lf 102263909990440) (lf 102263909990440)))) (node (node (node (lf 42333143932933) (lf 85767947091996) (lf 42333143932933) (lf 42333143932933)) (node (lf 97318390243469) (lf 1008911876090232884) (lf 97318390243469) (lf 97318390243469)) (node (lf 1720468) (lf 138001058529300) (lf 1720468) (lf 1720468)) (node (lf 3195139) (lf 7453232287984164061210) (lf 3195139) (lf 3195139))) (node (node (lf 1220755) (lf 1026906483659030556) (lf 1220755) (lf 1220755)) (node (lf 16711622839) (lf 12214550582) (lf 16711622839) (lf 16711622839)) (node (lf 123709622460577) (lf 138000118349866) (lf 123709622460577) (lf 123709622460577)) (node (lf 3309873) (lf 828759099599880230) (lf 3309873) (lf 3309873))) (node (node (lf 846764701413228684) (lf 1116998268757737512) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 5033730115) (lf 12885770304) (lf 5033730115) (lf 5033730115)) (node (lf 8121032805) (lf 1130534363252768862) (lf 8121032805) (lf 8121032805)) (node (lf 3424613) (lf 909835988728627270) (lf 3424613) (lf 3424613))) (node (node (lf 88255274378863047984037892) (lf 837764095804915756) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 50032947060803) (lf 868442) (lf 50032947060803) (lf 50032947060803)) (node (lf 811059) (lf 8191327221019652587528) (lf 811059) (lf 811059)) (lf 94565113888779)))) (node (node (node (node (lf 1335443) (lf 918844284475113544) (lf 1335443) (lf 1335443)) (node (lf 126456052375714) (lf 8412634126500250615852) (lf 126456052375714) (lf 126456052375714)) (node (lf 114362968260748) (lf 138002266234954) (lf 114362968260748) (lf 114362968260748)) (node (lf 7986798679) (lf 828759097855049740) (lf 7986798679) (lf 7986798679))) (node (node (lf 647185) (lf 918820090991247388) (lf 647185) (lf 647185)) (node (lf 1450033) (lf 125351037157428) (lf 1450033) (lf 1450033)) (node (lf 2040025) (lf 1130493677161185312) (lf 2040025) (lf 2040025)) (node (lf 3293453) (lf 7453250305681208459296) (lf 3293453) (lf 3293453))) (node (node (lf 14563942549) (lf 94561490010152) (lf 14563942549) (lf 14563942549)) (node (lf 12953559197) (lf 918836585679126586) (lf 12953559197) (lf 12953559197)) (node (lf 55531981545509) (lf 1130522265537675312) (lf 55531981545509) (lf 55531981545509)) (node (lf 3375425) (lf 936859784308146214) (lf 3375425) (lf 3375425))) (node (node (lf 1318945) (lf 123151745499176) (lf 1318945) (lf 1318945)) (node (lf 56629748359235) (lf 125357748158536) (lf 56629748359235) (lf 56629748359235)) (node (lf 61030211084331) (lf 6494001586253917896712) (lf 61030211084331) (lf 61030211084331)) (node (lf 3391859) (lf 972881979022803006) (lf 3391859) (lf 3391859)))) (node (node (node (lf 11074084997) (lf 9329000538) (lf 11074084997) (lf 11074084997)) (node (lf 58827831894059) (lf 9150593961442522431532) (lf 58827831894059) (lf 58827831894059)) (node (lf 14966972619) (lf 1130514566271811592) (lf 14966972619) (lf 14966972619)) (node (lf 136904835801273) (lf 8191327223218675843084) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 3288473609) (lf 837755298638151708) (lf 3288473609) (lf 3288473609)) (node (lf 1466419) (lf 16643981364) (lf 1466419) (lf 1466419)) (node (lf 6241869901) (lf 792723702222815268) (lf 6241869901) (lf 6241869901)) (node (lf 3440925) (lf 7305676355290286866468) (lf 3440925) (lf 3440925))) (node (node (lf 85231410240267290920763402) (lf 5771788328) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 105565935583414) (lf 1035930175990972474) (lf 105565935583414) (lf 105565935583414)) (node (lf 57731273252903) (lf 138001460527166) (lf 57731273252903) (lf 57731273252903)) (node (lf 3342663) (lf 114361558761520) (lf 3342663) (lf 3342663))) (node (node (lf 1335331) (lf 15435874344) (lf 1335331) (lf 1335331)) (node (lf 126457663250626) (lf 9150611993433217990732) (lf 126457663250626) (lf 126457663250626)) (node (lf 7315693613) (lf 7969786148149640167432) (lf 7315693613) (lf 7315693613)) (node (lf 3473789) (lf 7969903275824812474438) (lf 3473789) (lf 3473789)))) (node (node (node (lf 109960827576452) (lf 136348770959466) (lf 109960827576452) (lf 109960827576452)) (node (lf 26941055082509) (lf 1008906378532012084) (lf 26941055082509) (lf 26941055082509)) (node (lf 1008921229322158224) (lf 137998105083916) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 2056429) (lf 7453340371076686266388) (lf 2056429) (lf 2056429))) (node (node (lf 1220755) (lf 8486403079600620503068) (lf 1220755) (lf 1220755)) (node (lf 65425170161703) (lf 918834385313693750) (lf 65425170161703) (lf 65425170161703)) (node (lf 123160269275294) (lf 137999849914406) (lf 123160269275294) (lf 123160269275294)) (node (lf 3195179) (lf 999900283352629284) (lf 3195179) (lf 3195179))) (node (node (lf 51129237020685) (lf 918836583665713192) (lf 51129237020685) (lf 51129237020685)) (node (lf 106115557105825) (lf 12885606464) (lf 106115557105825) (lf 106115557105825)) (node (lf 8781695141208057757862) (lf 1130534361642156102) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3473755) (lf 8560262124484747264048) (lf 3473755) (lf 3473755))) (node (node (lf 55528088969251) (lf 7379517379178834346028) (lf 55528088969251) (lf 55528088969251)) (node (lf 128106595147913) (lf 868438) (lf 128106595147913) (lf 128106595147913)) (node (lf 7449944113) (lf 972852292208853000) (lf 7449944113) (lf 7449944113)) (node (lf 126453166161960) (lf 1071984268622545000) (lf 126453166161960) (lf 126453166161960)))) (node (node (node (lf 81000834017446539126980612) (lf 85769020833820) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 6936768500368374268044) (lf 918844280247222324) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 65427317907527) (lf 1130525562193559572) (lf 65427317907527) (lf 65427317907527)) (node (lf 3318163) (lf 909828290133966874) (lf 3318163) (lf 3318163))) (node (node (lf 10537312389) (lf 1035913683048022044) (lf 10537312389) (lf 10537312389)) (node (lf 34638576115739) (lf 9150611981338590085174) (lf 34638576115739) (lf 34638576115739)) (node (lf 1153045214564909216) (lf 1130514568553513002) (lf 1153045214564909216) (lf 1153045214564909216)) (node (lf 3473717) (lf 936845490656772134) (lf 3473717) (lf 3473717))) (node (node (lf 2214846491) (lf 1026930672914726952) (lf 2214846491) (lf 2214846491)) (node (lf 14161600707) (lf 8265060189303468556360) (lf 14161600707) (lf 14161600707)) (node (lf 66527500738601) (lf 6272523563778688778248) (lf 66527500738601) (lf 66527500738601)) (node (lf 3408231) (lf 1044943977549987910) (lf 3408231) (lf 3408231))) (node (node (lf 125355869642914) (lf 864785692495446060) (lf 125355869642914) (lf 125355869642914)) (node (lf 99740291233317385855918090) (lf 126458870415456) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 2023651) (lf 6272586616372495335436) (lf 2023651) (lf 2023651)) (lf 425991))))))
set_option maxRecDepth 524288 in
private def p33352 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x194c86146f78cfe1bda868c0050759433e03280671911433605f8c42a197010c0fe41ed80d605bc83941e983d6276a0f2c1e503da07a44ea50c980a641d605290750d15431e3c786b8a18b194c0cc90c385da0d12860c653047a25a285ac653216306641a2508f8ca6430282dc6610cbe194c82d90b100d6423c10390b5050243060e98252a1530d1c0d3507f8ca60d54173833e840f423c66a90b12152181c6778207044a089c6258d7b0076017c1f3c3e708e1081e8478cd519de0704024905b04aa194c103809b014605f483f8cb92142349c1a28341211b0b6c1a39036840f423c66a8cef03820124858806b2152416c32982071a4e09bc685806705264304846834505b6083c36a87a30d4a02cc21380a4a11b416c858826f1a160a4c03380490ca606746bb9071014a1a9433d86d520f60b6c84650c1a0b642c41038d2704de423c302860903b2428465c806b215202f46258d7300760664860508da11a0cfa860c6530c0e18141a280b3086a10dc1c381012051081e8478cd519de0704858806b20b60954330865f0ca60a7c1408253003e425c64e8065218242fc0608206a18342c403590a9084e41c4059819d1aed42fe14680490ca6029483b86a5068e19ec19f86d505b6083a847c199211d42f616d833ea127424c368508fa162416c13b8d27217a312c84790bf0452430285fd0b1211e0b6c85e8c4b008e416c13b8d2704e6342c14590bf0cea1b4483d90c185da33ba85fd0b120b609dc69390bd189602fc1398d0b0516095432986f1055e0d1c1a050b782d64252847d0b71972194c847833ea17b42dc65c81271a7942ee2c68202a06f0abc81b820ea1731ecc36850b7833e42c482d82770cc21974329834506820bcc1b850b58ca606648468340a1671ed435a50b18ca642c40cc8340a163416c84690af8cc2197c3298285051242ae03790aaa153416c330865f0ca6029c0548341056242a414290ad851242ae0e68252a15303246b950a7883235ca852c43f09c11cd63d98734a1471ed435150a1831e194c1ac8340a0b7416c69e509f8d8a06a284ec0c12131426e329834101660d1c2139099834e029483a86c4a12b194c0a5c06d02953206640815500d631b282dc6532102416c6938355068202a4159506d8cea1a2c029505ba116342c82d825719aa0964636804300d632e484c8c4b212a054404782e920d942560cc8653068a0d041738347212a33ba84cc04300d6198406181fd011e007c0908175212f065483050958452030483f8049034e1b2433d868f00a600b46a950938f661a2a848c7b50d59423e1ab8d3ca11b0d5469e508b8ca64226037824ea10f1064204502180e24082842c67f0dad1e1e3dd8786a1071b5c052867f0d5141e63299078840f32e48408d3c83ff07fc00a8206a103194c1748357067d41fe0be865302fe327483ec06d20f141ee0e2820ea0f3039c0a75077855e029437890758f661a82640c15102a605546408c6d20e701040475071885e10ac837cd5f2076359282dd05b0ca60cfc1a2819d032a063c8378c4b126634f41aa8d27045208bc677906919a941be69e8cb9193a35dc330865d025a04846ba84ff190205d42738153111d41b6329906b81520d12834c1cb04351e5e17b86428d0f1a1c3cb50678cbe14ba832c017004607f23dbc7b70cb5418e3038470a0c3194c82fc06d029d417622184e0a0b70ba469e470785ee1912344c48d0b061182341c3070e161c3434486830df21e9438382d30c62089c17041d783aa075c30850598936415e2c7864082c304dc0b050558f4e1bee3dd86fa8d0b1ea434290538e460d2a827c61f074a1202276c65b09da413c3dc50518c4e19b417a864483a30744012471f8d121c7a382c7c50e09413e3dd876aa04b067c07d81748f430b5437ec65b204a1bf2319c6130c651d663d085fa8d7b1d643e286bca09b1f143ac504b8cce0db23a8c7c50ea14126329830f06220b3c12646bf8d7e411e3d586fca08b170c20e5043892e19ac320476d8722003c39687b30ce5118631784e90f521eac3b6445788ae02ac2305041839e0734819503fa06640f603781cd049910161be8404a07701c421e837d081940e63358648a06f1b4481ac7b30de10c4e3298319062540ce3298312a06302a405584d8a05f110c816c19b09b140ae18e86688a97152c2a98610a05302bc01250278cb61ddc812c7ab0f7907460e781d10c21408e21e83b6a04310fc206501f8c8218941df501d8c4a191a80dc3e500bd13ce27990198872117a80bc65316854056066805ea02703441b082ba880b01c421e840489f313e433444db987e12c462344d789b602c426b5009886e4022808c19109e6403e21c84dca01b10dc1ed83b8a01710dc1ed83b6a0130f6c22f50078cb60d2c3dc87bb0e4140161908668a0070c7c3345001896a196c3ac8fff8f8a1eda7fec6130c6214947fdc7a70eeb1eec3ba4ff98c9e12fc2e08ff784ca3fd632d86ed0f321efa7f9c6071fe3171c3344fef8c9e12fc1fc84ba88ab113422a80b29fdb19ac17b84a5894a19127f5c0eb02913fa6309861d0c653f9e236846f00493f962dd82a70bcd2d6e32882c7064a0c125a4c4bd0c9e132c23284b495af2b5c244848b16952b5e5a4848d16b52b5656b8ad5091a2baa56bc48909162b5a7f1c2a70b760992317c6130c5d) (ReplayFast.packedGroup 6 0x440462f51f9808e32846568cab23ef15148e151f5831a32d40cd818d0cba140405680b1033210cc0be804700ca0294353878f0e3247ac35087b30d2e194c6a2830106622d0459c81a52262151467351eb82fa47d48f58d42a3eb192c3298301166a0cd45a184b1095e12ac2d1859f19c6307c8f9c2df05ba3ffa8f6c65323da32a28f8c5a5166547be0c68199033641e432980bd017e02dc6418ca9196e32e46528c51196a469439e8ca323db32cc18085a509622cca841d083042147ae25891e98b4a2fda8f3c301066146ee2168431237547962d28cf4a3c70a6c02380bf014a1a943d186d50422172c5bb51e187720f0402b479f8f761e7c2fd51df87ae117a8eec65315ee0c9459a51db808e08940158052a3b30ddc69f5159815a194c0df81c522b1475e013815500f54756685919919a9474e033806300d2315c67f873d1a05474614a828b1a1d473e0588429085a356c6bb91cd8ab2176a8e5c047005a0f4c02a51c9878e337a8e3c29d1a1547168ce90691979470e1e383aca38314e410e51bf868e0aea8dec43320e1435686a8214a37732cc81d8caca3731e3c38c51b79946466464f51b5868e46ce12a82b2a36310ac05250a9a1520aca8d7c36122ed428e00780a5214619da8d6c7690dc942ae3298cc3215633c28ccc1cd233146ae2068cca8e631e8c39851a9839a0a1239fc71d0e7d469e1aa82baa34b01ac329826f049d1c6e38d87690d7543fe87f80a4a347010c13981cd03f9468635180a4a33f33c41808d0ea33b01bc847519ba2da0d4262dc15102aa442462d51998ca601bc1368250a22f445c0d35073808a41ca8cbc047016e01ec02a9195a1d61a6a8c9c3010485464625e8465099612da8c7c4cb17f946362eb8d26a317019c1215189a0f231ba8c3c281050e461606382ba8e1b1eec38651838d5603d28c0c78f0dc545ce05482ba98df45cc637810b191945fe32e84d709c21134281517d80f645ee37287690d3d45e6063917784ee0aca8b9cc8d022245cc645866101da05d46468683123631348848c8505d632344e08c87044a45d608a8c24a2e703b4303847319061a0c64682f3138204b46128229190e0b9c647834916ed442603580c704ee44228b8d0a1191545be0dc8502a2db1ea439146838d0641e45fb860708e6126460184d717be132c64c516b84ee0ada8b4c63122cf196c3d387bb0f71454e37f86db8f321b6a341c6830646454c8ab91658cc21974085810706d5453624c84728d07405c3418b0498e731cc66c475b8f761d6a385c58b0a611a0e16389c10c961c2c60b86130c3a1a0c55e470b858e2af430b89c10c96194c183870b0f8a1be48b28d29229a32328b2c6050cbe181c55e82d305aa076c0f580ed181e14c431f8472a2c70aa41a547a98f561ea28b0c6a90149457e83c8c8ea2bb41e4646515b8c2e0b0c16a515984a633d28a9c34722a6405a81ac6dd206a0aba8abc65322a62c2a8aac3551919454e582832516ed1c7e38f870a8ba343b429c85d0a2a30b0c169514f9a8610b46a6514d832a0d1283cc19320f107b606281eca29710ec2eb511b9912169464a50c5a2360a7c330865d0ca606641a08371218a24cc66d8229021e30ca26dc4db1849452622385d6a28f10ec0595145a27e0d128a1c653033244ea8a0c0c321f9446e14f911b228231ca839c1cb03f931c605480ad20e531366389143189a054c627514382b205546374c7198e2320c0ab8c50a283194c89d913f8162175a89ec4270bad44ee1a282f3068144e612280a521461b7a892c7b30db9446e329893313f6088c115912513da0cfc16382f914a2276c309861d2235449617982a914154466892911918ad44de0ce84e0a26b33fc81d8cf8a17f071485f90c1138144ce0378653049e094c12a81bf217d44c62049121081e009c03e512f8f461b52896c223045230a2892c25f04b232f288bc6c921d71e8c3475099987e40ec61c5081809208a488b4c73a0b60a4486b8653224e4494875819920f20ba48408c87067e32841a3817f022a042c6158c73008e054c84c50eb8ca601840328067190e335c0ca90eaa24b03048928ca0a2571694671512982a2069a893c42d0862338c81d8ce0a24b02fc0938c2aa2471f143854d5d8a7a15146ae512180e240ec2048c610832355a88fc0c1017e309a88ec61722370b4c82a8630a233095c62951178052014a88acce30a8a355234cc7b50d31444e16d907aa223321c64a85452076324a7ffc5fb0cb63ffc3ce510f9aae41746b7510d8b962fda885c0c92213010c047510780ce01240e290ed048a1b4c882c7b50dbd435686a86d4a2070124876510182fe0554052807d21ff1a843d98696a1fb01ac01d808ea1f7198408790d1821205d2843c661007600f40bc473d886a421a33fc42d0862355233ac6d10dae19d433f868b0e7a434287cc6a5014919ee05286a10d4a19d433d868b0e7243468688056a1ef1e8c39c50f584e6093a879c6d121d943c6024804b19c143be65b90811a7543b60e28210a10f01ac84350eba0c243a600f8252a1cf42dc65250e5885a10c4871cd192076344a870c5a506f612c4200507980da41e286fd03b1ab5435e86b86610cba194c86f837105da0cfa86fc653031e430a86ec03f20351bce3da86f2a1b701c486cc4350165435e32982e7216143563d186a4a1a7)) (q (ReplayFast.packedGroup 6 0x467486791ab02fa011c8e380a50d461ed436f8301237e090c12a920ea37f44fc8fc9207060241e4027919d219e46ac0be8047238e0294353878f0e320ccc05481bf233a471c197c21b05b646fc197520f8666483605482b6a417011c05286a70f1e1c6435287a30e721a8c3da86df078e0dd41d68539043a08840df82db048646d41975209868e0aca903c04f233a41e4902d18922363272901c5a508014806027919d194641e4644866118ae05dc0aa91fd0336341a8ffc325034d47f62588904a38f0a548e351f9a35644fc83c804f233a433c0be80b1015a011c204840d0e7a103c8fc8d0b19ee0a748e080a4a3f346ac83c804f233a433c0be8047052a02948e08c9118be009c880818d1955470635287a30e720dcc0118047078e47041d651f7992200b41e38054a35744fc218842f033635da8c6d07f1a750cce199918d0332343a8c6c333016246ac872918ca38b16945a143fb852a0c04005800d028a0fec12451aba0f2013c8ce90cf066633c414a817d008e0294353878f0e3241e41998c8b009e05f405880ad2356066c69051aba33a33c414a83010ca62cd419a84b105b6346420691578046086a199c0b10bae0cca663c233079a19ee023867a98df0c045864333866631bc0c68cb898df41e4027833321ae46748ac8cc718de47142d29157235646ee0c68c82a2af46ec2199156a3570c041999079009e4674867817d008e0294353878f0e320cd416d818d233a198432f865320d2327c140825713f531be63791ab238b063465151ab8602405a8abc4310322437a69ed03b1ac5331e0c68ca88667013c8ce80b1015a198432e865f033e175c86b836d23ea0ccc1a482a91a9a33d46948cc70046072c20682811a8616944974cc7809e0bac10d4333809e02c42eb90d70cba19840cf836d23ea46748ac90790cbe194c6638333193a342c4f782810396013c10d82eb1a790cce83c804f233a433c0be80b1015a011c8fb9077045e0ccc10d91c522ae008c0e585a523550cce83c804f233a433c0be804723ee0294353878f0e320b6c1994cc7a0f2013c8ce90cf02fa011c6a691f7198e41da8fbc5cd16ed47d615282a712f1331e1178cc68cff19fc6af84291ac947be0cd8d48a3af1a8405251c38e7a350a4f7c349060227ba663ccc71a520bac8345159a3a20a3c67a404f8162175c0275131a19e32240e29082809f06640279071a0e20a6c14e8cdca0e333bc14c8d4c809f47bc0c68199033641e40be80ad008e194c0278cef193a32e46a68d7720e2019405286a10f661a2c8988d0b04a607348ed8cd4a26341e464e806502fa011c83880a50d461ed436f86b5016202a40568301038a090c12a8c81027e050c00084b11aca10242079101183331b439e8d72809f47bc0cc819b20f2013c6758d49193230646838301226210b421890dfa1be358a898cc191a0e071483c8c9900ca05f405880ad008e029435186a50f6a1e8c36f8739049216946b1903b081a356c1b985452386354260cd079193201940be80b1015a011c3298253004606fc0e6840d199e358c112802b085a420c05285390a8a1a846ad87b3236d013e8f7818d033205f402386610cba10cc60c836d009e475c03280a50d4a1e8c39c913122b2328466e8ce323c633628efc34916cd45668ac91df0452089485551598cba19840cc818d06da02b432981bf0382456412990ab194633fc8f1c34923c312c45b351df886605f40238065014a1a943d186d50cba19840cc818d06da420c107854505b6478c8ef91e1196612c48ee51e38a7202c405686531a8233d41298023077d477e8f0834923be47728f0c06508662d9c8f191df896234628ebc65d0cc206640c6836d086641e40be80ad0ca6321c6478c8319163224114834904a620740df91e2809f19743308199031a30641b6843320f205f4033804f190e323c6418c8b038a08a41a491e2983310cc8f7907902fa02c405680471832462464391d7219e322488d80a50b4a40ec20686a52222324c1b987a319221ce48e151d7a0f205f405880ad008e194c12991a52332008c0df8c4f190a018c0138225014a420c35085390a8a1ecc64991b78d16478260cc43323de06340be804700ca029435087b30d16013c60c8ca123b646da60cc43323de05f40238065014a1a943d18739009e44c4353878f0ece1a843d9868b0d2e063483c80ad0ca630648fa91df096233fc12791a504aa475c63151dfa3de06340be80b10152134c27184e723ee33e468291df1a0547de83c8661234a46640bb890502aa476c62951f58cc2338c66b84b1234a05dc62a81551209306621991ef02fa011c03280a50d4a1e8c39c804f22621a9c3c787670d461ed43a181990c0a17f43258653073215948fa8c1919ba338c258837b08022cd426a84d317ea14342ce82ff08fe11f42728ffea3eb10cc0be804700ca029435287a30daa1a843d98697015a194c2a291eb04a6093c8d29199037e0954108822523ae314a8f5ccff09622fd2898c0b1015a011c32983f3081a008c1b9825319ee335c8fb9134809f10cc8f7817d008e019405286a70f1e1c6435287a30daa1ce435087b30d2e06340cc80b1015a18142fe91eb207610242068565081e0dcc8fa873d23f247ec0278c6102aa44c28fdc06519be3154016815500f9013e03280470a8a43b41d6804f078e) (ReplayFast.packedGroup 6 0x167c60f84ab095e061c32586a70f1e1c648f98334842b029435287a30daa420c10a81c905be17747ff506da40e482c2588d65095612bc8de818700ca013c023865320da33fc14b921f2422350c1a29213014a1a8c35286a70f6a1e8c3c786df0daa1c641769220a42702f405f92131965484667f86530602204c05980d52421487e90584b11aca41b467f8297237a061c03280470156487c05280bd017e32cc68c82bb06c234c290fd20b096235948368cff052e013c32986a50f461b549148d43068a0d0416d921f05da338a914c6a70f1e1c646b28297030e0c041988347244a34641a48cb3244f0444698522581560aea911cd650c0a17f43299222a0db482c2588d65237a061c032922520da46da912c0bf016e34648d28c62a17f08a485f52238aca44545a05221852e013c3298ce32442350c1a2834105b6487a910cce3038a0a5c60f818700ca192c180824304920cd42da85a323e546de023865300de423c1298ce3004606fc0e6829b19960294112802b0d42420c3d98539236e445290fc04720f608a469883551a3141b6057920b096235948de818700ca011c329908f04a6338c0e6829b19960294112802b20da1a8290ed0eb0dc1482e8a5920b1add486e1aa8d3aa43314e42e95217817e02dc62c4cdf808e1ce436a83ad078e337c68881c50452084290ac2292105484e8508d18a417452c90552119a3233fc19186610cba197c32980d3019232cc1b68c63050a483e12c89eea387198432f865300de093c12980b3039a470a905d1ed240f12c46b0520184ae43128f6c4410bad470e06482889a7f194c03782530046110420641df80e202ca027c0b120f2077c05b804f189e325c39e85d7240d32f627b845e809f06340274cad98ce1cf46b74c7f9a92351462e84b1238531e66838c571a0612c439e8cfe809f077c05f80bd009e329463c907f194d31e60ef80bd016e314465a873d009e4674651913f197247b40cd8cb6866709dc86541df809e41e405881df0666324c81d91cd240d0cce0c6819b066531de6568cbd0cfd0cce027919d18ee44fc05881df1a7e416c14b833320fe33ca63bd13f009e0ccc0ef8c7f18ee41e48ce90cf02fa011c0528c7920fe416c9059201207641e4027919d219e05f402380a50d461ed43a186a10f661a2c63b920f240634c2907c0b1008e0dcc00283b707820152905c1df1a5d4806027919d19e531e6353878f0ece1a8c3da87430dbe1ad4867817d016202a463c81430282002c64083011a82353481d92031a853206353878f0ece1a8c3da874319f244d46518d0707fa103c26984e309ce340c68283d708b131e60be80a9015a05448b28c8123f23504654903b02a605546a18c7918ba169402083ff081e02428fcc653239f0c0459a4c8199723534640830104aa05140048242a2cb328c62f8d0709a606948b28b6698ef063463b51bf860246ae32991c4a1c335dc258906e98ef066c63b4d3f9a7e0a5414b8d41239a353269fd19d19ea33e48e691c698f7471c63d4cbd82aa448263bc04f03be31fc8ce832f20f2433c0be80470332327c1808295014a31dc35187b50d6a1b7c09f80090486095483c804f233a433c0be8047014a1a9c3c78719066602a4904833098ff02c42eb91bd1ab6473c69e4c7782a2013c8ce81df065e066464f8295060241e4867817d008e029435186a70f6a1e3c36f8719227e31dc6ad8d77196e40ec0a981551ac631fc63385a518e209541234c77993e0a5418084b120de0cc463b8cad207647b263bc65d0ca6054c0d28b3909fe04640868c76993f35046a4903b0962350a197d1350962341a0efd079009e4674867817d008e44fc8d581df193a32241978297014931ee67a82971a99077e0ef91ab227e41e4027919d219e05f4023819923de33d46a68297014a1a8c3da874318f643846a14c7ba0f2013c8ce90cf235605f402381df227e353467a8297014a02c4056840d238234fa0efd1ab227e41e4027919d219e05f402391c7014a0cbc0c681de865f46ac89f804f20f202c40569207081a470464841df83be013c8ce8d03065e41e4027919d219e46ac0be8047227e471c05286a30f6a1b7c35a833301520c0409f8009048631d612a82b68803103c204432fa0f2013c8ce90cf235605f4023913f238e029435187b50d6a0ccc0548401065e317c180920b028a036463d4c5f9946054c63a432f880205440ef9079009e467486791ab02fa011c89f91c7014a1a9c3c787190d461ed436f86b5066602a40568cbd06020cbc0a28c9f0012317c1218255011e319265ec1df009e32ae8ce8d02993f05546518c9f0386096c121440183be04dc303840102a631f4086847098bf013c8ce913f238e46ac1999079219e05f4054804118ae482c62f4401809e467489f91c723560ccc83c90cf02fa02a4651920b19550cbe027919d238e05f405481cb065d077e83c804f233a433c8d5817d008e44fc8e380a50d4e1e3c3b386a30f6a1d0c35a864b0ca647e490391bf1a16306c67f837b031a328c90081df0336341c258840109a62cd40a084d50b42167427282ff01ba11fc7ff41df86f61a8c3da87430cee1a843d9872d0d1646ac1999079009e467486780a9015a011c0a88153221231d465e80410056024467b840f078e0ff41c98057026a077c00751bfa27e47e49039079009e))) (q (q (ReplayFast.packedGroup 6 0x4d6040804f09c204d436691bf010210e46b04c1d81560ada366c081009e168e270859f8872111c6b94135810204d402790a4826b0204027859f195a020409a8541a33a3352259c04f09c104d660f829d030a02040278cd5026a168c259905d1aa912ce040818500ca1b3425984ad0a811b36027905d19c1150614e8047014a01bc0278653049e094c12a81bf039a417435287a30daa1a843d986cd053a011c3258c1d1a263324114802b03ee07d4108820f0b6e0b042a045a3853a06140328047014a168c66c8c5380de1a843d9868b008e194c12981cd197600ac11791c900ad168e0378047009e194c2a284e10872094c68e81bf242904d60378065008e0294040804f0ca646648d2824f04a609540df813520ba355435187b50cee1a843d9869700ca011c6648c610056168a09ac065008e029435187b50cee1a843d9869718a600ac66f8ce318aa0dec09a4cdf808e1514112908298a71a8c3da86770d421ecc34b8065008e332c629837b004e04d609a807a99ab013c6818ccf8872138260fc0810b3e013c60f8cada0ba19fa60fcd0b00de423c677832320e20614032804f008e029435087b30d1619ec6938229183e41746af4c1f809e307c1e58d751ae610e427884dc983f01bc023865300ae009c0158c6d21ea335233dc6a10f661a2c685806f211e33bc8ed91d48bbb0a3c14c8cd88b3f013c10a4543a296358210ac44709c102069058081042a40ec6ad85430b3e0b7c6a485dd02fe43ba2eecd77183e0a5c2188065008e07142ee854519be420a16fc59f00ca061416f459f816e32b216fcd77052e40ec6ad843100e2011c05286a10f661a5c16f8d211ade1cf421a840118cd150e90580811aee085481d8d5b086201c40328d07211e33ac14d85450b3e150c6a481850cf5167e2cf82148cf701c48478ceb199e40ec6ad82df0cf6337e1148d20999f40ec6ad83c71aa10b7e0278d531add085690580811aee358c10a80bd017e02dc65b8d2118ce42846a491a505bd31fe6758d770c0a17f43298d5b1843159438cc545167d085690580811aee358c21682151a92150c68385a50e32307e675918d21ad1c6604085dd1a4208a44e045dd809e194c90d83408a87019402780470ca601bc847908b19d6094c1a2834104aa0a6c0df81cd05b60d1c6678225041e1b5c36887690f661aa437880a5055e05fc69090a1196d085690580811aee08548ce82dfa37e341a16ec249001204fa10ad20b010235dc2168065030a011c14e80a50d461ed436f8ceb042a341c2d28301038a092210ac08119d6482c6bb842d00ca0614023829d014a1a9c3c78719095a12cc610864b183e348411485dd042a0cd480b82df05ba16847ff42158bba01940c2829d05fe08542a0c5430a823ffa60fc06f0d461ed433b86a10f661a5c0408065008e194c8d2824f04a6319c12a81bf004e168e853807b07ee04d609a800e8103482c027906d0102168c60f8cdf017a02dc63f8d4d21ad337e040920b20da168c60f8cab052e01c48de818700ca011c05286a10f661a5c68890d71a1e351466f8c7e880309642004d11a416020483685a3183e013c6a98d4520fe34da60fc18700ca0c0460f804f00e202d40598435017a32d481d804d0ca625a40288b1707d604ac69b4c1f852a08ec81d8071237a013c02386610cbe194c05286a70f1e1c6460f8331217e1cf421a8285081202cc4fd8451054e344458b83c71a2542fe3298d1d055225a266fc259086a100620090a6983f46f402380a50d4e1e3c38c833506620b6c1a386610cbe0aec0639069050e0ad22d1d06d009e168c66f80bd017e02dc63f8c1f1a9b354c8508cb499bf020490585a319560a5c836903b00e246f40c38065009e011c05286a10d4a1ecc3d186970daa450c85f8d4d0e7a10d4204840d081e0dcc0598cdf01a615148fd8ca098e731cc66d50bf9a82338485f8d12a287482c8de8065030e02042d18cab052e011c05286a50f461b54836903b009e354c6a68d569aa701c467b4d4d852e013c023865319ce35140e28545068a0b6c10b45a3a41617f4836903b0c0a1594040818700ca194c18091f30b45306606384248b47168c05b8c188b4733bc14a85fd207618142b291bd008e0294353878f0e32168a67bc43518f3035405945a38ca62d0419a820d12d1020602786530102168c8ce90c319e9168e63c920b010232ac83680710ca6094c011840b081a10d412785fd207618142b285a29957416c6a64c79810233d48a18cf2983f485c39e8d1c8b47197c3298425011a481c60f432f808e33bc6af8d271aa608a401683c700ad02068368071241646f40c38065008e167c040919d065e471c0528cab086a33dc8e0840c8b3f01c402780b5017e02dc63c80b3086a34748d28c648103482c19190710bfa41b481d86050aca01c48de818700ca011c32980a50d421ecc34b859f0b46093c1298023081a102c21a8081240f04dc8f9cb430b962d02853c02700fd02062078255008e029435087b30d2e17f43028565010231940468c1f9236172c48c45a3a41646f40328187064641c402380a50d421ecc34b85fd20da40ec302856500e2194c1978cd70a8a2d0409b8d0318f210d4013840100f9167e03880650ca6342c127825304aa008c0e6840b19aa103c853802b00fe31b2257c4b119c6194c1808b430b46) (ReplayFast.packedGroup 6 0x28d40408065008e194c05286a30f6a1ad436f8c7919ba0c044058145028600240a8824304aa096412b8c55221632ea63cc6a50f461b5421d80470452174216fca350102194c67382df1a892cc68a58b309833103c22d4b31946a194c6738d031a8a0a640378253049e06140df825518f128d606b8081009e347460c8c7b1a4e268c68990e3086e470c8f48cf09347435c66c8d270cc218142fe865f0ca60e642a2856517e62cc44d18225215608ec2d2823d1a3228d439e82849833035c68e8c191a2610dc040804f0cf6470c6784c1981ae31ec0408c1b233a306263dc0d72296347216fc22905bd31ce1148c7298f3019402380a50d4a1e8c36a8081045241dc10782db23b9306e1cc85fd0c0a159466c907f1a4d3066329919f166919ee8fc8d0e8b4302bc3298253049e06fc12a903685bf0c044b140d78102013c06b919d05be109c33d85d7183232ac2168d6b0b4130668de8081009e34bc33fd05d081119ee2138399085216846a985d70cfd168660c8d6085bf035c02782df030a35d48508d5510790b7e06b804f0ca6430c16f80d7233a020402784d50bae16748fc85408b3b351465580d51aa634f22a0cd6b1a05135623e91f908ff351421b8d4088fb340c21b8cf885bf0b7c06b82ff809e434a16fc0d7233a0204032804f008e0b7c2eb8c7b014a1a8c3da874308fe31e4032804701ae467416f85d718f60bfa16fc0d7233a0194023847d09a631ec05282df1a8a10e46a442df8d461ed43a184d301ae467404080650a820b7c21c843f0b3e316c6b044d3888e10ec6b7447d81ae46740408065009e011c85f8c7b014a1a8c3da874308fa11fe67a8d451956354c62d8d4288fb019402382ff814a020432991cf0d4e1e3c3b386a30f6a1d0c06b919d01020194027864b0ca619ec6818c1b09aa354c59a8bf709a611fc23e8cff05fe16842ce837b07fa130c7ff50bf8ca610ec6a291cf1a0534be3298d5b1a0e35dc81d830123e2358a63cc6a30f6a1d0c06b919d009e138416fc08100ca35dc68382df1ac6316e1bd9202907f194c59a4541a33a1504683483d830a061c6a440d7809e035c41e84270bae416c8de8431085a443c6a9867f20ba358a41ec0d7009e020462d883d19ce03546a985d70166338c82d806f107e169466b483d81ae020462d85d720b6194c027834106aa20f46978d372076035469880b300de20fc2d28cf2907b316c06b8653009e0d041aa80810c0a17f41cc85d720b615942a28d37107a31e262dc0d72142316c0bf8d4f1abf10e465a4c5b81ae194c027834106aa316c69784371a6d329e027865306820d548508ca698b7357c06b905b0ca6013c1a0835519b6013c06b8653068a0b6c1a08355068e42840328047053615140528d590d4208943d98ca7198a1b1462d81a69abf013c06b865306820d5421d8d369ab343540524d4f830e05fc65b44b3852641ea06bc0d71a8a0354040804f0966175c6558c6d1a8240ec69ecd43016631de03791e5107d31b66558cdd184318142fe8399217d12ce06b8d4519ba020430285fd086e10ec8778d4081af020402780d7084e13842594409884e013c26e80810262198433f8d5700e2102439e901109e2113c0bb8d4f18ee35641e888da896744f48de8d77086210b469e8d5e81af035c25980810c0a17f421c8443088e167c61090bf19cd035e040804f01ae31b46738d6b81aa33a642380b298db0614032804701ae175c83880a50102194c674839918da473c81d8399030a0194027918d1ad646dc89a518d9ade341c837c0d5231935ae040804f108e02cc098866101aa031c0688cad196a05dc676c15523f931b60c28065008e029435187b50e861b7c35a80810ca635cc33d906f01aa0c040e283fb07fa202c0a18243081e01e40a88255012a31b2674c0810c0a17f42b28d5f20fe35aa06bc18501020194023865301ae41c405286a10f661a2c6748cc9086e339c59a83011a0646648ed8ccc99d306140328047014a1a9c3c78767010218142fe83990aca47046758ce719de13545fa847b074a14ec6748b9307c233b28e0c08120fe06140328047014a35ae0408653239e19ea06bc185010201940278047088210ec2228d6119ce355c1bd8299014a1a8c35287b50f461ad439c9219075a0f2c6b5811301ad463603780b2a21b01c42044d5f8c0a17f46af8565221a2fd28a1c047014a1a843d9868b00ae000c8414cc98102194c6708b35060233e48cc8cc9044a26a287accd7234a3152877ccab217f159483fc54517e9317e62e91a519e9035e30485fd01ae041408c82f081af061405780650ca6007c06b80df04a605140a0830118bd04d62eb8caa81030204027813509c141b66a29011195135d6329817f218632a26aad01121423512688c071081904d60408c21026a02042238cab088610e430285fd1a8a344468e90d719ce15942a28d51845226fa688c04f0ca604d404084391a8a0d041aa8d36984310e42218d56826b020409a80bd016e344403580b5009e02cc040843f18413446632901118a1307e6b08d730b4a307a66accad2022328c8d28c50995b31948d28d0298c3342c8d28c6c984304d405b80bf0102194c21c859f1ac2347463291a51a060c048e24c1f873218142fe86531842339a09ac081009e429409a4c1980e2102432f8d53183202ca366c3491615)) (q (ReplayFast.packedGroup 6 0x53c010840d086a355a2e8c081008e41e464590cf193a02fc21880a50d421ecc34591f6800f1004040804f000e134e85280d6800f100481d808109a6062420090790bba15041f98081008e32746458c87222210c405f822919220f1c8a18675000e08422a0d03b0102013c02384411a7e344401090611922322c6498c87191200b41e380bf0452015c34587b30da21742200c4010e861504200818920e241e4040804f193a322c64a8c93190e01a4216874520ba035a3a2c0bf008e029435087b30d1608a405f8081008e014c0168c908a8310042a08743a33a41e436b459f9a3233c42d28d268a8306242009079073217f4302856501023274643854501023544645447f809e02f405f90e7242d0b7e8e8915919e106260409189009e194c20082df191e32ac036814f004206242d28d43081a10d46a2418983120b7e200804f05be15048ce847f0b3d150616f8081009e194c2a0874300e240ec2068c930042053a3a1c541080241c416f804f08fe02048c4804f008e324c64e8c87192a1b5c034842d2332469482e8c85189e035c0e08225016e172c841454185be013c27085fd080218141cc856520e20b7c040804f008e035c3a183f300e21034010837320c2324464e9111078e10c41d6885b0e721e8c35280a5016e150439e8c4e8e87100416f804f08fe02040278c9720de1b5a23fc6610ca611fa36bc08124090b7e16f8401233a41e42cfc0812312013c64b8c9d1aa6446a16fc0810b3e0b7c83c8c97086e324a2cfc0af0102462402786530872167c21f8c971ac2053c2d2801f04a6340a16fc081009e1b5c6a982de8daf020406b840120e241e421380af010246243298c9d190e325488d8069233246941298c85189e06fc05b8cde8cf7342c2a28cd68b3b0a6466b447f80da42540a780e108fe02ca2a0c081009e02f405b8cb518ca42dc64b44d3a0f2324a200d14b080111fe06380d102f5102639a868a831302040278653191e33d403681888803020416fd079192d0626874814e81af062483c8c988103013c04080d7016a02fc16f8409242e3474035873d2426451c82d90d7134633646898437238633c42d289a500a208b42008b9088130b7c06b80bd194d0b7e06b80bf0102134c33d84d3009e020406b80bf016e0b7c2048d530a8232ac6a185a5134a019404080d7013e134c16f85411956013c2ce847f017e02dc2048d531a86316c3a287a30e7202f4836837b1a9232a402380510756044c23d8d468d53337465586050bfa15946a0854517e5176e3cd872b0e520d422a0c5db09a7020406b80bf016e0b7c20484d3242e33c4035908f19b2306c68989a901ae02fc0408051045a10045c944d3809e020406b80b7017a335462f84d3233a328c2a084d51a0e044c5e8847b1a09134e06b80b721ea0b7c630804f010202d4674808101ae02fc05b82df081218142fe84370aca41fc66444098ca634746a291cf19590b7e8a582de88030f6469142df81ae02dc05f8d1d1a8a176c6564145894613ea06bc08101ae051420482df20b6435c2008c53224d1026040865309a6473c204467f86922c22204c14505be46f48a78cab1a9240ec21884088b4347745b344d3828a035c040804f05be46f420084d30b4210c4216867f21bd1686330865d1956342c6bb806f211e4044677836d197208a41a4896e89a705148de8d731ade10c4216840920763582200d0e51a4d0b7e89e814581ae020451a814505be435c63989a887ff40ec2b2432f808e08a42d042df828a013c329834505be452c1768ce685bf28d416f828b009e0514329834505b60194023822920f61b5c3b486a9014a061c26985d685bf28d40a2914b009e194c1a282db06820d1c0238d0300de423c845825319ce09540df8229051a40da0a2ca3501ae0204032804716620b7c8ce9159014a1a8c3da86b50dbe1d0c0a2832f080247e46a28cab1a8240ec6a18c770b4a480c1ff800b001a103c0a0824502a2095412c8c5d01920252200c32f028a2cc40328047146a035c16f919d22b2029435187b50e861a843d986970102202c6a28cab18b6350c038873d086a100462e480b865e176e3298081239d0cbe16f919d19e60b7c8ce8cf501ae0204330865d05d647745b3811106d905165988065008e28d406b82df233a456405286a30f6a1b7c35a832f028a351421d85db239a14e42a88d41198e352a0a2c08100ca194c180880b028a050c00480d902a2090c12a825904ae452c63e8c65199a175c02280ab011d0cbe8ce8d030876176c8e685390aa233e46638d0885bf2cc451a808100ca011c16f9071014a1a8435187b30f6a1a2c35a86df0e860cbc62a8c791a8232ac81d8d4323b2480a63cc081047613548388b3100ca194c1808b33028a00241218259224231e48958cee98f32cc403280810602051400080470452014a62ac32f01ae013c62a8ce119ae339c21b91c298ab28d40408c53845226a2378c06f014a1a843d986f10ca6356484182db037e47741288255055d0cbe5988065008e0b7c83880a50d4a1e8c36a8a35065e314c1808cdd195608a42a290ec98a7020441f432f85be2cc4032804720e2029451a832f18a6335a197c2df166241c42fe860507321594040907f01ae0e640328047014a1a843d9868b065d0b7e16f8b31830a05fc836883c85bf2cc416f80d723a2) (q (ReplayFast.packedGroup 6 0x11fc80884b1024e34ea36bd0110016001c26d86d18222090a2a0c007185e150469046b1827610ec27085a08d4f1a9c05245a18cba1984005836d042a168425881151a751aa6690867f8962168608a82428b3b198432f8653050a05dc2ce83010b4219fc2588cb7241e319a33fc653161227cc1a4825918a116863298ca518b234840aa84b1117d16766788c571946341c0aa83490962233a10ac0070ca630b46178c2709b60c0433f413b826a04ec10a812719b5085609d8cd70602002c66c86610cba194c1b68ca106922c24258821519d504ee0058135027608546b78541896211fe09382438cc218242fe865d05e20da42d0413b801604d42ee813b042a01240c280651a060c040e284d30d461ed436f824304aa11fa269cd1d196a35bc06091b088ff030c3308399a1a243f209dc65d0cc2002c1b6865f084205dc10a86610cbe0a1432e86530a02340c1808d6f096222fc58d8b2f161227cc03c81a518a1002e329800b015a05f409d8c8f192a321c0348049053244fc9028c9d23324694127842d190a313c12a80310732035c05c91ba87331044648413b801602b400386050bfa194c09d8399186a150423f8cf504a6008c269855d201a351223fc3990a8232ac0058d4302761694054818d0336028a1ccc399000e11fc61f43998a8204ec1cc800b015a194c0c6819b0b3a19ec1ed90fb0d62005401d82530d511ac6054805e8d531aa418091f90ca612c48708cb718ce16940aa88c28d53315c6518ced1a0d19ee003866109b6311c61391f9185a46940bb85d199da308a2cec00b031a02a4330865d026a04541b582ba8a8344fc00544d5825a140c26b432f89ae017c25185028277002c09d832f1a8512be0908174865f337405885d7195635042a285fd0c0a1594330818d23de32a425886a90b4a33d462f91a502aa05dc47f413b801604ec05885d71aca44542fe86050aca19840c6922317ea0c0409b8cff123246940bb413b8bfa002c05885d70cc2182432e818d033612bc08a82f106d602042d0400b801601bc09d8189065d134e066801507be017a0c4c0d5086e02ca09dc5fd0ca6002c0378253003e18240c4847d027604d223ec0d5087202ca0c4c47d0ca6002c0378253031212be2fe86050aca001c6158c4b1872136c83f447da2960cbe005806f0ca6094c09a8189803e18242fe813b822a0bc408240d7a1fe01fa005c6050bfa194c00580d7240a061441e8d4319ba33d4655905d0b4a15946a086a90a8a04ec59f40d78312323c8a480d68313452441e40a3800e30d41cc8c9f1a8a0f6c02f803d0076421c6268900809f00ec02f400b8016013c902832f021e002c027920508fa134c82e8399065e028c2578d431952327c65585a51a8a0f6c87d81891202055462e44afa0ba0e6490290cf09aa46fc6718cb321be01248de91f91ac212bc1ed80a5031202e463144d5a0ba0e6487091f889a70cbc08785fd0c0a159419786610ca6134c6a18cdd1a8232ac63685450b4a2cfc09b90d1122d134e180922309c20c0432991c5029e35da23ec00b009e0cbc23e847f822a34c223ec5fd009e1814005832f08fa41742b284390992194c23f8cdd1a8232ac2a285a50d522cfc09b90fb122d11fe1808c1f221d11f623e8399086e358423f8d49237e35da23fc4b109a911f623e8d430602488a23ec47d1a9235dc18085a518fd11f625891f90d521694655432f800e18142fe8653185630d461f8c4b0602169459984db20ba159438c8c38809f175c0278007065e043c612432f888e013c0039227065e10360878c46865f013c005810f0962001c32991cf1869013e02785d6829f0c04258883e826b001c621400b800e30b40878cff026a342c2168cd70092001c61680cd1912028c86786610c0a17f4651814f0016029405c8c571a0601ac01d818907ca0f6c2ae8d5d23d6341c26e844f21a202420c4c03b2029002e27086a70f1e1d9c35187b50d6a342c2168007185a033466b8d07096245940a08c21001632020a7c6050bfa340c23e8439086e19ec683856523d504d68a58d028147028c14a829319b9028e2ce8cf4809f452c681804f244902062588d3a809f197422380070cc20dac8ba8007009e045461a404f800e0c0408a84db107d001e329804f000e430c83c818900e2053c09a809b0146001c040804f0ca6321c645847f19120d041a28253068e0b6c011832f081911fe0a780811916321c114818920760fcc00391890c0a17f48f6905b0aca4444860892d215e1cf464b4189a0f2062217fc78f0d6106260a781350136028c0038081009e011c3298c87191608a4269806f2116094c12a8341068a06fc8464135800e04d40c482ff0a810626003804f017a06246a6847e8a8341e409a814f2076001c04080470c0a17f46438c93191608a4146854120b61594218854522621f748994135826a46742e8467583660dc22e8d07909a7020436b8401a296325a09ac13520f2062605f80bd000e02048b88c82826b04d483c8653000e013c1a08081190e0a348aa8c8a826b41e40a78007064602046458c95190e0624213842d026906261148081192a01a4003804f008e194c05291330d4a32243d186d522260d120a7c0070102013c329834106aa4572003c08122be0624040804f0802001c8ce82df23da134c81d80710102013c32985d11926) (ReplayFast.packedGroup 6 0x319c024829302aa02e484d44d3848611fe005865308030d548b9834087f71ecc359432f80c602ec12f803100f50b7e21380b284e709cc683424f8ca6094a121c0071865085606682ba801741e4005404f83d63ff2005c04f001646740a7c4012409013e0a78d29029e168c027414f809e043c027800b233a136c12740a381a2028c15d413b831a02ca051c00706c230ca027c00b233a001c330865f0146013c61a8d431a1e33d41218cab0b4a04ec067814f00be00f401f803b210e0a0488c8c4d1125053e6558d0f000e30d41f285a082773514027c65d0cc2028c1b6800b233a194c0278d19196633fc1a48c6e809f002c051865d0cc20db409d8215029e013c18083fb05be01ac09d830107f6033c8ce86610c0a197c02f83e50a5e0cbc23f82810126113c26b447f8396080a197c30108fe405c2cf85a5069232e216fc661233a197c1428301019e181402f83e50a5e0b7c8d586610cbe0a143298d27197244644f742df83960802027c0cf0cba19841b6919d05be33c46858ca306920cbc1ed804f194619840bb86cd18ad0cbe8ce8cf119460d248f08d07018210b40c290cf19f2012c05286a10f661b142e884d6829f002c051865d0cc20db409d919d042a340c18083fb029e0cbc257c0a901561382197d19d0cba19841b6832f029f340c0a783011a4232dc1a4847e842b452c10a43fb8cbe194c01e803b210e313421188bf11860fe445e4215801612bc051865d0cc20db409d8185233a0b7c86785d70156111c2ce8d030a8200ec26986a30d4a1ed43d186b50dbe1ce41fd85d3095e150429c82150782017a10ac543075a355a09dd19d000e30bc10a91490d61028e00580070cf619fc61a813b0cfe001c61a84d5014519fe33d800b000e19fc61f813b014619fc00384d5187d19fe33d80a3001619fc26a813b819a4674330865d0cbe0aec15b836b02761aa414344d5819a198432e82bb09aa0daa33fd19d000e312c8df8c2c8cf7452405145dd996a02e463245438852355a051c00b233a001c2a18c351a8633d46a480cd0962090c65585a50146350408b8d4708f62f422a1c0070bba30fc06685431ac20aec005919d19fe32cc0038c3f0cc2197432f836b0d5204ec6318177050e332c0aa825b11291776005867f0cf6033415d80cd233a198432e865f06d604ec2ee86a9050e0ada354c0cd0c0a17f401d805f05e60f941ed855b044119fe005914b233a17766b7814f1a0515060258d56895f11148e6413b85e641a2005c00b0276322c0038c25192e452c9028c9d00de15042ef8c9a827704ec2578d290b47001c0938c34895f04ec0058d4300ca32a40bf8243229e168c6948d0f1952030466e8049051a029435187b50dbe32ac0038c351a8a033c1f284af00be33d40088540895f0a340038c350cc207142d2824504aa096462e84af21f9168e6558d0f0b43177c6a54541819e198432f865307ca437402f801500760a24128440d807e017a121d14b1a8904ee09d840d2022090c69b44dba02204d2206c13b244e04ec0058007081a12c4368424f800e30b426d91f88487044409dc13b00161774330865d06da093c1218ce31a3232cc0248349018215040cd8d628487093c0cd800b000e090c3548c2e88ff194c5848b0b096209ce2d28d76849f1974330800b06da04ec2ee818500ca09cc6718d19196601241a480c108fe15046b185a109c2109c12745a19966198463181770d991506659818500ca194c8de80a516ce2c3435081370f661b140d342738016150437882430b4209cc6af84e084e7177413984e10872339a139c0c10692061403285a3085a1384127c04900de194c21c824f04aa09cc83b82231999174627181ac84871974330800b06da04ec12185d10cfe1c6436b467f8cfe32da38cc0c300761974330836d0e8a1974330836d0cfe0d243b387190e851d9e30285fd0aca356c2a28b748e8b478c6bb45d1800e309c26d91de84871974330836d02ee17443a2866102ee174465b84b123fa090c0908c4c8e8b0d2433f86cd18cd1d0e33f8d6e8ba3001c61385d1188d1bc60038c2f0cfe348427084391a39168603786610cbe194c856824e8a831974330800b06da04ec2a085a10d621bc403580c3016610e42218d0306021d0a378c5a1199e002c09d865d0cc20db42a081770de21684270830108861d0e60f8d568de3328c62b83490d9b055446b46b1800e194c6258c2d184e169418086cc8a83194c2cf919f168504ee0038743227e04ec3588c3e8277197c330800b027601bc329824f04a607341448743018a17740c28065227a02cc21d8447088a43c42a086f1024e020412146f18ca601bc12981cd000e30ac26d90cd225a486437847438276194c0378253039a093c12a800b0bba0614032874319c634646658cb30092088c1a480c1227a41da3a1c00b027644fc32f866100de194c1278253039a0a240df82550bba06140328007227a1d0c22380b301861d1461747438bba061403287430e8a030c059843b088a43c46738065030a177426986a50f461b5490c8211044604546624745800e30ac613911f225a01241a490768e87001c61780c3016610ec68e413ba27e04ea38cc3db00bd1b5e33f8cea8277002c003813b187e11fc358c1271a6111fe67f83011a32198432e836d19660d243298b0c8277002c09d86b10dae))))) (q (q (q (ReplayFast.packedGroup 6 0x35e03180d68f57012484147a3817244021b3c29506cd1e7603391928f33018c8cb478f80c6429a3c5c293220d015e023805680a7011c0294059808e016202ac04700a9016e023805a8b5719342d545a98c9a16a22d3c64d0b4d12e632784b8896b193c25a45278c2a149a09fc065027d083e024820e80ff018c03f424580ce09120a0c06502810eb602583ac80f7018c03d43ab80960eaa1d7c04b075d050e03281428427012410942178092085a108c04904210ff603483fc80fb018c03e42d78c2e0b5a16ac61705a90b6630b82d885a7185c169424980ce0922318c6130c610c1632883048977193c25d44b78c9e12da184c65106110c1e32883068c6b184c31a45298c2a14a2291c6150a45149630a85248eb31eac3ac47818f561e02384c7ab0e111dde3d587768ee31eec3ce47498f761d22374c7bb0dd119e63d186788d5f1e8c35747418f66475a339c7b30ce51cae3d987408e531cac39447138e561c4a381c72b0e051bbe39586ee8d871cac361476f8ee21dba3b0c7710ec11d363b8874c8d831dc436047858f321e2a3c1c7990f051d2e3cc874a8ef31e643bc45fb8f8a17ea3bec7c50f091cce3e2877c8e3b1c74399446b8f1e11aa3aac78f0ea91b2e3c786ca8cef1ed433b472f8f6a1cba367c7b50d9d196e3e1865a8f731f0432d479d8f72196a3a7c7bf0cb51a063de865a8bf71e742fd446b8e9e11aa007c681001d19f633e800e8cf319e400746778cee003a339c673001d1ad605e80470d6912ce02484b28dab05fc36a483d8c2e4542405c64f23211f7631290588f9b033c80444f381a613ca04bc06b012d024e0358092880f01c4203440b80e2102a129c06f04a50936037824c84a301bc128430f8ca60c3a048c06b0121023e035808e812b01ac04a43158ca60c52188c65306210c36329830c8f9701b47f5414980da05220a3c06d028d0536036814c81030fcc040479b800e42623b4c37d20451d9e01f90148e8b033c86e4743800e312a39cc007188d1c660038c448e2f001c61f4715800e30da379c007185d1bc60038c2c8ddb001c61546e5800e30a236fc007184d1aee0038c228d5b001c61245a3800e3122052c0a51e2e3d241238ea71d0e0cc46eb85431cbe042c7b1459fa06a09122a1c0c101b2054c01490810a831a343da86ad01e90cc608a8f62848f04447b140a58b460cc435d828f048e029473b8d8d1c0239e4736822900c609640e282450a86167a052c1850a8201240528db11c323a7c05f8229004e0d240aa86b48dbb144c1c346b5a22e014a2a0c065051e3bd46d28e9d1c2a0c0405f8155004e09642a042478da2041c1478067048e391c73b8d8d1c02071412c82450d1f1b843d1868f0d65091e0338107051e06141808247038a092437087a302221ad2123c0671c2a394c12c80d902ae091c139813e86630cc435dce7d1dfa3c9c032818506020a640e282490dca1da435d8f3d02223a8436a86d78216395a36ac06501b2054c09f43318b460cc473c8ef51b6206143688e9f06921b5472a810b1e591b5605f8153222e4202368c1111e591ae637f86a38f321bb2198c5a30d721b440528d8d1cda1a8c723810b1cfd02960e28067051e061418080a504921b7c3da87150daa042c1988ea28dab0c040c2828f06623922368c28f1b4a39dc74e80bf030a0c041a486d11ca6042c78546a38692060405f81c500ce0a3c03590810d161a3c3d987a30dba1b2412281a704aa095c0a88e7122163a2a052c28f00ce071418082490dbe1ed435186e10f461b543478679030a012406c836702a6363c05f822900520294876800f00ae109c29c8373073e0f041dc8eaa8da3054c366c2dd034d1ae6033828f0b461ac40e28111020e1ad43d186e104920c0473f46b58d1e371c72c86b3817e420227cc41b09f11ac60888f0a8b47168c08a8f3c8b4716742d186a9822a3cb2352c5c70501168e08785a28d431a840aa81531bf51a8670181571c9119fe033830104921b943b4869f06ce000403d459f851e167a2d1c5a30cf7045473f45a3838a0a3c2d183670bbb03642e8c115021239622d1c1150212168675181531cb1167e0608349055d0d9e033818506020d9c09f459d822a3c2a16ec0670d961b1c3c787b50dc61ad416e45438de61b7a2a0d17d048d136e33784d5863a3fc2269ce5f02423d8a23fc5c708390ec60908e46873301241cc83bf0d1614e43d990f28733014c0168f9c86df047472f433186920cc21b3c24904e7460435c424f8daa1e8c38b42079e7a08a46e3414f86de19941b34081a0f2002c85a800b2142198423f819909a603340a7806f234a093c0bb80150212017c626811722fe24140408c8c829f134c00590a1040e053c33081770212313448d4207819a002c85086610732002c0cc80cd00d602cc01d86090c0a181c13b805f03b2040401283b1070d053e00585fd0332428433086050cbe05dc0a7905d2292159482d92050b4a335c6518c5719f205542a287cd11fe11f41fc842111dd053e0a7800b2142134c103866102ee09cc25887cb02123132139c0af0bae09ca103c00b2142135465185a5040e452c65a44d5801642846a784d303321354005847f0332134c06680b30cc242840bb80690ca633cc2d28207229611142ee90f10212313445f823f2135135606690a11a9e01a42588ceb1a0e) (ReplayFast.packedGroup 6 0x81c08c805b014a049c6e3817f0606150c0cc822900820304146859f011e05447b6802d0d6a014c1a387088b3f0714033828d04aa09142cf86e1068e44bc34784b28a8703247c143b188860eda181c5431cb1049e084803b0186046402d88950456017c7c383e51f05016e052805b024e3bf473e8f271c46044475081151b760c0c36b439b87f60502181c293038a0554131825d004e02e41d8817f00ca012468b8d1506460364139830311860fec339874102820dcc213878b00aa0f041cd8c1a8f1702e434686910d321b2c03e81a7097e401a1d8c25b1469098e01380b713e5049e02d80a502320a3409380c104c639e470081c504b2091437090eb18560a3473c8e01038a0ec40608159005e1e2a131cc39188a3864013815519f633f4114817f01820c8c029868b0d1a1a441fd869921221b2c03d807d0352098c261865b0e261acc06c86d501e60c161618304988b0a340e28c45004e30da622c543188530e661c81151b61310e0858dfa987f033c80d4c39987204546c1802f0216361a61cc1c5051a30dc08a8d82986f03040aa878b84b227ca093c119051a016c3c58e791c0239b40e282590176091437090eb024e30ae6c682290f77009c029478b840e044474f42df82ae03d202dc0a5064601ac08a805b1dfa39f47938dbb00920714149806502223a840bf80bd1eb603243dd82250f1606640858e5701b2054c139830311860b7c3a04c1b876e3d4a586c437076d230e35586c501e6069c3dec2d30df61c841a547bb817a1e2c029868d2122042c72b80d902a603d23c5c02d1e9d1c26617868a8deb10dc22c46b1818a1eea02dc11500b63bd46d886b10d67042c72a46b19cf2036401481111d3e054c3de468f85b60d0a0c7c0a90681016e08a80a5023201240e2805b04523634103810b051636346c3815301b203040338c37031d016e08c8115014a0c8c02d8d8d0d660e8e0858e4680b7016c38481190dea042c0cf80c90d1e010c6158255011e05d418f86b080b7046408a83a300b504ae2a785d880b73a2c02d80c50256046437a810b161904ae0958e6c80b7046408a805b074708a46f5405b9d161c2408c86f500b60104021868e80b7016c12a8093074641140ff43a391863baa02dc17f01820714024828b00ce09143c586e1220a14e487591a100b6109c1d183c1077a3ef2586c5431ccd1c2609581111cd91ace0e2828b0d661a2c85c9125041e440c1248621058e0c1c387870905c51a3e461868f02a6393208cc1191ced27be3a0909e912b081c060819f023207140528c1b0d62071414582450dc21b8c89790c71cb2083c58686d48f7f41040fe46f5814a0464103810b02fe071414587bf0186361c0a980d90dea22523dfc0c1033e0714024828b00ce04546c3815301b227bc6cd8043186e091412a808f02ea0c7c174828b038a361c06c817f02a61efc1394c3782fe1b8c88290c70d9646840a081a9084e13342718ded033a136244ac0a922750bfe17f867c840f0464095822b0452088c1038d8f1d323ac43a28eac840f04441158223040e3b647c387451f05063e1528244825704640e2828b00ce0294191812b017e063c44a8caf1962380c12c8027048a167c8d6869f0f1e01ec2dc84c7122d30d608e8e2a9867014c0138e2a985f071485c9125041e092416d8c32912b063c09580bf023207141458c2f023a38ac12c8027112930be0c7812b023204446174c2b838a0a2c12286e121d630aa617c1c5051638ac72c82590d664874122427d8cd2170c0ff418f831e09f4612c10b1d451bd617e8273827e09cc124427d831e04ac4618e99008604640e2828b014a392406c86b300521a2c34690b9224a4244107824504920b6c12a80f505fa0544835808e831f04ac08c80a5031e02fc617804304fa30d461b81ed02de095437a8347018a001c6128f82986f30d46178043018a07141458e5901b21acc014868b0d1a4494848824504aa023c0a880f4986b0d5c08e8c35210a1a4c6154c35831e0714145820f05b630ac3459125049230ce17e833c985f230c616c1111db130ae05f86b300a600b473047bf85fa0cfa347c68f04ae1efc726468f817e07141458b0b048a1a3c7264c299fa214fc7df4c27821e04446e34c25812213e40de4c21886e0efa141c41b012509fe141866704fd04ae0958c211847363c0908ea29843046c08e8dc6825704ac6c781151d45307e2db877093df0714145825713dd306e03383470b3e09548a0831f02e904ae087812b1b8d09f602180c504fa05c40474b0d85fa42f2293d0270a4d1ac6153897482331ac474e859d1b4a030408c492d811e025c064904491ff24b436441199e162c3459f8f0b11fe04647904bf381b2460a47fc8ff005203642a0c54100a92cfe7858153161920fe82684cd09691bd61458067055e167c37a8003107d2cc60bf815300521ad2586c10b1ca52c2e0e1802b11292c260a980d9005215040294a358062070c4f9c07b22f609124f7c035048a24b437049a380ce095c0e1859e8d371a6c496c6af01e9245e32d8729069923fe1e88f1891df0474095c12b08f1230e05f828b0056095c0e18895848a1b8441fd0eb00a51f160ab87b48f871ee43b784e88f8318fc2cc47bf805203643dec5410d651eee22f84f908b51ed606c83668f670474785459f8516167a33fc2950cfd)) (q (ReplayFast.packedGroup 6 0x4e415e80d51d150af673682bd044a39c470080270526071416e80550d161a3434891250e5e1b2c1228255215201e40ff851b072e3a2216ece7f05ba3a2409283d11d190b767368e01004e0a4c0e280670092391c0ac826304aa42a41e086c70d8a1a643a0807d084e103c22d8e8a857b38040138293038a0e9c02982490d1642e425983251cfe044473686b502b20e8a09dce87018e04ec0c08e6d057a089473891af1cfd0af60c08e6d057a1a2c8ed80531ce200a4884816f1c8d0af614981c521724494259832d049104ee0638e87000e04e4736813b044a39c413e8e7e827739fc14981c502760af434586912172449436584b323fe092215ec05300520e8a09dc0c7000e0a4c0a891091ce22c2c12a809502763a2c20d82bd06ba19a209cc1111cfd0006001805b0002031c06880d502723e92123d19500f904e614981c50602092437190c70266167c06c8e6702163e0a099c2dd0d4100060008185048e1b5a000c009000604cc1128293038a019c024805b027200047b18e31004e0b7c753815504c6095485486c90d8e1b1487586990e82015403e84270782103c22d8fa485bf0d841b781572366098a000c05b00060024099822502720a4c0e2806700920c0412486e10dc644148d690eb218e1b2c8d0869f084e0b7c18182dd0b3e000402a83c1021638ac751807d0352103c27184591f050b7608582dd1c550c0e350859f0002036402a8dfb1c920f0403e81a9081e138c22c8e6685bf000c0e2805b001204cc1128139020e0976088825d1c5504e600381391dc63d8c13ec2770086024c09d87b304f904ee1b182bc82730a4c0e2806700920c0412486e10dc6441487590c70d96468409c813b0b3e000406c805505be0c0c1a391770782109c74c81a909c6117c775430386020c0c61242df9c9239340d38277241104ee0a891091db23a640a9810b1c9904e6003813902a205c42cf800101b201541e0816f084e1ac47334139a21230b2099c00900060a4c0e2805b05be061436b813b1c62009c029868b0d1a44948488249026604e408380f51cbd04ee0c286d70526071409d81ed1cbe036401480530d161a348929091049204cc07a42df8006002414981c500ce01241cc83a704920c04718802700a61a2c34686910e821a6484886cb084e0b7c72f81071d4e055403e81a9081e138c22e8fa4874f1b848758053005a009c719439980b6000c00484011ec61004149813b07323a9c584810b1cbd0e6614981c500ce01240f68e5f01b200a4029868b21721d043399103084e0dcc1d383991f41100614981c506021b3412481510dc2442487591db00a600b477242df81b20b7a12ec7c51cb104ee12a827716163b8a004c00300b6002409d8d8d019a0aec1aa8e7e82770a4c0e2813b019a031c0688d831b1e05540bf8dc7021610046c382fd01b209ca09dc13b04b90d9e6e38331821610046c382fd04921b8c86386d50222363a12ed1a71b8d04ee09d80730f16066408a8331021205cc12e817f1d45097614981c500ce0124751825d0d8a069c1a382b304aa09143e791050166109c8d0425da24a0972198c11505bb0554751413b85260714087813b1c0605fc08486a11bf6036413982fd080238aa09dc19905260714033804900d6045405984271d4605fc09d91610d4e05448d686cb034e46d4122425d98ea09120a1c34106860c6c23e413b80ce01ac8a080b304aa109c89c400980b6002406680d51bd5002600480dd8cf63632004c0030526071403380490276133436b84d3066230ec61e8dd71b1e0c041b3867f00120b74124800101ba097434b81a90dc6441403e84c3218e46843db883f02850cc62e883308bbb12f434045d1838a1f142e844d380e6055461186a0899b07140878dd70f8a1c2209dc00305260714033804909a604ec36b85dd1bae360c6c7830100d60b7412481a90dc6441486391a10286109c2668ded112b066c05945dd8006177419847b386ba0af22eec1c50bba0d9a384c1071b0d16767b181c506ce036472c44d380b6000c14981c500ce012409d86d709a6375c6c1830100d6092488291a1084e02cc0cd8ded0866175c6f744d38b3a0aec0e2829302a2450412a82450dc646e436b83470e123a9c0a984d28e130a4c8f3413b80060a4c0e280670092043c6eb8d83060206140358249220a4684213813a8daf06140bf8ea68b3b0424350400380b6000c06a8f1e8007016c36b859d1b4a000c70a80b7004e3bd473b805b1e2e0a54180870900121a5c03d82551e3e1ecc06a8e9d24120c0a3d9c59d1b4a3bd478b80031c2a1c240138e770f6600245f947b38f66394a001c05b018e000c36bd1a71e15000e3848ef51cee3c5c0018e771dea1b5c74e8f17052a1c242ce8da5017a0c04181834702fe0b740d480090d16016c063806500aa22548bb8eba912b0f0427180470386092488291a1084e117c78f478b86b20aea384ce770dae2cfc74e46d780b6404c78546cd80121a2c02980038002000c1b3400986020a541fd91250b3e0024124468f86b245e22cfc301030a04fa2a1c34308fb0b248194447833a11f2181c17f0d9902961ba83aa80b7016c0528f3c81bf037c08242078332451a052c05b014a3cb2093c4470bb1046622183be814b016c73f8119038a0a34052805b040e30dc0198f6c814b016c73f805b1c56) (q (ReplayFast.packedGroup 6 0x121423c4c4785aa1c0c3d88632988b17143344c438b5e30aa61ec06b00de0a1413f85c5161130ee2928c398ef21bfa61bc2c105a90fde07d817887eb0fd41fb90a2986b1bf441e4c338c3a30ae3098c2a985f14242924c2d815a01c41a2800a9857459c614c5850c61309e07d8172984b15ec2924c2387f212d260dc57b0fc92fce056801902092cfe3a786870bc12cc63a787790a452c2e14280a705752c26008801b04050d761ae85a8905316bc2dc8828946b19443b849f38b721ee23e7c7030f9d108622f842091ff0b0c3d0478f804e01548ca878e9187029c15b483f8d0e1d3a3e7c7b10c611f160e9821c890317ac2fa84808f83072c10e47b584663c4a3d9c0d1032202ca3ccc445077909460e682508f1716dc34b476b9ff618c23afc2a7200d0ae615c85a88e1f178c384c6870f590ff625883fc8dc71dbc3dc46d7806e03d22a0c3d10a811b4620d845c8d9b145c364c6290c210ac6158831d0b8e021414240978a6a170c2e280968d8f02ac10e801500bd1b160c980e70209167621e859c8d6b0c2c12846b3818e024a358d0470e451aa619b82c906191a86046817a8d3f1a744a4857b156d1a762c285771289111e0dc84468d2f141c292468f8cda19a233fc0e1028d19ee2db87b68ce711c42e8c60b0a5d1686064845c8b3b0df41dc44478a0613fc1b8844706d5134e30b874e899b1d3c34385e689670324049447d85821c0c1694427897a13aa16ec5b105b910062dc8680875f19bc27d43a78e9e1e142d543a38e1e411c8ad439f8ed613a21ccc7a70c650e062dc841686df1454289802486cf45b41a6436581f611ca1b1c2a704cd0d8618c866886bf1254238435d8f0a1d3a1acc65b0bd218ca1aac7b70586448c1844333862e19a2198d1670c5d0cb63a5875e85bf0b0c18442dd80d2019c13d42b98f521e22141d1670c6509f60d2816284f714242d54273802607f2131c301066909760ac807a849300b405f823307a6015a0bec0bb082200cc03f40d78176104401980d6827300b41e383ad0812015206ec1930295026e2e38422813302ac2eb405b87c21f02004c0d5056d000e1c0837f0c2100060008003001236c405e86d11d3d002635480038002002405e81390002002405b80bd0006016c04c8e031c7230d404d8e3106b204ea04dc1c504b9026604c8001001202f40838c2481330004004805b013202f404d8ead1d460d5409d409b816a1e2a04cc001001202f400181c50132026c04e804900b603747538e491d5a0c0406c8029049209cc370815121d644bc33c910906e63a64112805922060f041cf853902663aaa06ec00900060714000809b013a016c06e822502223d8c72c8ed906020364884815104e50376000800901320274001805b01ba404c72c80d9005205f47b141ab85760d941af866882fb0714024830104921b84875912f0cf20164881837307820e7c29c8f77026710dc1dc40dd82223e0a004c0dd0002000c02d8009026604246e38355027637aa09fc27b050504ce0e2809d027e0d9c099810f1c5602e4751413f827e371c04e81c5066104fe03581c5013e026c04e80b500761e2c0998ea300be0f040be81991f06111c0c4813f07ca3e1472c8255057603640a98245068e1b8437190f7218e1b2c0a081ab0996139c7df8c29075d05f61f18f82827f45040ba8353057104ce05a91a68013002408581091b8d002600181c5001204cc08a859c8267375c3da8d868013309c00481150b4100266c381531b1d000602d800100123cb41aa813b1e6900260008f2d00023ccc001800900b604cc112810b1cf2061414c8049027e035479a413f9cf233fc760813f1c3239540ab806502223a7c0be82552152055c06c802711fd05f6013879900f60f0434b869d0e821b2c21381a91e6a138c22f413f818e09f2099ce791e6605f470c802700a61a3434c82dd00f601f42e086b300a61a34848868b07f60a640c2829f01b2098c079813f064a0af409942dd82ae1aca0becf331cf205f435942bd8382476c849820e82fb0a640c2817d01b200a4029868b07f642e409f8263064a083c0df81c106663b02131c11116623a7a0bec1111d3e054c3594133907a1ae4132400980021aa46d840018006016c0048001026639fc1aa8e8b0277035415d413384c605fc0998ea301a21e2a099c26302fe04ec112817d052607141aa81111c0604cc196417d857a3b643478ea28277098c0bf817d0526071409d82dd1c06009c029868b21724494259824905b60bf41a242dd82760b7c131817d05260d6416e413b85be098c1ae813b00d6061c0bf8eaf088e3ab21aec17f02fa0a4c8ed868b185e0d6475142df84c605fc0be829306aa30bc34591db00a6009c0148c43057b0d548bc81111d31098e14981c5057a0b7c715826301aa3e0a131c2bb06b23a8c0aa8c7504c50b7e8d380d506aa38e416f8155065b098c12a82b485bf03540688eac85bb30bc3458c32857b0af416e86910d960b7c1129185068e0d5476c8ea32252442216fc29305ba1a2c0e29125048a095434886cb05be3a8c1968b091cb10cb60638041011e05448544303833202ca16fc2dd0d160a4c0e29125048a0954063835505650b7606391db230a0d548b58ed8857b0d648c2413b8d1e3b62000c0011d0e04ec0c08139827239b209dc0090002016c001813b1d0e) (ReplayFast.packedGroup 6 0x5242a183109dd7185c6304ee583d624ca771c2c10c4217ea76ccc3905b13b06306903e9cfb39f47f44c8b8ca6322a75dc19f06a13ae60dc84fe9d6307c4757c2c105a532161c18c8499df33bc32d4a1f8b62287a756c5b50b66273223ec47d0cb53aae18b82c9066e0c3a5decbbd0b7e16f45104bbd948617045de4a1f8b6a16cc50f4ea78086024274cc2c11d313a8e14f82809d43186c47d427d8d861ca40d2831906260c34098832304fa0d3c039829f05092efe2d985b1177d3a7e06480909d3b41543174e9983b60b4a746c435080d3a2e30b82829d13194c16486cc8a8705242a14e878c9a14242d88e7fa04e149273ec2c1198939e621a84711cef11b46884e71886a117a736c6250ac9399e0558d109cc3456c16a82c1158d397e0388e599fce11c272bc0f90049395682a86349ca718745774e4d9a2210d4212468989961a22724c6130c2a2ada723c1a509dd38e6246848b17a938ce19283669997332c29b4e31893a11c2715c61b19cd0e7e3ad839e9c47033c02f4e1582620b7a6d2c5b71b49380e07682d49c030c8c1704dfb8cd619a26f7c5b717b137b68cd86329bd7186c5ed427b8b6209ea6f0c57f1381376e2fc82d291ff194430b88fe9baf064c07381489b77331431a4db18f4e18c26d2c5771a7d366e3b886810f4e411c66b86309b07162c2888d8282cf06940b34d8f8b16319a6c3c58b18c6361a6c6c5091849361e10d855e9b0718942ad4d77a08e0b626bac6f905a535ce2b187a69adf1ac41a8404f8afe013a6b5c35122da18c26b2c5b116d1358e16c90470eb9358600b82029abf15dc7fe4d5d874a151a6adc1cd0a6935663178d558c362a8a6a9c5650aba163c1db4cd599aa3fa21b3c3671fd135460fd85349a9f411c16a4d4d8b6e196a6a5c2a909990e9e30a83a69a930f841eb855e874f19342d883a686ab19441aa43a78a120e9a6a2c5b7181934fe8b386349a1718745314d058c9a2af2673c489050532762db85af156932560d286e2925b01044964c9381823412646c063191931ee2db8c7a84c70a541314c258b6e309203fc03100fd0f361e68ce68da30324368425d805e09723cec2950f3932260cb814898ef16bc63b478b8ad21e2a09fc0c9027d321e0328069192a40ec6498067191246746438d3f193a18142fe8d448297194c0a68021029602c46888195001515362a68d0a8d7b00ec35e4c2d8ca630b26a3c06500ce0b7a6a2c5450aca216a6a1c0ed08ed35060f882689a7b03b416c4d3b85920bc2612c1eb184934de0cf829f06e134c63318d2f88e218043224d298f26178a693c01f0026080a691c1cb043d34862f387090c69037e06f812e990707146414d1d9f0e3e642d28f309a3316bc2dc85b7177934562bc8d149a2f2e842e58ba2973b18a4288855a930315bc2c2898092ff34545ce858512fd34562c38583136d344e01d83e50d79343e0e6820082c313040b04cb58a3200921a2c34506860c5c819489183a60932075c0eb20bd1ade65a82290d6d21a64348d0f110a07ac4484d0f83c6079c453486990d221ec0f8886a9a1717fc302860b1a13075c10e4d0788ba0faa682c1591a091eae0e087aa8dc71b8c27744f589ea19a2393c35109de1dbc3934d0584be01ea681c2a706a133fe24c85028d6f089476646af8d5e1ada67ec60108e501f601780b900f933ee2978cf98c1611da67ac6350e12178203fc25f00fd33ce3d6863499e308f45ad4cef8e060b62676c61b0c6533ae318905505a933a61e483cf1bb5339e6738fad07aa3eba673c3d107a63f221e6c3c7079a0f2c7dc42bd844a0af2671c3c31bb933866f383c31bc11eae11187aa99bf48043784cdd81021c5a66cc2251db5335e2f682d499ab1e9c37d8c36839307240e385fa999b14242d885249997166c2cc85110a691e8e03287a28ac71bec16c455f8ac617fc2af4cc9878e3dba03ec15900f9331e2e3808d084933163d38cbb8df60b4a625c1eb10791a6e625863480fb1a6c03e4393872632e6397868c98c7189c17a8c628f7b0b043de4cb785520d4209cc375027132d675c822f1df532ce11182251b7d32c661c82d2995f0dd41c84cab86ea32aa656c60b08e132ae346872f072132a62eb856286c3194c1b046a186421a82653c31706d9329611482251d8d328e2888560994308a479d47ab851a1eaa64fc60b0c1e076264dc2c906320c3a64cc37507860eaa64bc8f70912241a108c1c105360842648c017003a008c7f38474991f02ac2ec4c8d852202ec87c4c8b863619a2642c3850c21320e149821681d303a408246bd8186017a354c3170d51058e35e81628667194c199457d8b7a15f2610c66f20550fbe1f78c2107e1320624d847098ff17dc16b4c7d8a12148a2bec38d0afa148a63dc57718f61de429285eb0bee18c482a82d698f71bfc3d682d70bda18c263cc7930bcd316e2888c5a98ef172c28685a698eb0c842e3808d050930d630b8c3498e7368478383c71e1121667798f0b0b4a3c523cac7770f291f9642c85730fc931be2c287ea98db1714633c5110a5d31963128c638cda190a630c68118bf411c1694c5d9e6238bc12c8f4498b716342974c598a0e18547ff4c57815e029c22f4c558036086a275c6e309d5314e0dc837098a3113c2814c4f87f22d22626c0ed1891099e14f826698971e9c37d915a9893)))) (q (q (ReplayFast.packedGroup 6 0x16bc8364d8f8b7627a26c3c485204d360e07d8d5b893a11e26a7c0fb1e31213623185f91c0512a66018a410b6a19345f582d70c2e0c6c4268c0517ae11942548fd117761d3c32d87b707f21e14381904d097631dc0988bff0a22162c29981db207e331615f82d289530c6c6018a410b6a19342e183830846363c31c85d317fe05b42e584a8909b300c52085b50c9a2fac16b8617063621347e88bbb0e9e0fe43c28c7717fe14445208c030c9a185c2da87b7209a1a043d4906108c6183c7f78bd70262186c81f90830c612136316884d0b860e0c211867101120d3c6738afb0a6a0b0430e81db198a18ca694c3371e4d339e30585150a26395c23b44ab83c60b4a254c4a90e9e1a1c2f085670a5e3b0429b44a989523f4c2558e8e895312a42568e948c7311e423b86390ba1335e23184708c6718cc31884850ce7159c3394cbb8ac2157422283b68dcf170c62d43838b86322a16bc2d719ae102c0118017093e397a16bc38305ae0c6c32983f314a228e425e8cbb0dce27b430e8d290816008c00b8e5f090a339c3194d2994720fcc2e18d4f0a5e159c3188ce78f4e1d6c5a48a309977294433886690b8632ec205438385ae40ec804864d0c2e0fcc2da838319ae44342208d831fa2361a66bc31b0ca6170c6a786690a5e18e473c847108f210940b6907e8707402416b8cd70b6a0c6c326861707e634a432d87b70e0641341c18b4917f22bdc30e8ce68707356c205838308ee03b461b8aee9ab70c6c2e18d4f0a6a076c7578aee9a5312f47e88bf91ab62bda66bc5b520760c6c326861707e61b9c66b91ed1b0634a46c3c74f0f6e1e148268c7717ea2d245ee4d29a076360c2da83f3097a3f445b38bf50b86353c15385cb18ee14bc3c385671a51335e37385b50636193430b865307e619c433485c308160e0c74490a50e9e1e1466b8c7718290b5e520900905ae1b9c81d831b0c9a185c32983f30b6a3bd43a7878520a61a3c2e1910d081611040118d872151414e30b864d0cb61c0c6028afb0c3a0b041418c4d05a93f8e07684789c07380c23b4ef5a0120b5c18d86531dea427c3474f9d95e212fc5714ef5a0120b5c373831b180a3f4457d8d5b8c3a170c6a782c10a5e14d42b381db22391b9e35486e71dea102a6a7c60b1a9d1b9e2e1834f9ab61aa216bca4116da3e74373864d0c2e16d432d870306363abc8298afb0c9a185c2da874f0d463f8c11d87b7209a196c381831b07e60b241a7903305ae04c42fc84bb17d5414e32686530ce219a42e1840b0706335c60246e78636194c8528b6d1f3a1b9c82980ed1aee0fcc3c48c771fa22ffc2e18d8ea0a716d482990471d5e2bea829d0a70c1e11da373c31b05920d3c373830d04763f8c6bb86ea8dcf0c8c6bb86e698bf127c81346e7854e414a1a7c2c90b6a0c6c1f980ed214e0d3c186823b1fc61b9c3be85ab0bee317a1a7c2a720760c6c1f9832323da360c84c834f0e421e1c854cc7717fd426607682a70b6a067c0bd8073213209aa853c2a706361bac3918fe304d608ec039830d02f60c8c0cf834ea14b19c4334909f8b863f4284dc64f17ed4266351872506954256253901ca11f078c757508d8b063482843c61d1d15420e2b38532a10316ec526507f8c16183c1c1903f081641ee2e18534a0ef131426188f0949f16ec527507189962f7a836c5b90b762882804cc0317ee402452785bb0c9e185c1f9906ca0df1874582506d8f721d845a48bdea0c311dc23880ed090a311a82cc48917bd402625e8bf69fe3186c7454d4f88ee170c3068515070a3fc468880e1016210d4804814899770e0c1c2847708e203b42428cbb0b5a311e6a785e90be6311a65dc5350a5e076c2b3903698f73ff43d385f719752f5651e8bfb03e215dc2dd8c7b01da2f527e1c5ed19612f5623c848517aa36ec30d85f71ff93ece020808e9be73ecc7e183c71be540de6b98634a06b0c8c342502b898a12f4480502781f611e2811ca4f0b7e303a5c5c489091a2e2a80dc4650969405e0f881eb125131fe8238c7ea02b03ec23b4be98c521464308490d83e207ac498490392062fa4260890c920712f42628902954b2a4425f8aa4a02722441864fad8c1618047d65009884a05b423b4ff1849a40ca7f5cfeb114a13045524feb897a13144514d4f8c26353a7e8cfd1097a130c5d94af395f212f45794fe98c260a0a7e8cbbb097e2faa7e4cf0d045237227dfcfbf16aa12fc5b04fbf897a130c5a94fbd8c362f427dcc4bd10ed2e262468b889f5f186430d8bdc91a3233c25e88d09f5b08642b243318c260cc266bc6130d02411c2388477090a03b466b8e8a9ad706946b543c9879e0f247d54fa59ff618ba7d0c0ed186d3e7652081e313613e6626189089a9f3a2c34085ed1a9d3dde30c8bc49edb078c4d54f6389162a727adc1e712852ed61608dba8f5703043d548ed976a130c26288ec9ea7130c26288ca9e9f131c43c4bb5976a131c4834f359e6a2eec7a4c4c7121d3cd626184c511e53cce5fe84c317813cc67988a91098e2292798c4c3098a227a796c04508ed11f630b847c9ab7356c1264f2785e634ea342c6850c613c8616483148ed716c43b58c7c9d770a7c75d4f1f83d61ef2491c1f103d6248a78cc1b302f5356e28a8d5a9dfb1c0c77e439985821e7c1cc4f1783ce3ff277ec5ed05a53bd6011824c8a87) (ReplayFast.packedGroup 6 0x3fc630d899c9f8716e42664f5b9f5e18c23dec3250f793c5e11582331b41294e1068a529c5712642384d5f9abe17b46584ddb9746122c5ef4a2988c628a22bec5090af93506227847108f211b46a08663084a10740b7902109f9350628184fb02de408420f4cb5953212fc5554bd584762f52628c60108e12fb65f69026980311b42384bed8932013a5eac3f30b550d0e0548342977b166c2ad4ab58a12169a0efc44103bd2ac6314855c89d7172c6ae44b78e06376a250c4b70f6d114e312866b0942415a225c66b094231420b6c453089602ca027c04f02da2ff40278c5f02da13ac6068ab5156212f45f64ab589122f62558c16d009e13ac5ec816d18be013c2758c0d0c362ad486190231d1513ae027816d09d612f45f844eb809e05b427585b5148d13ae275864d009e05b44948bda945303b423949298c2638aa275c16d009e317c60843f78c2a2ef2027c04f0c1e4052027c4eb07ee013c62f8c0102da2f52254c64d097e12a231ccfc30a49013e31c84eb07ee16c42848ab11452186c0278928956318e428485b109d60fdc0f890e317ad2abe28b8cb48c730fdc62f8c0489d718e427583f7153a122c6c18a84941f18746a0463987ee2abc27583f713a62a7430d8f5a89d70fdc62f8ab087ef13ac1fb90591e2d13ae1fb8f17091a122431c84eb097a193c7f88d83141d3fc62d884850c2a07c434090471fc60b6278bcf170c7213ac1fb816d097a193c8728a2d20463fc2872c6150b7e439278bc63909d60fdc2d884bd0c9e43a42d88f16a1d33fc45184f178c2a43926a0c5090b623c5a31ccd87157a13ac18d85b1097a185431c8aa299e733cc29244eb87ee05b48118aab17ee2f44284861b009e26a21fbcc5f09d62afc25e864f21ce0fdc0988c5f097a193c87386150f6e41344058be087ef185418d903314a208ec32d86ef1a8201cc1fb4ffb8b623fea78bc57f1e2d439e2df85b1149943960f8828299e71de46794c2f985e18d27adc5b112863d6c2bf8ffa873318741cc50e38aee186c7fe4da58c2a3692870c6a3047609927fdc62f185f3fec61750df8c462f5a809c32d08293d6e0f88f5a9a770b248098d3aa1bb262c25f899e811302240bd50d58eee1e2a772c1f11dc9434e16086230eb13b9677289daa1a31dc4867c7211a0543360f58c38a18f172c55d50238b5e408a61cceaf187230ba51bc64f0c9a28da658ccb1185d176e2ed85e68f2b1e542f350c38c9e19345f650c18a1a18842e5820d0a9131862208c851a212ef60f88c60943f287c5de50bf80060efa743c6151d0d42f62c282a91a4142de2c2894c92df0a9c152896ea16b0a942f150ad886a4432855c585054a3482854d0910e6d12de82684b6a14f193c3268bb0a14b078c4d4509f85ee191a173c89105ce0c3284dc11d0c8942661fc8c76861f0d0c18747918e661e424b8c97114020aa44944971854e0a944b850838c9a305a840c2c10f413ab60e186790dc2462a54ac5110a65275e7568a9513ad41fe0ba8179018a024a838c64f0c9a2f9a364c5110d910d66326909a85070d6438182d30be617b4141506da0da16cc2da8a1ca0db2edc2e08a3ca0c317cc16942b9857218c2829c5c3002e02245275025854a0992804c2c10c3a0b827e7c2a3069510860358071014e02bc2104fa980da0c42793c2d106190e7e25e839e9e33187430c8b0295031224540439f9016132c1cf4ef58a1a172c2d44ec18c3a0cc20b6cc5f02d9356623886630ba10d3e55584cb154505b607d834f1b0611e4242816d15663aa455f8d051c06184c3b887a71ab224ee2c1858512750e0e3098d3e869f0e0c33885c3063603ec0d98175069e1b1254ac5c115293aa626184bd151d0c46187831100de0b4274ac06d00de0c42747cfa909ce3aa2168c2cf05a20092744c51503b10af614c82bc9caf130c27447a18c2e1e8257ac64f0c9a2d92575c64f0c9a2bd21acc7b106b12b8626184bd15c1293e72684228e9710d4688468f884618ce064845e8bcb186c30e8aea89531edc8268fee82db135c0b64417893e0be4324416d82da0b5e2d78a4e82db12a431982d702da3f4420b84eb98be2fe220bcd870c9e185c18d874f0f721e143b78e89082e13ac5d683f917c219b463b8bdd0b161f7422b8b8d133a161c7e744eb8c9e1edc826831b09d5105e32786170e9e1a1c3c2874b0c722eb41fc8be116be28c41538c77099a1794371841717ba159c2e4819f00e6144431285330aba41cc0bd46398c9e1edc82684eb8996202c2758131204905b631982d70b86108c0b684bd0c9e170c1c186170636194c3dc876f1cae132c31c868f17c118e633880fb0c7105b6044806b0706170c18d816d17f12ed6244848d171918ce74786331fa22ed25a4c4cb073e2d225dacd870c9a2ed47de8e8a976b361c326831b176a2eb41fc86170e9e1d2c3718417033e01cc74a817a976b19347f846338b860b5c211862d070619c45da8e8f0c9a185c34087a91d82186c3194ec18c5a0e0c338808900d6170c6c38ce7069e14bc2b38e5306612ed6044806b0b86361c25e8ce7069e14d42978af703b6159c5da4e9581da311a747cbf7097a426c30b87b90ede360c25e8b8b1d1341c427447bf8b5e42020b6cce70c7214d40b687be9cbf162c3234e578636170c21184e9090a11c423c860b0c1e05b481f85349c07)) (q (ReplayFast.packedGroup 6 0x20362e18de48fbf006c10e80af014e117440687df102a0aa46de480d902620346d448138a7a14ec78d480d8a7e37a23fac7e30fea2fca401c06f00da0b2418947f5814e159c15d8c630fc91f8e5f980190ace470c5ce47d59afe1f546be82571b011f5612c825b1b2515a62628c948033006442980af015a029c8c187e30ace1f542b447e38c4a15a200cc0190ace214c3ebc627014e004402f84a7213d006600c85698ad221723eac0af195108060aa81a88033080405780ad0032159c082862905da32a2100c8530ace080431280af18aa32a2100c625014e01ac008806f003601b42b38c631e420bdc32186630cca0aec14282010faa36bc008801b040601bc036885710261fac40181eb1b160c046c847d580d601bc13f87d50af621443fa823d10191f563f187d5047a1f5a429cc1b10a535fe6bf8d9104be36aa3edc2bb04fd15a62b485730fb5470e05785d6a383126c23c4cf999f241ea8dfc64d0b66131c3b850cd8b6243327d2cfa518f946f632c91978afe465a8ddc905098a2faa468c8d1098a13045b051b7990211b452751b5836603ec3504b338ca62cca460c4c3098e23026a8c5c51aa146ce14380c7012140ae28a81f920f52f9e815890b09822f9a8d8c64d0b5e3fa28d7c2c501de0b528d5c4c50ee1469e1379140838f07040e382d2842707041128212a34b18743e78eaea02f250c55681e713a53db680b8f6d147546862fb82d28ea71cd43a9519f8b6e1342204c40922a9466e2df919aa27b00dc89e4733858608f418442b98a1a172c2b782b88c430b04310820d0956152439986f8a33b172c2f04ea3864a2d6c1a5823b1d453956076915b090a39528cdc1f109a146661258312a32f07ac26851958a22464e2e1852ea323171429845298f2a14a2275c57109d51b96330865f05021b92611c0230036005418d8f2688c3186c2658460818700ec061450b808612ca0fbc465184502ee30e8c28800b097c05d800d000a1b4c34c86cf00f601fc0fb84c70b6e142c1c58b30a31b170c29b4dfd82b2054c6fe50e38c02438a1c9c02d06ee10441c980b700ad462e21b83bc98132c344dec01700bd26ce4d98c09136e15a44de4949936e25240f88930a313078c0f38ab68e131c242f349b38b0a15dc2b789b2a30b461453081e313cd46160f581e7138930262bd857318111ff642987f903e21ff28c1cc5501654606013807aa2ff0c7c0bb414b82961ab21d6c37b08520eb28bec02700a945ee05480b108b503a63378499025e13fc23982f3033603a2183c2c7060d45e601f820303fa45de2e2852ea2eb033c1f2845f0d7a115c21a84229f4f19ac2814e8f9d1e3e9a859d10904de0762385c5110e1531ee0e9821a887b10f41be83be8ecb48942ec454d8a9a1f0429a4639886613a2172c04905c9134626885eb0c71134663d8630884f132c21343998c2e0e620a0c4d1028242cc3b241b183620cec0a7517183de20f28b6c2f30366053a8b5c4c10ee134fe30984c71a7d168620c85a081cf0c440738024a2cb12c473a51618b5e16e44c84bbf977e30342de8bc6a1b3062c03680d321b1457e2e382b4a2bb0ddc01c867c8fab01bc035827f0fa9456681c845ea21f00a406c8153017a05048878054993310bc64c515588520dec1d5515181b205fc0a0514f81ce32228a1c091002e101a2a0c0290a8144f61ba83c3072144ee1f180cf09e21162896d12d0e4144d63c88546a2670c9c1a551318b8a316a897c4bd09d144b63869126a25704dc40551299f4211d2893c2c3060d1c263848630a24b194416185faa2431bec32882c3109a17ea88dcda10a8a3712170c2c7064a0b82649c5c519f214d2017c02f19254466046809a956b16c455a44178cda105a88bc5c71aa131f62d88c7c80ff02ec03f425d81720972882c5c52209392630b8e48a12f194c84b4fed8c4e3fb21fac06907e9111e3378446835703240d54d6f9ade456a88ac4bf0d01444e24a84fe8d7f1af413f416182c21afc8ad4eb989323ae27d4c5af0b722f1a6fcc253050d379603580710845377e1e68ddf1bca37e2754cbdf1806132c5fb4143863601b403780ad02863ea2061c0c301252a967548aa4a223144c29750a1a142002a887d0b30d19442e0ce83408ac318a42b05107898624a2882c51503f214c2166c2cd20bd43de87b8b7884cb08f4132508b8de6422c35d5103874a2f82880c25706952d2625e8b48a1ff193c3288b349e5311b423b4b2f9e522cbc25f8b1c9e5312f42618b1a9d8717042da8b569c4b08ec1824e1b80da01bc8194e0b8cca05ea66fccdf1e52389412d8ed299bf337c12b825f1c35337e70582591d851b96379800b19be1b92862c32514c5422e84590c504b21bc2139c01f04e5337e8448cdea12f008c00f905f212e02c487ecd11001543ee24c84788e37182c29a459f9b963d041148f0e84c703642cf871b04c543de5a28325160d37961e28de4a1eb00a402a50f38b8209aa652c95d12d20c944bc40e581ca36546528eb6a1e3078c41e50e9948228e42658a3081cb43a4072445988721162877c4c309dd43b67878edd044a372a874c22f04463682872cdcf1e8a08a478941af82f605e40d7905ea1c7183c17843558c2e0d52072cef7194a36ca071c0e301ca184278bcf171dee08b46d9505985ee0bc282bc2c305822b12810c61b1759) (q (ReplayFast.packedGroup 6 0x267285dd0bb0f8147663058474a17742ec8ec51dfa12a11d2648c109192142ee0e590bb043932460808c910049477601b8394a3b700dc1ba8394a17700fc85d51d9839626f285dc1cb217535fe2e38d7e8407072c5ce8202a3af24c41538976a3ab00fc10142b98c320ae28e8c04304053d3e2618f4ea39f19445a24245838a0a4c12251cd815202c422f48d791ae231a8e4c4cb171907a6772894b03ce07a28e3c0d508bd454e8a98238a38b02342e38a4ea1cf439c52285b5181931662de8c58a387076c41e5183885e15928c0c4710c1641ea1a6c131069945fe190891ca2fb193c3288a64946b18542db8a349e3f0aa478f51798c3a33aa6cdc6131b3545a6065840ca2a33b747a082231e1d44b62888c54869b44b41a651478b5e2af2887c5b1232d383e2db8e0e91af443c46b47bb816e1eea862d0c514d92c7658e84c5117944e62bb84d0a21f0c9445c50e5858607ac65850d38b622f22860caad114e069453c4d659aca2daa857c5af12350a5614c82951de5295e2468a56a157188c5834c958996325284ac0f701fa0092824ce95209108060bf8200a11705fc88742658b6a09920fbc4bf03ed1b9632986e481d306e40744d41892a35023dac2290f693f3e24e8fce806303540184eb98cde3ae283ed0af211536be05b917c8b4310d42d04c9988f632620d8c15322a105be17981b0828700740a140c582de03120b4c1691b5d354e0c9907c996316c465842838c2e0a0a223c6251aa5098e24c8446830b06141314c398b6230e2849c61721a53eae2dd90aa828700440a1438189860e020e8c04503a1080605c82009bc7140c331841c99c709648c0435b80da064c22a435386a60d6c334483b9bc620ec1e58ce29bc73f047d583d11bc536ae2ff860d0c0a36aa812c0ff01f22aba80ccdcb0e8a3e22809cd43188d1c9e0d28726a01b40340274707893e1c1a806c5c719153ff6262868089bf406421c80a909bd3fd617b8ed89f9f03f423a4f2b8b721782790c21903b13c6e7f681048e1f1c3c3184f178a2241ea77ac5c706c10d9e2dd8680860f0c94183815306cd3b662c790948d9f16ec81241f5982a172c60b40318876117a002c2230382012412f803100c61b4c00286990d9e19dc197807f03ea0b1426385b901de1e82762c079098e3fd41354e9f8b8246aa748c067227139de2b990c08d2f3b6434b478b9db21e2a739c1eb1db23092444c4c5111138f630e8e278c2645a270ec4c31f8538660d285da9c1f07ac2b54cb98ca20b1c3cf456b8c2e1d3c32d87790e0615aa3a9c5bf03e21dd437d856ba3421492290c56b0c324472217c003076d0cce3378332875710bc273847b07561d4c247409f8e6e1a341d5809f00a908c6118852100b232e41ca454181b215021fec42b07f917be022804302f1148e34085ef0a4538362de85b3181d37fe07081489bd3010474f4daf81c2062c0a440c5818a024602080909b57000c1dd4da98c2e401a6cac4a70c4e191a6c8c5ef1ff9362e19081749b0307ac4d44401898e10025a0cb411c4e383c12b8e1c86d3198c33383689aff113c2124d7d8b6e2ff26b6c31706d50b3616482cc9953171c22d4c95897e16cc1fc901303ed31be2d78ef498af172c2b885e098ab171429a46fd8dfa423a613c663183710742118be98192023a178c60d0bfe0bc25b9c31f06d92d065a08f2b04b63b525a0c25f04b23b12109c5cb1381015e109802b00ad214606788508d8f0f7c2aa86c70779176621d85d8967b0f645864b0385963eb45f449fb817a01524dec03f040614448bc485f86fe11da42ec3d70ed1215e0cc810490a703548a3485187b626f48064057a126015a424c181051e1d02420c00320151ac601183b6887f10fc73b43a38746449a33fcfcf0d6212aa1b2c47306ca19fa41dcfb1078e37c2419cb7516820c94581482796022dcc1928b3c904b282c4f6832513f5204e18c88128f1f02dc3c74727898a1c9a40ac8151dc23c4c1128dce902b205411682271b29205675b82311b41204e189819506191ff678b90e48feb297c4f281f115f11fae5968aef064a2d7a3f2c939124625ca254c5b30951006663780188fc7175c5ce47d785e62fca371c4c30dc51f46328864d101d1e5e11e807100d601bc03680791c3237fc1fc8137101d1746035806d22fd13662e8835e8577125423c4205840a209c25e8824840b12fc261883a80331e5c00c884110921f5c00c8797040a13644248841097a193c05780ad00d601b426e82bb1c7a3a446b684ed033e055461387d089b302bc053845c840b1e5c05780ad09b21f8c3cb80191092210425e864f00e201ac008801b00da315c6c18de50136203441987d10b5a132c10287fd1c9213b470681551ce51f8e038806b083d1f5e265883280330064057801d0fae0efa3efc06b00de198c33282868faf02bc00e8019076e02b42b3849b2386189432380af014e0bdc8c18cad0ab91e5e00c80af003a219c1db8453077d1d7e2e39004857716bc42f42b38b761d7a00cc019014e219c3ef879705660aec61e42b38fd62fcc3ef80a7056608c41198011003607f43eb82eb1d8d1e5e5f986270ace19943cb47d7814e004400d82b303fa1f5a3efc56718c62fca3ebc22d046608c475a45d58b8a308200cc7e30fea2fcc00c85670fca189c82185670fae318c05785d50fbe) (ReplayFast.packedGroup 6 0x3b466a8f4f192d22d657c84c5116944165808ab9131b421c2428fe3210119ce2bb85850ce621ee43d84c7131919ce2bb8ab90ce624ec22a85772046263c0808b011f33420407682ba8ce711542bb898f20460404580908723222ff222ac93b08aa19cc2b38f988ce724ec4cc85c50ce526662bb8585133244128c8c48917b544162bb8585220a23f44d551058202394c2bb90b7a362303a7ccc5c509b13d3e2628be389822f8a47ec4bd098a23f26a4cd4918a2157229bc53703f922de6788b38915f22bc2d988b69d6739f453b4b7d96fa13142638ae29bc33d3c4c584c510e52e3e5c789e70b6227a25c7c5b50b7e2bf25bec8af098622ca485d077121526664cc89aa931f19346f090c290fb21f4263898e9303131c7cc493b927626024bdc1db156124ee00c858316fa48b42e28567220a14448c891111aa23f9c75981db127642dc73e858512f52df65c785830ace2c4c8ca8b7d24a52e3e905925496fb2df49108b8ea4a7494c30e8583245e47f42c2897b1fd149562b385831626465446c9254a4af03b48a652558b06494c50c85831516160c8fe8613245e196c381908f1309494e2c190b6942f494c50685b3142d494e2da85c1170949462578500a48b0324753523b826e1cca85bc101216d48be2d785bb142d48b6316897ea143194432689f69f83010c022817a96fb130c25e858316f92f0e0ed8cac83a3159c2e18cfb231a03e40e84ab18032159c299860b0a26145484a84768a8719bc80144458b5e16e45e141018ace04042228981057612541af846d02120fba222c4550202126428880190ace11145588d5b06be03f42a18fe69563171428885671f82494c91d44458032159c62d91110a6e2ac42228fe71d6541f600590a120f92cb65968f408a87086491741018202150c4c081091ab532b66568532820348b422a85431302159c24e810120ca0fba916c4550ace150c4c08ced8a66182c71841018ace17140fd81010a5d31b632689c09497186452549818b0626022a1c45518da150c2b38ced093a0fc2676c5670a2214cc314804d1947328c916855c98cf0fb4299454388aa14442b391770a852cb61198dca8a8749142b3845518ce494481e80b103b6170c33385ad0a2218a413990651976086483981fd008611e424283590a8606bc6768b2d127533b62c188dc965b184c34087a9186a33b45965251a0ca2ac22a1c6a90a85491622a8fc18ace2a52558c3b70fc5111628886291f822ac42228ca298cf11542b38c6698db1154922856718d949162b3845524a2144492286e708ba02649178b9d07ae14cc929d07308f1494621b843b173949162b3919508ad3ace84a914c8a6f004c29b81d18ace444400c852f0c1618142ff81d09d2749140054e3f9c7e3a4c0aa8eb28ce712743394101803204041b7497b92f612244be45378ace14da927c0190ace444467d852f0a2a42520dec0ab016206f26a7c31f1a9d388e01e8e22a49b12648b7524b912234a2924c04f246d491e43484c51ed9150e0278542a48b337483e5243826e12a285dc4c315650fb685d83eca483022c527523f88e248f6236909508f148ee3148c01197507460e88476a46310dc21744558aee48c20ddc455037602ca91cc0e1029948de6eb8eaa9d8b17047624d6d866e35b291ac46d023148ce2dc91148dc716e437152318b0a26e24ccc489133148be314855d0ac248b61d985d686770cec059522b8b0a16bc4da521b898a2a1246cd21b11b2236a0bbc08d02ed48a65d28b13973e2a2c2db919713092c3e58984c3161d2dce33781b716e5314e3378c52a44f2c5c1928adca44718545985221897e2dfa90fc4c51c4d058e0b184baa43713042638b7c91b312fc46c48bb9176131458948dd91ba131c2628b7e91bb237426188d8973716dc2d78b9a970316e42db8b80a43338b47c184111edd485e259850289db132c27652159d5e30dc0ed80ed1d752136426839888c312f4230521395022a1275dc6a11d7647aa908c4bd150529fe54284c314fd47fe19091fea307182c3079182a41f03ac0ba520b81f643ea0ddc1bb0a05031e30d8e26812b031c04a52098f0e1dfa903c1a51a0548160d28cb69c1f15ec7074c75869608ec14f8c749aeb07ac28382c11dc635d2901c0a9056e05ba803c325200d28468cd8a10a40346f470751ff8b8e023414351fd8c9a2e8a8fdc5990a6140063279000a3f301ac72c4ab184322ac2275c50d09d547de0768cea8a430b0c29051f39ef63c3c2a28f92a3e316f488a51ef8b5e0e0a8f6c61d0e1133f6821849719f91c3e2b7870ea20317148024b5b864a44045ad470f8c321c3a8d0c7750df64684612470f8b5e172c38751158c9e44528bcc2c122f147ae190808d0b8e0a228f4c5af2339369e1178da681bb037469486c4972f15e45cb51e78c3218744ab4d1b9a36133267dc5c319f535662c8849b1ab21902383c6270e0d406673b87910bc517362e685e0a02f18046404fc18a2a072c2984f6d9eda405a1aac13706a934562d28f3c99230d3c55949bd9c5e0564752497f937a15dc4bf49bd9a2a25fc2bd8982809b072c3e0804d0d8e26f2101c3c51f81013601f90bb00be02640268485007e42ec0e5821b00be029c648404d807e1f040e5821b0406013408a81172031479618c830c9ca7186c72951e39fce11da8f0cb5f0552)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xb84846832b0f55147e2358445119a1114027867c88d71114235851f155a2a7c2308aa68a3f036c222846b0c9a147c2d7861d1d1615f647e8be3120d0cae19582e28a3f187431887a70df61ec4394864d242a16bc7998e8a88d7187431887a70df619347d2851f08d63fac6d2446b8c3a3fec0ed85b10c9a18c43d386fb1f4a147c28487870eea2f546c1846b1626494c2be88eb0d122a3a466c64d0c3a16c47fd92471c7919f632685b10cfa38f2464c64d1c7a187431887a50c262d5483b82c7113213045324399986e28a41cc489da4362272438c87117122f4a438c48b173d19f630e86310f4e184c2849077202a118c65c8a67097a2992235d0771549036e06d88d108d618b417d844514de1264326861d0c2618c43d387a90df6232446685af1c4e38ac2368871091619f2438c2b51e8221c42e18479149e24b420c8f8890e316bc4388b47054a13044ff48cd94de126430e86310f4e23245b48a75091629cc466912516a12da6406902b247d29d630e86310f521e9c30985af14ea2d1c8df84c116a52d1e4659115119d29d62d7864d1d8129be6ad80ed0c9a187431887a70df616bc7138c3714ea226a464c6fb14de2324757912503b646045a34b63887a0faa5b0c3190d55036e468846b01b52d56326850919ae17ea06dc44509323f8c30e86310f4e1bec326861301b630dc2d8889b0ee229d62608a74969719349104ad78b5e1dc2468c46b088a2342500cc7103da450406f48d191a218744fec64d0f3f16bc71346ab859e092c81988131bfd19f653989fd211e25b2235d20b08d50e6e1cd86aa88d711ac6c18ad688d711ac222861d0c5e03ec33e879f19f2076c759479f8b5e2d543d48613222a2d8233ec4450c3a18bc3d7876f01f619f467c81db1cfa29d453984cb225d19f6326861d0b5e3efc7f4446b888a187431787a70f0e1bec3ba8d8308d62d2c5b48d650a1233342be81db16aa2f54500446b888a11ac30e864d0b5e3fa425e8b6288d7193430e85b120ee3fa425e8a7486f3193449f42e59fc6366a06dcc3714f1003e30e86310f4e1bec61b91a5006a1e9438282c105ca1e1c32686130b62142416e876b03c2036c71e879f235e449426083790cfa003c235871d09160e4217fc5af1c79036e01a86310f4e1e1c32686130a120b743b581e10f3e036c1bc82ff0dad08267f3860f2376092c1048e0123c9343e0228d0e96b73abc2228b5b2012423c8b74b5b925e2d6c4b249b58b6e26d292ec1eb1d5d496e4aa8921233624d245ac6350f5219343098ffd070622d492d8953171e21b292dc5090b6207ac679525983b603b467c50098c3a3abc34282232011087e011821e92d70a944fe487190e246fc4b54cf18b2a3e4249bc91f19e224da07cc0ff01f20dba92accf920f603fc07c880d06dd494e542857d15212e3e26283829247248c3f281e7139126362228613171e1dc445a898d23363ff253bca3d21de2882479c4c1097e23ca45bc04f116e2902500ca771d622802927c5cb1e5549367988770a45b0f1c6e7522b83b62f527fec8971ffa297a594ca2b19e22ca2910c5b5235546ee7f3824b193d2a36576919b13c523ae54f857d151923a60ad8d02909b23ac474451f9cfa147c4265191877645761bf8470a24b185c8df51218c2e4492855c61b2155338e05b8ce2909317a442444618912118215cc5af05714326337924c9b23144c8c94c578c2e44821aec64d06b9148e30a852284fb011c8644231898a09f2015c02b046105060c38140909319546c843658b5e315a112c0c11091015e112805681d703ac1b24ee38c2e3b8a74ac06922b9039e74a80e6986b194461a4f279d2a3c9a275c61f09d52776309919b0a12278c4ee861b22412bf62db85af15f92f568ff8bd5223145be19289f6a0ef18d43d386fb0c9a14244264f9989822a3a7a7c6012305378e57484c71171325e48a84c117e1231e46384c116692f0e8dd84bd0982243a564c45f083d26ee2608e3c935b187431789998f5a265e3438fe4931b221c26289e4927f394c713493b8982131c5d84929a0ee242c2638bb690fb03ec6c5487b8ca21934564487797821ace2638914888b11146c1893a8ce7198c33282808adf09dc35944558c3a2542222c673088a115449d862d0ace15bc34f4537894614da339c6730ace111449d845510ee16142bb856f10f521de24a847907e20fa481d811b1bc519ce2228585127631b42bb84550202159c2b7895524563e622b7c49509b20aec33183f10236140a29bc66f22dd11162228abd0b5e19344cc89571e6216144a18929127d11162c2856f0202159c29b898d12ae21f422286728a6f26342b3893b0a2214cc0ed86e72262380c2c288770b0a04042b3899712a614dc4d64997927616146ad80ed0c260a0c16c8489208e261c9198996931b040449d8577192e16144dd90c3131a25524ddc5770b5e303a4abc5c3249d21de37388728ce7255c4dd85378c9a2f0a22ac67310ee159c8c98515231a170c22a853690ef3d3c2c28873a32221dc43948eb897a23aa43bc4bf10ed464626384c113113d3e22a8e030ce60d642b38f4f178616144a5510583ee2aaa7a7c585020225725e1c6130cb6421c1608703090a2f0c169498f8c3a46c2339c45512760404811898f0aee19cc2279105192f325c45384c51559325e45a849d08f2) (ReplayFast.packedGroup 6 0x3b437d8eaf03b633e400784450412187431887a904c2184c905893b102d08261048261073218b424c851e84130824701844506b238f2130c261001e082455e861d088a18c43d386fb0f621ca43d287050e1a2d6c503908f12e909860078209157a187422286310f4e1bec75781db058233ac0768399009e098467c892884c3003c1048399157a187422286310f520b0467580ed0f4e1bec75781db009e148c3d7876f103221c42e0826119f211148368d6b11e121c62d68a3d1126069467c881b142e123453b48198c3a003c22286310f4e1bec55e820907320b0467580ed0f5e1dbc75781db009e1ea42918e3d1032423c32789a4903328f44498cf91442356c40c45238c26281c67c8b571d8644545b243998c3a11140078abd058233ac07690fb001e08241cc8abd0a460b04222861d19d603b431887b10e52013c43889111486481c5fd48718c3a111431887af0ede466c51e8893098a06946ad8b8b09dd148e30e84450c621e9c37d870d0f4a1c143d8872916b50e66007839916dd133e31887a70f521dd42914399801e0824503844523362af2183c06f00d62c2a104c4cf001e2af410482c10c3a11145b4848519d6496473e4209801e0e6426788d10c3a111455e82c119d603b46ad88d321f62af4160861d088a18c43d7876f0f4e1c34675862d041248a471c8307119e2cda104c61d088a18c43d7876f157a2f9c10485b717f621c47234209888a38f48fe8e39088a46940ed8ef50fbe0b0430e8ceb01da3ca431887a50e0a171c80992410411234e222861d0c621e9c37d891124ba21fa468cabd16de187422286310f4e1bec92e8974899f133c30e84450c621e9c37d800f157a30dc45bc0ed21f5205e47892331201133e2678445001e2af48d281db0c3a18c43d386fb186e03b440b85c510361ebc3b78399116e23c45db87ab119f131472348b7899e11140078abd234a076c30e86310f4e1bec61b80ed102e171440d83990f5e1dbc48d8c031033069440c481b893a476429a4819971643ba40bc399001e133c68c861d088a18c43d7876f102e23c45db8bab034a12242138bb0902f205c263890a902f187422286310f52184c88a89010c3a11143188e3d0f52184c88a87af0ede2f3c83884891c8d133e1cc800f0c3a234c5ab85b9088a131c57a8e268733003c30e8445099e18c43d387b10df61ca41cc921515790e6690584cf001e205c2e2861d088a18c43d887290f4e1c343d48321157a46940ed8ea3179216e43168613222a2ccc1cc4817801e2f24007861d088a18c43d486131c1a44545fb46398b723cac8778e570bce18e414881832139133e0078b5d099e482c5b544cf801e206440d881702a2187422284890c5e1eb43d786870ede133c5ab80fb116e233667c902b119307ec8f148b7801e2dbc2db84450c3a18bc3d386fb157a1c2414f8e9923d5133e8778e570b723cac0c185e7099e0a4484e48a380de01ac14347f38d7a3682355c6310f4e1e1c3ba82ff8a1248ac66642e18b6a0e0a13dc4c7097e233a06dc3f905ba2ad413d82971d59003e30e862d001e036c24286ab05c20bfc28fc5c323022da490582fb20ca147c23c42ff8c9a11143f992131b063fac3cf42e18d56036c30e844505fe482c17042ff888a19343f992131b063cc417f47f3891a3d8a3d5c7ab091a122c5d447ab96f612245bf46ab81b61114344c4850c3a18c43d386fb1fc630da33ec62d0b310d2e6e38dd10b4a36b2163c5b31a7d036e00784450c5a0b1c06d849924160d2c2e1847108f22da417d846d0a3f2804527434b8c3a0b8631882e10f4d0b8e44f84bf11450b8630988ab237e2a6206dc2c7001e036c22282e1156616bc3268b8f217a21aa170c2e10b86187422286310f621ca43d3870d0dd203ec67c8f2903b6293c8e28073009e24dc15485af069609ac19289c685c316bc30e84450c9a2a9471342c78c3a111431887a70df630dc07690fb001e0b1c4c7861d088a18c43d386fb186e03b48d281db19f23cd2163c61d01b6111431887a70df630dc076800f234a076c67c862d058e263c17182e10ca6013c1ccc5c50ce24012171c0db0c3a111431887a70df630dc07691a503b633e4163898f0cb21eb4343870d0c9a0b8c0278399220e22da1cccfe513e10b8e30e84450c621e9c37d8c3701da46940ed8cf9058e263c31685c5165e19c464542e19632130c59342c78c3a18c416087a50e0a0c94171400f8c3a111431887a90c9a184c1708d87001e0b1c64e88a70d02130455342c78c3a111431887a70df6193461b80ed0f3e356c589848b11ee13045e6400f888a036c1708d87090a187431887a50c9a184c2d8800f16aa0afc163847108f211b41cc832b1c7a147c26089d1141e250228fc61d0c621eb43438fe511090e6644c89bb14c90b861cc82e124161874235cc9723610e6617084990c3a036c22286310f4e1bec3d2864d0c5a184c2d885091ff62d541cc82bf08e211e423680fb11920cac71e82fb056a21a47a084c1054e2742195c0fb0632386c355909485c3187406d84450c621ec4394864d08d6408c71e851f05c20cac4ea90c11a050cae30e86310f621ca43d386fb186e23f448388e914750b8628f80db08d6408c222861d0c621e9438287ad0d0e1e0c3d3870d009e2ca46c18b130b9a26b427587f313aa27d416091a51c66)) (q (ReplayFast.packedGroup 6 0x38f44ef499f911e279450e84c71c7a193c519494d9442115c15281e31da1222e22b86350f4e1bec4a1894d1ad2222c1c1494d911e279450e84c71ad2421a32bc457088a184c79884551a360a944e5848d13a517865108457006a111424286350f4e1bec2f08e03128608be4a684850c6a1e9c37d89430f5a1a1c2f3822f0cae222e5be861d111508be2428383050634d4117812d188125365108a409287078c8478b7d050517862428455888a08464eb8f311a0a0e0a029c5b9152100d601a8a21124a115c6f0844500a6193c8fe8d69091a267a029c3831c7a254c246894c806b1114510848514aa115409684450c6a1eb434387a7124a115c6f0800f068e18b43098a5b0b3214e44a18c4705060e0c8d880350bc231042f380bf00a6268c3458d01217231ec1088ce494b7111449284571bc235c41c149439286341452d4a55924a295252dc91f10d63a7c49e4a5588ae378469a838294873b746e5822f1e8128ee33784ff226e053a510c00f0cde111475c90c9093206e421c8a2106be32b4305858d18aa14d478c8e030cce1c2414f913706d928a6152894a9443003c8648eb9087245ec2704a179126122c46c48db91b6122c47a4a0f8f521e9c3099115237e2e442458bce920f429c4838770930347a44c04a0d8c26429c3b849378b7216ec49b8a0c941328242468a8094132a742458a84940f1f148c34a018b5e363a460c8c1163927c62dd85b913e1279e4f391d6936b16bc4da47db80de01ac05387da921701bc485427184e22dca4ffc6b71b46088c6dc49e78552279a4fec813029127d62bd8a448bdf17bc83f456f808615ba4c4c98921b926ee1fc89ba93cf0a9450449dd92ce15ec59d44558c3611524e3c0ed10f126ee63b92091ced26b61548e1891172e3c7f484c31115262625e84c3131126962dd85b9144524962dd85b91249263e2d78d44931b440c5d24975a1aa1a02293c6150a4d20c6245848d106124fe2f5890092772d8c20e4937891a2872496d0331bfe065618681952065037e0cd80de922339c42114003800640a485f41af835e024c054905e88072ce45b6832515f50f262018bfe8407080c1e489111f69080e7ec82031f6124461e18fc4921746cc14049098cd61912483c4c1098a2eba480c6151cfd23f60fa8f9691e3463c5f848eb820e053a474c5cb1815100e5fa84cb17b90e1e2018386903f30145fc84cb17c101c6038806b2432207a469c65f11a6002a42cc06b00e2029c0578ac886970d2c42c46ad82fe41e435648cb81aa10e422d482380f243ca1eac8e910460f541e78ddc879b377c1e68ce9119523a64118fb507a237d2473c43708bd208e7d88df107a63f620b4c1691bfe45ec28148218a22419c364480788e220347f3453f900e14f429f8f80900f3c2429d8f148fe3005c1dd47c98f9232cc6ce82291da51f267808da71d79154e8c5855316791e5e411881f100e1fc43e4879710410d2e47382290695239e7918d151e8d234e212910c91a309b481e45538aa6000a467cb9323922e620d6c0bd0359232e1e68ce0919310e427f48bf9ef233246e448bd9f1e3e0c2d28f2e88eb183c23a48b580e2107a458c0d308b922be4068ce691272e9c26088e690f321e467c44af895e13f23d5c7ab111b130c7a447ab8cb21eac4268b8f09822eba43cc80d0b863ca4527804323c640ac04780ab0192344482242e385c6131c7cc47338e66131c25f888c8e67222c2608a1a8a47148c26384bf117d148e58d84c11179147e30d8fbd098212fc473427b84f62d4c26088ca873722ac2608aaa86f324242608be484c321e4260899e847b186c2448330841316e4572400f801e2c14104800f047a482c31684990a3e378c2228e5313f90826104800f16010826007844506f208243d3877504c233321bcce53088a003c1bc823d0932482c30986310f4a11e42388b550c1e11b419588c70586298a1bcc00f088a08f424c864d15fa389c30d82e514b508f61bc800f112608f41bc85230c9a111400786350f4e1bec32c861307361ccc456c8af098a12f445847f5901a33e483d80f701fa0dba399c0fb009e33e40ed8733097a297c41e8ac48e672974355c83d15850e6e40687a70df61ea4815881910e24254076851320f6076c16c8ffc847b0de400788930d560de4007864d088a18d43d387a50f522634027839b02a208f4456439b8cb212f457987f5185d08f638686fb116a29844f38ac71cc21ccc8b8823d01b20c1407a8329073522d64ee8a5c915b2b3c4ee8a548d570de4291800f088a1aac449c893115a22be45984c115e122b625e84c51162224e6c18ad48d57196445a88930c6a1ec43948659115a1aac57948ad8c3603ec75d8d0b15da076c26848938c6a1e9c3c38659159a2b3c262850919e648ac4564817854a09921bcc00f0a460de43268445102e2b543738f190f3d21c64648c92903303ec3a5d119198e3ca43a54379801e1934222881906f22be42d885e51c4d0de624483790b622bb240cc00f0c9a111457e83828a47003c1cc8522902f1114382c64d23dd148e222800f0a461c14571848915bd1c1632685b3127d148e222800f0a4619341c186350b6622bc3d78acb15c61dbc72345238c9a360c56a91ee87332b847ce4261a30a496a104c6310c362a34685400f8732003c30e8445157a18c41608ceb0f4e) (q (ReplayFast.packedGroup 6 0xc1728035090a409c50b851f049a18c201ac6130d02389c82385ed0c36267451884ab1545000e70184450c6a1e9c3d486fb000643fc1c1822f0932482c23c852308aa0b8a001c445006a000c0a185111c06194c16486c908da0d641c185350cc6199c0b4804f0f5505a624c847901f603f40b4827b0e66147c18882a720691156076869a86df02ac04c9182837716e451241438286360c0dd422f8c260e0c5978aa5045e43c44c441438c5a000c0dd836f0ce2050c2e283210b3214c20a1c36f000611140dd8faf0c621e9c0a190ff0c26380c1cccfd10ee1050e0a1804e86df482c0dd41438286221a178c8c90a050b963268dda849b184c3d48a0f222a236a0ddc4450c2606ec1728faf0c621e9c17883591c4e223412642f1800616b4701839906dd0b960dd8003088a3ebc31887ad0d0e1154172835f0c160d6462a8e2705e21cca172c1bb08aa11147d7848305ca193450b8e2689073ebc31887ad0f061e9c3098ddb0c9a46fc71388d911f613ac48c44558b5a0dbc38d835e86df16e42d782e59756122c5c241bb888a18d43d381bb05ca0dbc22a8f351419115600185ad1c060e6629a87db0c161454289845486df06ec22286350f5a1a1c7d785b906de19344c0838286df24a41ac8fe88377000c22286350f5a1a1c172835f0c163ebc1ac8c551c060cc40dd82f19fca09ea172c4450c6a1eb43c182e517922eb45e284eb170d0b9622286350f4e1eb434386130b720b948df919d12310b962dc8faf0c6a1e943a88bdf18262e8c17283a50be2120a172cd3f12350936483884c83771ccc51b87de82eb19345ef416f8b5e16e45d540f988ca4482061c6b713fe3662001c0c31b06000a075d20f08ed037630580f908ed000e06185e1018600d40b7833701ba111400185c51f5e03ac6d84003893a418c40d853501fa03dc30685ff0a2a144c1b79029000604240538d0681d743fc3098f3501d505be06185e101ba00d422282f3093a32b40b7829f246e05d479a854c82eb17141788c5482df0da438d847081d7380c3b840dd81860d7c3058c55092a19bc06e8c1d241a230c0dd40dd81860d7c30585350cce0e6401a40c38c5a1a2406e8209018619bc06e84851186002460e84fb0f66140a061c0dd090a00d40ba80c30cae05bc07d81b301d6362a061c0dd090a00d417980fb0366353c061812e82eb18b4344817484132ed41728b9882eb00d406e848502ea18b410490890cea1444165824d247d19d631684850b3232b2126c8310f2d08260b782f30ca60b24755887b0f961b220bac2f3111d0376316868901ba0824027831f01f606cc6a9817481bb09342888c55006a093406e8e03088a43fc48582098cea0822126c62d0d1200d41048675088a380c79a888b0d523aac126801f0206052233aceb9119643222a6c61321fe380c26642f18a9a0bc2104c8a5063e18b41048ccb0cc619d2452c8a50a22315445949378cde4942459c035114a111406e90ff1166380c485cf35070522ce01a862d1996199c1cc42cb85963c8206ec6290d523aac44880dc914b18b4452866319952296452831f041219d2452c62d0d120824447862d1c06082401a844510f63cd4445488f8372126475c90c9087228ea298c5310c0a19a2445d0ff1f5e0cc243dc317066e34ec1b485ff23f51f7e52583308d131714665439985e6314a172c48b17ad08261798035806a0b94104920b15d6014c222861307321dc471387a71e3244c434446578b8a194c32b42e5841200d402984451442013c43d8399070612141728a5f1b06295a3cfc4c309991a2656a86348caf1f7c80242098412288430e84450c2618c43d3898922c231b43b842118b5e0842117c657098612f450d4209888a08243448a21006a0824222879f045e44043efc7df110f315407c8c928f3f187431787a9129a184c701804f2142195c3cf8a1b097a30aa3cfc4c31855195e5199115143908be3028c54842316e458f4209888a18745108a99217608ba029c5af041100d601a800f0cae288401a82110bc22bac5be80531c063c6461542118c3a014c10884851442111431887a70df61e7c445861d0c621e9c37d908f1c061ccc51b8e268f3f18742228f31045f2af4682879e80a7084424280350bc2288422291e70c621e9c3d68687045e221c37d844500a6222e62a860b2251084601a800f0422195e18e85c518aa182c28985150cad1c163828abc910f253c436912512b1195e7e7890b08a908be49e8abd249e251a108c445144208bc30e862f0f4e014c37d8e030422250c3998a37070517862c68a94845f380c30986350f4e1bec2f0822f0cae250c4f48887224a278232bc9c5112e2d2c55e45e19242254c4368b4b12b1115624e91de845f1bec309822f128628f44479125143908be4528a91012b46fc55e40538c3a380c6f08c6d1c4d00d601a85c50c5a332a01aca21045e178414f84450c2600d424691fd11ba014c7e18ad280a7123446e91fd126e38f201aca2108ae00d411785e1012a0a7c222805308aa279457188b303c601e470444558c3a18c43d386fb211e41b44cf405380a647b452f422f888a28847018657006a115422b822f1115195e2228455006a28842dd8656929b187474e908e88ab288422a46578c6a41544a145e1806a288422285e11c06195c445894d133f267c24691fd11ba) (ReplayFast.packedGroup 6 0x7142d290650d5a095474845a38e8618142fe83f320761e6c2b281350e2a177c02dc3c30b46016c38c4857802e234c011821b0ca6215c0efd145227e02640ef800a90af18142fe80210e86345c2b2837d10ae002a469c6530d7a017c05580cf20d6234a4bac4450bcd25ce3128e5e92db196c77e8e268d6719b417a86b320a1190e312864292d714442c5862520d232ea35cc2a50d71251e22291a48d9f07ac36786eb208e1ddc25585f718491ae60f182650d7243c2459c8b3128d256630a8617150d25362db8826928f25cc1528a0288532a2c41e8b16862b07ec0fc802484670b4418a422d845a08cc6f3822b1b4508ce11982291e3908b67ac8db9045a3bea107c04b00d210a487c40058382088c002828d041d1f9633184248c1b18343f28a7903c6280a4a1c215051123c6812847687ff31841ff43cd91e22f6a099c3d502660f3249fc5b712e924be92b87a09253185c0f18cee924f161c2f3492383ce256a48cc33f001524460ed8c349217185c67749098a9e1e62483c1db11fb41ec00148db83b63c5c001427984f20ad2280c42f24621402465c8cb124e0a9c4b648cb855225aa464cc851d19231e3138908828746340a147cf8f9e0b6245cc5d309ae207c47e429380920a4a321c58b0c8522ce15482a7125514062218500914b452c633488f8a2a21ec1af488d84960b2a445c51501f621c2149c1c505263a421dac49b20a10e1e1da83868a2b171428a81f90a6921ee3058d511fcd13b632784ec90ef126472c443d887a462c20e484d8c4e1292424c4c117dd20d641a8515232520fe286835c906b364484a8cfa90631fd4001481b8c362a7a34dc5710d351f9e12d8f248fbf16ec41f90b48f9b36ac29747b39366165476a47ab856a25fc2cd8ed48f2f15ec4404791a28224ea252c66b09491df60f58e868e372af40f5871a8ed7244422b471b957a07c449746b7826e449a1b8c6630cce0dc2359c1131ad91a6e34d91e88d3b1da4211469b8f2213aa344c98d18291a0e60284c31795195e0a9880a8c7307c4075c61501d5183628d89228bff171c13c80da8aff1af420680cf084915363e6841e899f23448b644c99d0e2af222ac00f011315dc04440eb8d0231fc48040898622133c8da831103660224905831081130c445f68311063e18b428d80890a9a360c80a80eb0c02181c305860f016244fc2178bbc8113133c22a87a70eea0c442e8831f0992076c2a6808923c611dc8448221193d153607d831088ab18d4318861d08a913266668abd23361322267c4cf090a409c18844cf847a076c8cf84ce8a3f008c6b044cf847a076c26786348a0707fc11e445595f61224577443f893a48f471843118622003a122d1ad04890c462bb8310828b113c0a2849506be0aec281843f03da107a188c3110a9a18342d8864d178617fa188c3110a9a16c4326866f08aa3bd42bf85b10c9a17fc463851f0c3a3ef426088b88aff342c2bf445588aa18362a68d0b0b6219342bfc39b1c4d1536188854d0b8e246c2bf8333180616dc26286888aff41bc5a1857f180618c4262869a8aff3084341813717ed153628d8abd2046466c8cb892e88ab115477291a488ab466c4f6426184c213147dc43118a3615dc306831108aa0c4452c861d01b6076c31884cf8f4e1dd46668abc88ab15fc49e431181b6076c2de91390d3a16f406d81db06220b9206dc0030716036c5e0438b81b6000c359800301b61adc08085b917b6186c8618e2681b7036c2db854d1531036e06d84bf098e2412188c4c71155036e35b83110202115435b81010b7a0bf4309919b09a2146426781f307160d6471387b70c361df447d883517be2f4407780da88ab16f422a451f8c62142432b431186221adc0808639098e148c28f891b1d421daa188c6b7020216f453682e30621147e1c68f350586236428f91f7057518e62de9197020243fc31c43118ca20c4235bc23d001d133e30984cf0bd617a4598469b946a1e9a344ce5306b2389a28ccd9b0bd217cc67542cb8a320b2a33ad0171ab1113632e84d70a06113c856800b089a44da0b1c4c102c517c602091f88b9b185c6ba45318b5e1732015c3d3005514864249200899327dc2908a4889070a94762423d888a120c00185f1047a13242988995221e2f22298ce0d02a20d1c33a87e90fce26c42988489133914c626185310c6919d60f586750a12357a33acc0317be11845fb44c99782430c5fe8f33099108f62f88483000619d479a899518da26c4706823c8ceb000c33a91971c1a434a33acf351782430c5fe84c99c1a13222f8d20b0be1195e3d38c570f4917c62f8860d090518e67f88e268c1b16dc8cb899518da220c26385ff9b3631341c145f1800626e490580031782383486188771bd630aa11ec23d133915368cb8994899308f45ed448380062ae44a58a990afe120c2648ab3098605443ff8801068e35545518631091214c63d687af0d0e1dbc31c44c98906000c55c894b153219bc0db8abd1aaa15fc3b58c29071a1e9c545875b1546444c264910484e319bc645833704e21aa227dc23d1545120e54c88ab098e000c55c85bd129615fc22acd050623355471342e5909224fc713427ba4961aa2126c5770b0a24aa117c2a50bcd05a6090847880e324cc4dc8eb11295000e0a1912d028617840014035917e01c2001c4451c06)))) (q (q (ReplayFast.packedGroup 6 0x11e203dc0911ca206340c9807b1d3506b62048054834f02447288e7502ae368405b802f1e0e15047868f0f086a068627b845c833710d4017819b1b420f8c22d419b886a0244728802f017a066c34886cb034205440ac91431c25068621a802f08ba138c27881a903063c420cdc0bd012239440148435005e01541e0845a82fb326485486d681c311ec05ac1171e1d024605a810d01c23c24048810709fa066c82e409181c23c24783810d01f6336c21b809108e21804307846d108210bc59e8da1078200b4072409181c23c2421b8091076e0384784810d22b9024601780fb016a113c0488e130d221b2c27181071d3608041ad8e7482db00b44fd40e1816a04347838f0f078603ec271802f020e375c74d8e750212368401680bd00aa1a34348872f0d9632bc100840f01c105566d780b7048d03966d080591b5e1ff440a91091c2503860488e12816b3c3401780b51e0e038437a84591e2203940918c73119d03967888f091e1e0f0c23d8b8c81c33c1c0708f0b06ee02d401783c101f60244709803308220e4438e86951b5e04246d040e1816a00bc21a845c816b039405a80e11e1210dc600802f19b611c4300860b0c1e191491883bf167a1b9c7898d49003240bc1038f1121c604ae40f84550799038605a8c011e1e041c74d8f0707860dd41d580e11e22112481641278796047e2048dae816b103c05a40e5881e039405ac11f016a3a6a072c0fb0cc6103c0178cdb1e1e30047838de508e21804305860f01c20f0422480e507b60f6485f8da11a9200b4083902f040e3a6c78890e309ce27ec34686910e5e1d541cb8311092503967878c011e0e038422483c11e120dd40838e9b075640b478840e1961a3c241e18b8d08f63c440cd900e816b00bc0918da11e0e02f405a80e111ce31ca070c0bd016a00b402a868d0e5e32bc1c88f0906e62c3205ac02d07820f5c02a8cab1e1101fe2e78f1480f7422c73a402f9e1a02d406480cf1c263684013802f00aa31cc03d8f1501aa3bdc0678da10192384c01787bb0f6a009c05a805507822422017c07b1e2a033c6d080ab005e31cc78383d302563c4a017c07b1e2a034c74d802f03064524788402f8d221b2c34686990d160fec0678da101a63a6c0648e1301aa3bdc05a807f1ca20564017825d034e338c75b825506923bcc12881cd1e0a0bf435a86d51ce901fe06a8ef70192384c0678da10d1a1a64070807f081e035e055910c80ff1e3c03f825504b2035c75b40e18d1a1a640678da10192384c06a8ef71e16039478480e107b21ff4783841102fa0e4c03f825504b2146c75b8d0f1de5038678580e501c23c22072c0e51e1e1a2c39a807b1e2a45541d6847b0a72049c78840e19e16039434886cb0d1a1a640678da101a63a6c0648e1301aa3bdc070815509c606b4153817d1e0d03860708f0682ab3c3c03d8f150f3224245c685570c8e25f4244898281cb035477b80c91c26034c74d80cf1b4203940868e5081cb1a3434c8159005e0974671816d1d6d035e81e8ef280f701ec78780d7050d0386152817c81af034c74d81830192384c0678da1086602d406a8ef7052201ec7878f07008e323487582491e260f840708c7304fa2cf43b48f0b01ae095483240e19b5e368203dcf0701aa3bdc14880cf1b42011c0648e13004e018c0698e9b016a0f444fd868b00f63c4421981830e8101ee05a80d5019e032470980d31d363c1c6d0802707a227ec070868d0d323bdc0728e7502aa338c03d816d9de6095481e40e58d1a1a6434580d51dee033c6d080470192384c03180d31d3603941128f05229e354c0a88ce306163bca072c0a9014e10c42168f091e1610140b6903081c31a4c37b868d0d3243ac77b82911b42011c0728eb7005e0cbc12f8e5102a205541578e75034203846468c8908663c4213ec0631b42009c072827c850f3c442789030850b185433d417982f208ec70a4177a2b61be489182c3064247fc8f5823b053e0c246b78131033e05da122c325060905fe31f8f568297189c82c413583fe0ad476a40c18f263f92051c6250c81025e2d7835c801718142e2852f0ca6002c04b81f904a5025e30486050bfa181c14d400b8c0a445c33088190b8a002c04b8286801719842e28de50146002c142809b19ee1092005c819081e095488480c1026a1cf43a2901100161c540a586f10e2e1ce48a590d706ee0ff482d86ed0e8e169412240c19032095409a91090e7a1d14005814b0de21bcc36f8717229605fc060874321ae169421682930dd9028e2e28de5014604d405880a90e7a0c0c00541358c0e04d41f386bc8147198440c840f0b8a0a1404d842522960fcc3a287430d761e6c38a814b0de2012c2188033052e1e8c05186de869b16e42b44305869a03b48ad86f90df6448c3908c7506090d3604683210d4205e40cf834c8a6b0fe471d43c58f8a34a21abc0bd13dd0a6e29a865f0c21090e87b8455104d077e2d785b9170906be0d7814c828312c40a041bb8c621ea43098e2706ce06ea0e2c1c5129103fe07f8fe68103243404041c58102462448689d8810326dc8c48a4480b7005c46982430ca6077c8ab8857002e234c30285fd038a3374040903b0f36159409a8715078a016a0e2c01711a6455c37687430536012442b865300461bcc2d1800b0e2e0cfc1298357085a1bc437286df223e) (ReplayFast.packedGroup 6 0x1b4c3978dbd07820f646db91db1b7102e61e0810b016b14e40ff8ec71b6602f402b80290aa215547a38f3b086204e479c40a5833e12140ff82db0c3a0bec3188ec7025e1eb430680ed0d0e45e47f289d4813f02742cd88b3056a0f9479f8091090a05a204ec8b300e20ad47a282fb013a01c415a88b300fe07fc76a860d06a21c8c3d486310c361c943438fe51455027604e8f45022a370204ecf4503fe3b5405e82db05d60ba478182bd1e950246459807f00e2408c690407180fe39244bf810105f6093415a8577116634342bb81010b0a25542dd80910cb61c0c038409183fe3b1c6c188690982268203fc07f012227d44984091856a279c0ff81c50f563b1c17d807f1982439c048869f1c92196c7fb8c35008e1ca43778703047627741598d0304d60b64164832302b20c3418d87971225024604e857b0122360c44040918982269a03fc2b503fe279c0e287ab0f66439c724807f013e279c15a809114a2279c15a8ec705f6029453d875318f102964e184a31da6138c16d83c10a72029426084930eae421455487530d9e1b646418234814b02846c188a881431d4c060409f93ce07fc0e282b50f56439c7248091013b21246c1891281233304266407f856a07fc4f381c50f5633048738e4901221d3c03f8687148a08bc4db40919b06240a03fc2b503fe279c0e28cc121ce39243a7856b008e1a1c7f289d880f715ac264406d8b5e16ec51e40598b2a0fba023c97714f6383c5b84031803201ac03788c316821fe2017c2b706e100ae7dd8e4508223f52014cf0700da0f040488e5100f63684014804700623a6c0aa8f0b19b60ddc786843707b23c4c0158eb7005e1a346d7805901ca384c3fe8171035615bc27c86d0805f0244728807b1b4205547858377008e01b401483c11e1a0f64789802b1d6e00c474d802f0e5e42441c8840f0822384c753815102d6068436b406d80623a6c786807f00da080203fcf0d00fe3c1c03d8da100623a6c01783d1197a3c3a036cf0d008e01fc1db80170122394403d8da100623a6c0178cdb013a43d46d780bf1c263bdc03681aa813b0554785809d008e01fc1db80211e0e0ddc0188e9b0d161cac1fe8e75031605240da88ce813b3c34023802f013901fe02384371e1901ee0c6803102523a6a023c0311d36043c0188e9b1e12368402383cb02263c3a023c0911ca200a4786807b02a2011c0aa8f0b1e120dec02580311d3601a466d811f22aa027c709873f212205ac34a8e7500b243d406c80bf0cee03cc77b81dd03563adc021813e80f7011c0188e9b02aa3c2c784837b01223944017810f1b42044c0148f0f024e0f2c7099155013e1cec3978f070eaa44f420784911d4e0e2a023c0311d363c240238f0f08f63c448088f0c808f00c40898e9a80633c340cd818302aa3c2c0488e511e0e00dc018807b008e0f041f183d71b423c2405e805521d6083a036c41b195212ca023c0911ca23c1c01b819b02aa3c2c0238e7501b2054c258806d01e9011e03f807b022e138c01881551e16066c215818300d23684023835702a2375a03fc07b006205547858f0706ee02447288037033610ac0c18069005e115c22f840f086e3c2402580b921f21cc41c8811718e501ee7878f0702aa3c2c0488e51033601ec73a80a100d210ac0c18031034e368403f8dd71aa62e341e78f130636067c689817a8143055478580691e0e066c21581830062069c6d0837707820f6c1d58f08813b10dc60c407f8326336c23d86c51e1210dc58683bd06fe0b34366407b81b2054c25886d700db1abc0d84031833600bc018806d1b4201ec03f8c091e1101fe070819a80f70f6c1f18f0908f63c3a036c031013a3c1c0aa8f0b033610ac03d83c100fe3c2409c847b1e1e0f84112806d1e263bdc00c88530a7d01fe1e0802f086e0f64789801900da02ca03dc0911e0e066c03d8f0910be2c3203dc09d02aa3c2c21581390a72176403f406d82aa3c2c0c9916500f500c604e80911ca23c1c01b81551e1600c46d0806d01423c2463981ac814300bc21b8b0d077a2e3400e83d306063c4c782854f053a3c52036c0911ca23c1c01b81551e16066c21583c100aa1a2c34887350eaa029478483d71e1e139c247403182aa3c2c7838377033600c41e083db07c63c241d58f0e8063089477b8f070122394401880d91cea01b40c981891e122e341e180b48063089477b87671d6e028404e8f070336060c0aa8f0b0122394401781411de60a5414b81c31e0a3c5474a820700621b2c036806b09c637f40d44141844a3bdc783819b0122394403781411e2a0a74782819903123c24123817d0169091e0488e5102a205648d38e1282830554785819b0856024472888530062064c2718e7502a60502112c02f051e0a2c1488f051de63c5403782068337066c0c641a7808e0f4405e907502d9068606c8e748337066c78840b9817202f43f98e12833700bc78684390336117c2788f0c833700bc786843907c23c4c00c889482ab0634786885d034e384c0d08e9b012239440ac8f0d1e0e00dc0c6819b081e045c6d08c7302a9069e1128f0d03423a6c0cd818c8343063401781a71c263c3421a84190341069e0c68129034e0f043b48c72834f02440c68e51048e39d40ab81291b423c1c01b8155081e069a123d0d91e19089620c8f0c840313cc788418d8122)) (q (ReplayFast.packedGroup 6 0xbe405640df843e0eea038c5bb00e102fe1528822815b19b469740578526015c0ba84850526015c75c920b037219bc054819d20c602fc05682b7209502fe337831d184217fc1b640ad8526015c905848501be43248318c21015a05a407480fd17d243fc05f861b04121114238846d149e06ea06fc29300ae482c75c81b90cde0c5c19980df0226065c19c85ff2091037e149817500ad02b606f829300ae0c7413180ad02e9037e02b829301be480c0ba40df8526015c9058eb9219206e42428bf301be098c8a0866708e211e4305846d01fa293c61f80db0a5e07fa05fc10308aa0a4c2428057017e0c5c87f8209088a394c5ed828f02de389a081c0570526040c0baceb9199e432205fc057052602fc179883904c502fe14980571d72432421c81b90cde121405f8669199e11340ce805b21f902fe222848504120a4c02b8eb9219211540ba85ad0cbe0a740f685d5051e14b42958bf308e211e41318ccf08da41cc090917b227e35241f7405785260824242844500ae05d405f81ed03b60a3c0b78296851f2da490580bc817f02fc2d78dee817f08242428445051d015e10480bf06b2015a05fc48b001e0a4c242862d017e2e6c14ac1df16d248ba05fc0bf1a3220a44478e02817f3504238860f017e0a5214ece3d15d90a6e32e844d09fd02f660088790b8603f405e4293841212142228c4901da0a6c55e8519053a122430d829319d6076c15f82c303da2ce45fd8c01065616fc51e429d841203b422285190caa12142db8bd902de266c5b4815f14590a6e62480ed04121114326829b0b62389c28c8d5485370a6c3268c4901da082422285af1c4e146440d429b8c9a31240768209090a11140f681db052616bc14bc19b15450a4e244861b0f9e2aca148c46f08da0c540f6428f88f203b428c8aa284130a3c9058208851f0a44188851b04121214222862d0c260a3c30d848b0c621e9c3d287750526246c5aa8ccd057e076c06d88e5052b11c4303860108f2113c0a2847f1afe40ec63085f107d22c0c2ca429389822fdc26084450c3618c43d38775199a076c06d848508f2122c149814514222a0a149c4850c3611e422286310f4e11c423686130f4a2d5415f850906562aac8de8c5712c50a3e1488485088a0a3c284829309823ef460086310f4e1e9423884790c1e2a6c8cd8c57144e0cac5924293852222848de887485230824148829311ea23dc25f80bf11250a4e26384c1174e02fc5e642918412121430d829101b6076c23c80ed10e60b8c6b98c28852302fc64b428f91f213045e7428b8cb21342104c20917850a1e8ad8b388413360c104427d97860d6422290e905c23aa2138c4cb1209097662487c2849b33646e44249907a2ce20a9d12702a6456a123cabd088a3332120c2a91c1e16dc27285da847f185460f422f8cae109a112c1010c61083e2228630840f141c92e81eb0ada30ea016c5af0ae600b2100c5b70af20e34294418d831a1c2a0f7c6171b5230d432d829f03b61c4c712828083db460400141e58c4e410a0eec58b2085070e0ed80ed19f2000a052c61f0149070628b838682db0f440b641278c32049a0dbc80d119906d640688348363181c7a74169825a05a20d6c5bb06c506ae26189f28353145443841a7836e0cdc1388b73001224dc15b41a185e63e420cdc61312d906662d882fe831b162c4b590650b8a44420c5c8190005058600584d482bf185c1b381e31aed05767f5870480ef187c2ba8d5c80eb0fe42d9813702c20e8c8ad81810dfe1be43808785209a448c3608fef09720b7c0b285f508ce11a411f824100ee01d42d38433214505660c585bf03e20a9c135861702ba0b640ac815f21a1057638186fb0cb61c840ae8d02831707c42df86170dd61bbc35190470e4a0b641698d030be6056c32d4145889e12540a287e51f6607b42574189854a078c8a984aa830715cc7a2417d8b72249a0bcce5b0c7e39a20b8c1db106105ae6d9863f1b8105560f582a90472468436c40e581ca27aa0a0c5090a4d04fe207838a8147162c05141398b6e1854340412f8036004461e81fc824f187c5f0411f898e170434041138672329a088d185126a24840f8895481eb07a44dc8a4703c62ae2079c1c51dc103964918afe81c30bbc68440c796f230140d2891c8183464c40680dc817f21e42e1849901fa30045b480bd949e023c7338c1a8173111423040b5864202340bc91fe814b0ea42878546813f37441148f46813b446c6e8407f8b6e0f4429440718c2e1bf202bc445018d00b62e582a920310036016805700fe01c4006919b012216dc04e85eb0f2a149204ec5b70e11024615382a51271015e0ff807f00e200342db802d00ae467c4e482a90f56360c44289d109820b9202bc4d1123d00b60f4800d80fe01c40ff82b5116602742cd800d00ae00b40888e96805b01fc038809d0b360034459802c80af22cc0ff82b51d8e00b630683510e421c8c37d87a90c6217b430d8d5b01da0b5454f400d813a166c1e085950a720244459807100fe07fc15a809f014a02d417d80571b2600b44fd868b0d1a42e439782eb02160ba475a8e4b1d920a6410b800d23ba3b2a016c02d1d95015e02b81e5125607bc4a24057878202d429c80b905d60ba405f80bd13f6015c3468e4f0e5e3bfc1ec8ef923b63bea05fcd851b3e36d40e08299042e) (q (ReplayFast.packedGroup 6 0x483406880b28417163428888a5173908064f382791e723c8c79e8f471c3e10442d28bc6838f163428886291945065e288858d0a5e199c8bb86291a760bb465141918bc216340c88197038e10ec3f141c78a2216340c883ed0ac106462c68191032e1b9c2028f871f1a15642c686e70782144428d83d707b640746e78a9522ee3dd42858e2f072610443fe882b241a214a0cbc1910b1a1b9c28886290aba2e74202819707ae407454a91770012142c4488c5d1a3a29320cbc58d1f1906460c885c90a221634373805722ee380c67a41918b1a2e747c683d700ae3e420c4d1f514160aa4499417f83d626120b9c5d70ab505c67ba922d1efd05ae09288be82a3383c0f59060828721ec23840bf83c602fa08bc1b310f902d60bf8f5880ff3abc3554077816a1c7c75d4051935201dc5fc8051172619d45f88aab00fa2bdc16081eb0af632c45fb407d80ee2fe40288b9300fa0ed45b3407d955601f45fa807f17e2141c4d4857b0b6e3094154879480ff01dc5fc80510cea2e4a03ec051172601dc7fa8bf880ef2aac0288b9300ee03b46ad407780fa111416c87030f6201da03ec07d214a28e203ec07d0b0a26a203ec07d17e201445c988470a2a21ec718407d9b0214844d440779f7a18c2028c07f135201f45fc85890c6a1e9c3ba805117e22aac0f58ccd17ed01464d4807d17f2162403f86350f4e1bec028807703b63abc555407780fa20c45fc405180fa2fe41e0815100a216640a14051935201f45fc858900fe18d43d386fb1556076c41e8b3502a22fd457b811716ce0aa403089a900fa2fe42c4807f0c6a1eb436d8235041608e402887a70df620f430c87a50ea21e0c4218dbb1bda1a142fb85f903020cd48dc8bd10d4e01dc219904e82a32bdc29c807d17f205ac0a8883082d72d9c55589a9055201f45fc858900fe18d43d887290f5a1b6c3d386fb196e458c0c0817102ab08d441e81c705320cd4127821682a3076c4d4807d17f2162403f86350f4e1bec555883d166a045e91b86a9066e133a03ec49f022e26a40568b670552055457b81510cd6028c5f88aab00fa07ac3de8201166a3bd45d94151935202b45b3815515ee045c2c382a900fe0f045f58727120a0544555816b1a3e3d7c7ae858b0c76115c5f8875f00f905ae08b8beb1352161c0568b6700fe45cc912813b09ba35a47eb8fd90482162c5f84155935202b45b382a900fe0bdc0a8cf4102763e2209fc16b1b7d04a618d8dfa822f2f445fa869b17ed043e0019053115e23f203fc07f17f2122c5e8407f890a26a40878bf10b0202b45b3807f1555043e4d48485015a2d9c0878af717a2121c5f5866b01462fd40168bf6821f3fb45f5848717a101fe15481eb00fe055203ecaab05b601f424f82c1068e146c51c81f113520ad40ff857912de062403f8ed280fb11545fc40698b760694034403d84b2097c75f401386fa0e142b240118022033c7c640119eea00447ca80131efe045c1ba83c30756043c752401380be005c8058f8c80231af402f8013007a01f40088f8d18923e44094913b09e2382c0b9900d032e417a03ece5d1c5e05444de815703220524742401180be005c1348011076e3dfa008c05f002600446448e8480231af4717805f002a00447ba803d1cba3e3415c8ea504d2103406c8117090a0f0c8ac807d027e238a15cc129247d09a621c8f8c822f045c7c84225853a47520d6c57b173d01be03783028317189c84f416581da02d2034d1ab219d019e54b88a900f22762032c445206e0b8c382406394fa0ccc536406182ca1e9c15c886100ca111403087890f52058a030c64d00ca01841a3800f0c2601a403180670b5e21542d585eb0bee1fa411287a70f621ba437d8729035a1fec40082d5196e1dc4169815b03b6062c3e9420f8c9a2b5a030c06500c2083c032861b106d018640e806104d21e9c430831d00ca02243c3874900d2018c033864d0b5e16ac22285eb10aa0b74337884b070220bc40c921f0fa50b761758c4484d3019404487a705d221543c3806700d216bc2d5850500ca241c37d86e904d20b743f7426980c6019c13442e980ca02243d386fb0dd2018c0338805109e1fdc2dd8abd186e070c13442dd9d5e1fb2030c81d0f4e018415cc5b70f0e0b740328abd232e1f82030c7a710aa21843c3870d0df60194030806900ce16bc15c85ab10b617dc40087e91a8e12ac40887fb0ca60b24354824b05c321ec364416580ca11140b1c0570c6901960b1884b05d21f4c42284c100ca01a4031883708ca12ec3b186c3116e05920b1c2e90fa60b84032806900c6211440e81a502c6119441b42ef8c2a3532174c2e124160bbc02782ef00c6019c40e87fb10220ba440042ef9032212c417806500d2018c422883707020cb440542eb990e425c329825323a50316062921685d3351c38886a303590b9624b80ac85c30b3443242df893602b2166c49f01590afe28d862d00190af62df84550202466c55982bd097a2aaa15ecaab0c9e13ea15bcd370f3d0a1e1438ab2855f194c48c429da3520a2214bc2d9228d0a4e01282d1233105d60ba802484e3196c3d0870305860b644b381e313f108267d488190f7d06e68558be0833b072c8e84175839e07344fe904082df09c448741198762110c08c858f203d044e3b48b0d083d040e0f5856d0d2d03a65298a68815b) (ReplayFast.packedGroup 6 0x159c1058984817f077c4c282050ae62c540ae80bf0b8a06b20aec5c3035902fe50a815d15b22a2484786ff0d4605540568b83017e237c24b804e840b077c0aa856705f231920efc1df02d7170c33386630cbe31144c28155015a16b48fe8a8b14322e1c30b82a50f3e05aa0efc98502ba2e7c54590cd15b905764c281df0b8a25645cf866702aa171c631856705ea02b424286630b5a47f41028283170a05745ca428382aa318c2b386b3162e082e8728a8a840b0b940aa41df930a055435981a797462a2c58b86b9143105ae24b8b9882ab2e9430991fd088a055414c816b0ee238f43d38163160905ae5d2816b02aa069c5cf84990529069e8fe818188aa058c11f87a682ab2a2c5d28155051a2e7a0aac1df174a05ac5458659088a2e8c0d3800f169e0b6c0b187a70f5a1ec44c286fb0db61a1c39482a9196e458c2f1870f0302055446d8d16834f070c56e8163130a1e9c37d81a703b6078c00188191431069e0d3842883bf23940ccc4c100a105ae0ef820b02d6227440c8a7e82d706645cf820b03be2e94222816b1032000c102805703b607e481b887b1a8505ae5d2844503322e7c0ef88dd10f203b402b816b206d082e0cc8b9f03be2e9410581630f4e1ea437d82ab056e2374141887901da080416c42b78cb2184c02782b9101a0adc06e811f20f6470c59c42b98006470c58742b7901a037483d81db107a2c42155c1df24222aca105c199173e2e942228add1516070e8d281c322f1077e5d281df088a184c8fe922f0ee2082a0efc199173e2e9430991fd05320aac56d81630f4e1bec3b881df036e03b40b5829685572af422291fd1c7a46948bc925903bd0a66222861323fa16bc107820b9c4e1e9c30e816315b906665d291fd08aa058c3d3823f05322e94105845502c61e9c3c38775088a2e645d184c50332239214ccba508aa058c3d3851b0c2647f45c08398851b46f44c242839112284a100c1e3130903062cc80c0825f1dc432a864d025e2af203fc7a70df61ea43098201246601fa108d147107a084213cc64f094109a645488ff118909462a28f7881e707fc079424f8c9e45aa124c61322ce058a120c0070b3108e62dc8074846f451c73e8a0084033abc41e8ac082df05bc47d41c98df6194441e924c830f0924559416b83b61fd20aec2b70dc504f6160861d128e076c001844523ee33e2097c10100e9047e32785dc811f16ec0f18c34810711b436e407d82d620ea003c6290106023c12a827b0c5a01f42e1812f02c61e9c37d80070a2223f40ed82d901da21e403ec07d0106144447e81db011e0954003816302022fb43d686870b7601d446c8873054a249a047c0830ca6144431482c90c22023c40180b310f5023e28888fd03b6001c080808f023e482c701873300e9047e0478083000e144447e81db0202047c0278f34811f01f404186530a2218a4164861111fa170c047412f9916482c338408f88da194c3148a4f008607f410c836f17da023a08fce0300e902ce0fc888c8123002c2ea4083800e14440b187a70df623f40ed808301660b64076887902c61e9c37d81db107a04044f880908167001c0b187a70df6144447e81db107a020c0598101101a1f4440788090f8e015c16340b38a2223f40fc808303b6001c0b187a70df621ec08f864b0016058c3d386fb107a148c10881010335020e04183211032144447e800702c61e9c37d81db107a1eb434382110166222a08fc5110c52331430840b3825e0a7c4ba40838166203403e800702c61e9c37d851111fa076c059906504e6331482980251a7a08642e1862920ca293c0418511232611dc30383ff208a154c7d6843b21f6117a059c057000e058c3d386fb0a2223f40ed883d13e20a0c9058b2e80fb001c28881630f4e1bec08086e718b616b403e8d8311fa076c41e80918a4601d203ecc5b0cce144489888fd0166163431482c905ce208481f855d1b0644fc3e54007800e1b9c8988e0300ae040455e864d00fa273469f8d83110901f600381630202266403e82f3016501f655e864d0dce058c3d4861314e2047c6c1889a800f144447e81630f5a1a1c080800700fa04f404885111aa207e424c8806827b001c5518a8b153229f44a5848b0b7242f2048c9db0b7602442f3407d82c61ebc3b7800714122acc3d48613069e018c0ae85bb0122341410092110d01018e1278ab2800f0d1c28888fd03b6058c3d686870db61e9c3ad87a50202184c120866f04a217142ea81611a0a2af48a3800715461ffc4a58a8b00fa018c54c861b046e08e4298846507f23fbc14681c9055604f465a875b0e92406c20a818707120e3c0cb425184d2015c12842698a2223f412081db02c61e9c3748abd0736069c4a589db102e29b2128c1010e0909060b187af0ede2acc5048241069e093e55284e88483282455981630f5e1dbc1208819069e3fac274424194122acc0b187a70c26492411a917d0b761dc425e8fab128105765598a0902ba08d64e780b913a10576080881902b9085e0b187a70c261dc4327807c82c704040b1420b857a2862100c101091a348203ac19b0bd217cc88e406180c201d20e3c0610ed9065e03090a28323018433b40d180c219e2059c5e10a2216348bb819704a214bc33186430322040400c86e7038e086410583b3080a1564865820105da199c331836906d6))))) (q (q (q (ReplayFast.packedGroup 6 0x14e24e8d8300b600040ff84710c1e182c30386011ab603f4029805904320b2c1ff841f184e31c43ee87cb001a3aac8444059980242542f888b480a7000424e8d8300b6011c3318707001a26cc2ca82f301e6015c0d04047893a30046c18791149d000624e8d5b0b8e016400081091275000602c8053093a30042e38a4f010a01cc6f2923f1b06356c07b84710c1e0cac0a6805b01fa03b4224844f08320efc000804705e622e2000c2df0e0e08043328567187e00040ce8a0680030bdc2e984d700a2193c307860b2166052c0378c9f03b60004032826106962f9a000c0290ba626d41a58001182602741148e7b09623d0a032c07b121625141a58abc80b3014c24e8c010b8e293c04280731bca48fc6ad84710c1e0cac6c1805b0c16181c30080ed04320ffc859841d0892113c02c8ff5008f01443278e49131e240c13486810f72011c82386c102ce0a1a02cc2f3067623aa029c49d0b8e379491f8c011ab611c4307832b1b06016c30586070c0203b402886130c5a04040b180570f4e1ea437d805304320ffc20e844f050e118408f91470b5e456c59540539ab61274029812119e1014e6008058803b014c14a801d0ece00fc0a2800f03fa0c7461e803f1fce050c091847680a70a5400e8767007e01b400f81cd039e45a402f80a9001e05241a28115029d007600e806d028a014c02dcb690179014e0a2801d00da21e402985c30932016c031c69d086e18ca02dc145003a01b443c8053093247348078125052a076c0768e5312ae015c31787a70df60a5c04b815900c630c402d4063812e051400e806d10f204940298499239a403c0ac829503b603b4729895700ae18bc3d386fb052e018c696805a80c7403c0ac81db078e34ac02dc05102de3244260819a80a7025c822876900f900d622286350f4e1bec73e828f15d62df40298e26803b01b414a81db003a43ec076805700c900760078145088a0a540ed862d006a144c72986310f4e1ebc37d876f01f645dc2cc805b0a2645dc236801d0046115c04b84770286121409288bf0a96331403140fb806a419414a403588ae051422281af00da0a540ed80971ca618c43d387a90df603ec0fc803503760edc05781a88377135c02886131be63244757923315d100d607b909520520edc3eb803481f7111407d41af80da0a540a281fb008a111487d80fb80a23cd43278e53037501b60a2806d001e06cc07d85d1035101b6007831f00da0a5490581b301f6013c7e085ef04e606ba036c145052a076c04b920b10320744027806d1566469457d406d80da43fc24681df070501b611b848d00d90a560a280031e2e19f48c6428f8bda18741698a62828b003c044862d028a0a3c4bf8b0101ea46920a2c2950112025c0a2848d1602245430e84c5216d05160a2808917f90a560a291b5011218b426b83cd12fe115c2cd8fda828b482c337831d051e02242228b01058218748d28ceb03b603b40a280da851f022455c417d82fa025a146c8bf012d06b62b8809682ef07ac0d640639922018a03bc07702ed0a0e2df83f68503131c11cc445047108fe24c828e841707c43c54205888a07b472a8cf883cb02cc17041dd863231120c6c1eb234105fe3fa80da82b33dcc6e683c71ef905560fd81f90b8a30846168876828b3fcc8a64129828a0aea05fc5cb181d02864748c06812f025c5d0817f014205540c68155151605fc4c281290cd602848fe8b9f15ba125c0568b4f1e3e489c05f836111ca056450c417f82fe04a4426815482ff025c5d0815505ea2614545817f173e2d3c0f581dd0ace16dc15491a118f107760aa81e5025105fe0aa81290c4e0772094ca8b012e04a40aa817f059a2d32094c12902aa081432e8706840b04a40aa820518c6082a102c205041705fc5a74205973205544c28567040a2e7c09480a123fa19b435990031c1e131445d90e511c108160aa8205025105fe04b8ba1025205540bf82058b16080624f818a82ff05fc4c28b9f035b16dc15491a10af631e20bfc0a102aa076c385817e80ef03b403b41a781da1d2a094c155059a04a45a74185834e32da094ca8b15ba0b045cc91fd030a23940d681291dd6077e25e805082532e64545818511ca06b4094817f82fe2e7a094cadd05822e6409480a102aa47f4385858b0a22076c77584c323262e1a0d6c5b9245e20645c34185830a16bc5d141858c2e47f48d58721240a2612094cba1012f2a2c5d185af012e2b7409491fd09a61e0c73b8984812f2e8c2868185025214e4050815523fa2a2c30b89851a2e15cc2d7820f012e196c3c9823b0e06178c14f82a9169e0c74359828103b610a20d3c23f0e4106160c28a19054e0d1c094853923fa174c68b89850ae61f7c15a8d24830b2d3c16681548253014426084bd11ca482c5cc40bf8ca604a2050ca8b017e2d3c333865f01422e7c3318c45143208040c280a1173e170c5c386171d5e411c9198050830b199c32f80a1173e198c6228a19054e170c5c38ba30c2e16b48fe8add130a078c0d38483059208142fc8051097e3fe4254890b030a0aca050c1ad143202fc5a781df0141081615186670b5a19fc16983230dfe438418641df8af626120d6c5c723fa2e1c4c28e0f02d712fc02840bf817e2e8a0aec57b21c902fe0aa82f90cc6055405f8b9f0c862e840b58573130902fe05f8155082e) (ReplayFast.packedGroup 6 0x2d2c90f87a70c3a058c4ae40899382022400e81630f5a1a1c02c80c100f6025c1b289be8113270422280870c26000402b86350f4e2654261820e80b303044a58059003a058c3d386fb011a25a202cc089129601640438001088a000c31a81db0f4e1ebc81b86fb0eb61dbc028883d10de08bc4b040899296016404384e3090a1234244809703da000422281db1bc201d400085b9130d01666c180590006076c4a58087003a058c3d386fb107a257c261823880b318b40008058810f021c060808900db0004316806c8113029404381630f4e184c04480951279022604480db03b6030404381630f4e1bec3d4861305a60b642f980ed0802262c3ec914d09320a440288925049d02960448882811b20f40ed82050005021e0438089a41626c2043c087001e252c05280890002023411e4089812e0a542c18088810f003c04380c10122055411e40c1808e26e2052c0e9028902360ed808d027a0a04436408d927a04f44a74087808e2acc04389aa8113076c8d2895c810f04f44a940478c26011c22a81630f5247c40284047810e02240b187a70eea15dc023823d03b633345e4408788aa021c0238bc8810f011c54c8509010e011c59181630f4e1e94023902118ad021e0758047001e058c04685770f4e1dd466681db18fa021c3d687830f4a014401c85090c9a15dc0238613175a20b454c8f77178a11940f085fb09d6172c16280a5038d021e06d800f10060b2432986290182021c5ac40c191e21842043c88d01b6200c0b187b10e520c6407f8fe7010e05ec0cf8cb713290236023800f02c61e9c55e818d1321011e07580470632194c00085c708aa0304083808d0221030607c845502c61e9c07580c123d6076c0d38562818303ac023831908aa200c07c81630f4e171c06081db0ac603b47948477149e11bc0458174818303ac2e380470ca60c6422a82c910060004080851b0c5a0a24352808b04963f9c07e84710246425404b86cd024a10f406041118b8e0b2418c8653020e09bc18981950f9624b423b41078846109421a8e7909ea471a060c59302e1011e02390ff0301011e07c845502c61e9c37d8107107a07ac38680eb008e01443d284c10222030422a81630f4e03e438686fb01d6011c47d411180a21304284887e820f03e408881eb01d611540b187a7020e43fc09589650b6204a2095c051098221ba094c24908a9044622a810101f2015c87f828b1b49041e2e3808d020e3ca45274107811a0c842e380ed0ac6076c6fc8023149d03f66f291e281f72c243ed40f988aa058c3d38775048e076c3c38abd0b6203ac2848bd50c2616c4455824f00a103ae15f808902c61e9c3ba810101d607a466640eb857e0224179871b057e022428d862d020207fc770859b01d3000428140e5854244ca060c61b01f102f688a8050817306cc83c887c810b185c3db408180a20f340fb407d8b8a0c6416481f904963a243548a0680f7200c164865303c901be41d83eb012d01b612081b480b3007400380c0808f20f48ad81db02c900be0608001800200bc24d8c810c024704335909b089500060178c5f005e126c0568c8108da183c23191c10cea000407e80591a623b64036832b236e306c2d0804680db01ec028864f01da48e40368c91079a0f2430b82850a0e24fc77181eb12b901b603d84d700a201bc03e822100d901f619f84d700fa32947b4407d867e3da476f81eb104d01ee028864f115a12f47f5857d04c217341bc406f83b60cfc327806f1ed22534485406f9a4601b619f8f691d0600a446b8ca5026e03a202cc02f02164702029c90b21020442017c0591b06014c0288001093a356c23880ed08c600bc2d685c30b8e01b44818e490c9e1ee43db865b0d021d84891870300de01f403d82d901ca07c428e9093145d01ee075863900f603943118a2e80fb2acc4548a6b22562a8203dc7b701d618e40728a4d05822d52037cc0d156e244c59d923b148901b6028864f00d900be6ad80ed00b2014c000802f00f601bc82b85e5088a33aa037c07b0002016401784551b06356c07e806f18360fcc029849d08e2118c0768051097a01f409584b50eba411c730407d805e014425e807b1ab601bc076864f000211140e180b913c6057c4a8407b805e356c02c8ab31b063fac30980fd00de306c1f9849d08e2118c0288c91200216ec11a402f957e00bc6c180591206356c07e806f18360fcc24e847108c603b4028808100f6358c25a407b80b2207a017cd83005d01be6f2843f0a2a127423884631ab603b402c8d8300a60144327800100de11547298057088a15f4580833119aa451a037ce4900a2193c0dc8903182e263c60885091ffe019655f82c3168901666c184950576113c02c80650a2a04a2032c053089e000429b833f05f6090c7b240539b06014c24a82bb025235fc5b085f080a70144327800100a616b42e1806500db115402b84450afa0e0a032c9030002014c2e185ad00a2193c24e84711c92118c3408c11157e2f8460b8b070a12424a029c0510c9e37940298903103e00bc24e8d5b01fa10fc2388b6108c6306c1f984b50ec2439c72487b880a7000472984550c263794028864f00ae111431787a9005e15f46ad843f16c2408c340402f893a016a000c49d1ab603f46008d8300b60004029845117d239e45278c270e0e00341798107005d)) (q (ReplayFast.packedGroup 6 0x4cc2d784d30ef205d4354823b01fa07f46c6862903ca000a0bac61700da038c02b817503da44b400141ed80da038c0998e0f01f905d602c820f0efe07b40b3407d80fa01b409cc133000604e43bb80590a1200d461280fc80fb00d402c85af026601b405080eb02521714071861709a605d432d8785059201f403d887b02ce31bc11d82311c5602fa0bac06d006a185c0718057058204cc340847d03b601440ba850518a904e6071813880ff420403f420b8582015a0a0c059026605020abce2d1d02055c72d4195803e0b3c82081cd032a052203cc07918d100f666f87d5038600f2104c90b1cde12b4767420782ca25fc2cd8ee0840b185c26187a101da09720fec16703fa0162101cc4b01f902ee04a81070176074461a4201821e025408386b9017507f60a1883e83f7193c30b865b096e09e20fcc4bf01d107d602b820701f907c627f82f109c10686905804e833f069c1cf404f80da013a0bac64f02e202bc3ac406da41601b407480bf0026000c0608d8302e901b680691b50ce1004e02c864d00a2206403680e9097e00d430b87b90ec2004c0988fef015f1194060401380da014440c8059002603a425f864d006a185c32d872901d603f465b819f22c60c8c88a90471936362c7d080568027014490584d72416016440c81a103ca02bc8988457039e03a41fc8fcd081607c4011821b002507c6220910c815f482c40c81670286174c6c180ae83cb1aa403d83c48343180480a40af88ae14e42cc81ad1fbd019e0ac80e300cd024608181e50b8a136405781030b8a0244886920b219207c492281e507ca06847498c2083e3079408185c5063a228c44740af815e040c44781e582ce16640d681030b8a050c2e98d7b1841040e08185951366079426d81430ba635ea081c003027a03f40b388b7020600d20f2c167000622dc0f241ed9cee03f20f2c0350416011a033c90b00cd01e607480a100f2011a0e8c00303d600d20e7c0bf09960302080c4bd097e04020e4c3c1072901561e0805482470f040914097873a025a0e3c3a1012d07161e3809683870f2c04b41bb87a2025a0dcc3d3012d06ce1e18096835f0f3c04b41a9874a025a0d3c487012d02ce2c3809680fb02cc03e40e181c208820d0c5150439067625e84ec81ff06740ef80fe833b482c071417f898603fa071c199014100f60bf803d1c2e095c710403d807a1f9a005cf170a222034005831501c606da0cdc579012d06361c68096830f0fa4101809683030f5404b408787de021a0bfcebf1c0e0964766417b8002025203bc5b100ee02fc0ed81df186905d602c8097071a3254028400380063042032c00300c903ce00180f280cf000c0334171800606e20b7c00304e100c60018030818f000c0634167800630520b2c0030389058e001868882bf000c3414159800626920aac00321cd053e00191ce829b000c4f3414b80062e5a0a2c00322fd050e00181f4827b000c5df41338006420a097c0030f7d04ae001898e8253000c43341258006218a091c0030925047e0018aa08223000c573410f8006288a083c003152d04060018bb881ff000c4d740fd8006270a07cc003147d03ae0018b7881d3000c5e540db80062d12060c00317c102fe0018c048177000c59040b980062352052c00312cd0286001891c812b000c4c9408d800628ba044c00313b1020600188a880ff000c4ad407580063ea2036c003041101660018c1680af000c58340478006294201ac003157d00be05f80a0803b0aa4568400f8d7a1d9c1124007854a0aa45024003808e000c00380510006011c007810f03b6020400e862d005e058c3d386fb030e1ea43098211023d007600780590005003e007835901022f0c00181630f4e1bec023844502fe015c1c181db0039003e0019237001d007604689c7052d000e0078081008e1114316801d0002000c0ed808900ea01b402b862b1eb61e9c37d8035017233145f9851501ba21ec3084075808e007400080030112076c040844500ea013c02b863500fe01b203ac0891e32011c00e80010006076c0408f351c0601d2044c047003a020422291310b1a015c044827d09ae12747f040899b060072036c4451eb61eb43438abd00da47a45494075888a389c03a8d0480db431c7954059801e0204023804f0d520cdc40c916d04da000a007c62d0102003c02386710112016404a806d0b8a000c0ed81630f4e184c0e4812f06c2230204ac5c50c5a19c400781630f4e1bec3d486131032014400181db1916047c0c3405980b216bc5bb4059810216bc601800f02c61ec43948059196e022404a81a5215d02562dc85af10322f22046c00303b60842044c18905ae0234007408181020222046c1630f5a1a1c4ba4089808e000c0ed805900a20d64044920b11e602542dc808d1866298a046c5b9011902565748bc90c3a310a044c04700a2000c0ed805902c61e9c3c380070112025455e90991575025602885b906b212fc046c445033502260b187a70f0e1bec5e48a99178a20f43878c6f16460aa411d86a916b1021e09980968103011c000806d0039011e0408057008e2f6c30d846b181d020602c8047181e482c0438145160202ec3d3875b0002011c0408bc0810f011c9058bfd00a212f460785af042d02060408bda80b3022404384e300b2013c222861318da270449988830b6a) (q (ReplayFast.packedGroup 6 0x196c3dc87290e061d3405091af024a03a406d818d186a012c07281a303c207cc194805107ea1052006c139006a482c02081a1029e000c06d8065017e016403b800d008d00ce0198035000601640ae80fc806700cc0d080da80670024005807d029e00cc0718003027a00d405280030c2a053c34090470405012e32d87130d02411c0a98916808300240754039858624ba019c00b006600044bf4033806600e4004807d029e171c0718003006a012c02080508097038c00480b9028a16dc0f740418d6e448c1424039801201f40a7800101c6012c01a803301d6030405081c7012e0c9c19480030b6e0bbc2b587290e0607840f981a3235e065a019c00900fa036a006c1df0505002e006800980a200cc00580092416038c02c80350cde22dc09280a101fa036c0ae80610006058407440338016002402c8035116e194c2ea80030a1239cc07e4009808e00e4004800b006618a413d80e30c9e22dc01a8617025e05ba019c035025e038c327800b116e00ca01cd20b001500ce494807e8017030401c803300a2073c005814f006a02fc30b81a7097a067c3e18131026e04bc08b80a08073002c06d403380020144005807500b204040e7814f006a185c3db80e9209a0fe480d80c08017002c0048317006600d401c804100a204cc02c8617009e038c0b8806b1e2e000c0958509041602bc7ff406b839e04cc02c8001009e038c0ed819500ce000c09581411d0e06bc3e1814a80cf00042e3842110f201ec041909480830104600810d1e51015e2d7890a80830fcc004804f006600e400085c70842016407183170ca6010468880571e2e000c1d3823b1e4e0d4c3524057809e06548148fe701ee11da020c5c70116393201cc0750266016401a8617009e038c3db904d018203a402881cf03ed00ce02780e3001600d4023805701fa04cc03840178c2e00d2005c0090c52002c036827a8017002c00b85c5006a170c02c808f040200cc2618ab316721ae407c4017801600e400085c703fe005a01cc15f01fa00d4001814f1c1d00ce0bf8094802f0bcc103400b80a20bcc0058017027a073c26b8101006602ec02c83f9215a3e1200bc00918b6005c6654033839e00c626b8f8a802f002c0048c5b08ae005c20682f320623e2c0e78050802f002c0048c5b0a2214bc179845700120a343b4854f00b222f407491a32431002e00486290002005c78b807b0afe0bcc1468031001640ac23681c104a60ac422f403185e600041469203201e01440e78f7d1ee607146e6402b9b963dc40e28f7a802f00042cd897f002e0bcc0794017806a00048da80e312fe000c02c877d01f9002601580090206024400b80010bb2050c01980310056040c0048091002e000485680828063040c0048091002e1714018911107ba3002018c0090206024400b81430ba600e2015c5d3001202440a18051039e135c7ee40178b8a059c2cc81ad0f9a06d40aa40098206002400b8567003200ac24a82bb06be13642368667010e0484131402b802e040c0a185d300e62ac200bc1430ba600ac00481030062019c00b80010cde125415d80410189005e00080330002005c04180d70125019e035800900020f641ee80790066008c00b8e58806300ac004800100ce00c41ec83dd00f23004019407986be48d41d740678012000408181db20ca14b402c813300e622dc1af811b0666150c300860f00a2080403390c9119214d2039d065001200e6000803380a2016420581cf09ae3f4c1fc80e88063011c0b3810300b21434004800102b2049c01885a90f121e1c3c087930a9200cc2f1805902ce0024000815904be02346698ee7082620fa019c059000205642d4878d0dde31ac70882671c52088c07f835c8063146c0188e111c6a38dc01c825706ea0724714872d241a307439a84e11c86326424e8e408063146c12d82591dce3ba476b803306ea483460e81c90e5a1cd424e8eed19321384777402b801200040ac810302ce04cc2e981431af201cc01580310a6603740718b3e80570164286800120ca01e47b08c1d0ade2344203802b020e05ec08782010c421aa40884079800201e4203808d0056142c7ef408d800205ec152810e80f3000405580b1207a3cdc03c850b21b600ac7228259021d01e624e818680e7050c2e98ced20ca0efc21b8fde8013040c0b38599035a00242e981431de201cc6d5853280e7059c0d6859901fa3f2c0d4811f03c60232004c167035a16640819065077606d40b180fd001206a4039811e801322dc7328f7f20e604841168009219101ce83283bb020616640b381ad036a03f40b188b703b6011c0ac82a505b21bfc351826b00e6353c03c806682c7059c0d6859902ab115c0b18fc48207165408189b302ce000c2838155006a03f461281d10b6e1dec381883d01b601b40fa41558006141c0b281ff02aa00d4668852512021dec0718703009e0194169411b892a0004303829b08e6102c08d907c811f011c07e808f01b5068e15681a306a1079603e800c82eb12fc194830102e9067689a91e882eb0fd425d40e7833a0142052ce0f014901ee3b4841d00c7018c22b406d8d6601b435980e700f604ac0d080350d523aac09880e30ca6076c13a8c2100a2073c0fd40e78d661aa4125833706320bcc3e290e300da234479688eb1e52039a036c03500da01f430b80e300b2) (ReplayFast.packedGroup 6 0x164428f802508f63de41ef83bf244a1f0479f8fc900b100965ee80251e7e013c8f040258006013c002800f1f1a164428f87650f8248947c78029077e0942007c003000a159c6ca86c50017000c00284a71db2002c7c6818b001e348c01480251e7e08ac02c40258006013c0028ed9094e002c0c5800f1a4600a432386031f1a0ad43b2826d22e63e3c18983410a7a20cc7b2400f80060014253800b03163e3476c8edb00b2089c02b400b800600142c8800f1db603d4027800f1db6016400580290446093410a8f3e8017000c0078005094e3b6400580210cca191431382208017000c0078edb000a16442538ed90cc6171c32285d30c4e3e3c01781eb00a2002c55e4021809e281a007c003000a1644584851f1a4e07fc0078293004a06fc0e681cb1e5e009c0108058804f013c00180050b222c24693851f001e00940e580290092073479781bf03fe0a4c12a84a71f123a041ef8f6f1ef20dd4019802701a2064437087370f3a32647b2910b1f15009e01b802680670364013c1091cb500860278255000a3a046e48fc91e7e45cc13b83411c5a3d9405b80270f3a487402a400f800600142538f891d02017402180451b923dbc71681571cb602dc2a040058006127c001804f000a18944b986450cc6199401086bd001e250c001804f000a25cc01086250c8a198c332800f1db612947c482b51eda00cc79f400f801e07fa010c0211f1100167c48005004301d46e4400580ee017c01480791db6001416d83bd077602c4010810480f301dc1de80ab0819017e00186c70316037a002c6bd1c5a34cc69a805f019a323c79f8f8f0bbe001202fc0770fe2017a03bcf791f1206cc7b7407583763dba032c05900ca005c22b84d700e901960278017034e2d7c5518bad0c2e130c1ac806480eb013c02c8d691ace3f5c02884cb097a2d7c0328bac80e711c4034c49f00050166001805918be220a02cc04f00e624cc4a5861712f201644d880510c9e01a2039c9c10b5e31b44ce894b0c2e01644d88073132a06ac3b08c4f00a101ce027899d1296185c02c89b112f2000440c81a70ad2220a038c04f03fe03d40c482b51981018602781ff01ea062415a8ed280b301c44dc8061132a16f402c894a80e3000c33a80030cd601ac05189bf035a267430f81a91382084c286819c80d7125c0014061847e26e4000819b009e000c4a58fed12ba19ac4bc89c1187207a477a896921f609140768883186e066438180510c9e0bba02cc0030cd61c1c4ae88b70c2e30dc82380bc802f000c62f8016805b317c0014017809e000c5b68ab317ae127c01680590e4a26c41549163002e162c5ff919103520184001804f093e04ec23c810b1e750186001804f1ef2355c7aa863b05ee0ad40ee8402802f013c4d880b316da185c0da80171e6a2eec6b8806080b3013c5b68ab3121e2ff44d887250dfe054465b81eb02b60b62016c059005a26c202cc9b100061a1c24f82a902fa016c5dd402d81660aa43438d7d0bcd00360278a7d000600b402c849f1546252c00680b3156619ac0518ab90c2a16dc0cc8d051a950166001804f0cea114c5598a7d1296016455c402d809e000c53e8aa300d62ae433a802d156613140d281a709de1dcc3948cb7129500b6001804f157600b453e406b8006013c55d8a7d00d60694559802d9fda298c4a5802d157901b62e58abc80d7013c53e80510c9e13040c2894a80cf000c24f90fb023a0022006c2a90019019605980618b72352a02cc5b70af626b202bc2210051013e166800280971a3c22b4047808e012c6ea81bb1f45012e0d981c51bb1011e7cf8dd303863e6a020cdb303763ce201cc2b503123b5201ac11d08ea000c05681bd116242fc0374033834e232a00bc0030cea115a009c1210301002e5318abb129626ec54c4009800619ac7d3917b03e1000e00b80bf0006004c071800b001201f405080db006a12645b480e90b720024005807d029e185c01c846300a2490c02c40138016000c009881901d204a406d816b0006002c2dc80351222221a00bc00b0006005c009881901d2030401a814f00ca16e402884cb0409005e00580030012005c00080e90a2a01f40758129014200d443d814f0c2e11c4242834c802f038c27180030016005c074880d205606dc43d80ed08e212143fa81db00b2193403383f300a22d2402b811e802f0024005807d01d60304050814f034e00d430b834c801b069c393400b808201440978017001a011c15380330016193c00180e9034202844bd8ec4806700340fc8035008e193c30b89970e9d0036005864f00120684071800d011200cc2698687029a179a006c00b001a265c019c0010006159c0d6919502cd003639281a101c6000c327874f0c2e020468181a5047e2aca005c00b01b6038c25f8003008e00d4074925503b620f437f86a3054e099402c400b811e00d2001c00d0006185400480c101d216f4019800b017e031c073400b8066028400480e30006003407485bd024a010430a800b008e01f40a780db006a01943db87710f4230d401c804b01e203bc826872103c2118c0288327034605d41aa400b84aa002a019cd830006066c0308035009e01440e7800d0202193c0198003025602149118751018202fc0d3848080c30034001818d01d1013e00481e5006a482c0a7800d027a0104001861501c6)))) (q (q (ReplayFast.packedGroup 6 0x3d401c80b300b10036016800f003601542b39023000a004400080691802009c23c805101da04847d9864f097a014c089800d110a28a4001401b80d2016a007c00f0016006a007c00f005a015450f807109c601a400e8fe30055007600281ff004e01d40068897110a28a4798889910d232fc803400f805a0154007801d001607fc50f802101da00bc015800d10d6221451488a7005221a465f857b1c3900be00e800b00e100ae00284e3004e014c04a88ed02ee3782014c00d113d00860348478803b003c00dc4e300d20192007c005004e1b140028011000201a401684e3004e11c423c860f01da3ecc00791cd0ed6199c04b4011800201a400d400580d20012003c6650cc631ec83480e6800b008400280790112015c01b807f000d001602c8011006600741548f4100523cec0208851000900a60d98f38803b00740088abb00660164024817718150076008803315760164045800702ee002c6054011803a004411087c100f6031c02180d91d8e03d40248006803b0164014820d0056010c03d801d030500ae015802f07ca0012017c0590052083400380c715de00740d491911e7500ae2e980590b3e1ff4014820d005600bc02083d9000900be02c801d00f6031c01b8663000a0f64025402b8052027c04e8545194100463e282210f8201ec3398036800f001c22b8004800f00ac35e80070076004401784df000900ee3b4854c805f1af40d980051ee63ce4067847b08be037c21a809a802300ac42c80071ed606bc0028011187e005491f401b814e006c91f402b80560014003918b009d00ae03c80370cc600ac03180048057013c003c00700f2022401b80570cc600148ba80630055001e0038021811e0012003c02f00b23d040038021007600f42cf80cf1f1100ee3e2803b009a1afa01dc7c1148500862e98059007e00ec5968a431f22348c024807b006e198c010403b805e00fc3e280591e82001c026827f0ce600ec02f8084807f3d0402c80290b3e4544115803f1f22017e61f8f88807b167c2069150805f174c0378f7b23e63e4c0368f9100be0084331803700f60882010c06100b21f147c98d39004200dc300860300f603846918f6723ca00bc76e81eb0079017e02481a900bd008633280610f820082037cf9300da3e44049807b006e198c3328091077a0efc03780490a3e008403040939f2601b47c8822100de024621b8f8880df0ef41df804907be147c876821280db159c021807b00da174c7c9853b0a7a3dec014821f077d01b60688f410bbe174c7c9404b886e1674025406780fe13fa02fc5cb17bd013e0278dc503763daa027c1b30386370a01ed0c500bd006e00d80cf009e11e2001c0f701f201b4001401b803602a400f80e30209006e06580a9007a019c00d85970156170c01183b900de3444025406d838a02d2033c0230156006c1dc845700dd00f603f81f08037006c0ea8092803701b403385c701a601740ff806d00ce171c048908901a6029404c801b003e005455782cb03b2155403780c9007a02bc023409180da0264333801b003e005455780ab00460b4418681d30121019e03c806d0cc600dc077806f00ce115a04cc0a300f201b401180150cbe006c00f8aaf01560b4430883b7014202ac2eb8fac80db01b410c8093804602ac00d801f002a2abc048c099012501b60558023076e032c05580a9003e01bc06a80c901220a7433283210632051c036804700a202fc05d81f109c203c471f81a70181024603780c901aa03cc069805d0142011c04880cd017202bc0f3803d03fe030c3e481c30366365a01ecc7b20d200f2048c0a10036007c00a8aaf0152008c04c809118f608cc61187ca81f306cc0dd8db881ef36dc7a681c31ea101d6006807481e7006c00f8015155e01e40558023014243f40eb85d70125034e03c801b003e005455780ab00460edc0b940cb804602ac1db80d3019601ba078c4cb002d03be05586b081d701fc67f40259eda03a4012401380260012007c00f02160012027c12100090076027801c81d3013c4b84039809e00e2073c04f230d039602780fa800f013c0034003827e000a071c18b0005037e02788ca816b02d400140dd8232000a06dc04f055d0366027818881af013c09a40d1809e4892066c04f1949031e4638002818b013c18340c1809e100a05fc04f0fd502f667e80028177013c46b40b9809e209a057c04f104902b68218002814b013c8af40a3809e063a050c04f0685025e027830e812b013c7a94093888e000a048ce6d0005023e027813a811b1f74001408ba072000a044d01d0005021632480028107190400140818c76000a03fc66b000501f631b800280f7189c00140798c4a000a03bc49b000501d6027889a80db013c19e405f809e29f202ec58b0005015e2c7800280ab013c15a40498b22000a022c63f0005010e3238002806f19140014033809e2dd2018c63d0005009e17b8002804b013c15a81ff1da1003e00191c1000600140078e6b02f2398c0dd81151b11003e0028e63037206bc6c4812d1cd1002e33a8002800b000c002800f0b22163c0058edb00b200947c7802703d600ba013c003004a3e3c002800f0b1e01b455d402580060014007858f0ba5003e0078f8c8017000c0028ed9000600140078f8d0b22349c00581931e3600c4001804f000a129c7c4800f1f1a) (ReplayFast.packedGroup 4 0x1dc0024001800200440348007002731440414011a1620094013847108f2181c3079231001900160028478801b388c023400b80d6001c60080dc800300740758ab301d62ce4328905700a21194003801715f6002c046800121be2ff45ff8bbb001a3162003c6650cc6001c0628002800f000c003843f0036001c00086650052198c010802d08f20fc40478de90539001e00380290042004c23c40078cc6003c001802900fe008400d845700c63004008800708be10ec2af8086800b042c002402b82420012014c0810009009e03e8004804b011400240218062001200ec8ef0009003e0138004801b12f425f8bba8007001402a8069001e159c00e800d08f2048406c8002801b0014007801d00d2464402e81ff004e1da406d854f0aaa020403e800d00aa11c401684790c1e01440d880ed023a1404811864f016203a45598f6d0f96082200ec01b000a002c0ff800f00ae000403e800d00d2015400c80e91eda330c7698d9302461d54348802d006a3b2c0b68e968033001408590fa801f0014007810b0179003e007800b03fe0004006806900aa03a47b68ed301ae048c00c8755087e1a4400a801b1b2600742598e051d9602dc8e5401d801e002c0068024803705a4002400f80d2003c62880ac801f005c006c02d001e000400d81ff001a)) (q (ReplayFast.packedGroup 2 0xc00080071dea0192002c0010ca6001c0ee80028003003c00e800500d2001c00980270002138c858847108f2181c30780510056135c00580bf034e132c6fb8fb7038a3f5c9188fc680173a3c91880468003000400c80c08003007400290b100220004035806721f6002c006401181d600065eb8001000b) (q (ReplayFast.packedGroup 1 0x4003860100d2020a000c0050002002400180e5087e005400f8023059e092c1498813005a0522004c00b004a000c0008007003a3bd4004400b804a) (ReplayFast.packedGroup 0 0xe6)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33352 : (runProg 6 (evenMask 217) (s33352,get4 s33352 0) p33352).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.H3 := by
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
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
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
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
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
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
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
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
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
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z611 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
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
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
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
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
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
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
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
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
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
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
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
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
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
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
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
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1766 := (m.upC 34 0 [35, 32, 38] (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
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
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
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
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2564 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2631 := (m.upC 50 0 [54, 58, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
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
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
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
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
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
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2882 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2944 := (m.upC 56 0 [60, 24] (by decide))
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
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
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
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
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
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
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
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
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
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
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
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4148 := (m.poolC true [19, 37] [4] 0 1 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4175 := (m.poolC true [19, 52] [4] 0 0 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4185 := (m.poolC true [19, 62] [2] 0 0 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4188 := (m.poolC true [19, 62] [4] 0 1 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4309 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4355 := (m.poolC true [26, 52] [4] 0 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4453 := (m.poolC true [31, 52] [2] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4549 := (m.poolC true [37, 62] [2] 0 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4617 := (m.poolC true [42, 62] [2] 0 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4645 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4729 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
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
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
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
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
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
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5902 := (m.poolC false [18] [57, 60] 0 1 (by decide))
  have Z5906 := (m.poolC false [20] [57, 60] 0 1 (by decide))
  have Z5926 := (m.poolC false [34] [57, 60] 0 1 (by decide))
  have Z5930 := (m.poolC false [36] [57, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [46] [57, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5991 := (m.poolC false [3, 27] [60] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6005 := (m.poolC false [3, 36] [57] 0 0 (by decide))
  have Z6007 := (m.poolC false [3, 36] [60] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6011 := (m.poolC false [3, 39] [60] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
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
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6095 := (m.poolC false [5, 51] [60] 0 0 (by decide))
  have Z6097 := (m.poolC false [5, 54] [57] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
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
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6325 := (m.poolC false [15, 36] [57] 0 0 (by decide))
  have Z6327 := (m.poolC false [15, 36] [60] 0 0 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6357 := (m.poolC false [17, 23] [57] 0 0 (by decide))
  have Z6359 := (m.poolC false [17, 23] [60] 0 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6395 := (m.poolC false [17, 51] [60] 0 0 (by decide))
  have Z6397 := (m.poolC false [17, 54] [57] 0 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6431 := (m.poolC false [18, 39] [60] 0 0 (by decide))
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
  have Z6469 := (m.poolC false [20, 36] [57] 0 0 (by decide))
  have Z6471 := (m.poolC false [20, 36] [60] 0 0 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6475 := (m.poolC false [20, 39] [60] 0 0 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6495 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6509 := (m.poolC false [23, 36] [57] 0 0 (by decide))
  have Z6511 := (m.poolC false [23, 36] [60] 0 0 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6515 := (m.poolC false [23, 39] [60] 0 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6529 := (m.poolC false [23, 54] [57] 0 0 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6539 := (m.poolC false [27, 33] [60] 0 0 (by decide))
  have Z6543 := (m.poolC false [27, 34] [60] 0 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6549 := (m.poolC false [27, 39] [57] 0 0 (by decide))
  have Z6551 := (m.poolC false [27, 39] [60] 0 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6673 := (m.poolC false [39, 43] [57] 0 0 (by decide))
  have Z6675 := (m.poolC false [39, 43] [60] 0 0 (by decide))
  have Z6676 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6677 := (m.poolC false [39, 46] [57] 0 0 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6683 := (m.poolC false [39, 51] [60] 0 0 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6709 := (m.poolC false [51, 54] [57] 0 0 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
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
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [36, 46, 54] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  intro h28 h30 h40 h56 h63 h64 h75 h76 h84 h87 h90 h98 h106 h107 h109 h110 h117 h120 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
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
  have u11 := (R u75 Z493 75)
  have u12 := (R u76 Z546 76)
  have u42 := (R u106 Z2136 106)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u67 := (R u75 (R u71 (R u65 Z125 65) 71) 75)
  have u122 := (R u126 (R u121 (R u106 Z2997 106) 121) 126)
  have good : Claims4 f s33352 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R (R Z4311 u63 63) u90 90) u127 127),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z913 u84 84),Z5240,(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1897,(R Z5848 u117 117),Z1897,Z1897⟩,⟨(R u121 Z2956 121),Z6926,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z271,(R Z4919 u84 84),Z271,Z271⟩,⟨Z1124,(R (R Z5354 u90 90) u107 107),Z1124,Z1124⟩,⟨Z2210,Z6168,Z2210,Z2210⟩,⟨Z3327,(R (R Z7357 u28 28) u40 40),Z3327,Z3327⟩⟩,⟨⟨(R u76 (R u75 Z522 75) 76),(R (R Z5032 u109 109) u117 117),(R u76 (R u75 Z522 75) 76),(R u76 (R u75 Z522 75) 76)⟩,⟨Z1461,(R (R Z5498 u63 63) u127 127),Z1461,Z1461⟩,⟨(R Z2504 u110 110),(R Z6475 u40 40),(R Z2504 u110 110),(R Z2504 u110 110)⟩,⟨Z3569,Z7584,Z3569,Z3569⟩⟩,⟨⟨(R u7 Z713 7),(R Z5133 u84 84),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u65 Z1701 65),Z5657,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2682,Z6720,Z2682,Z2682⟩,⟨Z3787,(R Z7753 u28 28),Z3787,Z3787⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4484 u109 109),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R (R (R Z968 u67 67) u84 84) u87 87),(R Z5264 u117 117),(R (R (R Z968 u67 67) u84 84) u87 87),(R (R (R Z968 u67 67) u84 84) u87 87)⟩,⟨(R Z1974 u110 110),Z5942,(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨(R u57 Z3033 57),Z6985,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u7 Z312 7),(R (R Z4943 u90 90) u107 107),(R u7 Z312 7),(R u7 Z312 7)⟩,⟨(R u56 Z1191 56),(R (R Z5388 u90 90) u107 107),(R u56 Z1191 56),(R u56 Z1191 56)⟩,⟨Z2285,Z6300,Z2285,Z2285⟩,⟨Z3382,Z7438,Z3382,Z3382⟩⟩,⟨⟨(R u76 Z586 76),(R Z5058 u84 84),(R u76 Z586 76),(R u76 Z586 76)⟩,⟨(R u126 Z1546 126),Z5540,(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨Z2576,Z6524,Z2576,Z2576⟩,⟨Z3615,Z7619,Z3615,Z3615⟩⟩,⟨⟨Z761,(R (R Z5166 u84 84) u109 109),Z761,Z761⟩,⟨Z1770,(R (R Z5701 u63 63) u127 127),Z1770,Z1770⟩,⟨Z2731,(R Z6808 u28 28),Z2731,Z2731⟩,⟨Z3837,Z7776,Z3837,Z3837⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4644 u109 109),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1041,(R (R Z5297 u63 63) u127 127),Z1041,Z1041⟩,⟨(R u71 Z2019 71),(R Z6011 u40 40),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R Z3118 u122 122),Z7033,(R Z3118 u122 122),(R Z3118 u122 122)⟩⟩,⟨⟨(R u7 Z342 7),Z4972,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u57 Z1239 57),Z5420,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u62 Z2358 62),Z6359,(R u62 Z2358 62),(R u62 Z2358 62)⟩,⟨Z3456,Z7506,Z3456,Z3456⟩⟩,⟨⟨Z621,(R (R (R Z5080 u84 84) u90 90) u109 109),Z621,Z621⟩,⟨(R (R Z1603 u87 87) u127 127),(R (R Z5580 u63 63) u127 127),(R (R Z1603 u87 87) u127 127),(R (R Z1603 u87 87) u127 127)⟩,⟨Z2626,Z6576,Z2626,Z2626⟩,⟨Z3661,(R Z7693 u28 28),Z3661,Z3661⟩⟩,⟨⟨(R u1 Z814 1),(R (R (R (R Z5189 u63 63) u84 84) u117 117) u127 127),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1818,(R (R Z5742 u63 63) u127 127),Z1818,Z1818⟩,⟨(R u62 Z2792 62),Z6837,(R u62 Z2792 62),(R u62 Z2792 62)⟩,⟨Z3878,(R Z7823 u40 40),Z3878,Z3878⟩⟩⟩,⟨⟨⟨Z194,(R (R (R Z4719 u63 63) u117 117) u127 127),Z194,Z194⟩,⟨Z1089,(R Z5321 u90 90),Z1089,Z1089⟩,⟨(R Z2082 u120 120),Z6076,(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨(R u126 Z3199 126),(R Z7146 u98 98),(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4998 u117 117),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R Z1363 u28 28),(R Z5456 u109 109),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R (R (R Z2453 u107 107) u109 109) u127 127),Z6424,(R (R (R Z2453 u107 107) u109 109) u127 127),(R (R (R Z2453 u107 107) u109 109) u127 127)⟩,⟨Z3521,(R Z7529 u28 28),Z3521,Z3521⟩⟩,⟨⟨(R Z675 u30 30),(R (R Z5106 u84 84) u107 107),(R Z675 u30 30),(R Z675 u30 30)⟩,⟨Z1649,(R Z5625 u109 109),Z1649,Z1649⟩,⟨Z2663,(R Z6656 u40 40),Z2663,Z2663⟩,⟨Z3739,Z7732,Z3739,Z3739⟩⟩,⟨⟨Z873,Z5211,Z873,Z873⟩,⟨Z1861,(R (R (R Z5816 u63 63) u107 107) u127 127),Z1861,Z1861⟩,⟨(R (R u56 (R Z2899 u40 40) 56) u64 64),(R Z6861 u98 98),(R (R u56 (R Z2899 u40 40) 56) u64 64),(R (R u56 (R Z2899 u40 40) 56) u64 64)⟩,⟨(R (R Z4175 u84 84) u117 117),Z7849,(R (R Z4175 u84 84) u117 117),(R (R Z4175 u84 84) u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4380,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z917,Z5245,Z917,Z917⟩,⟨(R (R Z1921 u109 109) u117 117),Z5855,(R (R Z1921 u109 109) u117 117),(R (R Z1921 u109 109) u117 117)⟩,⟨(R u121 Z2960 121),(R Z6954 u40 40),(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨Z291,Z4925,Z291,Z291⟩,⟨Z1128,(R Z5358 u90 90),Z1128,Z1128⟩,⟨Z2248,Z6248,Z2248,Z2248⟩,⟨Z3341,(R Z7371 u98 98),Z3341,Z3341⟩⟩,⟨⟨(R u76 (R u75 Z574 75) 76),Z5037,(R u76 (R u75 Z574 75) 76),(R u76 (R u75 Z574 75) 76)⟩,⟨(R Z1472 u30 30),(R Z5513 u109 109),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨(R u57 Z2512 57),Z6488,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3575,(R Z7590 u28 28),Z3575,Z3575⟩⟩,⟨⟨(R u7 Z725 7),(R (R Z5140 u84 84) u109 109),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1713,(R Z5674 u107 107),Z1713,Z1713⟩,⟨Z2686,(R Z6743 u40 40),Z2686,Z2686⟩,⟨Z3805,(R (R Z7759 u28 28) u40 40),Z3805,Z3805⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4540 u117 117),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z976,(R Z5278 u107 107),Z976,Z976⟩,⟨(R u7 Z1990 7),Z5976,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u121 Z3059 121),Z6991,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u71 Z320 71),(R Z4950 u90 90),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u56 Z1200 56),(R (R Z5395 u90 90) u109 109),(R u56 Z1200 56),(R u56 Z1200 56)⟩,⟨Z2297,Z6316,Z2297,Z2297⟩,⟨Z3388,(R Z7456 u40 40),Z3388,Z3388⟩⟩,⟨⟨(R u76 Z590 76),(R Z5066 u84 84),(R u76 Z590 76),(R u76 Z590 76)⟩,⟨Z1556,(R Z5553 u107 107),Z1556,Z1556⟩,⟨Z2586,(R Z6536 u28 28),Z2586,Z2586⟩,⟨Z3619,Z7639,Z3619,Z3619⟩⟩,⟨⟨(R Z780 u12 12),(R (R (R (R Z5171 u63 63) u84 84) u109 109) u127 127),(R Z780 u12 12),(R Z780 u12 12)⟩,⟨Z1779,(R Z5718 u107 107),Z1779,Z1779⟩,⟨Z2741,Z6817,Z2741,Z2741⟩,⟨Z3860,(R Z7788 u40 40),Z3860,Z3860⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4668,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1049,(R Z5303 u117 117),Z1049,Z1049⟩,⟨Z2057,Z6024,Z2057,Z2057⟩,⟨(R Z3123 u122 122),Z7076,(R Z3123 u122 122),(R Z3123 u122 122)⟩⟩,⟨⟨(R u71 Z364 71),Z4979,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u121 Z1274 121),(R Z5427 u117 117),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2401,Z6376,Z2401,Z2401⟩,⟨Z3471,Z7513,Z3471,Z3471⟩⟩,⟨⟨(R Z647 u109 109),(R (R Z5086 u84 84) u90 90),(R Z647 u109 109),(R Z647 u109 109)⟩,⟨Z1614,(R Z5589 u107 107),Z1614,Z1614⟩,⟨Z2635,Z6592,Z2635,Z2635⟩,⟨Z3672,Z7699,Z3672,Z3672⟩⟩,⟨⟨(R u1 Z827 1),(R Z5195 u90 90),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1826,(R (R (R Z5749 u63 63) u117 117) u127 127),Z1826,Z1826⟩,⟨Z2825,(R (R Z6843 u28 28) u40 40),Z2825,Z2825⟩,⟨Z4076,Z7828,Z4076,Z4076⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4904 u84 84),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R Z1101 u30 30),(R Z5335 u90 90),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R u57 Z2102 57),Z6095,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u126 (R (R Z3210 u110 110) u122 122) 126),(R Z7163 u40 40),(R u126 (R (R Z3210 u110 110) u122 122) 126),(R u126 (R (R Z3210 u110 110) u122 122) 126)⟩⟩,⟨⟨(R u75 (R u65 Z428 65) 75),(R Z5004 u109 109),(R u75 (R u65 Z428 65) 75),(R u75 (R u65 Z428 65) 75)⟩,⟨(R u75 Z1373 75),(R (R Z5463 u63 63) u127 127),(R u75 Z1373 75),(R u75 Z1373 75)⟩,⟨(R (R Z2475 u40 40) u64 64),Z6436,(R (R Z2475 u40 40) u64 64),(R (R Z2475 u40 40) u64 64)⟩,⟨Z3528,Z7551,Z3528,Z3528⟩⟩,⟨⟨Z679,(R (R (R Z5114 u63 63) u84 84) u127 127),Z679,Z679⟩,⟨Z1654,Z5632,Z1654,Z1654⟩,⟨(R u56 Z2667 56),(R Z6675 u40 40),(R u56 Z2667 56),(R u56 Z2667 56)⟩,⟨Z3756,(R Z7738 u28 28),Z3756,Z3756⟩⟩,⟨⟨Z878,(R Z5218 u117 117),Z878,Z878⟩,⟨(R Z1865 u98 98),(R Z5821 u109 109),(R Z1865 u98 98),(R Z1865 u98 98)⟩,⟨(R u57 Z2938 57),Z6868,(R u57 Z2938 57),(R u57 Z2938 57)⟩,(R (R (R Z4187 u63 63) u84 84) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4419 u63 63) u127 127),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z940,(R Z5250 u109 109),Z940,Z940⟩,⟨Z1931,(R (R Z5862 u63 63) u127 127),Z1931,Z1931⟩,⟨(R (R u121 Z2964 121) u122 122),Z6958,(R (R u121 Z2964 121) u122 122),(R (R u121 Z2964 121) u122 122)⟩⟩,⟨⟨Z295,Z4931,Z295,Z295⟩,⟨(R u7 Z1139 7),(R Z5366 u90 90),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R (R Z2266 u12 12) u42 42),(R Z6264 u98 98),(R (R Z2266 u12 12) u42 42),(R (R Z2266 u12 12) u42 42)⟩,⟨Z3355,(R Z7389 u40 40),Z3355,Z3355⟩⟩,⟨⟨(R u76 (R u75 Z578 75) 76),(R Z5043 u117 117),(R u76 (R u75 Z578 75) 76),(R u76 (R u75 Z578 75) 76)⟩,⟨Z1497,(R Z5524 u109 109),Z1497,Z1497⟩,⟨(R u121 Z2535 121),(R Z6504 u98 98),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3594,(R Z7594 u28 28),Z3594,Z3594⟩⟩,⟨⟨(R u71 Z740 71),(R (R Z5144 u84 84) u117 117),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R Z1734 u42 42),(R (R Z5683 u109 109) u117 117),(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨Z2706,Z6794,Z2706,Z2706⟩,⟨Z3826,(R Z7764 u28 28),Z3826,Z3826⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4596 u107 107),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z986,(R (R (R Z5284 u63 63) u107 107) u127 127),Z986,Z986⟩,⟨(R u7 Z1996 7),(R Z5991 u28 28),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R (R Z3093 u28 28) u64 64),Z7003,(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩⟩,⟨⟨(R u71 Z331 71),(R Z4958 u109 109),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1222,(R Z5401 u90 90),Z1222,Z1222⟩,⟨Z2310,Z6327,Z2310,Z2310⟩,⟨Z3417,Z7477,Z3417,Z3417⟩⟩,⟨⟨Z599,(R Z5071 u84 84),Z599,Z599⟩,⟨(R Z1577 u63 63),(R Z5561 u109 109),(R Z1577 u63 63),(R Z1577 u63 63)⟩,⟨(R Z2608 u122 122),(R Z6548 u28 28),(R Z2608 u122 122),(R Z2608 u122 122)⟩,⟨Z3635,(R Z7650 u28 28),Z3635,Z3635⟩⟩,⟨⟨(R u76 Z790 76),(R (R (R Z5177 u63 63) u84 84) u127 127),(R u76 Z790 76),(R u76 Z790 76)⟩,⟨Z1792,(R (R Z5728 u109 109) u117 117),Z1792,Z1792⟩,⟨(R u62 Z2777 62),Z6823,(R u62 Z2777 62),(R u62 Z2777 62)⟩,⟨Z3864,(R (R Z7808 u40 40) u98 98),Z3864,Z3864⟩⟩⟩,⟨⟨⟨Z160,(R Z4680 u117 117),Z160,Z160⟩,⟨(R Z1074 u117 117),(R (R Z5312 u63 63) u127 127),(R Z1074 u117 117),(R Z1074 u117 117)⟩,⟨Z2069,Z6044,Z2069,Z2069⟩,⟨(R u62 (R u57 Z3131 57) 62),(R Z7097 u28 28),(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨(R u71 Z368 71),Z4984,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u121 Z1280 121),(R (R Z5442 u63 63) u127 127),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2423,Z6395,Z2423,Z2423⟩,⟨Z3498,(R Z7517 u40 40),Z3498,Z3498⟩⟩,⟨⟨Z652,(R (R Z5093 u84 84) u107 107),Z652,Z652⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z5599 u107 107),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2646,(R Z6620 u98 98),Z2646,Z2646⟩,⟨Z3716,(R Z7708 u98 98),Z3716,Z3716⟩⟩,⟨⟨(R u65 Z847 65),(R (R Z5200 u90 90) u109 109),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1833,(R (R (R (R Z5795 u63 63) u107 107) u109 109) u127 127),Z1833,Z1833⟩,⟨(R (R (R Z2872 u117 117) u120 120) u127 127),(R Z6847 u28 28),(R (R (R Z2872 u117 117) u120 120) u127 127),(R (R (R Z2872 u117 117) u120 120) u127 127)⟩,⟨Z4116,Z7838,Z4116,Z4116⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4908 u84 84),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1106,(R Z5341 u90 90),Z1106,Z1106⟩,⟨(R (R (R u106 (R Z2183 u98 98) 106) u110 110) u122 122),Z6112,(R (R (R u106 (R Z2183 u98 98) 106) u110 110) u122 122),(R (R (R u106 (R Z2183 u98 98) 106) u110 110) u122 122)⟩,⟨(R (R Z3315 u120 120) u127 127),Z7314,(R (R Z3315 u120 120) u127 127),(R (R Z3315 u120 120) u127 127)⟩⟩,⟨⟨Z457,(R Z5008 u117 117),Z457,Z457⟩,⟨Z1389,(R Z5481 u109 109),Z1389,Z1389⟩,⟨Z2485,Z6452,Z2485,Z2485⟩,⟨Z3545,Z7566,Z3545,Z3545⟩⟩,⟨⟨Z692,(R Z5120 u84 84),Z692,Z692⟩,⟨Z1658,Z5641,Z1658,Z1658⟩,⟨(R u56 Z2672 56),(R Z6683 u40 40),(R u56 Z2672 56),(R u56 Z2672 56)⟩,⟨Z3763,(R (R Z7744 u28 28) u98 98),Z3763,Z3763⟩⟩,⟨⟨Z882,Z5224,Z882,Z882⟩,⟨(R Z1870 u98 98),(R (R (R Z5827 u63 63) u109 109) u127 127),(R Z1870 u98 98),(R Z1870 u98 98)⟩,⟨(R u57 Z2943 57),(R Z6874 u40 40),(R u57 Z2943 57),(R u57 Z2943 57)⟩,Z4208⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4455 u117 117),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z958,(R (R Z5257 u63 63) u127 127),Z958,Z958⟩,⟨Z1954,Z5902,Z1954,Z1954⟩,⟨(R u57 Z3020 57),Z6976,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u7 Z302 7),(R Z4938 u90 90),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R u7 Z1146 7),(R (R (R Z5372 u63 63) u90 90) u127 127),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u106 (R u76 Z2281 76) 106),Z6284,(R u106 (R u76 Z2281 76) 106),(R u106 (R u76 Z2281 76) 106)⟩,⟨Z3373,Z7405,Z3373,Z3373⟩⟩,⟨⟨(R u76 (R u75 Z582 75) 76),(R (R Z5050 u63 63) u127 127),(R u76 (R u75 Z582 75) 76),(R u76 (R u75 Z582 75) 76)⟩,⟨(R u126 Z1535 126),(R Z5533 u107 107),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R u121 Z2548 121),Z6512,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3610,(R Z7606 u98 98),Z3610,Z3610⟩⟩,⟨⟨(R u75 (R u71 Z748 71) 75),(R (R Z5159 u84 84) u107 107),(R u75 (R u71 Z748 71) 75),(R u75 (R u71 Z748 71) 75)⟩,⟨Z1765,(R (R Z5692 u63 63) u127 127),Z1765,Z1765⟩,⟨(R (R Z2717 u84 84) u120 120),Z6799,(R (R Z2717 u84 84) u120 120),(R (R Z2717 u84 84) u120 120)⟩,⟨Z3830,(R Z7768 u28 28),Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R (R Z4620 u63 63) u107 107) u127 127),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z996 u28 28),(R (R (R Z5291 u63 63) u109 109) u127 127),(R Z996 u28 28),(R Z996 u28 28)⟩,⟨(R u71 Z2012 71),Z6004,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨Z3114,(R Z7022 u40 40),Z3114,Z3114⟩⟩,⟨⟨(R u7 Z336 7),(R (R Z4965 u63 63) u127 127),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R (R Z1232 u87 87) u120 120),(R (R (R Z5407 u63 63) u90 90) u127 127),(R (R Z1232 u87 87) u120 120),(R (R Z1232 u87 87) u120 120)⟩,⟨Z2319,Z6348,Z2319,Z2319⟩,⟨Z3446,Z7494,Z3446,Z3446⟩⟩,⟨⟨Z611,(R (R Z5075 u84 84) u90 90),Z611,Z611⟩,⟨Z1582,(R (R Z5571 u63 63) u127 127),Z1582,Z1582⟩,⟨Z2613,(R Z6556 u28 28),Z2613,Z2613⟩,⟨Z3645,(R (R Z7689 u28 28) u98 98),Z3645,Z3645⟩⟩,⟨⟨(R u76 Z803 76),(R (R (R Z5182 u63 63) u84 84) u127 127),(R u76 Z803 76),(R u76 Z803 76)⟩,⟨(R Z1814 u67 67),Z5736,(R Z1814 u67 67),(R Z1814 u67 67)⟩,⟨(R u62 (R u56 Z2786 56) 62),Z6832,(R u62 (R u56 Z2786 56) 62),(R u62 (R u56 Z2786 56) 62)⟩,⟨Z3874,(R Z7813 u98 98),Z3874,Z3874⟩⟩⟩,⟨⟨⟨(R Z165 u12 12),Z4704,(R Z165 u12 12),(R Z165 u12 12)⟩,⟨Z1079,(R Z5316 u90 90),Z1079,Z1079⟩,⟨Z2078,Z6060,Z2078,Z2078⟩,⟨(R u62 Z3191 62),(R Z7131 u28 28),(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨(R u1 Z392 1),Z4991,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R (R Z1314 u28 28) u30 30),Z5449,(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨(R (R Z2449 u107 107) u109 109),Z6408,(R (R Z2449 u107 107) u109 109),(R (R Z2449 u107 107) u109 109)⟩,⟨Z3509,(R Z7525 u28 28),Z3509,Z3509⟩⟩,⟨⟨Z663,(R (R Z5098 u84 84) u117 117),Z663,Z663⟩,⟨Z1640,(R (R Z5607 u63 63) u127 127),Z1640,Z1640⟩,⟨Z2658,Z6640,Z2658,Z2658⟩,⟨Z3733,Z7716,Z3733,Z3733⟩⟩,⟨⟨Z859,(R Z5206 u90 90),Z859,Z859⟩,⟨Z1850,(R (R Z5803 u107 107) u117 117),Z1850,Z1850⟩,⟨(R (R (R Z2876 u87 87) u120 120) u127 127),Z6852,(R (R (R Z2876 u87 87) u120 120) u127 127),(R (R (R Z2876 u87 87) u120 120) u127 127)⟩,⟨(R Z4148 u84 84),(R Z7844 u40 40),(R Z4148 u84 84),(R Z4148 u84 84)⟩⟩⟩,⟨⟨⟨Z267,(R Z4914 u84 84),Z267,Z267⟩,⟨Z1115,(R Z5346 u90 90),Z1115,Z1115⟩,⟨(R (R (R u106 (R Z2188 u98 98) 106) u110 110) u122 122),Z6136,(R (R (R u106 (R Z2188 u98 98) 106) u110 110) u122 122),(R (R (R u106 (R Z2188 u98 98) 106) u110 110) u122 122)⟩,⟨Z3321,Z7337,Z3321,Z3321⟩⟩,⟨⟨(R u106 Z473 106),(R (R Z5025 u107 107) u117 117),(R u106 Z473 106),(R u106 Z473 106)⟩,⟨(R u76 Z1439 76),Z5488,(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨Z2500,Z6468,Z2500,Z2500⟩,⟨Z3563,(R Z7580 u98 98),Z3563,Z3563⟩⟩,⟨⟨(R Z703 u110 110),(R (R (R Z5126 u63 63) u84 84) u127 127),(R Z703 u110 110),(R Z703 u110 110)⟩,⟨(R u1 Z1668 1),(R (R Z5652 u63 63) u127 127),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R u56 Z2678 56),Z6709,(R u56 Z2678 56),(R u56 Z2678 56)⟩,⟨Z3780,(R (R Z7749 u28 28) u40 40),Z3780,Z3780⟩⟩,⟨⟨Z897,Z5233,Z897,Z897⟩,⟨Z1879,(R (R (R Z5837 u63 63) u109 109) u127 127),Z1879,Z1879⟩,⟨(R u57 Z2947 57),Z6879,(R u57 Z2947 57),(R u57 Z2947 57)⟩,Z4248⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R (R Z4312 u63 63) u90 90) u127 127),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R (R Z914 u84 84) u90 90),Z5241,(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z1898,(R (R (R Z5849 u63 63) u117 117) u127 127),Z1898,Z1898⟩,⟨(R u121 Z2957 121),Z6940,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z288,(R (R (R Z4920 u63 63) u84 84) u127 127),Z288,Z288⟩,⟨Z1125,(R (R Z5355 u90 90) u109 109),Z1125,Z1125⟩,⟨(R Z2213 u11 11),Z6236,(R Z2213 u11 11),(R Z2213 u11 11)⟩,⟨Z3331,(R Z7359 u28 28),Z3331,Z3331⟩⟩,⟨⟨(R u76 (R u75 Z525 75) 76),(R Z5034 u109 109),(R u76 (R u75 Z525 75) 76),(R u76 (R u75 Z525 75) 76)⟩,⟨Z1464,(R (R Z5502 u63 63) u127 127),Z1464,Z1464⟩,⟨(R Z2506 u110 110),(R Z6476 u40 40),(R Z2506 u110 110),(R Z2506 u110 110)⟩,⟨Z3570,Z7586,Z3570,Z3570⟩⟩,⟨⟨(R u7 Z714 7),(R Z5136 u84 84),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u65 Z1703 65),Z5658,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u56 Z2683 56),Z6725,(R u56 Z2683 56),(R u56 Z2683 56)⟩,⟨Z3789,(R (R Z7754 u28 28) u40 40),Z3789,Z3789⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4500 u117 117),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z971,Z5266,Z971,Z971⟩,⟨(R (R Z1975 u98 98) u110 110),Z5956,(R (R Z1975 u98 98) u110 110),(R (R Z1975 u98 98) u110 110)⟩,⟨(R u57 Z3034 57),Z6986,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u7 Z314 7),(R (R Z4944 u90 90) u109 109),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1193,(R (R (R (R Z5389 u63 63) u90 90) u107 107) u127 127),Z1193,Z1193⟩,⟨(R u76 Z2286 76),Z6304,(R u76 Z2286 76),(R u76 Z2286 76)⟩,⟨Z3384,(R Z7447 u28 28),Z3384,Z3384⟩⟩,⟨⟨(R u76 Z587 76),(R Z5060 u84 84),(R u76 Z587 76),(R u76 Z587 76)⟩,⟨Z1553,(R (R Z5541 u63 63) u127 127),Z1553,Z1553⟩,⟨Z2581,Z6528,Z2581,Z2581⟩,⟨Z3616,(R Z7633 u28 28),Z3616,Z3616⟩⟩,⟨⟨Z772,(R (R Z5167 u84 84) u109 109),Z772,Z772⟩,⟨Z1771,(R (R (R Z5704 u63 63) u117 117) u127 127),Z1771,Z1771⟩,⟨Z2732,Z6811,Z2732,Z2732⟩,⟨Z3854,Z7778,Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R (R Z4645 u63 63) u109 109) u127 127),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1044,(R Z5299 u117 117),Z1044,Z1044⟩,⟨(R u71 Z2021 71),(R Z6012 u40 40),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R Z3119 u122 122),Z7035,(R Z3119 u122 122),(R Z3119 u122 122)⟩⟩,⟨⟨(R u71 Z361 71),(R Z4975 u117 117),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u57 Z1242 57),(R Z5423 u109 109),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u62 Z2362 62),Z6360,(R u62 Z2362 62),(R u62 Z2362 62)⟩,⟨Z3458,Z7508,Z3458,Z3458⟩⟩,⟨⟨Z623,(R (R Z5081 u84 84) u90 90),Z623,Z623⟩,⟨(R (R Z1604 u87 87) u127 127),(R (R (R Z5583 u63 63) u117 117) u127 127),(R (R Z1604 u87 87) u127 127),(R (R Z1604 u87 87) u127 127)⟩,⟨Z2631,Z6580,Z2631,Z2631⟩,⟨Z3663,(R Z7694 u28 28),Z3663,Z3663⟩⟩,⟨⟨(R u1 Z817 1),(R (R (R Z5192 u63 63) u84 84) u127 127),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1820,(R Z5743 u117 117),Z1820,Z1820⟩,⟨(R u126 Z2815 126),(R (R Z6840 u28 28) u98 98),(R u126 Z2815 126),(R u126 Z2815 126)⟩,⟨Z3879,(R Z7824 u40 40),Z3879,Z3879⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z4729 u63 63) u127 127),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1092,(R (R (R Z5326 u63 63) u90 90) u127 127),Z1092,Z1092⟩,⟨Z2083,Z6080,Z2083,Z2083⟩,⟨(R u126 Z3201 126),(R (R Z7147 u40 40) u98 98),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R u65 Z421 65),Z5000,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R (R Z1364 u11 11) u28 28),Z5457,(R (R Z1364 u11 11) u28 28),(R (R Z1364 u11 11) u28 28)⟩,⟨Z2454,Z6428,Z2454,Z2454⟩,⟨Z3522,Z7533,Z3522,Z3522⟩⟩,⟨⟨(R Z676 u30 30),(R (R Z5107 u84 84) u109 109),(R Z676 u30 30),(R Z676 u30 30)⟩,⟨Z1650,(R Z5626 u109 109),Z1650,Z1650⟩,⟨Z2664,Z6664,Z2664,Z2664⟩,⟨Z3741,(R Z7735 u28 28),Z3741,Z3741⟩⟩,⟨⟨Z875,(R Z5213 u107 107),Z875,Z875⟩,⟨Z1862,(R Z5817 u109 109),Z1862,Z1862⟩,⟨(R (R u56 Z2900 56) u64 64),(R Z6864 u40 40),(R (R u56 Z2900 56) u64 64),(R (R u56 Z2900 56) u64 64)⟩,(R (R Z4176 u84 84) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4392 u109 109),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z924,(R (R Z5246 u63 63) u127 127),Z924,Z924⟩,⟨(R (R Z1922 u109 109) u117 117),(R (R Z5856 u63 63) u127 127),(R (R Z1922 u109 109) u117 117),(R (R Z1922 u109 109) u117 117)⟩,⟨(R u121 Z2961 121),Z6955,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z292,Z4926,Z292,Z292⟩,⟨(R u7 Z1132 7),(R (R (R Z5362 u63 63) u90 90) u127 127),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2250,Z6252,Z2250,Z2250⟩,⟨Z3351,(R Z7383 u40 40),Z3351,Z3351⟩⟩,⟨⟨(R u76 (R u75 Z575 75) 76),(R Z5038 u117 117),(R u76 (R u75 Z575 75) 76),(R u76 (R u75 Z575 75) 76)⟩,⟨Z1487,(R Z5517 u117 117),Z1487,Z1487⟩,⟨(R u57 Z2515 57),Z6492,(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3589,(R Z7591 u28 28),Z3589,Z3589⟩⟩,⟨⟨(R u71 Z733 71),(R Z5141 u84 84),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1718,(R (R Z5676 u107 107) u117 117),Z1718,Z1718⟩,⟨Z2694,Z6765,Z2694,Z2694⟩,⟨Z3806,(R (R Z7760 u28 28) u40 40),Z3806,Z3806⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4548,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z977,(R Z5279 u107 107),Z977,Z977⟩,⟨(R u7 Z1992 7),Z5980,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R (R Z3069 u107 107) u127 127),(R Z6995 u28 28),(R (R Z3069 u107 107) u127 127),(R (R Z3069 u107 107) u127 127)⟩⟩,⟨⟨(R u71 Z322 71),(R (R (R Z4951 u63 63) u90 90) u127 127),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u56 Z1201 56),(R (R (R (R Z5396 u63 63) u90 90) u109 109) u127 127),(R u56 Z1201 56),(R u56 Z1201 56)⟩,⟨Z2299,(R Z6320 u98 98),Z2299,Z2299⟩,⟨Z3412,Z7468,Z3412,Z3412⟩⟩,⟨⟨(R u76 Z591 76),(R Z5067 u84 84),(R u76 Z591 76),(R u76 Z591 76)⟩,⟨Z1559,(R (R Z5555 u107 107) u117 117),Z1559,Z1559⟩,⟨Z2593,(R (R Z6539 u28 28) u98 98),Z2593,Z2593⟩,⟨Z3620,Z7641,Z3620,Z3620⟩⟩,⟨⟨(R Z781 u12 12),(R Z5172 u84 84),(R Z781 u12 12),(R Z781 u12 12)⟩,⟨Z1787,(R (R Z5721 u107 107) u117 117),Z1787,Z1787⟩,⟨Z2744,Z6818,Z2744,Z2744⟩,⟨Z3861,(R (R Z7798 u40 40) u98 98),Z3861,Z3861⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z4671 u63 63) u127 127),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1054,(R (R Z5306 u63 63) u127 127),Z1054,Z1054⟩,⟨Z2058,Z6028,Z2058,Z2058⟩,⟨Z3124,Z7084,Z3124,Z3124⟩⟩,⟨⟨(R u71 Z365 71),Z4980,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u121 Z1276 121),Z5432,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2402,Z6380,Z2402,Z2402⟩,⟨Z3472,(R Z7514 u98 98),Z3472,Z3472⟩⟩,⟨⟨(R Z649 u109 109),(R (R (R (R Z5087 u63 63) u84 84) u90 90) u127 127),(R Z649 u109 109),(R Z649 u109 109)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z5591,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2642,Z6596,Z2642,Z2642⟩,⟨Z3675,Z7703,Z3675,Z3675⟩⟩,⟨⟨(R u65 Z840 65),(R Z5196 u90 90),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1827,(R (R Z5752 u63 63) u127 127),Z1827,Z1827⟩,⟨(R u56 Z2826 56),(R Z6844 u28 28),(R u56 Z2826 56),(R u56 Z2826 56)⟩,⟨(R Z4092 u109 109),Z7832,(R Z4092 u109 109),(R Z4092 u109 109)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z4905 u84 84) u90 90),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R Z1102 u30 30),(R Z5338 u90 90),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨(R Z2105 u42 42),Z6097,(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨(R u126 Z3302 126),(R Z7165 u40 40),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R u65 Z431 65),Z5005,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u75 Z1375 75),(R Z5474 u107 107),(R u75 Z1375 75),(R u75 Z1375 75)⟩,⟨(R Z2477 u64 64),Z6440,(R Z2477 u64 64),(R Z2477 u64 64)⟩,⟨Z3530,(R Z7552 u40 40),Z3530,Z3530⟩⟩,⟨⟨Z680,(R Z5116 u84 84),Z680,Z680⟩,⟨Z1655,(R Z5634 u117 117),Z1655,Z1655⟩,⟨Z2668,(R Z6676 u40 40),Z2668,Z2668⟩,⟨Z3759,(R (R Z7741 u28 28) u98 98),Z3759,Z3759⟩⟩,⟨⟨Z879,Z5220,Z879,Z879⟩,⟨(R Z1866 u98 98),(R (R (R Z5822 u63 63) u109 109) u127 127),(R Z1866 u98 98),(R Z1866 u98 98)⟩,⟨(R u57 Z2939 57),(R Z6869 u40 40),(R u57 Z2939 57),(R u57 Z2939 57)⟩,(R (R (R Z4188 u63 63) u84 84) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4420 u63 63) u127 127),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z941,Z5251,Z941,Z941⟩,⟨Z1942,(R (R (R Z5865 u63 63) u117 117) u127 127),Z1942,Z1942⟩,⟨(R u62 (R u57 Z2966 57) 62),(R Z6961 u28 28),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨Z296,(R Z4933 u117 117),Z296,Z296⟩,⟨(R u7 Z1141 7),(R Z5368 u90 90),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R (R Z2268 u12 12) u42 42),Z6268,(R (R Z2268 u12 12) u42 42),(R (R Z2268 u12 12) u42 42)⟩,⟨Z3357,Z7392,Z3357,Z3357⟩⟩,⟨⟨(R u76 (R u75 Z579 75) 76),Z5045,(R u76 (R u75 Z579 75) 76),(R u76 (R u75 Z579 75) 76)⟩,⟨Z1498,Z5525,Z1498,Z1498⟩,⟨(R u121 Z2541 121),Z6508,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3596,(R Z7595 u28 28),Z3596,Z3596⟩⟩,⟨⟨(R u75 (R u71 Z742 71) 75),(R Z5146 u84 84),(R u75 (R u71 Z742 71) 75),(R u75 (R u71 Z742 71) 75)⟩,⟨Z1735,(R (R (R Z5686 u63 63) u109 109) u127 127),Z1735,Z1735⟩,⟨(R Z2713 u120 120),Z6795,(R Z2713 u120 120),(R Z2713 u120 120)⟩,⟨Z3827,(R Z7765 u28 28),Z3827,Z3827⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4616 u107 107),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z989,(R Z5285 u109 109),Z989,Z989⟩,⟨(R u7 Z1997 7),(R Z5992 u28 28),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R (R Z3094 u28 28) u64 64),(R Z7010 u98 98),(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨(R (R u71 (R Z333 u67 67) 71) u87 87),Z4959,(R (R u71 (R Z333 u67 67) 71) u87 87),(R (R u71 (R Z333 u67 67) 71) u87 87)⟩,⟨(R (R Z1229 u84 84) u87 87),(R (R (R Z5402 u63 63) u90 90) u127 127),(R (R Z1229 u84 84) u87 87),(R (R Z1229 u84 84) u87 87)⟩,⟨Z2313,Z6328,Z2313,Z2313⟩,⟨Z3441,Z7483,Z3441,Z3441⟩⟩,⟨⟨Z602,(R (R (R Z5072 u63 63) u84 84) u127 127),Z602,Z602⟩,⟨(R Z1578 u63 63),(R (R Z5562 u109 109) u117 117),(R Z1578 u63 63),(R Z1578 u63 63)⟩,⟨(R (R Z2610 u98 98) u122 122),(R (R Z6549 u28 28) u40 40),(R (R Z2610 u98 98) u122 122),(R (R Z2610 u98 98) u122 122)⟩,⟨Z3641,Z7654,Z3641,Z3641⟩⟩,⟨⟨(R u76 Z796 76),(R Z5178 u84 84),(R u76 Z796 76),(R u76 Z796 76)⟩,⟨Z1797,(R (R (R Z5731 u63 63) u109 109) u127 127),Z1797,Z1797⟩,⟨(R u62 Z2780 62),(R Z6829 u28 28),(R u62 Z2780 62),(R u62 Z2780 62)⟩,⟨Z3866,(R (R Z7809 u40 40) u98 98),Z3866,Z3866⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),Z4688,(R Z162 u12 12),(R Z162 u12 12)⟩,⟨(R (R Z1075 u87 87) u117 117),(R Z5313 u90 90),(R (R Z1075 u87 87) u117 117),(R (R Z1075 u87 87) u117 117)⟩,⟨Z2071,Z6048,Z2071,Z2071⟩,⟨(R u126 (R u121 Z3157 121) 126),Z7101,(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨(R u71 Z369 71),(R Z4987 u117 117),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R (R Z1310 u28 28) u30 30),Z5443,(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨(R Z2425 u63 63),Z6397,(R Z2425 u63 63),(R Z2425 u63 63)⟩,⟨Z3500,Z7518,Z3500,Z3500⟩⟩,⟨⟨Z653,(R Z5095 u84 84),Z653,Z653⟩,⟨Z1634,(R Z5600 u109 109),Z1634,Z1634⟩,⟨Z2647,(R Z6628 u98 98),Z2647,Z2647⟩,⟨Z3725,Z7712,Z3725,Z3725⟩⟩,⟨⟨(R u65 Z849 65),(R Z5201 u90 90),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1834,(R Z5796 u107 107),Z1834,Z1834⟩,⟨(R (R (R (R Z2873 u87 87) u117 117) u120 120) u127 127),(R Z6848 u98 98),(R (R (R (R Z2873 u87 87) u117 117) u120 120) u127 127),(R (R (R (R Z2873 u87 87) u117 117) u120 120) u127 127)⟩,⟨(R (R Z4119 u63 63) u127 127),Z7841,(R (R Z4119 u63 63) u127 127),(R (R Z4119 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨Z247,(R Z4910 u84 84),Z247,Z247⟩,⟨Z1108,(R (R Z5343 u90 90) u107 107),Z1108,Z1108⟩,⟨(R (R (R u106 Z2185 106) u110 110) u122 122),Z6120,(R (R (R u106 Z2185 106) u110 110) u122 122),(R (R (R u106 Z2185 106) u110 110) u122 122)⟩,⟨Z3317,Z7317,Z3317,Z3317⟩⟩,⟨⟨(R Z461 u12 12),(R (R Z5011 u63 63) u127 127),(R Z461 u12 12),(R Z461 u12 12)⟩,⟨(R u76 Z1426 76),(R Z5482 u109 109),(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨Z2489,(R Z6456 u28 28),Z2489,Z2489⟩,⟨Z3546,(R Z7568 u28 28),Z3546,Z3546⟩⟩,⟨⟨(R Z700 u110 110),(R Z5121 u84 84),(R Z700 u110 110),(R Z700 u110 110)⟩,⟨Z1659,(R (R Z5642 u63 63) u127 127),Z1659,Z1659⟩,⟨(R u56 Z2673 56),(R Z6688 u40 40),(R u56 Z2673 56),(R u56 Z2673 56)⟩,⟨Z3764,(R (R Z7745 u28 28) u98 98),Z3764,Z3764⟩⟩,⟨⟨Z884,(R Z5227 u109 109),Z884,Z884⟩,⟨Z1871,(R (R Z5828 u109 109) u117 117),Z1871,Z1871⟩,⟨(R u57 Z2944 57),(R Z6875 u40 40),(R u57 Z2944 57),(R u57 Z2944 57)⟩,Z4231⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4456 u117 117),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R (R (R Z964 u67 67) u84 84) u87 87),(R Z5260 u109 109),(R (R (R Z964 u67 67) u84 84) u87 87),(R (R (R Z964 u67 67) u84 84) u87 87)⟩,⟨Z1966,Z5906,Z1966,Z1966⟩,⟨(R u57 Z3021 57),Z6978,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u7 Z304 7),(R Z4939 u90 90),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u7 Z1148 7),(R (R (R Z5382 u90 90) u107 107) u109 109),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u106 Z2282 106),Z6288,(R u106 Z2282 106),(R u106 Z2282 106)⟩,⟨Z3375,(R Z7413 u28 28),Z3375,Z3375⟩⟩,⟨⟨(R u76 Z583 76),(R (R (R Z5053 u63 63) u117 117) u127 127),(R u76 Z583 76),(R u76 Z583 76)⟩,⟨(R u126 Z1536 126),(R Z5534 u109 109),(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨Z2560,(R Z6515 u40 40),Z2560,Z2560⟩,⟨Z3611,(R Z7613 u40 40),Z3611,Z3611⟩⟩,⟨⟨(R u75 (R u71 Z749 71) 75),(R (R (R Z5161 u84 84) u107 107) u117 117),(R u75 (R u71 Z749 71) 75),(R u75 (R u71 Z749 71) 75)⟩,⟨Z1766,(R Z5694 u117 117),Z1766,Z1766⟩,⟨(R (R Z2718 u84 84) u120 120),Z6800,(R (R Z2718 u84 84) u120 120),(R (R Z2718 u84 84) u120 120)⟩,⟨Z3832,(R Z7769 u98 98),Z3832,Z3832⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4624 u109 109),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1023,Z5292,Z1023,Z1023⟩,⟨(R u71 Z2013 71),Z6005,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨Z3115,Z7026,Z3115,Z3115⟩⟩,⟨⟨(R u7 Z337 7),Z4967,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R (R (R Z1233 u84 84) u87 87) u120 120),(R (R (R Z5411 u63 63) u90 90) u127 127),(R (R (R Z1233 u84 84) u87 87) u120 120),(R (R (R Z1233 u84 84) u87 87) u120 120)⟩,⟨Z2320,Z6352,Z2320,Z2320⟩,⟨Z3447,Z7495,Z3447,Z3447⟩⟩,⟨⟨Z615,(R (R Z5076 u84 84) u90 90),Z615,Z615⟩,⟨Z1585,Z5575,Z1585,Z1585⟩,⟨Z2619,(R Z6560 u28 28),Z2619,Z2619⟩,⟨Z3647,(R Z7690 u28 28),Z3647,Z3647⟩⟩,⟨⟨Z804,(R (R Z5183 u84 84) u117 117),Z804,Z804⟩,⟨(R (R Z1815 u67 67) u107 107),(R (R Z5737 u63 63) u127 127),(R (R Z1815 u67 67) u107 107),(R (R Z1815 u67 67) u107 107)⟩,⟨(R u62 (R u56 Z2787 56) 62),Z6833,(R u62 (R u56 Z2787 56) 62),(R u62 (R u56 Z2787 56) 62)⟩,⟨Z3875,(R Z7817 u98 98),Z3875,Z3875⟩⟩⟩,⟨⟨⟨(R Z166 u12 12),(R (R Z4707 u63 63) u127 127),(R Z166 u12 12),(R Z166 u12 12)⟩,⟨Z1082,(R (R Z5318 u90 90) u107 107),Z1082,Z1082⟩,⟨(R Z2079 u120 120),(R Z6064 u28 28),(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨(R (R u62 (R Z3194 u30 30) 62) u64 64),(R (R Z7132 u28 28) u40 40),(R (R u62 (R Z3194 u30 30) 62) u64 64),(R (R u62 (R Z3194 u30 30) 62) u64 64)⟩⟩,⟨⟨(R u1 Z396 1),(R Z4994 u109 109),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨Z1341,(R Z5450 u117 117),Z1341,Z1341⟩,⟨(R (R (R Z2450 u107 107) u109 109) u127 127),(R Z6412 u28 28),(R (R (R Z2450 u107 107) u109 109) u127 127),(R (R (R Z2450 u107 107) u109 109) u127 127)⟩,⟨Z3512,(R (R Z7526 u28 28) u40 40),Z3512,Z3512⟩⟩,⟨⟨Z665,(R Z5100 u84 84),Z665,Z665⟩,⟨Z1641,(R Z5618 u107 107),Z1641,Z1641⟩,⟨Z2660,Z6644,Z2660,Z2660⟩,⟨Z3735,(R Z7718 u40 40),Z3735,Z3735⟩⟩,⟨⟨Z864,(R (R (R Z5207 u63 63) u90 90) u127 127),Z864,Z864⟩,⟨Z1851,(R (R (R Z5806 u63 63) u107 107) u127 127),Z1851,Z1851⟩,⟨(R (R (R Z2877 u87 87) u117 117) u127 127),(R Z6856 u98 98),(R (R (R Z2877 u87 87) u117 117) u127 127),(R (R (R Z2877 u87 87) u117 117) u127 127)⟩,⟨(R Z4168 u84 84),(R Z7846 u40 40),(R Z4168 u84 84),(R Z4168 u84 84)⟩⟩⟩,⟨⟨⟨Z268,(R Z4915 u84 84),Z268,Z268⟩,⟨Z1118,(R Z5350 u90 90),Z1118,Z1118⟩,⟨Z2194,(R Z6140 u98 98),Z2194,Z2194⟩,⟨Z3322,(R Z7343 u28 28),Z3322,Z3322⟩⟩,⟨⟨(R u106 (R u76 Z479 76) 106),(R (R (R Z5028 u63 63) u107 107) u127 127),(R u106 (R u76 Z479 76) 106),(R u106 (R u76 Z479 76) 106)⟩,⟨(R (R Z1442 u84 84) u90 90),(R (R Z5493 u63 63) u127 127),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨(R Z2501 u110 110),Z6469,(R Z2501 u110 110),(R Z2501 u110 110)⟩,⟨Z3564,Z7581,Z3564,Z3564⟩⟩,⟨⟨(R Z704 u110 110),(R (R Z5129 u84 84) u107 107),(R Z704 u110 110),(R Z704 u110 110)⟩,⟨(R u1 Z1672 1),(R Z5654 u107 107),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u56 Z2679 56),Z6712,(R u56 Z2679 56),(R u56 Z2679 56)⟩,⟨Z3783,(R Z7750 u28 28),Z3783,Z3783⟩⟩,⟨⟨Z909,(R (R Z5234 u63 63) u127 127),Z909,Z909⟩,⟨Z1888,(R Z5839 u117 117),Z1888,Z1888⟩,⟨(R u57 Z2948 57),Z6895,(R u57 Z2948 57),(R u57 Z2948 57)⟩,(R (R Z4251 u63 63) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4355 u117 117),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R Z915 u90 90),Z5242,(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R Z1919 u109 109),(R (R Z5852 u63 63) u127 127),(R Z1919 u109 109),(R Z1919 u109 109)⟩,⟨(R u121 Z2958 121),Z6948,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨Z289,(R Z4921 u90 90),Z289,Z289⟩,⟨Z1126,(R Z5356 u90 90),Z1126,Z1126⟩,⟨Z2242,Z6240,Z2242,Z2242⟩,⟨Z3333,(R Z7360 u28 28),Z3333,Z3333⟩⟩,⟨⟨(R (R u75 (R Z545 u67 67) 75) u107 107),(R (R (R Z5035 u63 63) u109 109) u127 127),(R (R u75 (R Z545 u67 67) 75) u107 107),(R (R u75 (R Z545 u67 67) 75) u107 107)⟩,⟨(R Z1469 u30 30),(R (R (R Z5505 u63 63) u117 117) u127 127),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨Z2507,Z6480,Z2507,Z2507⟩,⟨Z3572,(R Z7588 u28 28),Z3572,Z3572⟩⟩,⟨⟨(R u7 Z719 7),(R (R (R Z5137 u63 63) u84 84) u127 127),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u65 Z1704 65),(R Z5659 u117 117),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u56 Z2684 56),Z6737,(R u56 Z2684 56),(R u56 Z2684 56)⟩,⟨Z3801,(R Z7756 u28 28),Z3801,Z3801⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u67 67),(R Z4524 u109 109),(R (R u65 Z34 65) u67 67),(R (R u65 Z34 65) u67 67)⟩,⟨Z973,(R (R Z5267 u63 63) u127 127),Z973,Z973⟩,⟨(R (R Z1976 u98 98) u110 110),Z5968,(R (R Z1976 u98 98) u110 110),(R (R Z1976 u98 98) u110 110)⟩,⟨(R u121 Z3046 121),Z6988,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u7 Z317 7),(R Z4945 u90 90),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u56 Z1195 56),(R (R Z5390 u90 90) u109 109),(R u56 Z1195 56),(R u56 Z1195 56)⟩,⟨(R u76 Z2287 76),Z6308,(R u76 Z2287 76),(R u76 Z2287 76)⟩,⟨Z3385,(R Z7451 u28 28),Z3385,Z3385⟩⟩,⟨⟨(R u76 Z588 76),(R Z5062 u84 84),(R u76 Z588 76),(R u76 Z588 76)⟩,⟨Z1554,(R (R Z5551 u107 107) u109 109),Z1554,Z1554⟩,⟨Z2582,Z6529,Z2582,Z2582⟩,⟨Z3617,Z7636,Z3617,Z3617⟩⟩,⟨⟨Z774,(R (R (R Z5168 u84 84) u109 109) u117 117),Z774,Z774⟩,⟨Z1773,(R (R Z5707 u63 63) u127 127),Z1773,Z1773⟩,⟨Z2735,Z6812,Z2735,Z2735⟩,⟨Z3858,(R Z7782 u40 40),Z3858,Z3858⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R (R Z4647 u63 63) u109 109) u127 127),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1046,Z5301,Z1046,Z1046⟩,⟨(R u71 Z2022 71),Z6016,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R Z3120 u122 122),Z7036,(R Z3120 u122 122),(R Z3120 u122 122)⟩⟩,⟨⟨(R u71 Z362 71),Z4977,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u57 Z1245 57),Z5424,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u62 Z2364 62),(R Z6364 u28 28),(R u62 Z2364 62),(R u62 Z2364 62)⟩,⟨Z3469,Z7510,Z3469,Z3469⟩⟩,⟨⟨Z625,(R (R Z5082 u84 84) u90 90),Z625,Z625⟩,⟨(R (R Z1605 u87 87) u127 127),(R (R Z5586 u63 63) u127 127),(R (R Z1605 u87 87) u127 127),(R (R Z1605 u87 87) u127 127)⟩,⟨Z2632,(R Z6584 u40 40),Z2632,Z2632⟩,⟨Z3665,(R Z7695 u28 28),Z3665,Z3665⟩⟩,⟨⟨(R u1 Z823 1),(R Z5193 u90 90),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1821,(R (R Z5746 u63 63) u127 127),Z1821,Z1821⟩,⟨(R u126 Z2816 126),(R Z6841 u28 28),(R u126 Z2816 126),(R u126 Z2816 126)⟩,⟨Z3881,(R Z7825 u40 40),Z3881,Z3881⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z4731 u63 63) u127 127),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R Z1098 u30 30),(R (R Z5332 u90 90) u109 109),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨(R u57 Z2095 57),(R Z6084 u40 40),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u126 Z3203 126),Z7156,(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z5001 u63 63) u127 127),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R (R Z1365 u11 11) u28 28),(R Z5460 u117 117),(R (R Z1365 u11 11) u28 28),(R (R Z1365 u11 11) u28 28)⟩,⟨Z2458,(R Z6431 u40 40),Z2458,Z2458⟩,⟨Z3524,(R Z7540 u98 98),Z3524,Z3524⟩⟩,⟨⟨(R Z677 u30 30),(R (R Z5111 u84 84) u117 117),(R Z677 u30 30),(R Z677 u30 30)⟩,⟨Z1652,(R (R Z5628 u109 109) u117 117),Z1652,Z1652⟩,⟨Z2665,Z6672,Z2665,Z2665⟩,⟨Z3752,(R (R Z7736 u28 28) u40 40),Z3752,Z3752⟩⟩,⟨⟨Z876,Z5215,Z876,Z876⟩,⟨Z1863,(R Z5818 u109 109),Z1863,Z1863⟩,⟨(R (R u56 (R Z2902 u40 40) 56) u64 64),Z6865,(R (R u56 (R Z2902 u40 40) 56) u64 64),(R (R u56 (R Z2902 u40 40) 56) u64 64)⟩,(R Z4184 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4400,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z926,Z5247,Z926,Z926⟩,⟨(R (R Z1923 u109 109) u117 117),(R Z5858 u117 117),(R (R Z1923 u109 109) u117 117),(R (R Z1923 u109 109) u117 117)⟩,⟨(R u121 Z2962 121),Z6956,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z293,(R Z4929 u109 109),Z293,Z293⟩,⟨(R u7 Z1135 7),(R (R Z5364 u90 90) u107 107),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2259,(R Z6256 u28 28),Z2259,Z2259⟩,⟨Z3352,Z7384,Z3352,Z3352⟩⟩,⟨⟨(R u76 (R u75 Z576 75) 76),Z5040,(R u76 (R u75 Z576 75) 76),(R u76 (R u75 Z576 75) 76)⟩,⟨Z1495,(R (R Z5520 u63 63) u127 127),Z1495,Z1495⟩,⟨(R u57 Z2518 57),(R Z6495 u28 28),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3591,(R (R Z7592 u28 28) u40 40),Z3591,Z3591⟩⟩,⟨⟨(R u75 (R u71 Z736 71) 75),(R Z5142 u84 84),(R u75 (R u71 Z736 71) 75),(R u75 (R u71 Z736 71) 75)⟩,⟨Z1724,(R (R (R Z5679 u63 63) u107 107) u127 127),Z1724,Z1724⟩,⟨Z2695,Z6773,Z2695,Z2695⟩,⟨Z3809,(R (R Z7761 u28 28) u40 40),Z3809,Z3809⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4549 u63 63) u127 127),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z980,(R (R Z5281 u107 107) u117 117),Z980,Z980⟩,⟨(R u7 Z1993 7),Z5984,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z3071,(R (R Z6996 u28 28) u40 40),Z3071,Z3071⟩⟩,⟨⟨(R u71 Z324 71),Z4953,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u56 Z1202 56),(R Z5397 u90 90),(R u56 Z1202 56),(R u56 Z1202 56)⟩,⟨Z2304,Z6324,Z2304,Z2304⟩,⟨Z3413,(R Z7474 u40 40),Z3413,Z3413⟩⟩,⟨⟨(R u76 Z592 76),(R Z5068 u84 84),(R u76 Z592 76),(R u76 Z592 76)⟩,⟨Z1565,(R (R (R Z5558 u63 63) u107 107) u127 127),Z1565,Z1565⟩,⟨Z2599,(R Z6543 u28 28),Z2599,Z2599⟩,⟨Z3632,(R Z7646 u28 28),Z3632,Z3632⟩⟩,⟨⟨(R Z783 u12 12),(R (R Z5174 u84 84) u117 117),(R Z783 u12 12),(R Z783 u12 12)⟩,⟨Z1788,(R (R (R Z5724 u63 63) u107 107) u127 127),Z1788,Z1788⟩,⟨Z2772,(R Z6819 u28 28),Z2772,Z2772⟩,⟨Z3862,(R Z7799 u98 98),Z3862,Z3862⟩⟩⟩,⟨⟨⟨Z141,(R (R Z4672 u63 63) u127 127),Z141,Z141⟩,⟨(R (R Z1072 u87 87) u117 117),(R Z5308 u117 117),(R (R Z1072 u87 87) u117 117),(R (R Z1072 u87 87) u117 117)⟩,⟨Z2061,Z6032,Z2061,Z2061⟩,⟨(R u62 (R u57 Z3129 57) 62),Z7089,(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨(R u71 Z366 71),(R Z4982 u107 107),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u121 Z1277 121),Z5436,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2403,(R Z6384 u40 40),Z2403,Z2403⟩,⟨Z3488,Z7515,Z3488,Z3488⟩⟩,⟨⟨(R Z650 u109 109),(R Z5090 u84 84),(R Z650 u109 109),(R Z650 u109 109)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z5593,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2643,Z6600,Z2643,Z2643⟩,⟨Z3677,(R Z7705 u98 98),Z3677,Z3677⟩⟩,⟨⟨(R u65 Z843 65),(R Z5197 u90 90),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1828,(R (R Z5790 u107 107) u109 109),Z1828,Z1828⟩,⟨(R u56 Z2828 56),(R Z6845 u28 28),(R u56 Z2828 56),(R u56 Z2828 56)⟩,⟨Z4104,(R Z7834 u40 40),Z4104,Z4104⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4906 u84 84),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1103,(R (R (R Z5339 u63 63) u90 90) u127 127),Z1103,Z1103⟩,⟨(R u121 (R u106 Z2117 106) 121),Z6100,(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,⟨(R u126 Z3303 126),Z7301,(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨Z440,Z5006,Z440,Z440⟩,⟨(R u75 Z1384 75),(R Z5475 u107 107),(R u75 Z1384 75),(R u75 Z1384 75)⟩,⟨(R (R Z2478 u40 40) u64 64),Z6444,(R (R Z2478 u40 40) u64 64),(R (R Z2478 u40 40) u64 64)⟩,⟨Z3531,Z7563,Z3531,Z3531⟩⟩,⟨⟨Z683,(R (R Z5118 u84 84) u107 107),Z683,Z683⟩,⟨Z1656,(R (R Z5637 u63 63) u127 127),Z1656,Z1656⟩,⟨Z2670,(R Z6677 u40 40),Z2670,Z2670⟩,⟨Z3760,(R (R Z7742 u28 28) u98 98),Z3760,Z3760⟩⟩,⟨⟨Z880,(R (R Z5221 u63 63) u127 127),Z880,Z880⟩,⟨(R Z1867 u98 98),(R (R Z5824 u109 109) u117 117),(R Z1867 u98 98),(R Z1867 u98 98)⟩,⟨(R u57 Z2941 57),Z6871,(R u57 Z2941 57),(R u57 Z2941 57)⟩,(R Z4191 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4452,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z942,Z5253,Z942,Z942⟩,⟨(R Z1945 u40 40),(R (R Z5868 u63 63) u127 127),(R Z1945 u40 40),(R Z1945 u40 40)⟩,⟨(R u62 (R u57 Z2970 57) 62),Z6965,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨Z297,(R (R Z4936 u63 63) u127 127),Z297,Z297⟩,⟨(R u7 Z1143 7),(R (R Z5369 u90 90) u117 117),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u106 Z2279 106),Z6272,(R u106 Z2279 106),(R u106 Z2279 106)⟩,⟨Z3359,Z7396,Z3359,Z3359⟩⟩,⟨⟨(R u76 (R u75 Z580 75) 76),(R (R Z5046 u63 63) u127 127),(R u76 (R u75 Z580 75) 76),(R u76 (R u75 Z580 75) 76)⟩,⟨Z1499,Z5527,Z1499,Z1499⟩,⟨(R u121 Z2542 121),Z6509,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3608,(R Z7596 u28 28),Z3608,Z3608⟩⟩,⟨⟨(R u71 Z745 71),(R (R (R Z5147 u63 63) u84 84) u127 127),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R Z1736 u42 42),(R Z5689 u117 117),(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R (R Z2714 u84 84) u120 120),(R Z6796 u28 28),(R (R Z2714 u84 84) u120 120),(R (R Z2714 u84 84) u120 120)⟩,⟨Z3828,(R Z7766 u28 28),Z3828,Z3828⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R (R Z4617 u63 63) u107 107) u127 127),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z992 u28 28),(R Z5287 u109 109),(R Z992 u28 28),(R Z992 u28 28)⟩,⟨(R u71 Z2007 71),Z5996,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R (R Z3097 u28 28) u64 64),(R Z7015 u98 98),(R (R Z3097 u28 28) u64 64),(R (R Z3097 u28 28) u64 64)⟩⟩,⟨⟨Z334,Z4960,Z334,Z334⟩,⟨(R (R (R Z1230 u84 84) u87 87) u120 120),(R (R Z5404 u90 90) u117 117),(R (R (R Z1230 u84 84) u87 87) u120 120),(R (R (R Z1230 u84 84) u87 87) u120 120)⟩,⟨Z2316,(R Z6332 u40 40),Z2316,Z2316⟩,⟨Z3443,Z7490,Z3443,Z3443⟩⟩,⟨⟨Z606,(R (R Z5073 u84 84) u90 90),Z606,Z606⟩,⟨(R Z1579 u63 63),(R (R (R Z5565 u63 63) u109 109) u127 127),(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨(R (R Z2611 u98 98) u122 122),(R (R Z6551 u28 28) u40 40),(R (R Z2611 u98 98) u122 122),(R (R Z2611 u98 98) u122 122)⟩,⟨Z3642,(R Z7673 u40 40),Z3642,Z3642⟩⟩,⟨⟨(R u76 Z797 76),(R (R Z5179 u84 84) u117 117),(R u76 Z797 76),(R u76 Z797 76)⟩,⟨Z1803,Z5732,Z1803,Z1803⟩,⟨(R u62 Z2781 62),Z6830,(R u62 Z2781 62),(R u62 Z2781 62)⟩,⟨Z3868,(R (R Z7810 u40 40) u98 98),Z3868,Z3868⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),(R (R Z4691 u63 63) u127 127),(R Z163 u12 12),(R Z163 u12 12)⟩,⟨Z1076,(R Z5314 u90 90),Z1076,Z1076⟩,⟨Z2074,Z6052,Z2074,Z2074⟩,⟨(R u62 Z3181 62),Z7112,(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨(R u71 Z370 71),Z4989,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R (R Z1311 u28 28) u30 30),(R Z5445 u107 107),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨(R Z2427 u63 63),Z6400,(R Z2427 u63 63),(R Z2427 u63 63)⟩,⟨Z3501,Z7520,Z3501,Z3501⟩⟩,⟨⟨Z654,(R Z5096 u84 84),Z654,Z654⟩,⟨Z1637,Z5601,Z1637,Z1637⟩,⟨Z2649,Z6632,Z2649,Z2649⟩,⟨Z3729,(R Z7713 u40 40),Z3729,Z3729⟩⟩,⟨⟨(R u65 Z851 65),(R Z5202 u90 90),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1838,(R (R Z5798 u107 107) u117 117),Z1838,Z1838⟩,⟨(R (R (R Z2874 u87 87) u117 117) u120 120),Z6849,(R (R (R Z2874 u87 87) u117 117) u120 120),(R (R (R Z2874 u87 87) u117 117) u120 120)⟩,⟨(R Z4124 u84 84),Z7842,(R Z4124 u84 84),(R Z4124 u84 84)⟩⟩⟩,⟨⟨⟨Z262,(R (R Z4912 u84 84) u107 107),Z262,Z262⟩,⟨Z1109,(R (R Z5344 u90 90) u109 109),Z1109,Z1109⟩,⟨(R (R u106 (R Z2186 u98 98) 106) u122 122),Z6124,(R (R u106 (R Z2186 u98 98) 106) u122 122),(R (R u106 (R Z2186 u98 98) 106) u122 122)⟩,⟨Z3318,(R Z7322 u28 28),Z3318,Z3318⟩⟩,⟨⟨(R (R Z462 u12 12) u42 42),(R (R Z5021 u107 107) u109 109),(R (R Z462 u12 12) u42 42),(R (R Z462 u12 12) u42 42)⟩,⟨Z1427,(R (R Z5484 u109 109) u117 117),Z1427,Z1427⟩,⟨Z2497,Z6460,Z2497,Z2497⟩,⟨Z3547,Z7572,Z3547,Z3547⟩⟩,⟨⟨(R Z701 u110 110),(R (R Z5123 u84 84) u117 117),(R Z701 u110 110),(R Z701 u110 110)⟩,⟨(R u1 Z1663 1),(R (R Z5646 u63 63) u127 127),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2676,Z6700,Z2676,Z2676⟩,⟨Z3776,(R (R Z7746 u28 28) u98 98),Z3776,Z3776⟩⟩,⟨⟨Z885,Z5229,Z885,Z885⟩,⟨Z1873,(R (R (R Z5831 u63 63) u109 109) u127 127),Z1873,Z1873⟩,⟨(R u57 Z2945 57),(R Z6876 u40 40),(R u57 Z2945 57),(R u57 Z2945 57)⟩,Z4232⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R (R Z4467 u63 63) u127 127),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R (R (R Z966 u67 67) u84 84) u87 87),Z5261,(R (R (R Z966 u67 67) u84 84) u87 87),(R (R (R Z966 u67 67) u84 84) u87 87)⟩,⟨(R (R Z1971 u98 98) u110 110),Z5926,(R (R Z1971 u98 98) u110 110),(R (R Z1971 u98 98) u110 110)⟩,⟨(R u57 Z3022 57),Z6980,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u7 Z305 7),(R Z4940 u90 90),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u7 Z1149 7),(R (R Z5383 u90 90) u107 107),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u106 (R u76 Z2283 76) 106),Z6292,(R u106 (R u76 Z2283 76) 106),(R u106 (R u76 Z2283 76) 106)⟩,⟨Z3376,Z7417,Z3376,Z3376⟩⟩,⟨⟨(R u76 Z584 76),(R (R Z5056 u63 63) u127 127),(R u76 Z584 76),(R u76 Z584 76)⟩,⟨(R u126 Z1541 126),Z5535,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2564,(R Z6516 u40 40),Z2564,Z2564⟩,⟨Z3613,Z7616,Z3613,Z3613⟩⟩,⟨⟨(R u71 Z751 71),(R (R (R (R Z5164 u63 63) u84 84) u107 107) u127 127),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1767,Z5696,Z1767,Z1767⟩,⟨Z2722,Z6802,Z2722,Z2722⟩,⟨Z3833,(R Z7770 u98 98),Z3833,Z3833⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4632 u109 109),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1032,(R Z5294 u117 117),Z1032,Z1032⟩,⟨(R u71 Z2016 71),Z6007,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z3116,(R Z7028 u40 40),Z3116,Z3116⟩⟩,⟨⟨(R u7 Z339 7),Z4968,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R (R Z1234 u84 84) u120 120),(R (R (R (R Z5414 u63 63) u90 90) u117 117) u127 127),(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,⟨(R u62 Z2351 62),Z6356,(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3451,Z7497,Z3451,Z3451⟩⟩,⟨⟨Z618,(R (R Z5077 u84 84) u90 90),Z618,Z618⟩,⟨(R Z1600 u87 87),(R (R Z5576 u63 63) u127 127),(R Z1600 u87 87),(R Z1600 u87 87)⟩,⟨Z2620,(R Z6568 u28 28),Z2620,Z2620⟩,⟨Z3649,(R Z7691 u28 28),Z3649,Z3649⟩⟩,⟨⟨Z808,(R Z5185 u84 84),Z808,Z808⟩,⟨(R (R Z1816 u67 67) u107 107),(R Z5739 u117 117),(R (R Z1816 u67 67) u107 107),(R (R Z1816 u67 67) u107 107)⟩,⟨(R u62 Z2789 62),(R Z6834 u40 40),(R u62 Z2789 62),(R u62 Z2789 62)⟩,⟨Z3876,(R Z7818 u40 40),Z3876,Z3876⟩⟩⟩,⟨⟨⟨(R u76 Z182 76),(R (R Z4708 u63 63) u127 127),(R u76 Z182 76),(R u76 Z182 76)⟩,⟨Z1086,(R (R Z5319 u90 90) u109 109),Z1086,Z1086⟩,⟨(R Z2080 u120 120),Z6068,(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨(R u126 Z3195 126),(R Z7135 u28 28),(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨(R u1 Z405 1),Z4995,(R u1 Z405 1),(R u1 Z405 1)⟩,⟨Z1352,(R (R Z5453 u63 63) u127 127),Z1352,Z1352⟩,⟨(R (R Z2451 u109 109) u127 127),Z6416,(R (R Z2451 u109 109) u127 127),(R (R Z2451 u109 109) u127 127)⟩,⟨Z3517,(R Z7527 u28 28),Z3517,Z3517⟩⟩,⟨⟨Z667,(R (R (R Z5101 u63 63) u84 84) u127 127),Z667,Z667⟩,⟨Z1643,(R (R Z5621 u107 107) u117 117),Z1643,Z1643⟩,⟨Z2661,Z6648,Z2661,Z2661⟩,⟨Z3737,(R Z7723 u40 40),Z3737,Z3737⟩⟩,⟨⟨Z866,Z5208,Z866,Z866⟩,⟨Z1852,(R (R (R Z5810 u63 63) u107 107) u127 127),Z1852,Z1852⟩,⟨(R u56 Z2882 56),(R (R Z6858 u40 40) u98 98),(R u56 Z2882 56),(R u56 Z2882 56)⟩,⟨(R Z4171 u84 84),(R Z7847 u40 40),(R Z4171 u84 84),(R Z4171 u84 84)⟩⟩⟩,⟨⟨⟨Z269,(R Z4916 u84 84),Z269,Z269⟩,⟨Z1119,(R (R (R Z5351 u63 63) u90 90) u127 127),Z1119,Z1119⟩,⟨Z2200,(R Z6152 u40 40),Z2200,Z2200⟩,⟨Z3323,Z7347,Z3323,Z3323⟩⟩,⟨⟨(R u106 (R u76 Z481 76) 106),(R Z5030 u109 109),(R u106 (R u76 Z481 76) 106),(R u106 (R u76 Z481 76) 106)⟩,⟨Z1447,(R Z5495 u117 117),Z1447,Z1447⟩,⟨(R Z2502 u110 110),Z6471,(R Z2502 u110 110),(R Z2502 u110 110)⟩,⟨Z3566,Z7582,Z3566,Z3566⟩⟩,⟨⟨Z705,(R Z5131 u84 84),Z705,Z705⟩,⟨(R u65 Z1698 65),(R Z5655 u109 109),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2680,Z6717,Z2680,Z2680⟩,⟨Z3784,(R Z7751 u28 28),Z3784,Z3784⟩⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R Z5238 u107 107),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1893,(R (R Z5842 u63 63) u127 127),Z1893,Z1893⟩,⟨(R u121 Z2954 121),Z6919,(R u121 Z2954 121),(R u121 Z2954 121)⟩,(R Z4308 u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),Z4376,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R (R Z916 u84 84) u90 90),(R Z5243 u117 117),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R Z1920 u117 117),(R Z5853 u117 117),(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R u121 Z2959 121),Z6952,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨Z290,Z4922,Z290,Z290⟩,⟨Z1127,(R Z5357 u90 90),Z1127,Z1127⟩,⟨Z2247,Z6244,Z2247,Z2247⟩,⟨Z3335,Z7364,Z3335,Z3335⟩⟩,⟨⟨(R u76 (R u75 Z573 75) 76),Z5036,(R u76 (R u75 Z573 75) 76),(R u76 (R u75 Z573 75) 76)⟩,⟨(R Z1470 u30 30),(R (R Z5508 u63 63) u127 127),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u57 Z2509 57),Z6484,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3574,(R (R Z7589 u28 28) u98 98),Z3574,Z3574⟩⟩,⟨⟨(R u7 Z720 7),(R (R Z5139 u84 84) u107 107),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R Z1706 u98 98),(R (R Z5662 u63 63) u127 127),(R Z1706 u98 98),(R Z1706 u98 98)⟩,⟨(R u56 Z2685 56),Z6742,(R u56 Z2685 56),(R u56 Z2685 56)⟩,⟨Z3803,(R Z7757 u28 28),Z3803,Z3803⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4528,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z974,(R (R Z5277 u107 107) u109 109),Z974,Z974⟩,⟨Z1977,Z5972,Z1977,Z1977⟩,⟨(R u121 Z3048 121),Z6990,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u71 Z318 71),(R Z4946 u90 90),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u56 Z1197 56),(R (R Z5391 u90 90) u109 109),(R u56 Z1197 56),(R u56 Z1197 56)⟩,⟨(R u76 Z2288 76),(R Z6312 u28 28),(R u76 Z2288 76),(R u76 Z2288 76)⟩,⟨Z3386,Z7455,Z3386,Z3386⟩⟩,⟨⟨(R u76 Z589 76),(R (R Z5064 u84 84) u107 107),(R u76 Z589 76),(R u76 Z589 76)⟩,⟨Z1555,(R Z5552 u107 107),Z1555,Z1555⟩,⟨Z2585,Z6532,Z2585,Z2585⟩,⟨Z3618,Z7637,Z3618,Z3618⟩⟩,⟨⟨(R Z779 u12 12),(R (R Z5170 u84 84) u109 109),(R Z779 u12 12),(R Z779 u12 12)⟩,⟨Z1777,(R (R Z5717 u107 107) u109 109),Z1777,Z1777⟩,⟨Z2740,Z6814,Z2740,Z2740⟩,⟨Z3859,(R Z7787 u40 40),Z3859,Z3859⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R (R Z4648 u63 63) u109 109) u127 127),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1047,(R (R Z5302 u63 63) u127 127),Z1047,Z1047⟩,⟨(R u71 Z2023 71),Z6020,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R Z3121 u122 122),Z7062,(R Z3121 u122 122),(R Z3121 u122 122)⟩⟩,⟨⟨(R u71 Z363 71),(R (R Z4978 u63 63) u127 127),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u57 Z1248 57),Z5425,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u62 Z2368 62),Z6368,(R u62 Z2368 62),(R u62 Z2368 62)⟩,⟨Z3470,(R Z7512 u28 28),Z3470,Z3470⟩⟩,⟨⟨Z646,(R (R Z5083 u84 84) u90 90),Z646,Z646⟩,⟨Z1606,Z5587,Z1606,Z1606⟩,⟨Z2634,Z6588,Z2634,Z2634⟩,⟨Z3668,(R Z7696 u28 28),Z3668,Z3668⟩⟩,⟨⟨(R u1 Z825 1),(R Z5194 u90 90),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1822,(R Z5748 u117 117),Z1822,Z1822⟩,⟨(R u126 Z2818 126),(R Z6842 u28 28),(R u126 Z2818 126),(R u126 Z2818 126)⟩,⟨Z4068,Z7827,Z4068,Z4068⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z4732 u63 63) u127 127),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R Z1100 u30 30),(R Z5333 u90 90),(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨(R u57 Z2100 57),Z6092,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u126 Z3208 126),(R Z7158 u40 40),(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R u75 (R u65 Z424 65) 75),(R Z5003 u107 107),(R u75 (R u65 Z424 65) 75),(R u75 (R u65 Z424 65) 75)⟩,⟨Z1372,Z5462,Z1372,Z1372⟩,⟨Z2461,(R Z6432 u40 40),Z2461,Z2461⟩,⟨Z3527,(R Z7545 u98 98),Z3527,Z3527⟩⟩,⟨⟨(R Z678 u30 30),(R Z5113 u84 84),(R Z678 u30 30),(R Z678 u30 30)⟩,⟨Z1653,(R (R (R Z5631 u63 63) u109 109) u127 127),Z1653,Z1653⟩,⟨Z2666,(R Z6673 u40 40),Z2666,Z2666⟩,⟨Z3754,(R Z7737 u28 28),Z3754,Z3754⟩⟩,⟨⟨Z877,Z5216,Z877,Z877⟩,⟨Z1864,(R (R Z5819 u109 109) u117 117),Z1864,Z1864⟩,⟨(R (R u56 (R Z2904 u40 40) 56) u64 64),Z6867,(R (R u56 (R Z2904 u40 40) 56) u64 64),(R (R u56 (R Z2904 u40 40) 56) u64 64)⟩,(R (R (R Z4185 u63 63) u84 84) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4408 u117 117),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z938,(R Z5249 u107 107),Z938,Z938⟩,⟨Z1924,(R (R (R Z5859 u63 63) u117 117) u127 127),Z1924,Z1924⟩,⟨(R u121 Z2963 121),Z6957,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z294,Z4930,Z294,Z294⟩,⟨(R u7 Z1137 7),(R (R Z5365 u90 90) u109 109),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R (R Z2264 u12 12) u42 42),Z6260,(R (R Z2264 u12 12) u42 42),(R (R Z2264 u12 12) u42 42)⟩,⟨Z3353,Z7387,Z3353,Z3353⟩⟩,⟨⟨(R u76 (R u75 Z577 75) 76),(R (R Z5041 u63 63) u127 127),(R u76 (R u75 Z577 75) 76),(R u76 (R u75 Z577 75) 76)⟩,⟨Z1496,Z5521,Z1496,Z1496⟩,⟨(R u57 Z2521 57),Z6500,(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3593,(R Z7593 u28 28),Z3593,Z3593⟩⟩,⟨⟨(R u71 Z739 71),(R Z5143 u84 84),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1725,(R Z5680 u109 109),Z1725,Z1725⟩,⟨Z2700,Z6787,Z2700,Z2700⟩,⟨Z3823,(R (R Z7762 u28 28) u40 40),Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4551 u63 63) u127 127),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z982,(R Z5283 u107 107),Z982,Z982⟩,⟨(R u7 Z1995 7),Z5988,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R Z3092 u64 64),(R Z6999 u28 28),(R Z3092 u64 64),(R Z3092 u64 64)⟩⟩,⟨⟨(R u71 Z326 71),Z4955,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1203,(R (R Z5399 u90 90) u117 117),Z1203,Z1203⟩,⟨Z2308,Z6325,Z2308,Z2308⟩,⟨Z3415,Z7476,Z3415,Z3415⟩⟩,⟨⟨(R u76 Z598 76),(R (R Z5069 u84 84) u117 117),(R u76 Z598 76),(R u76 Z598 76)⟩,⟨Z1574,(R Z5559 u109 109),Z1574,Z1574⟩,⟨(R (R Z2607 u98 98) u122 122),(R Z6544 u28 28),(R (R Z2607 u98 98) u122 122),(R (R Z2607 u98 98) u122 122)⟩,⟨Z3633,(R (R Z7647 u28 28) u40 40),Z3633,Z3633⟩⟩,⟨⟨(R u76 Z785 76),(R Z5176 u84 84),(R u76 Z785 76),(R u76 Z785 76)⟩,⟨Z1790,(R Z5725 u109 109),Z1790,Z1790⟩,⟨(R u62 (R u56 Z2774 56) 62),Z6820,(R u62 (R u56 Z2774 56) 62),(R u62 (R u56 Z2774 56) 62)⟩,⟨Z3863,(R Z7801 u98 98),Z3863,Z3863⟩⟩⟩,⟨⟨⟨Z157,(R Z4679 u117 117),Z157,Z157⟩,⟨(R (R Z1073 u87 87) u117 117),(R (R (R Z5309 u63 63) u117 117) u127 127),(R (R Z1073 u87 87) u117 117),(R (R Z1073 u87 87) u117 117)⟩,⟨Z2067,Z6040,Z2067,Z2067⟩,⟨(R u62 (R u57 Z3130 57) 62),Z7096,(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨(R u71 Z367 71),(R Z4983 u109 109),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u121 Z1279 121),Z5437,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2406,Z6392,Z2406,Z2406⟩,⟨Z3489,Z7516,Z3489,Z3489⟩⟩,⟨⟨(R Z651 u109 109),(R Z5091 u84 84),(R Z651 u109 109),(R Z651 u109 109)⟩,⟨(R (R Z1630 u30 30) u64 64),(R (R Z5597 u63 63) u127 127),(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,⟨Z2645,(R Z6604 u98 98),Z2645,Z2645⟩,⟨Z3703,(R Z7706 u98 98),Z3703,Z3703⟩⟩,⟨⟨(R u65 Z845 65),(R (R Z5199 u90 90) u107 107),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1832,(R (R (R Z5792 u107 107) u109 109) u117 117),Z1832,Z1832⟩,⟨(R u56 Z2832 56),(R Z6846 u28 28),(R u56 Z2832 56),(R u56 Z2832 56)⟩,⟨(R Z4108 u117 117),(R Z7835 u40 40),(R Z4108 u117 117),(R Z4108 u117 117)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4907 u84 84),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1105,(R Z5340 u90 90),Z1105,Z1105⟩,⟨(R u121 (R u106 Z2119 106) 121),Z6108,(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,⟨(R u126 Z3306 126),Z7309,(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨Z446,Z5007,Z446,Z446⟩,⟨Z1385,(R (R (R Z5480 u63 63) u107 107) u127 127),Z1385,Z1385⟩,⟨(R (R Z2480 u40 40) u64 64),Z6448,(R (R Z2480 u40 40) u64 64),(R (R Z2480 u40 40) u64 64)⟩,⟨Z3534,Z7565,Z3534,Z3534⟩⟩,⟨⟨Z689,(R (R Z5119 u84 84) u109 109),Z689,Z689⟩,⟨Z1657,(R Z5639 u117 117),Z1657,Z1657⟩,⟨(R u56 Z2671 56),(R Z6680 u40 40),(R u56 Z2671 56),(R u56 Z2671 56)⟩,⟨Z3762,(R (R (R Z7743 u28 28) u40 40) u98 98),Z3762,Z3762⟩⟩,⟨⟨Z881,Z5222,Z881,Z881⟩,⟨(R Z1868 u98 98),(R Z5826 u109 109),(R Z1868 u98 98),(R Z1868 u98 98)⟩,⟨(R u57 Z2942 57),Z6873,(R u57 Z2942 57),(R u57 Z2942 57)⟩,Z4195⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4453 u117 117),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z943,(R Z5254 u117 117),Z943,Z943⟩,⟨(R Z1948 u40 40),(R (R (R Z5871 u63 63) u117 117) u127 127),(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨(R u62 (R u57 Z2972 57) 62),Z6975,(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨Z298,(R Z4937 u90 90),Z298,Z298⟩,⟨(R u7 Z1145 7),(R Z5371 u90 90),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u106 Z2280 106),(R Z6276 u40 40),(R u106 Z2280 106),(R u106 Z2280 106)⟩,⟨Z3372,Z7400,Z3372,Z3372⟩⟩,⟨⟨(R u76 (R u75 Z581 75) 76),(R Z5047 u117 117),(R u76 (R u75 Z581 75) 76),(R u76 (R u75 Z581 75) 76)⟩,⟨(R u126 Z1530 126),(R (R Z5531 u63 63) u127 127),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨(R u121 Z2547 121),Z6511,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3609,Z7599,Z3609,Z3609⟩⟩,⟨⟨(R u71 Z746 71),(R (R (R Z5157 u84 84) u107 107) u109 109),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R Z1738 u42 42),Z5691,(R Z1738 u42 42),(R Z1738 u42 42)⟩,⟨(R (R Z2715 u84 84) u120 120),(R Z6798 u98 98),(R (R Z2715 u84 84) u120 120),(R (R Z2715 u84 84) u120 120)⟩,⟨Z3829,(R Z7767 u28 28),Z3829,Z3829⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R (R Z4619 u63 63) u107 107) u127 127),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z994 u28 28),(R (R Z5288 u109 109) u117 117),(R Z994 u28 28),(R Z994 u28 28)⟩,⟨(R u71 Z2010 71),(R Z6000 u98 98),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨Z3106,Z7021,Z3106,Z3106⟩⟩,⟨⟨(R u7 Z335 7),(R Z4962 u117 117),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R (R (R Z1231 u84 84) u87 87) u120 120),(R Z5406 u90 90),(R (R (R Z1231 u84 84) u87 87) u120 120),(R (R (R Z1231 u84 84) u87 87) u120 120)⟩,⟨Z2318,Z6340,Z2318,Z2318⟩,⟨Z3445,(R Z7491 u28 28),Z3445,Z3445⟩⟩,⟨⟨Z609,(R (R Z5074 u84 84) u90 90),Z609,Z609⟩,⟨Z1580,(R Z5568 u117 117),Z1580,Z1580⟩,⟨(R (R Z2612 u98 98) u122 122),(R (R Z6552 u28 28) u40 40),(R (R Z2612 u98 98) u122 122),(R (R Z2612 u98 98) u122 122)⟩,⟨Z3644,Z7687,Z3644,Z3644⟩⟩,⟨⟨Z800,(R Z5181 u84 84),Z800,Z800⟩,⟨(R (R Z1813 u67 67) u107 107),(R Z5734 u117 117),(R (R Z1813 u67 67) u107 107),(R (R Z1813 u67 67) u107 107)⟩,⟨(R u62 (R u56 Z2783 56) 62),(R Z6831 u98 98),(R u62 (R u56 Z2783 56) 62),(R u62 (R u56 Z2783 56) 62)⟩,⟨Z3873,(R Z7812 u98 98),Z3873,Z3873⟩⟩⟩,⟨⟨⟨Z164,(R (R Z4692 u63 63) u127 127),Z164,Z164⟩,⟨Z1077,(R Z5315 u90 90),Z1077,Z1077⟩,⟨(R Z2077 u120 120),Z6056,(R Z2077 u120 120),(R Z2077 u120 120)⟩,⟨(R u62 Z3182 62),Z7122,(R u62 Z3182 62),(R u62 Z3182 62)⟩⟩,⟨⟨Z387,(R (R Z4990 u63 63) u127 127),Z387,Z387⟩,⟨(R Z1312 u28 28),Z5447,(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨(R (R (R Z2448 u107 107) u109 109) u127 127),Z6404,(R (R (R Z2448 u107 107) u109 109) u127 127),(R (R (R Z2448 u107 107) u109 109) u127 127)⟩,⟨Z3505,Z7521,Z3505,Z3505⟩⟩,⟨⟨Z657,(R Z5097 u84 84),Z657,Z657⟩,⟨Z1638,(R Z5604 u117 117),Z1638,Z1638⟩,⟨Z2656,(R Z6636 u40 40),Z2656,Z2656⟩,⟨Z3730,Z7714,Z3730,Z3730⟩⟩,⟨⟨(R u65 Z853 65),(R (R Z5204 u90 90) u117 117),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1849,(R (R (R Z5801 u63 63) u107 107) u127 127),Z1849,Z1849⟩,⟨(R (R (R (R Z2875 u87 87) u117 117) u120 120) u127 127),Z6850,(R (R (R (R Z2875 u87 87) u117 117) u120 120) u127 127),(R (R (R (R Z2875 u87 87) u117 117) u120 120) u127 127)⟩,⟨(R Z4136 u84 84),(R Z7843 u40 40),(R Z4136 u84 84),(R Z4136 u84 84)⟩⟩⟩,⟨⟨⟨Z265,(R (R Z4913 u84 84) u109 109),Z265,Z265⟩,⟨Z1114,(R Z5345 u90 90),Z1114,Z1114⟩,⟨(R (R (R u106 (R Z2187 u98 98) 106) u110 110) u122 122),(R Z6132 u28 28),(R (R (R u106 (R Z2187 u98 98) 106) u110 110) u122 122),(R (R (R u106 (R Z2187 u98 98) 106) u110 110) u122 122)⟩,⟨Z3319,Z7326,Z3319,Z3319⟩⟩,⟨⟨(R u106 (R u76 Z470 76) 106),(R Z5023 u107 107),(R u106 (R u76 Z470 76) 106),(R u106 (R u76 Z470 76) 106)⟩,⟨(R u76 Z1430 76),(R (R (R Z5487 u63 63) u109 109) u127 127),(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨Z2498,(R Z6464 u98 98),Z2498,Z2498⟩,⟨Z3550,(R Z7578 u28 28),Z3550,Z3550⟩⟩,⟨⟨(R Z702 u110 110),(R Z5125 u84 84),(R Z702 u110 110),(R Z702 u110 110)⟩,⟨(R u1 Z1666 1),(R (R (R Z5649 u63 63) u117 117) u127 127),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u56 Z2677 56),Z6708,(R u56 Z2677 56),(R u56 Z2677 56)⟩,⟨Z3778,(R Z7748 u28 28),Z3778,Z3778⟩⟩,⟨⟨Z887,(R Z5231 u117 117),Z887,Z887⟩,⟨Z1876,(R (R (R (R Z5834 u63 63) u109 109) u117 117) u127 127),Z1876,Z1876⟩,⟨(R u57 Z2946 57),Z6878,(R u57 Z2946 57),(R u57 Z2946 57)⟩,(R Z4239 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4472,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R (R Z967 u67 67) u84 84),Z5262,(R (R Z967 u67 67) u84 84),(R (R Z967 u67 67) u84 84)⟩,⟨(R (R Z1972 u98 98) u110 110),Z5930,(R (R Z1972 u98 98) u110 110),(R (R Z1972 u98 98) u110 110)⟩,⟨(R u57 Z3032 57),(R Z6982 u28 28),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u7 Z306 7),(R Z4941 u90 90),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1182,(R (R Z5384 u90 90) u107 107),Z1182,Z1182⟩,⟨(R u106 (R u76 Z2284 76) 106),Z6296,(R u106 (R u76 Z2284 76) 106),(R u106 (R u76 Z2284 76) 106)⟩,⟨Z3378,Z7428,Z3378,Z3378⟩⟩,⟨⟨(R u76 Z585 76),(R (R Z5057 u84 84) u90 90),(R u76 Z585 76),(R u76 Z585 76)⟩,⟨(R u126 Z1542 126),(R Z5538 u117 117),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨Z2570,Z6520,Z2570,Z2570⟩,⟨Z3614,(R Z7618 u40 40),Z3614,Z3614⟩⟩,⟨⟨Z758,(R (R Z5165 u84 84) u109 109),Z758,Z758⟩,⟨Z1768,(R (R Z5697 u63 63) u127 127),Z1768,Z1768⟩,⟨Z2723,Z6807,Z2723,Z2723⟩,⟨Z3835,(R Z7772 u98 98),Z3835,Z3835⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4636 u109 109) u117 117),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1038,Z5296,Z1038,Z1038⟩,⟨(R u71 Z2018 71),Z6008,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z3117,Z7031,Z3117,Z3117⟩⟩,⟨⟨(R u7 Z340 7),(R Z4971 u109 109),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1235,(R (R (R Z5417 u63 63) u90 90) u127 127),Z1235,Z1235⟩,⟨(R u62 Z2356 62),Z6357,(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨Z3454,Z7505,Z3454,Z3454⟩⟩,⟨⟨Z620,(R (R (R Z5079 u84 84) u90 90) u107 107),Z620,Z620⟩,⟨(R (R Z1601 u87 87) u127 127),(R Z5577 u117 117),(R (R Z1601 u87 87) u127 127),(R (R Z1601 u87 87) u127 127)⟩,⟨Z2623,(R Z6572 u98 98),Z2623,Z2623⟩,⟨Z3651,(R (R Z7692 u28 28) u40 40),Z3651,Z3651⟩⟩,⟨⟨Z811,(R (R (R Z5186 u63 63) u84 84) u127 127),Z811,Z811⟩,⟨(R (R Z1817 u67 67) u107 107),Z5741,(R (R Z1817 u67 67) u107 107),(R (R Z1817 u67 67) u107 107)⟩,⟨(R u62 Z2790 62),Z6835,(R u62 Z2790 62),(R u62 Z2790 62)⟩,⟨Z3877,Z7819,Z3877,Z3877⟩⟩⟩,⟨⟨⟨(R (R Z190 u67 67) u84 84),(R Z4716 u117 117),(R (R Z190 u67 67) u84 84),(R (R Z190 u67 67) u84 84)⟩,⟨Z1088,(R Z5320 u90 90),Z1088,Z1088⟩,⟨(R Z2081 u120 120),(R Z6072 u98 98),(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨(R u126 Z3197 126),Z7139,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R u75 (R u65 Z415 65) 75),Z4997,(R u75 (R u65 Z415 65) 75),(R u75 (R u65 Z415 65) 75)⟩,⟨Z1359,(R Z5455 u107 107),Z1359,Z1359⟩,⟨(R (R Z2452 u107 107) u127 127),(R Z6420 u98 98),(R (R Z2452 u107 107) u127 127),(R (R Z2452 u107 107) u127 127)⟩,⟨Z3519,(R Z7528 u28 28),Z3519,Z3519⟩⟩,⟨⟨Z670,(R Z5104 u84 84),Z670,Z670⟩,⟨Z1646,(R (R (R Z5624 u63 63) u107 107) u127 127),Z1646,Z1646⟩,⟨Z2662,Z6652,Z2662,Z2662⟩,⟨Z3738,Z7728,Z3738,Z3738⟩⟩,⟨⟨Z868,Z5210,Z868,Z868⟩,⟨Z1854,(R (R (R (R Z5813 u63 63) u107 107) u117 117) u127 127),Z1854,Z1854⟩,⟨(R u56 Z2885 56),(R Z6859 u98 98),(R u56 Z2885 56),(R u56 Z2885 56)⟩,⟨(R Z4172 u84 84),(R Z7848 u40 40),(R Z4172 u84 84),(R Z4172 u84 84)⟩⟩⟩,⟨⟨⟨Z270,(R (R Z4917 u84 84) u117 117),Z270,Z270⟩,⟨Z1123,(R Z5352 u90 90),Z1123,Z1123⟩,⟨Z2206,Z6160,Z2206,Z2206⟩,⟨Z3326,(R Z7356 u28 28),Z3326,Z3326⟩⟩,⟨⟨(R u106 Z484 106),(R Z5031 u109 109),(R u106 Z484 106),(R u106 Z484 106)⟩,⟨Z1459,Z5497,Z1459,Z1459⟩,⟨(R Z2503 u110 110),Z6472,(R Z2503 u110 110),(R Z2503 u110 110)⟩,⟨Z3568,(R Z7583 u40 40),Z3568,Z3568⟩⟩,⟨⟨(R u7 Z707 7),(R Z5132 u84 84),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u65 Z1700 65),Z5656,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2681,Z6719,Z2681,Z2681⟩,⟨Z3786,(R Z7752 u28 28),Z3786,Z3786⟩⟩,⟨⟨(R (R Z912 u84 84) u90 90),(R Z5239 u109 109),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z1895,(R (R Z5846 u63 63) u127 127),Z1895,Z1895⟩,⟨(R u121 Z2955 121),Z6920,(R u121 Z2955 121),(R u121 Z2955 121)⟩,(R (R (R Z4309 u63 63) u90 90) u127 127)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33352 ok33352)
