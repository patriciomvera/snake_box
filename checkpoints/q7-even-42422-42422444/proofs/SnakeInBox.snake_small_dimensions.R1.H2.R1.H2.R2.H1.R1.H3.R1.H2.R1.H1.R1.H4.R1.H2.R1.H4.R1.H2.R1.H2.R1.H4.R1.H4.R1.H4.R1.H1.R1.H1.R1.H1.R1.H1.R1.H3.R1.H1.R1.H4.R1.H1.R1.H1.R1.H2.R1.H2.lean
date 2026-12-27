import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R1_H1_R1_H1_R1_H2_R1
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
private def s24838 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 9329000488) (lf 286725) (lf 286725)) (node (lf 88858040197222780681601030) (lf 105558888153128) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 14966989007) (lf 16643981418) (lf 14966989007) (lf 14966989007)) (node (lf 7986798679) (lf 7010456379322219577356) (lf 7986798679) (lf 7986798679))) (node (node (lf 6346382602072256233604) (lf 954868679756480523) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 7449468967) (lf 7822284272944942678060) (lf 7449468967) (lf 7449468967)) (node (lf 53332287348821) (lf 1103472078591655956) (lf 53332287348821) (lf 53332287348821)) (node (lf 3326223) (lf 8781388850795878055956) (lf 3326223) (lf 3326223))) (node (node (lf 116558702747794) (lf 125353654517850) (lf 116558702747794) (lf 116558702747794)) (node (lf 136902151184567) (lf 1026920777310191670) (lf 136902151184567) (lf 136902151184567)) (node (lf 12986944728738600517712) (lf 891789696731021320) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3490121) (lf 747682203089240090) (lf 3490121) (lf 3490121))) (node (node (lf 990895282651824268) (lf 10469720092) (lf 990895282651824268) (lf 990895282651824268)) (node (lf 125908377215173) (lf 1026926274868330560) (lf 125908377215173) (lf 125908377215173)) (node (lf 2040009) (lf 972868784883023880) (lf 2040009) (lf 2040009)) (node (lf 3391869) (lf 7969930278730879074340) (lf 3391869) (lf 3391869)))) (node (node (node (lf 1597603) (lf 1008900880973791243) (lf 1597603) (lf 1597603)) (node (lf 1333091880732508168) (lf 704552) (lf 1333091880732508168) (lf 1333091880732508168)) (node (lf 14027399313) (lf 126450683035734) (lf 14027399313) (lf 14027399313)) (node (lf 1007723) (lf 7453232280287582666764) (lf 1007723) (lf 1007723))) (node (node (lf 1695883) (lf 109960491614280) (lf 1695883) (lf 1695883)) (node (lf 91880723694654925561987088) (lf 11543461932) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 66526963769417) (lf 1103473179177041956) (lf 66526963769417) (lf 66526963769417)) (node (lf 3195173) (lf 6272586621870053474326) (lf 3195173) (lf 3195173))) (node (node (lf 2214780949) (lf 136347495776267) (lf 2214780949) (lf 2214780949)) (node (lf 35738356244535) (lf 1026926274868150330) (lf 35738356244535) (lf 35738356244535)) (node (lf 6778806339) (lf 936830091722391560) (lf 6778806339) (lf 6778806339)) (node (lf 3424599) (lf 747687700647411744) (lf 3424599) (lf 3424599))) (node (node (lf 14966579351) (lf 1008892084881145884) (lf 14966579351) (lf 14966579351)) (node (lf 98531217785703672605851654) (lf 954873077937373256) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1957999) (lf 118759604551688) (lf 1957999) (lf 1957999)) (node (lf 819740903148535836) (lf 7969876236634862157862) (lf 819740903148535836) (lf 819740903148535836)))) (node (node (node (lf 13221666949) (lf 1008906378532012043) (lf 13221666949) (lf 13221666949)) (node (lf 24741897609229) (lf 136347495612456) (lf 24741897609229) (lf 24741897609229)) (node (lf 51133264076869) (lf 8486529217773582450784) (lf 51133264076869) (lf 51133264076869)) (node (lf 16577716415) (lf 7231799298206673846292) (lf 16577716415) (lf 16577716415))) (node (node (lf 3288604689) (lf 15301640203) (lf 3288604689) (lf 3288604689)) (node (lf 417811) (lf 94565114265644) (lf 417811) (lf 417811)) (node (lf 51133398212635) (lf 1103478677137915946) (lf 51133398212635) (lf 51133398212635)) (node (lf 3522861) (lf 6272631657866327261206) (lf 3522861) (lf 3522861))) (node (node (lf 50031738724379) (lf 7822194192156302082076) (lf 50031738724379) (lf 50031738724379)) (node (lf 175926222913568) (lf 116554004594746) (lf 175926222913568) (lf 175926222913568)) (node (lf 15906676901) (lf 1071939182068416520) (lf 15906676901) (lf 15906676901)) (node (lf 3391845) (lf 118759604551712) (lf 3391845) (lf 3391845))) (node (node (lf 3422871587) (lf 900814488306286632) (lf 3422871587) (lf 3422871587)) (node (lf 44535120437257) (lf 9150593976835685220424) (lf 44535120437257) (lf 44535120437257)) (node (lf 1941681) (lf 999913472794427400) (lf 1941681) (lf 1941681)) (node (lf 85767946993675) (lf 7969885249331675054128) (lf 85767946993675) (lf 85767946993675)))) (node (node (node (lf 106507) (lf 116557561364538) (lf 106507) (lf 106507)) (node (lf 130303739076749) (lf 7379517379178834346028) (lf 130303739076749) (lf 130303739076749)) (node (lf 9003002018649834406036) (lf 16443179016) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 3449251) (lf 792714901499150356) (lf 3449251) (lf 3449251))) (node (node (lf 14161191059) (lf 1008922874092453972) (lf 14161191059) (lf 14161191059)) (node (lf 11437512784544503578646) (lf 8412616117599299239990) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 15101304989) (lf 1103500669249847366) (lf 15101304989) (lf 15101304989)) (node (lf 3440955) (lf 891813891356016662) (lf 3440955) (lf 3440955))) (node (node (lf 10478164982626875818004) (lf 864776896133988380) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 6644359235) (lf 8412616123096857378880) (lf 6644359235) (lf 6644359235)) (node (lf 16040911015) (lf 118753161641992) (lf 16040911015) (lf 16040911015)) (node (lf 3482023) (lf 7231889378995314442276) (lf 3482023) (lf 3482023))) (node (node (lf 55528357437477) (lf 100061598367784) (lf 55528357437477) (lf 55528357437477)) (node (lf 13826089098) (lf 868438) (lf 13826089098) (lf 13826089098)) (node (lf 2007267) (lf 7674512144379207122956) (lf 2007267) (lf 2007267)) (node (lf 105562176487464) (lf 8191327254005001420868) (lf 105562176487464) (lf 105562176487464))))) (node (node (node (node (lf 1138821) (lf 94561892663307) (lf 1138821) (lf 1138821)) (node (lf 100617059360931) (lf 1035933474257109032) (lf 100617059360931) (lf 100617059360931)) (node (lf 16040714443) (lf 116555346788436) (lf 16040714443) (lf 16040714443)) (node (lf 16712130743) (lf 7969687071156861091852) (lf 16712130743) (lf 16712130743))) (node (node (lf 774704907278172292) (lf 105559156588555) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 12819243183) (lf 8486367059599694495788) (lf 12819243183) (lf 12819243183)) (node (lf 53332287348809) (lf 1103472078725873686) (lf 53332287348809) (lf 53332287348809)) (node (lf 3490073) (lf 7969741118750436147220) (lf 3490073) (lf 3490073))) (node (node (lf 3691175955) (lf 136347495645195) (lf 3691175955) (lf 3691175955)) (node (lf 16644513974) (lf 1008906378532306998) (lf 16644513974) (lf 16644513974)) (node (lf 123710025212121) (lf 1071933684510195720) (lf 123710025212121) (lf 123710025212121)) (node (lf 3342667) (lf 882790193923620890) (lf 3342667) (lf 3342667))) (node (node (lf 4228128799) (lf 10469851164) (lf 4228128799) (lf 4228128799)) (node (lf 1026930679425286276) (lf 8412724209487914467392) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 61030076604459) (lf 882798990016725000) (lf 61030076604459) (lf 61030076604459)) (node (lf 3506557) (lf 7305703377987562766374) (lf 3506557) (lf 3506557)))) (node (node (node (lf 2483101701) (lf 100064886734902) (lf 2483101701) (lf 2483101701)) (node (lf 58827831877675) (lf 15435874344) (lf 58827831877675) (lf 58827831877675)) (node (lf 5839167571) (lf 123152416637014) (lf 5839167571) (lf 5839167571)) (node (lf 1007709) (lf 7969786150348663422988) (lf 1007709) (lf 1007709))) (node (node (lf 1433759) (lf 1035937874518523976) (lf 1433759) (lf 1433759)) (node (lf 106114751783085) (lf 11543593004) (lf 106114751783085) (lf 106114751783085)) (node (lf 123709622493385) (lf 1103486373316771876) (lf 123709622493385) (lf 123709622493385)) (node (lf 3227943) (lf 747680004065984534) (lf 3227943) (lf 3227943))) (node (node (lf 5972959255) (lf 900805692213231644) (lf 5972959255) (lf 5972959255)) (node (lf 11732412989545260630046) (lf 1008916274136809530) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 15504007331) (lf 693636807732150280) (lf 15504007331) (lf 15504007331)) (node (lf 3440987) (lf 972867685371379744) (lf 3440987) (lf 3440987))) (node (node (lf 4362346525) (lf 1116978477548650524) (lf 4362346525) (lf 4362346525)) (node (lf 8486430125394151096454) (lf 1026930672914841672) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1648378493627121710) (lf 972881979022753800) (lf 1648378493627121710) (lf 1648378493627121710)) (node (lf 864776894657298443) (lf 8191327237512327004198) (lf 864776894657298443) (lf 864776894657298443)))) (node (node (node (lf 188423) (lf 100064618692662) (lf 188423) (lf 188423)) (node (lf 11068532857727317475340) (lf 7114276904) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 12544200348022960848916) (lf 134704670924888) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 16510599358) (lf 8191029990041315360788) (lf 16510599358) (lf 16510599358))) (node (node (lf 14026940557) (lf 868363) (lf 14026940557) (lf 14026940557)) (node (lf 100067571941522) (lf 9150611975841031946284) (lf 100067571941522) (lf 100067571941522)) (node (lf 104576584825608357357961242) (lf 1103500667773452336) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3326257) (lf 6494001593950499291158) (lf 3326257) (lf 3326257))) (node (node (lf 85232590957989897477251082) (lf 7379517370382741323804) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 106115557171377) (lf 123151745466426) (lf 106115557171377) (lf 106115557171377)) (node (lf 56631493189671) (lf 882790193923571720) (lf 56631493189671) (lf 56631493189671)) (node (lf 3539301) (lf 972885277557686304) (lf 3539301) (lf 3539301))) (node (node (lf 12013838499) (lf 94564040146984) (lf 12013838499) (lf 12013838499)) (node (lf 114912455614661) (lf 1117002666804592712) (lf 114912455614661) (lf 114912455614661)) (node (lf 1007735) (lf 5534689831825006821388) (lf 1007735) (lf 1007735)) (node (lf 1008892087766876188) (lf 972885284000301124) (lf 1008892087766876188) (lf 1008892087766876188)))) (node (node (node (lf 1155211) (lf 9060433978) (lf 1155211) (lf 1155211)) (node (lf 8707709976289488486540) (lf 8412535047308448284716) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 52232775721031) (lf 134704133701640) (lf 52232775721031) (lf 52232775721031)) (node (lf 3211529) (lf 891794094777696276) (lf 3211529) (lf 3211529))) (node (node (lf 12013756563) (lf 9060434006) (lf 12013756563) (lf 12013756563)) (node (lf 105015777091735) (lf 12214517814) (lf 105015777091735) (lf 105015777091735)) (node (lf 53332690001999) (lf 1103503968455868496) (lf 53332690001999) (lf 53332690001999)) (node (lf 3244351) (lf 7969849206241004863510) (lf 3244351) (lf 3244351))) (node (node (lf 86322065875085) (lf 9150449837458353291292) (lf 86322065875085) (lf 86322065875085)) (node (lf 15235326147) (lf 12885606464) (lf 15235326147) (lf 15235326147)) (node (lf 135805726941383) (lf 792723697592205320) (lf 135805726941383) (lf 135805726941383)) (node (lf 3539315) (lf 7231916400593078714404) (lf 3539315) (lf 3539315))) (node (node (lf 6778298373) (lf 105557411708968) (lf 6778298373) (lf 6778298373)) (node (lf 5436465227) (lf 15435874394) (lf 5436465227) (lf 5436465227)) (node (lf 2023603) (lf 5682272791614206427148) (lf 2023603) (lf 2023603)) (node (lf 327691) (lf 7969930297422576746566) (lf 327691) (lf 327691))))) (node (node (node (node (lf 1204359) (lf 954857684640038923) (lf 1204359) (lf 1204359)) (node (lf 1035927981531652230) (lf 109956934729768) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 1712209) (lf 1117009263874228308) (lf 1712209) (lf 1712209)) (node (lf 2039929) (lf 101164465258508) (lf 2039929) (lf 2039929))) (node (node (lf 81605370723245044590002182) (lf 1035933476472012864) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 16040452267) (lf 900814489514475564) (lf 16040452267) (lf 16040452267)) (node (lf 5973401673) (lf 855766400827375638) (lf 5973401673) (lf 5973401673)) (node (lf 3277083) (lf 972878684514615316) (lf 3277083) (lf 3277083))) (node (node (lf 5838921751) (lf 123154362876000) (lf 5838921751) (lf 5838921751)) (node (lf 11585104751532957909034) (lf 8486529194683838267446) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 1013431976714764496) (lf 738671705165299720) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 3375445) (lf 828753601236353050) (lf 3375445) (lf 3375445))) (node (node (lf 6375596059) (lf 8412670146501176623132) (lf 6375596059) (lf 6375596059)) (node (lf 1630279) (lf 1116998268758081600) (lf 1630279) (lf 1630279)) (node (lf 109412288167125515646877738) (lf 891809487940616200) (lf 109412288167125515646877738) (lf 109412288167125515646877738)) (node (lf 9060024331) (lf 891813892429758502) (lf 9060024331) (lf 9060024331)))) (node (node (node (lf 4630618117) (lf 12214951990) (lf 4630618117) (lf 4630618117)) (node (lf 783720904639398026) (lf 116554273030184) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 5839151123) (lf 1117019159478976598) (lf 5839151123) (lf 5839151123)) (node (lf 2007261) (lf 8781559983183671934988) (lf 2007261) (lf 2007261))) (node (node (lf 1187857) (lf 1106006) (lf 1187857) (lf 1187857)) (node (lf 12953460909) (lf 94564040491052) (lf 12953460909) (lf 12953460909)) (node (lf 1117015867454554312) (lf 1103500666968145956) (lf 1117015867454554312) (lf 1117015867454554312)) (node (lf 3424553) (lf 855766396733489174) (lf 3424553) (lf 3424553))) (node (node (lf 5972860937) (lf 85767947091996) (lf 5972860937) (lf 5972860937)) (node (lf 12819292335) (lf 14227767354) (lf 12819292335) (lf 12819292335)) (node (lf 1603340847750594628) (lf 792716001010696200) (lf 1603340847750594628) (lf 1603340847750594628)) (node (lf 3318163) (lf 972868784883023904) (lf 3318163) (lf 3318163))) (node (node (lf 6509830161) (lf 8486529180390187106332) (lf 6509830161) (lf 6509830161)) (node (lf 1646665) (lf 1008916274136957000) (lf 1646665) (lf 1646665)) (node (lf 1958063) (lf 972885277557686280) (lf 1958063) (lf 1958063)) (node (lf 10470121500) (lf 972878685991010346) (lf 10470121500) (lf 10470121500)))) (node (node (node (lf 1368199) (lf 105557411708939) (lf 1368199) (lf 1368199)) (node (lf 130304007577771) (lf 1117015860944044072) (lf 130304007577771) (lf 130304007577771)) (node (lf 121510330785989) (lf 134700240912392) (lf 121510330785989) (lf 121510330785989)) (node (lf 3187075) (lf 828747003763834900) (lf 3187075) (lf 3187075))) (node (node (lf 1812111379) (lf 16643981323) (lf 1812111379) (lf 1812111379)) (node (lf 20669825044) (lf 900819985864540214) (lf 20669825044) (lf 20669825044)) (node (lf 1810525) (lf 134703731900490) (lf 1810525) (lf 1810525)) (node (lf 3473717) (lf 7969741119849947774998) (lf 3473717) (lf 3473717))) (node (node (lf 86871888846986) (lf 10469457948) (lf 86871888846986) (lf 86871888846986)) (node (lf 106115624272048) (lf 125351037190202) (lf 106115624272048) (lf 106115624272048)) (node (lf 13208400242012121219110) (lf 91262015504392) (lf 13208400242012121219110) (lf 13208400242012121219110)) (node (lf 3359083) (lf 972886377069330464) (lf 3359083) (lf 3359083))) (node (node (lf 15235080355) (lf 94565113888808) (lf 15235080355) (lf 15235080355)) (node (lf 14027399367) (lf 125358553464916) (lf 14027399367) (lf 14027399367)) (node (lf 1007715) (lf 6124985642184786214924) (lf 1007715) (lf 1007715)) (node (lf 1116978478555529244) (lf 999907981276201030) (lf 1116978478555529244) (lf 1116978478555529244)))) (node (node (node (lf 1155085) (lf 126453166161978) (lf 1155085) (lf 1155085)) (node (lf 3288719403) (lf 900814488306401324) (lf 3288719403) (lf 3288719403)) (node (lf 47834326425623) (lf 1103472078054785036) (lf 47834326425623) (lf 47834326425623)) (node (lf 3195149) (lf 6125057704176870785044) (lf 3195149) (lf 3195149))) (node (node (lf 237589) (lf 125351037157387) (lf 237589) (lf 237589)) (node (lf 105015642841239) (lf 12214681654) (lf 105015642841239) (lf 105015642841239)) (node (lf 15101321423) (lf 693631310173929480) (lf 15101321423) (lf 15101321423)) (node (lf 3408193) (lf 8191237156723686408214) (lf 3408193) (lf 3408193))) (node (node (lf 121506572230797) (lf 900805693421453340) (lf 121506572230797) (lf 121506572230797)) (node (lf 14161633475) (lf 136352327729216) (lf 14161633475) (lf 14161633475)) (node (lf 16711999717) (lf 936838887815544840) (lf 16711999717) (lf 16711999717)) (node (lf 3424633) (lf 891813892295540772) (lf 3424633) (lf 3424633))) (node (node (lf 94569074278532) (lf 5771837480) (lf 94569074278532) (lf 94569074278532)) (node (lf 5302214727) (lf 126458870415456) (lf 5302214727) (lf 5302214727)) (node (lf 1108019663920054450) (lf 6493929530858903093260) (lf 1108019663920054450) (lf 1108019663920054450)) (node (lf 9060401192) (lf 8781623067663315697738) (lf 9060401192) (lf 9060401192))))) (node (node (node (node (lf 1335435) (lf 94567328825388) (lf 1335435) (lf 1335435)) (node (lf 26940786663433) (lf 1035937872303685672) (lf 26940786663433) (lf 26940786663433)) (node (lf 14027448521) (lf 9150621005030519259220) (lf 14027448521) (lf 14027448521)) (node (lf 25233924184) (lf 972854491231813644) (lf 25233924184) (lf 25233924184))) (node (node (lf 1433745) (lf 13422911560) (lf 1433745) (lf 1433745)) (node (lf 8781505959783715651750) (lf 900814490588217388) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 6510288981) (lf 134701180551200) (lf 6510288981) (lf 6510288981)) (node (lf 3440925) (lf 7674737328758622568468) (lf 3440925) (lf 3440925))) (node (node (lf 86871553228934) (lf 1117018059967332363) (lf 86871553228934) (lf 86871553228934)) (node (lf 12953559197) (lf 900825483422728250) (lf 12953559197) (lf 12953559197)) (node (lf 123709823844560) (lf 855765297221763080) (lf 123709823844560) (lf 123709823844560)) (node (lf 3490133) (lf 7453250302382673575962) (lf 3490133) (lf 3490133))) (node (node (lf 10671579287) (lf 85767947468828) (lf 10671579287) (lf 10671579287)) (node (lf 56630687899719) (lf 123158724870216) (lf 56630687899719) (lf 56630687899719)) (node (lf 7315693613) (lf 107764488110088) (lf 7315693613) (lf 7315693613)) (node (lf 136348502523915) (lf 999900283486847014) (lf 136348502523915) (lf 136348502523915)))) (node (node (node (lf 10000375941) (lf 100061329932299) (lf 10000375941) (lf 10000375941)) (node (lf 95668988559498) (lf 6040502312) (lf 95668988559498) (lf 95668988559498)) (node (lf 116562394103954) (lf 125351439925338) (lf 116562394103954) (lf 116562394103954)) (node (lf 1810621) (lf 6124994653782087483412) (lf 1810621) (lf 1810621))) (node (node (lf 5435957261) (lf 737291) (lf 5435957261) (lf 5435957261)) (node (lf 1466419) (lf 1116987273641639980) (lf 1466419) (lf 1466419)) (node (lf 136354476007624) (lf 1103490771497566246) (lf 136354476007624) (lf 136354476007624)) (node (lf 3326251) (lf 936831191234117654) (lf 3326251) (lf 3326251))) (node (node (lf 1261056276323024904) (lf 85769020833820) (lf 1261056276323024904) (lf 1261056276323024904)) (node (lf 35738356162593) (lf 15301640250) (lf 35738356162593) (lf 35738356162593)) (node (lf 1603340847750348836) (lf 891795194289242120) (lf 1603340847750348836) (lf 1603340847750348836)) (node (lf 3440993) (lf 972874282441244704) (lf 3440993) (lf 3440993))) (node (node (lf 1335331) (lf 1116978477548781596) (lf 1335331) (lf 1335331)) (node (lf 48933703852103) (lf 1117002666804461640) (lf 48933703852103) (lf 48933703852103)) (node (lf 1958097) (lf 972886377069330440) (lf 1958097) (lf 1958097)) (node (lf 85770967367708) (lf 1071957878195994672) (lf 85770967367708) (lf 85770967367708)))) (node (node (node (lf 4899086345) (lf 1105978) (lf 4899086345) (lf 4899086345)) (node (lf 103915728511141) (lf 126450951569448) (lf 103915728511141) (lf 103915728511141)) (node (lf 121510599237781) (lf 134701180551176) (lf 121510599237781) (lf 121510599237781)) (node (lf 3293443) (lf 7969687075554907602964) (lf 3293443) (lf 3293443))) (node (node (lf 5570224147) (lf 116557561380948) (lf 5570224147) (lf 5570224147)) (node (lf 34638307581975) (lf 8412580088802280210486) (lf 34638307581975) (lf 34638307581975)) (node (lf 6510321749) (lf 1103490773510832196) (lf 6510321749) (lf 6510321749)) (node (lf 3408183) (lf 7305703369191469744150) (lf 3408183) (lf 3408183))) (node (node (lf 18143888236557) (lf 1035913683047759900) (lf 18143888236557) (lf 18143888236557)) (node (lf 5033730115) (lf 125351439925306) (lf 5033730115) (lf 5033730115)) (node (lf 15504007367) (lf 107756703186952) (lf 15504007367) (lf 15504007367)) (node (lf 3539307) (lf 1071975465952673824) (lf 3539307) (lf 3539307))) (node (node (lf 1351717) (lf 900819985864507432) (lf 1351717) (lf 1351717)) (node (lf 972891882211819716) (lf 737366) (lf 972891882211819716) (lf 972891882211819716)) (node (lf 811059) (lf 7010429357724455305228) (lf 811059) (lf 811059)) (node (lf 94567328481320) (lf 7674737355146901635140) (lf 94567328481320) (lf 94567328481320)))) (node (node (node (lf 9887580933094851559428) (lf 136347495383051) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 3154468903) (lf 1035922479140782124) (lf 3154468903) (lf 3154468903)) (node (lf 103367511432038939215151126) (lf 1103489670241091596) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3211535) (lf 7453223277486374420500) (lf 3211535) (lf 3211535))) (node (node (lf 117108525670547) (lf 136347495612427) (lf 117108525670547) (lf 117108525670547)) (node (lf 9076653869361651925142) (lf 8486457137089800208438) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 53332690018385) (lf 765688905285599240) (lf 53332690018385) (lf 53332690018385)) (node (lf 3547567) (lf 8191246163922941165590) (lf 3547567) (lf 3547567))) (node (node (lf 990878240020267148) (lf 900805694495195164) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 55530236715075) (lf 954868681233039424) (lf 55530236715075) (lf 55530236715075)) (node (lf 16711999689) (lf 101166210138120) (lf 16711999689) (lf 16711999689)) (node (lf 3539321) (lf 1071957877390688292) (lf 3539321) (lf 3539321))) (node (node (lf 125355869642884) (lf 7114014760) (lf 125355869642884) (lf 125355869642884)) (node (lf 7449731143) (lf 15301689444) (lf 7449731143) (lf 7449731143)) (node (lf 2023543) (lf 6051225687487578062860) (lf 2023543) (lf 2023543)) (lf 123151745089547))))) (node (node (node (node (node (lf 548883) (lf 136348502523944) (lf 548883) (lf 548883)) (node (lf 88859811084653856798556166) (lf 105559156588584) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 16040730831) (lf 116554273046612) (lf 16040730831) (lf 16040730831)) (node (lf 7986798647) (lf 7231817308207136849932) (lf 7986798647) (lf 7986798647))) (node (node (lf 702640716170477700) (lf 105562176667712) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 7449600047) (lf 864785692227010604) (lf 7449600047) (lf 7449600047)) (node (lf 48934106603593) (lf 134702523645972) (lf 48934106603593) (lf 48934106603593)) (node (lf 3227927) (lf 6494001592850987663380) (lf 3227927) (lf 3227927))) (node (node (lf 116558232961156) (lf 126452897726554) (lf 116558232961156) (lf 116558232961156)) (node (lf 12886417590) (lf 1035927976699150390) (lf 12886417590) (lf 12886417590)) (node (lf 12986944728738600517664) (lf 909804095508938760) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 3162443) (lf 765696601867157530) (lf 3162443) (lf 3162443))) (node (node (lf 1302559) (lf 123155772080156) (lf 1302559) (lf 1302559)) (node (lf 125908377182341) (lf 1116998268757917760) (lf 125908377182341) (lf 125908377182341)) (node (lf 136354878750920) (lf 999890383049900040) (lf 136354878750920) (lf 136354878750920)) (node (lf 3416479) (lf 828755801064947750) (lf 3416479) (lf 3416479)))) (node (node (node (lf 7158066364012550996100) (lf 1008900883859898412) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1333091880732491784) (lf 737320) (lf 1333091880732491784) (lf 1333091880732491784)) (node (lf 15101206673) (lf 7114276950) (lf 15101206673) (lf 15101206673)) (node (lf 1007707) (lf 828755799320117260) (lf 1007707) (lf 1007707))) (node (node (lf 1302663) (lf 109960223211592) (lf 1302663) (lf 1302663)) (node (lf 11215841098488869093392) (lf 123156845821996) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 6510288969) (lf 1103475378200330276) (lf 6510288969) (lf 6510288969)) (node (lf 3227941) (lf 828747003898052630) (lf 3227941) (lf 3227941))) (node (node (lf 1543675913) (lf 774704900767809564) (lf 1543675913) (lf 1543675913)) (node (lf 96111964126363120197550110) (lf 13422362682) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 7181492323) (lf 972858889278226440) (lf 7181492323) (lf 7181492323)) (node (lf 3490135) (lf 792723697592205344) (lf 3490135) (lf 3490135))) (node (node (lf 14966841503) (lf 1026906483659063324) (lf 14966841503) (lf 14966841503)) (node (lf 98531217821735768226848774) (lf 8265096218100487585864) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 61030076833871) (lf 122058139484168) (lf 61030076833871) (lf 61030076833871)) (node (lf 819740903416971292) (lf 7674737338654227218470) (lf 819740903416971292) (lf 819740903416971292)))) (node (node (node (lf 13221798021) (lf 1008906381418037302) (lf 13221798021) (lf 13221798021)) (node (lf 26941055082509) (lf 123151745499176) (lf 26941055082509) (lf 26941055082509)) (node (lf 12544200349672429731908) (lf 1026943867457142880) (lf 12544200349672429731908) (lf 12544200349672429731908)) (node (lf 16040845503) (lf 7305586274501646270484) (lf 16040845503) (lf 16040845503))) (node (node (lf 5436088337) (lf 15301959780) (lf 5436088337) (lf 5436088337)) (node (lf 3959873587) (lf 8412724198492798189612) (lf 3959873587) (lf 3959873587)) (node (lf 52232909840411) (lf 134702523875376) (lf 52232909840411) (lf 52232909840411)) (node (lf 3178801) (lf 6493992586751244533782) (lf 3178801) (lf 3178801))) (node (node (lf 50031738740763) (lf 774704903854850076) (lf 50031738740763) (lf 50031738740763)) (node (lf 106115691421881) (lf 1026937269984591930) (lf 106115691421881) (lf 106115691421881)) (node (lf 15369543845) (lf 84664543035400) (lf 15369543845) (lf 15369543845)) (node (lf 3424613) (lf 972881979022753824) (lf 3424613) (lf 3424613))) (node (node (lf 6644097059) (lf 11543085096) (lf 6644097059) (lf 6644097059)) (node (lf 48933166948361) (lf 1026930673317609544) (lf 48933166948361) (lf 48933166948361)) (node (lf 15906513073) (lf 999917870841004040) (lf 15906513073) (lf 15906513073)) (node (lf 85771235835932) (lf 891817192172601406) (lf 85771235835932) (lf 85771235835932)))) (node (node (node (lf 221195) (lf 9060401210) (lf 221195) (lf 221195)) (node (lf 6936768500368374268044) (lf 100067101294636) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 9002984002601856041108) (lf 134702925594632) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 3514795) (lf 101165002129428) (lf 3514795) (lf 3514795))) (node (node (lf 10403111059) (lf 1035944471588290644) (lf 10403111059) (lf 10403111059)) (node (lf 11437512780695877238806) (lf 8486403093894271664182) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 14832803997) (lf 1103503967784779846) (lf 14832803997) (lf 14832803997)) (node (lf 3506491) (lf 936849887629803542) (lf 3506491) (lf 3506491))) (node (node (lf 10478164982626875817996) (lf 8412580074508629049372) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 13356277955) (lf 900825485704495168) (lf 13356277955) (lf 13356277955)) (node (lf 16577781959) (lf 122052099178504) (lf 16577781959) (lf 16577781959)) (node (lf 3359091) (lf 7305676355290286866468) (lf 3359091) (lf 3359091))) (node (node (lf 6778331173) (lf 1026920777309929512) (lf 6778331173) (lf 6778331173)) (node (lf 13624688778) (lf 16643981398) (lf 13624688778) (lf 13624688778)) (node (lf 2007219) (lf 7969660049559096819724) (lf 2007219) (lf 2007219)) (node (lf 105557411561483) (lf 8781623064364780814404) (lf 105557411561483) (lf 105557411561483))))) (node (node (node (node (lf 1204357) (lf 900814492534374444) (lf 1204357) (lf 1204357)) (node (lf 819750800901554310) (lf 105560230330408) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 14966972615) (lf 1117009263874195540) (lf 14966972615) (lf 14966972615)) (node (lf 2023655) (lf 738667307118886924) (lf 2023655) (lf 2023655))) (node (node (lf 253969) (lf 105562445135936) (lf 253969) (lf 253969)) (node (lf 16040468655) (lf 864785693569187884) (lf 16040468655) (lf 16040468655)) (node (lf 66526963769431) (lf 1103473178237517846) (lf 66526963769431) (lf 66526963769431)) (node (lf 3162395) (lf 7969759133148945661972) (lf 3162395) (lf 3162395))) (node (node (lf 5838659603) (lf 136348770959450) (lf 5838659603) (lf 5838659603)) (node (lf 136352328261814) (lf 1026920777310224438) (lf 136352328261814) (lf 136352328261814)) (node (lf 123710025212113) (lf 675621309442588680) (lf 123710025212113) (lf 123710025212113)) (node (lf 3178833) (lf 891797393312579610) (lf 3178833) (lf 3178833))) (node (node (lf 6375612447) (lf 136349911810076) (lf 6375612447) (lf 6375612447)) (node (lf 8412670170696942895236) (lf 1008911876761583680) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 58830516477995) (lf 891806189405683720) (lf 58830516477995) (lf 58830516477995)) (node (lf 3539325) (lf 7969786164642314584102) (lf 3539325) (lf 3539325)))) (node (node (node (lf 4630585349) (lf 864791193073483830) (lf 4630585349) (lf 4630585349)) (node (lf 90067113590792198824411146) (lf 868392) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 6107603027) (lf 1117015860944044118) (lf 6107603027) (lf 6107603027)) (node (lf 893021) (lf 7305793435686459179020) (lf 893021) (lf 893021))) (node (node (lf 1695903) (lf 1117002667811340360) (lf 1695903) (lf 1695903)) (node (lf 11879702701) (lf 136350985551916) (lf 11879702701) (lf 11879702701)) (node (lf 136904298930389) (lf 1103489671851704356) (lf 136904298930389) (lf 136904298930389)) (node (lf 3309863) (lf 765694402843901974) (lf 3309863) (lf 3309863))) (node (node (lf 5972877321) (lf 10469310492) (lf 5972877321) (lf 5972877321)) (node (lf 12953575607) (lf 1026930672914726970) (lf 12953575607) (lf 12953575607)) (node (lf 1035953273856082082) (lf 82465519747080) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3490139) (lf 792724797103849504) (lf 3490139) (lf 3490139))) (node (node (lf 6509830173) (lf 8412724189696705167388) (lf 6509830173) (lf 6509830173)) (node (lf 1035937878814244998) (lf 1035937872303800392) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 1648378493358686254) (lf 891820483057057800) (lf 1648378493358686254) (lf 1648378493358686254)) (node (lf 900805696441352220) (lf 828759099868315690) (lf 900805696441352220) (lf 900805696441352220)))) (node (node (node (lf 319495) (lf 100064887128118) (lf 319495) (lf 319495)) (node (lf 97318390292645) (lf 136347495645224) (lf 97318390292645) (lf 97318390292645)) (node (lf 12544200349672429617172) (lf 134699569741832) (lf 12544200349672429617172) (lf 12544200349672429617172)) (node (lf 15973728446) (lf 6051225691885624573972) (lf 15973728446) (lf 15973728446))) (node (node (lf 14027202705) (lf 1138794) (lf 14027202705) (lf 14027202705)) (node (lf 20669939748) (lf 1035922479409578028) (lf 20669939748) (lf 20669939748)) (node (lf 104576584825608357357895706) (lf 1103503966308384816) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3375413) (lf 828753600967917590) (lf 3375413) (lf 3375413))) (node (node (lf 85232590957989897410068490) (lf 100066027552796) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 869299194305118384) (lf 125351037157434) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 61029808136231) (lf 891797393312530440) (lf 61029808136231) (lf 61029808136231)) (node (lf 3359079) (lf 999906875724562464) (lf 3359079) (lf 3359079))) (node (node (lf 15235063971) (lf 1008900880973791272) (lf 15235063971) (lf 15235063971)) (node (lf 119310502125765) (lf 14227783764) (lf 119310502125765) (lf 119310502125765)) (node (lf 974947) (lf 5682263784414951669772) (lf 974947) (lf 974947)) (node (lf 1026906486276390940) (lf 909835988728627270) (lf 1026906486276390940) (lf 1026906486276390940)))) (node (node (node (lf 1269899) (lf 6040272907) (lf 1269899) (lf 1269899)) (node (lf 8707709974640019669132) (lf 8486322023603420708908) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 52232775720983) (lf 134704670638088) (lf 52232775720983) (lf 52232775720983)) (node (lf 3227913) (lf 936830091722489876) (lf 3227913) (lf 3227913))) (node (node (lf 14161240211) (lf 9328869462) (lf 14161240211) (lf 14161240211)) (node (lf 135802505339063) (lf 12214550582) (lf 135802505339063) (lf 135802505339063)) (node (lf 53332690001951) (lf 1103512764549021776) (lf 53332690001951) (lf 53332690001951)) (node (lf 3277119) (lf 7305793441184017317910) (lf 3277119) (lf 3277119))) (node (node (lf 103914386186389) (lf 109961632350236) (lf 103914386186389) (lf 103914386186389)) (node (lf 13624729795) (lf 125357211287616) (lf 13624729795) (lf 13624729795)) (node (lf 131407143297191) (lf 101166075904008) (lf 131407143297191) (lf 131407143297191)) (node (lf 3252619) (lf 7305703376888051138596) (lf 3252619) (lf 3252619))) (node (node (lf 88255274378863047984037892) (lf 109955995090984) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 5436465223) (lf 868442) (lf 5436465223) (lf 5436465223)) (node (lf 1859795) (lf 675616912067182604) (lf 1859795) (lf 1859795)) (node (lf 1138728) (lf 8191327255104513048646) (lf 1138728) (lf 1138728))))) (node (node (node (node (lf 1335431) (lf 954857688331354156) (lf 1335431) (lf 1335431)) (node (lf 8486322024707295297670) (lf 109957203165224) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1513254010252492816) (lf 9150593983432754987092) (lf 1513254010252492816) (lf 1513254010252492816)) (node (lf 206716307161176) (lf 855760899175350284) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 1187979) (lf 105562176831552) (lf 1187979) (lf 1187979)) (node (lf 12819226791) (lf 8265042159511796252716) (lf 12819226791) (lf 12819226791)) (node (lf 8120901719) (lf 1103489670912180246) (lf 8120901719) (lf 8120901719)) (node (lf 3293467) (lf 7305793440084505690132) (lf 3293467) (lf 3293467))) (node (node (lf 84023517546408279781031942) (lf 1117015861950873696) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 11585104751532957909018) (lf 9150611981338590085174) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 123709958095064) (lf 747678904554258440) (lf 123709958095064) (lf 123709958095064)) (node (lf 3391829) (lf 6494019610548032061466) (lf 3391829) (lf 3391829))) (node (node (lf 4228112407) (lf 8486457122796149047324) (lf 4228112407) (lf 4228112407)) (node (lf 47833655337027) (lf 116561655005256) (lf 47833655337027) (lf 47833655337027)) (node (lf 1941613) (lf 936845484885409800) (lf 1941613) (lf 1941613)) (node (lf 9060171787) (lf 909828290939273254) (lf 9060171787) (lf 9060171787)))) (node (node (node (lf 2483200005) (lf 954863185621057590) (lf 2483200005) (lf 2483200005)) (node (lf 783720904639398026) (lf 1008922871206674472) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 102157552558725185994768402) (lf 1026943867054456922) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 2007229) (lf 5682272796012252938260) (lf 2007229) (lf 2007229))) (node (node (lf 1140957193) (lf 704523) (lf 1140957193) (lf 1140957193)) (node (lf 11879686289) (lf 1008900880974135340) (lf 11879686289) (lf 11879686289)) (node (lf 123159866671304) (lf 1103503965503078436) (lf 123159866671304) (lf 123159866671304)) (node (lf 3457321) (lf 882787994900365334) (lf 3457321) (lf 3457321))) (node (node (lf 5972959241) (lf 1008892084880736284) (lf 5972959241) (lf 5972959241)) (node (lf 12819292319) (lf 704570) (lf 12819292319) (lf 12819292319)) (node (lf 1603340847750594596) (lf 101165136265224) (lf 1603340847750594596) (lf 1603340847750594596)) (node (lf 3342687) (lf 999890383049900064) (lf 3342687) (lf 3342687))) (node (node (lf 6510092321) (lf 1026906484061798428) (lf 6510092321) (lf 6510092321)) (node (lf 44535120453701) (lf 1026930672914874440) (lf 44535120453701) (lf 44535120453701)) (node (lf 16040911055) (lf 999906875724562440) (lf 16040911055) (lf 16040911055)) (node (lf 954848891969896476) (lf 891813893100847152) (lf 954848891969896476) (lf 954848891969896476)))) (node (node (node (lf 1630343) (lf 109960223064122) (lf 1630343) (lf 1630343)) (node (lf 103915460059301) (lf 1035953265466703912) (lf 103915460059301) (lf 103915460059301)) (node (lf 121510330785941) (lf 82471626653704) (lf 121510330785941) (lf 121510330785941)) (node (lf 3195139) (lf 7010456383720266088468) (lf 3195139) (lf 3195139))) (node (node (lf 5570207763) (lf 16644137080) (lf 5570207763) (lf 5570207763)) (node (lf 1499191) (lf 12214288438) (lf 1499191) (lf 1499191)) (node (lf 6510321755) (lf 134704134553680) (lf 6510321755) (lf 6510321755)) (node (lf 3506485) (lf 8191102048734865047574) (lf 3506485) (lf 3506485))) (node (node (lf 86871821664394) (lf 85767678803996) (lf 86871821664394) (lf 86871821664394)) (node (lf 106115490054320) (lf 7114276922) (lf 106115490054320) (lf 106115490054320)) (node (lf 13208400238163494748198) (lf 96760244731912) (lf 13208400238163494748198) (lf 13208400238163494748198)) (node (lf 3391851) (lf 999907975236206624) (lf 3391851) (lf 3391851))) (node (node (lf 12013887651) (lf 1116987273641295912) (lf 12013887651) (lf 12013887651)) (node (lf 14564270279) (lf 126458065109076) (lf 14564270279) (lf 14564270279)) (node (lf 1007699) (lf 6272559594774731063308) (lf 1007699) (lf 1007699)) (node (lf 1116978477548142603) (lf 1071965575314260038) (lf 1116978477548142603) (lf 1116978477548142603)))) (node (node (node (lf 24740957921293) (lf 9060565050) (lf 24740957921293) (lf 24740957921293)) (node (lf 3288719399) (lf 11543199788) (lf 3288719399) (lf 3288719399)) (node (lf 52232641372183) (lf 1103475376589717516) (lf 52232641372183) (lf 52232641372183)) (node (lf 3244301) (lf 6493992585651732906004) (lf 3244301) (lf 3244301))) (node (node (lf 5704491029) (lf 126452897726550) (lf 5704491029) (lf 5704491029)) (node (lf 105015642742935) (lf 136351656640566) (lf 105015642742935) (lf 105015642742935)) (node (lf 15101321375) (lf 76967961526280) (lf 15101321375) (lf 15101321375)) (node (lf 3440961) (lf 8781532967083465801750) (lf 3440961) (lf 3440961))) (node (node (lf 103914386137229) (lf 8265042150715703230492) (lf 103914386137229) (lf 103914386137229)) (node (lf 15235375299) (lf 954868679890862144) (lf 15235375299) (lf 15235375299)) (node (lf 15504023753) (lf 972867685371379720) (lf 15504023753) (lf 15504023753)) (node (lf 3449251) (lf 936849888569327652) (lf 3449251) (lf 3449251))) (node (node (lf 125355869642914) (lf 6040272936) (lf 125355869642914) (lf 125355869642914)) (node (lf 6375989323) (lf 15033253984) (lf 6375989323) (lf 6375989323)) (node (lf 2040053) (lf 7231799293808627335180) (lf 2040053) (lf 2040053)) (lf 5771689995)))) (node (node (node (node (lf 1597579) (lf 94564040146955) (lf 1597579) (lf 1597579)) (node (lf 26940786647049) (lf 109958276907048) (lf 26940786647049) (lf 26940786647049)) (node (lf 15101206735) (lf 1117009263874359380) (lf 15101206735) (lf 15101206735)) (node (lf 16712130745) (lf 828752500785184780) (lf 16712130745) (lf 16712130745))) (node (node (lf 1695889) (lf 954873081225707592) (lf 1695889) (lf 1695889)) (node (lf 1450033) (lf 9150485875051465343020) (lf 1450033) (lf 1450033)) (node (lf 66526426865737) (lf 16443179040) (lf 66526426865737) (lf 66526426865737)) (node (lf 3490077) (lf 7969885233938512265236) (lf 3490077) (lf 3490077))) (node (node (lf 100065692762246) (lf 1117019160485757030) (lf 100065692762246) (lf 100065692762246)) (node (lf 12684992669) (lf 12885426234) (lf 12684992669) (lf 12684992669)) (node (lf 1859683) (lf 882786895388639240) (lf 1859683) (lf 1859683)) (node (lf 3539285) (lf 7674611231267590848538) (lf 3539285) (lf 3539285))) (node (node (lf 12819095707) (lf 1026906483659030556) (lf 12819095707) (lf 12819095707)) (node (lf 56630687883331) (lf 125357748158536) (lf 56630687883331) (lf 56630687883331)) (node (lf 1941733) (lf 108863999754248) (lf 1941733) (lf 1941733)) (node (lf 85770966990876) (lf 1071957877524906022) (lf 85770966990876) (lf 85770966990876)))) (node (node (node (lf 11074117765) (lf 100064886964278) (lf 11074117765) (lf 11074117765)) (node (lf 1417261) (lf 123151745466408) (lf 1417261) (lf 1417261)) (node (lf 1744981) (lf 1117018059967332442) (lf 1744981) (lf 1744981)) (node (lf 134156258083004) (lf 6272568606372032331796) (lf 134156258083004) (lf 134156258083004))) (node (node (lf 2214731785) (lf 1138778) (lf 2214731785) (lf 2214731785)) (node (lf 450611) (lf 1008900880974168108) (lf 450611) (lf 450611)) (node (lf 1117015867454554312) (lf 1103496269055787046) (lf 1117015867454554312) (lf 1117015867454554312)) (node (lf 3375405) (lf 972859988789952534) (lf 3375405) (lf 3375405))) (node (node (lf 1261056276323008520) (lf 1116978477548240924) (lf 1261056276323008520) (lf 1261056276323008520)) (node (lf 1441187619047604256) (lf 15435874362) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 15369789637) (lf 936831191234035720) (lf 15369789637) (lf 15369789637)) (node (lf 3490145) (lf 107764488110112) (lf 3490145) (lf 3490145))) (node (node (lf 2617548835) (lf 819749693805658152) (lf 2617548835) (lf 2617548835)) (node (lf 44535120453641) (lf 8412724213885960978504) (lf 44535120453641) (lf 44535120453641)) (node (lf 1958065) (lf 999907975236206600) (lf 1958065) (lf 1958065)) (node (lf 85767678558219) (lf 7305793455477668479024) (lf 85767678558219) (lf 85767678558219)))) (node (node (node (lf 4899282953) (lf 475147) (lf 4899282953) (lf 4899282953)) (node (lf 97318390243469) (lf 136347495776296) (lf 97318390243469) (lf 97318390243469)) (node (lf 119311307415701) (lf 134701314785288) (lf 119311307415701) (lf 119311307415701)) (node (lf 3318163) (lf 738671705165398036) (lf 3318163) (lf 3318163))) (node (node (lf 10134659219) (lf 116557292978260) (lf 10134659219) (lf 10134659219)) (node (lf 65425170161703) (lf 109963377180726) (lf 65425170161703) (lf 65425170161703)) (node (lf 6510321693) (lf 1103496271069052996) (lf 6510321693) (lf 6510321693)) (node (lf 3522871) (lf 7969786155846221561878) (lf 3522871) (lf 3522871))) (node (node (lf 15944730714125) (lf 1116978477548388380) (lf 15944730714125) (lf 15944730714125)) (node (lf 5570601027) (lf 136347495776314) (lf 5570601027) (lf 5570601027)) (node (lf 15504007335) (lf 108856349032456) (lf 15504007335) (lf 15504007335)) (node (lf 3285391) (lf 828753601907441700) (lf 3285391) (lf 3285391))) (node (node (lf 3020202019) (lf 12214255656) (lf 3020202019) (lf 3020202019)) (node (lf 1663051) (lf 15033172054) (lf 1663051) (lf 1663051)) (node (lf 679987) (lf 7231790286609372577804) (lf 679987) (lf 679987)) (node (lf 100064618266664) (lf 7969885260326791331908) (lf 100064618266664) (lf 100064618266664)))) (node (node (node (lf 9887652990688889487364) (lf 136348770959418) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 4228243499) (lf 94565114003500) (lf 4228243499) (lf 4228243499)) (node (lf 103367511405016791359471638) (lf 1103496267310956556) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 3244303) (lf 7674584206371291693076) (lf 3244303) (lf 3244303))) (node (node (lf 117108525670533) (lf 136348770959446) (lf 117108525670533) (lf 117108525670533)) (node (lf 9076626847213796245654) (lf 9150539923744552026166) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 53332690018337) (lf 792710503452475400) (lf 53332690018337) (lf 53332690018337)) (node (lf 3227973) (lf 7969930271034297679894) (lf 3227973) (lf 3227973))) (node (node (lf 990895282651873428) (lf 9150485866255372320796) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 55531042054213) (lf 9150539929242110165056) (lf 55531042054213) (lf 55531042054213)) (node (lf 2040037) (lf 882796790993436680) (lf 2040037) (lf 2040037)) (node (lf 3187075) (lf 7305793448880598712356) (lf 3187075) (lf 3187075))) (node (node (lf 1368103) (lf 900825483422728232) (lf 1368103) (lf 1368103)) (node (lf 7449862223) (lf 136354743648356) (lf 7449862223) (lf 7449862223)) (node (lf 8121147495) (lf 6125012663782550487052) (lf 8121147495) (lf 8121147495)) (lf 125351036780555))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 136348770959400) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 88859811120685952419553286) (lf 1008911876090232872) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 13893198023) (lf 1008922871206690900) (lf 13893198023) (lf 13893198023)) (node (lf 7986667575) (lf 7305604284502109274124) (lf 7986667575) (lf 7986667575))) (node (node (lf 774698310208405636) (lf 105558888153099) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 11879702699) (lf 864785692495446060) (lf 11879702699) (lf 11879702699)) (node (lf 66526426882133) (lf 1103500665894404116) (lf 66526426882133) (lf 66526426882133)) (node (lf 3408153) (lf 828753600833699860) (lf 3408153) (lf 3408153))) (node (node (lf 954848892909928580) (lf 9329000538) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 136352328261814) (lf 100062672371766) (lf 136352328261814) (lf 136352328261814)) (node (lf 12986944728738332016672) (lf 936825693675814920) (lf 12986944728738332016672) (lf 12986944728738332016672)) (node (lf 3195211) (lf 101165404782618) (lf 3195211) (lf 3195211))) (node (node (lf 2214846491) (lf 125354795368476) (lf 2214846491) (lf 2214846491)) (node (lf 1026937276696404162) (lf 1026926274868363328) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 61030211084387) (lf 792726996127137800) (lf 61030211084387) (lf 61030211084387)) (node (lf 3441021) (lf 7969759143044550311974) (lf 3441021) (lf 3441021)))) (node (node (node (lf 872488965) (lf 1026915282100977708) (lf 872488965) (lf 872488965)) (node (lf 32438747504683) (lf 15033172008) (lf 32438747504683) (lf 32438747504683)) (node (lf 1008921229322158224) (lf 136347495645270) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 1007675) (lf 7453250294686092181516) (lf 1007675) (lf 1007675))) (node (node (lf 1433735) (lf 1008916276754251848) (lf 1433735) (lf 1433735)) (node (lf 11215908654132681342992) (lf 125355869110316) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 8120967257) (lf 1103478676735262756) (lf 8120967257) (lf 8120967257)) (node (lf 3309861) (lf 7010456384819777716246) (lf 3309861) (lf 3309861))) (node (node (lf 5972877333) (lf 85765799608348) (lf 5972877333) (lf 5972877333)) (node (lf 11732417495893935570974) (lf 109956934729786) (lf 11732417495893935570974) (lf 11732417495893935570974)) (node (lf 15369789635) (lf 999880487445102600) (lf 15369789635) (lf 15369789635)) (node (lf 3359067) (lf 101166075904032) (lf 3359067) (lf 3359067))) (node (node (lf 2214846493) (lf 1035913683048022044) (lf 2214846493) (lf 2214846493)) (node (lf 98531217821735768159698950) (lf 9150539933640156676168) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 61030076833839) (lf 130854232637448) (lf 61030076833839) (lf 61030076833839)) (node (lf 85765799510027) (lf 7969885243834116915238) (lf 85765799510027) (lf 85765799510027)))) (node (node (node (lf 1105927) (lf 1026920779659116598) (lf 1105927) (lf 1105927)) (node (lf 59926403915789) (lf 125351037190184) (lf 59926403915789) (lf 59926403915789)) (node (lf 12544200349672429731860) (lf 1035951066711900256) (lf 12544200349672429731860) (lf 12544200349672429731860)) (node (lf 16510730462) (lf 7674521155976508391444) (lf 16510730462) (lf 16510730462))) (node (node (lf 5436219409) (lf 15436144742) (lf 5436219409) (lf 5436219409)) (node (lf 12282388643) (lf 8486511174787770613804) (lf 12282388643) (lf 12282388643)) (node (lf 50033349713947) (lf 1103490772168654896) (lf 50033349713947) (lf 50033349713947)) (node (lf 3211569) (lf 828752501456273430) (lf 3211569) (lf 3211569))) (node (node (lf 85231410240267290920763402) (lf 8264916049926136627228) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 106115691421873) (lf 116555346772026) (lf 106115691421873) (lf 106115691421873)) (node (lf 9003074083391570215076) (lf 765696601867108360) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3457381) (lf 891820483057057824) (lf 3457381) (lf 3457381))) (node (node (lf 11208532131) (lf 954857684640038952) (lf 11208532131) (lf 11208532131)) (node (lf 48933703852041) (lf 9150611991234194735176) (lf 48933703852041) (lf 48933703852041)) (node (lf 1712305) (lf 1071975465952673800) (lf 1712305) (lf 1712305)) (node (lf 1008892087498440732) (lf 891820490707484740) (lf 1008892087498440732) (lf 1008892087498440732)))) (node (node (node (lf 352267) (lf 5771837451) (lf 352267) (lf 352267)) (node (lf 8707709976289488486564) (lf 7822239236948668891180) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 9003002017000365523092) (lf 134703328296968) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 3547567) (lf 855765297221861396) (lf 3547567) (lf 3547567))) (node (node (lf 12013723795) (lf 116557561544788) (lf 12013723795) (lf 12013723795)) (node (lf 105015777091763) (lf 9150485880549023481910) (lf 105015777091763) (lf 105015777091763)) (node (lf 1826911) (lf 1103500669518282826) (lf 1826911) (lf 1826911)) (node (lf 3522875) (lf 972878684648833046) (lf 3522875) (lf 3522875))) (node (node (lf 10478164980977407000588) (lf 8486367050803601473564) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 13624713411) (lf 9150485886046581620800) (lf 13624713411) (lf 13624713411)) (node (lf 15503777959) (lf 130849265942536) (lf 15503777959) (lf 15503777959)) (node (lf 3391859) (lf 7969759141945038684196) (lf 3391859) (lf 3391859))) (node (node (lf 3020201989) (lf 1035927976698888232) (lf 3020201989) (lf 3020201989)) (node (lf 113263322349706) (lf 15033172058) (lf 113263322349706) (lf 113263322349706)) (node (lf 2023651) (lf 8191020978444014092300) (lf 2023651) (lf 2023651)) (node (lf 109960223064104) (lf 7969903275824812474438) (lf 109960223064104) (lf 109960223064104))))) (node (node (node (node (lf 1335429) (lf 11543085067) (lf 1335429) (lf 1335429)) (node (lf 1035923583015338118) (lf 13422362664) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 16040714439) (lf 1026937269984641108) (lf 16040714439) (lf 16040714439)) (node (lf 2023607) (lf 747674506507845644) (lf 2023607) (lf 2023607))) (node (node (lf 647185) (lf 1008911876090232843) (lf 647185) (lf 647185)) (node (lf 11745452199) (lf 109962706092076) (lf 11745452199) (lf 11745452199)) (node (lf 6510288983) (lf 747680009770287126) (lf 6510288983) (lf 6510288983)) (node (lf 3195163) (lf 7969786154746709934100) (lf 3195163) (lf 3195163))) (node (node (lf 3691241495) (lf 1026943869403299936) (lf 3691241495) (lf 3691241495)) (node (lf 16644571321) (lf 100062672404534) (lf 16644571321) (lf 16644571321)) (node (lf 123710025179345) (lf 693635708220506120) (lf 123710025179345) (lf 123710025179345)) (node (lf 3342673) (lf 972862187813208090) (lf 3342673) (lf 3342673))) (node (node (lf 2080595991) (lf 954848888681562140) (lf 2080595991) (lf 2080595991)) (node (lf 1026937276495052932) (lf 9150593972437638709312) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 109412288176133265261609034) (lf 101166881308680) (lf 109412288176133265261609034) (lf 109412288176133265261609034)) (node (lf 3383707) (lf 855785095410728998) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1409392645) (lf 900819990092513334) (lf 1409392645) (lf 1409392645)) (node (lf 90068884478223274941366282) (lf 16643981352) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 6107619411) (lf 1035953265466703958) (lf 6107619411) (lf 6107619411)) (node (lf 208915397443676) (lf 7453376395475658784780) (lf 208915397443676) (lf 208915397443676))) (node (node (lf 1695919) (lf 1117002668079775816) (lf 1695919) (lf 1695919)) (node (lf 12953460911) (lf 954857684774584364) (lf 12953460911) (lf 12953460911)) (node (lf 136903762026697) (lf 1103490771363348516) (lf 136903762026697) (lf 136903762026697)) (node (lf 3326247) (lf 792716001010778134) (lf 3326247) (lf 3326247))) (node (node (lf 2214764553) (lf 954848888546983964) (lf 2214764553) (lf 2214764553)) (node (lf 12953575599) (lf 109958276907066) (lf 12953575599) (lf 12953575599)) (node (lf 1876069) (lf 738672804676943880) (lf 1876069) (lf 1876069)) (node (lf 3539291) (lf 101166210138144) (lf 3539291) (lf 3539291))) (node (node (lf 53328528777233) (lf 1008892085552283676) (lf 53328528777233) (lf 53328528777233)) (node (lf 1035941177416278150) (lf 109958277021768) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 1958119) (lf 909834881834975240) (lf 1958119) (lf 1958119)) (node (lf 900805696709787676) (lf 7969786166841337839658) (lf 900805696709787676) (lf 900805696709787676)))) (node (node (node (lf 581639) (lf 1116992772206690358) (lf 581639) (lf 581639)) (node (lf 103915728511147) (lf 1026943867054456872) (lf 103915728511147) (lf 103915728511147)) (node (lf 119311307530437) (lf 134700106678280) (lf 119311307530437) (lf 119311307530437)) (node (lf 135255903944894) (lf 6125012668180596998164) (lf 135255903944894) (lf 135255903944894))) (node (node (lf 114361021636748) (lf 16643981319) (lf 114361021636748) (lf 114361021636748)) (node (lf 20669939732) (lf 1116987273641803820) (lf 20669939732) (lf 20669939732)) (node (lf 104576584816600607743361050) (lf 134702926594110) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 3391797) (lf 7231871356900223533078) (lf 3391797) (lf 3391797))) (node (node (lf 87421711769747) (lf 819740899860201500) (lf 87421711769747) (lf 87421711769747)) (node (lf 106115624304824) (lf 7114244154) (lf 106115624304824) (lf 106115624304824)) (node (lf 65427854647335) (lf 936833390257324040) (lf 65427854647335) (lf 65427854647335)) (node (lf 3408231) (lf 909835981346619424) (lf 3408231) (lf 3408231))) (node (node (lf 11476983971) (lf 1026915279751708712) (lf 11476983971) (lf 11476983971)) (node (lf 13490512069) (lf 14227816532) (lf 13490512069) (lf 13490512069)) (node (lf 974931) (lf 666609712812425228) (lf 974931) (lf 974931)) (node (lf 1035913685531148316) (lf 936857586492899398) (lf 1035913685531148316) (lf 1035913685531148316)))) (node (node (node (lf 1400971) (lf 125351036928011) (lf 1400971) (lf 1400971)) (node (lf 8707709976289488437388) (lf 9150404810258172526636) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 48934106488855) (lf 134705073340424) (lf 48934106488855) (lf 48934106488855)) (node (lf 3326217) (lf 972858889278324756) (lf 3326217) (lf 3326217))) (node (node (lf 1220629) (lf 123154362794070) (lf 1220629) (lf 1220629)) (node (lf 101717107859607) (lf 123157516910646) (lf 101717107859607) (lf 101717107859607)) (node (lf 52232909938767) (lf 666609712007053320) (lf 52232909938767) (lf 52232909938767)) (node (lf 3309887) (lf 7674728322658879438870) (lf 3309887) (lf 3309887))) (node (node (lf 121506572230805) (lf 7822320292945868685340) (lf 121506572230805) (lf 121506572230805)) (node (lf 14161600707) (lf 126456722931776) (lf 14161600707) (lf 14161600707)) (node (lf 9076870067985174806694) (lf 882795691481792520) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3375481) (lf 7674638258362913259556) (lf 3375481) (lf 3375481))) (node (node (lf 125905692565667) (lf 475176) (lf 125905692565667) (lf 125905692565667)) (node (lf 6376005711) (lf 16643981402) (lf 6376005711) (lf 6376005711)) (node (lf 1859763) (lf 6051207673089068548108) (lf 1859763) (lf 1859763)) (node (lf 116557292929064) (lf 8781623065464292442182) (lf 116557292929064) (lf 116557292929064))))) (node (node (node (node (lf 1597575) (lf 94567060389932) (lf 1597575) (lf 1597575)) (node (lf 26940786663461) (lf 1008916274136809512) (lf 26940786663461) (lf 26940786663461)) (node (lf 12396644407632502259728) (lf 1026937270387376212) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 25233924214) (lf 882782497342226444) (lf 25233924214) (lf 25233924214))) (node (node (lf 1187975) (lf 1116998269764829248) (lf 1187975) (lf 1187975)) (node (lf 16040452263) (lf 8412616112101741101100) (lf 16040452263) (lf 16040452263)) (node (lf 53332287332425) (lf 1103500666028621846) (lf 53332287332425) (lf 53332287332425)) (node (lf 3375389) (lf 7674728321559367811092) (lf 3375389) (lf 3375389))) (node (node (lf 100615985488019) (lf 1117015860944044043) (lf 100615985488019) (lf 100615985488019)) (node (lf 11585104749883086422042) (lf 9150620988537844842550) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 123709958095056) (lf 792714901499052040) (lf 123709958095056) (lf 123709958095056)) (node (lf 3424597) (lf 828755800259641370) (lf 3424597) (lf 3424597))) (node (node (lf 6375596055) (lf 954848890023739420) (lf 6375596055) (lf 6375596055)) (node (lf 47834058006599) (lf 13422477384) (lf 47834058006599) (lf 47834058006599)) (node (lf 7315742821) (lf 972874282441244680) (lf 7315742821) (lf 7315742821)) (node (lf 9060401163) (lf 936849888703545382) (lf 9060401163) (lf 9060401163)))) (node (node (node (lf 4630683653) (lf 954863185889493046) (lf 4630683653) (lf 4630683653)) (node (lf 95669055742090) (lf 116555346772008) (lf 95669055742090) (lf 95669055742090)) (node (lf 14295916739) (lf 1117015860944044122) (lf 14295916739) (lf 14295916739)) (node (lf 1941725) (lf 675621310113693716) (lf 1941725) (lf 1941725))) (node (node (lf 2214731789) (lf 1138774) (lf 2214731789) (lf 2214731789)) (node (lf 12953460881) (lf 1026915279752052780) (lf 12953460881) (lf 12953460881)) (node (lf 136354476007636) (lf 1103478676869480486) (lf 136354476007636) (lf 136354476007636)) (node (lf 3195179) (lf 891795194289324054) (lf 3195179) (lf 3195179))) (node (node (lf 1261056276323024916) (lf 1026906483658653724) (lf 1261056276323024916) (lf 1261056276323024916)) (node (lf 864796144030826654) (lf 737338) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 1603336999258325028) (lf 855766396733407240) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3375457) (lf 891806189405683744) (lf 3375457) (lf 3375457))) (node (node (lf 53330676293649) (lf 9150611967044938924060) (lf 53330676293649) (lf 53330676293649)) (node (lf 48933166964805) (lf 1035937872303833160) (lf 48933166964805) (lf 48933166964805)) (node (lf 16040911023) (lf 1071964470836232200) (lf 16040911023) (lf 16040911023)) (node (lf 954848888546885643) (lf 909828291610361904) (lf 954848888546885643) (lf 954848888546885643)))) (node (node (node (lf 4899020805) (lf 109955995090955) (lf 4899020805) (lf 4899020805)) (node (lf 95119232770189) (lf 125351439925288) (lf 95119232770189) (lf 95119232770189)) (node (lf 117112149942421) (lf 134700509380616) (lf 117112149942421) (lf 117112149942421)) (node (lf 3227907) (lf 7231817312605183361044) (lf 3227907) (lf 3227907))) (node (node (lf 1812127763) (lf 116557292945492) (lf 1812127763) (lf 1812127763)) (node (lf 34638307680295) (lf 1026920777309962294) (lf 34638307680295) (lf 34638307680295)) (node (lf 6241869909) (lf 134704671424600) (lf 6241869909) (lf 6241869909)) (node (lf 3522869) (lf 6494019608349008805910) (lf 3522869) (lf 3522869))) (node (node (lf 1286173) (lf 85767947239452) (lf 1286173) (lf 1286173)) (node (lf 1597507) (lf 136347495645242) (lf 1597507) (lf 1597507)) (node (lf 13208400242012120989734) (lf 12348293128) (lf 13208400242012120989734) (lf 13208400242012120989734)) (node (lf 3441003) (lf 972891874627551264) (lf 3441003) (lf 3441003))) (node (node (lf 15235113123) (lf 100059450884136) (lf 15235113123) (lf 15235113123)) (node (lf 14027399365) (lf 14227947604) (lf 14027399365) (lf 14027399365)) (node (lf 1007667) (lf 6493920523659648335884) (lf 1007667) (lf 1007667)) (node (lf 94567060045864) (lf 972888582535184458) (lf 94567060045864) (lf 94567060045864)))) (node (node (node (lf 24740957888517) (lf 9329000506) (lf 24740957888517) (lf 24740957888517)) (node (lf 4228259887) (lf 94563771826220) (lf 4228259887) (lf 4228259887)) (node (lf 65426780905495) (lf 1103478675124649996) (lf 65426780905495) (lf 65426780905495)) (node (lf 3293453) (lf 828752501322055700) (lf 3293453) (lf 3293453))) (node (node (lf 696341) (lf 126453166162006) (lf 696341) (lf 696341)) (node (lf 7010591510958326464662) (lf 954863182332723254) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 123160269275294) (lf 738667307118723080) (lf 123160269275294) (lf 123160269275294)) (node (lf 3506497) (lf 7674737329858134196246) (lf 3506497) (lf 3506497))) (node (node (lf 121506572181645) (lf 8412616103305648078876) (lf 121506572181645) (lf 121506572181645)) (node (lf 8338874188302428700867) (lf 8265096213702441074752) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 2040039) (lf 1071946878649925640) (lf 2040039) (lf 2040039)) (node (lf 3473785) (lf 972878685588357156) (lf 3473785) (lf 3473785))) (node (node (lf 1026915284114751620) (lf 125351036928040) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 7449731147) (lf 136354475212896) (lf 7449731147) (lf 7449731147)) (node (lf 2007269) (lf 7453160222693544607756) (lf 2007269) (lf 2007269)) (lf 9060433960)))) (node (node (node (node (lf 1335443) (lf 94567328858156) (lf 1335443) (lf 1335443)) (node (lf 1333091880732508196) (lf 1117002666804314152) (lf 1333091880732508196) (lf 1333091880732508196)) (node (lf 15101206729) (lf 123151745499222) (lf 15101206729) (lf 15101206729)) (node (lf 16711884985) (lf 7969732107153134878732) (lf 16711884985) (lf 16711884985))) (node (node (lf 1302667) (lf 954873081494143048) (lf 1302667) (lf 1302667)) (node (lf 35737416605737) (lf 116559775957036) (lf 35737416605737) (lf 35737416605737)) (node (lf 5973385289) (lf 134703462531104) (lf 5973385289) (lf 5973385289)) (node (lf 3522845) (lf 7969930269934786052116) (lf 3522845) (lf 3522845))) (node (node (lf 100066162565254) (lf 1117019160754192486) (lf 100066162565254) (lf 100066162565254)) (node (lf 105565801250972) (lf 105558888153146) (lf 105565801250972) (lf 105565801250972)) (node (lf 6913040483) (lf 891794094777597960) (lf 6913040483) (lf 6913040483)) (node (lf 3359063) (lf 999900282681540634) (lf 3359063) (lf 3359063))) (node (node (lf 14966579355) (lf 85769021210652) (lf 14966579355) (lf 14966579355)) (node (lf 56630687948871) (lf 13422641224) (lf 56630687948871) (lf 56630687948871)) (node (lf 1941677) (lf 111063023042568) (lf 1941677) (lf 1941677)) (node (lf 85771235426332) (lf 7305793449980110340134) (lf 85771235426332) (lf 85771235426332)))) (node (node (node (lf 13221601413) (lf 100064618561590) (lf 13221601413) (lf 13221601413)) (node (lf 26941055131685) (lf 125351037157416) (lf 26941055131685) (lf 26941055131685)) (node (lf 51132995625029) (lf 126450951569498) (lf 51132995625029) (lf 51132995625029)) (node (lf 16577847519) (lf 6493929535256949604372) (lf 16577847519) (lf 16577847519))) (node (node (lf 3288473609) (lf 15033491552) (lf 3288473609) (lf 3288473609)) (node (lf 483379) (lf 1026915279752085548) (lf 483379) (lf 483379)) (node (lf 51133398278219) (lf 1103500667102363686) (lf 51133398278219) (lf 51133398278219)) (node (lf 3440941) (lf 999881586956828694) (lf 3440941) (lf 3440941))) (node (node (lf 1269787) (lf 7379472334386467536924) (lf 1269787) (lf 1269787)) (node (lf 175926223028272) (lf 868410) (lf 175926223028272) (lf 175926223028272)) (node (lf 15369789605) (lf 972859988789870600) (lf 15369789605) (lf 15369789605)) (node (lf 3514795) (lf 108863999754272) (lf 3514795) (lf 3514795))) (node (node (lf 2885984291) (lf 94561892663336) (lf 2885984291) (lf 2885984291)) (node (lf 48933166964745) (lf 8486511190180933402696) (lf 48933166964745) (lf 48933166964745)) (node (lf 16040730801) (lf 1071965570347876360) (lf 16040730801) (lf 16040730801)) (node (lf 85771235803164) (lf 7969876242132420296752) (lf 85771235803164) (lf 85771235803164)))) (node (node (node (lf 79791760605864921497911300) (lf 1138746) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 103915728511117) (lf 819749694074175532) (lf 103915728511117) (lf 103915728511117)) (node (lf 121510330671253) (lf 134701583253512) (lf 121510330671253) (lf 121510330671253)) (node (lf 3326211) (lf 747678904554356756) (lf 3326211) (lf 3326211))) (node (node (lf 10403094675) (lf 116554273030155) (lf 10403094675) (lf 10403094675)) (node (lf 65424633159703) (lf 900819986804178998) (lf 65424633159703) (lf 65424633159703)) (node (lf 6241820701) (lf 1103500669115629636) (lf 6241820701) (lf 6241820701)) (node (lf 3359035) (lf 855785094336987158) (lf 3359035) (lf 3359035))) (node (node (lf 18143888187405) (lf 7379562406379015110684) (lf 18143888187405) (lf 18143888187405)) (node (lf 5033746499) (lf 109964048269376) (lf 5033746499) (lf 5033746499)) (node (lf 16577847527) (lf 111055640723464) (lf 16577847527) (lf 16577847527)) (node (lf 3309935) (lf 7305658340891777351716) (lf 3309935) (lf 3309935))) (node (node (lf 6778298403) (lf 954863182198259752) (lf 6778298403) (lf 6778298403)) (node (lf 12175256455500754599946) (lf 15301640278) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 13651140118577370775602) (lf 7305577262904345001996) (lf 13651140118577370775602) (lf 13651140118577370775602)) (node (lf 9328607272) (lf 8191246189211708604484) (lf 9328607272) (lf 9328607272)))) (node (node (node (lf 95118293082253) (lf 900825487650652224) (lf 95118293082253) (lf 95118293082253)) (node (lf 7449468971) (lf 1116987273641410604) (lf 7449468971) (lf 7449468971)) (node (lf 103367511432038939215052822) (lf 1103464382010146836) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 3260687) (lf 7969732111551181389844) (lf 3260687) (lf 3260687))) (node (node (lf 85771907383428) (lf 123151745499147) (lf 85771907383428) (lf 85771907383428)) (node (lf 9076653869361651826838) (lf 100061598629942) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 53332689952801) (lf 101164465094664) (lf 53332689952801) (lf 53332689952801)) (node (lf 3227975) (lf 8191327228716233981974) (lf 3227975) (lf 3227975))) (node (node (lf 990895282651873420) (lf 116558702215196) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 11953940559313576148996) (lf 105559156768832) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 1876169) (lf 891803990382395400) (lf 1876169) (lf 1876169)) (node (lf 3219847) (lf 7674737337554715590692) (lf 3219847) (lf 3219847))) (node (node (lf 56628540153895) (lf 12885426216) (lf 56628540153895) (lf 56628540153895)) (node (lf 14027448523) (lf 15435907174) (lf 14027448523) (lf 14027448523)) (node (lf 8121147479) (lf 6272586616372495335436) (lf 8121147479) (lf 8121147479)) (lf 125353654517800))))) (node (node (node (node (node (lf 1106053) (lf 819749699509993516) (lf 1106053) (lf 1106053)) (node (lf 88859811120685952352403462) (lf 1026926274868150312) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 14966972619) (lf 1026937269984608340) (lf 14966972619) (lf 14966972619)) (node (lf 2040055) (lf 7453178237092054122508) (lf 2040055) (lf 2040055))) (node (node (lf 774704907479523466) (lf 105562176700480) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 11879702695) (lf 8412580083304722071596) (lf 11879702695) (lf 11879702695)) (node (lf 5973401685) (lf 134700240994326) (lf 5973401685) (lf 5973401685)) (node (lf 3424537) (lf 7674593213570546450452) (lf 3424537) (lf 3424537))) (node (node (lf 116558702747780) (lf 136348502523994) (lf 116558702747780) (lf 116558702747780)) (node (lf 136352328261814) (lf 1116992771199778870) (lf 136352328261814) (lf 136352328261814)) (node (lf 12986944727638820388896) (lf 972854491231649800) (lf 12986944727638820388896) (lf 12986944727638820388896)) (node (lf 3260747) (lf 855768595756744730) (lf 3260747) (lf 3260747))) (node (node (lf 2214846487) (lf 126454307012636) (lf 2214846487) (lf 2214846487)) (node (lf 954873085387358340) (lf 1035933474257322048) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 59930564976683) (lf 101166478606344) (lf 59930564976683) (lf 59930564976683)) (node (lf 3473789) (lf 828759099599880230) (lf 3473789) (lf 3473789)))) (node (node (node (lf 1409359877) (lf 100064618299446) (lf 1409359877) (lf 1409359877)) (node (lf 32438613270563) (lf 15301640232) (lf 32438613270563) (lf 32438613270563)) (node (lf 1728595) (lf 1026943867054456918) (lf 1728595) (lf 1728595)) (node (lf 1007725) (lf 7969759128750899150860) (lf 1007725) (lf 1007725))) (node (node (lf 1695879) (lf 1026930675263766600) (lf 1695879) (lf 1695879)) (node (lf 11215908654132681310224) (lf 126455380754476) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 8120901705) (lf 134702523777060) (lf 8120901705) (lf 8120901705)) (node (lf 3211559) (lf 738672804677025814) (lf 3211559) (lf 3211559))) (node (node (lf 2214780937) (lf 864776894657396764) (lf 2214780937) (lf 2214780937)) (node (lf 11732417495893935505438) (lf 109957203165242) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 15369789603) (lf 1071938082556772360) (lf 15369789603) (lf 15369789603)) (node (lf 3391835) (lf 891802890870751264) (lf 3391835) (lf 3391835))) (node (node (lf 6509830175) (lf 85769021243420) (lf 6509830175) (lf 6509830175)) (node (lf 927851487757353094) (lf 1008916274136924232) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 13503516619794991923246) (lf 891817184522125320) (lf 13503516619794991923246) (lf 13503516619794991923246)) (node (lf 85771235573788) (lf 7969930279830390702118) (lf 85771235573788) (lf 85771235573788)))) (node (node (node (lf 73735) (lf 1035927978913873974) (lf 73735) (lf 73735)) (node (lf 11068532859376786292772) (lf 126450683035688) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 12544182333624451366932) (lf 1117018059967381604) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 16510730430) (lf 7969669061156398088212) (lf 16510730430) (lf 16510730430))) (node (node (lf 11879456909) (lf 15435874315) (lf 11879456909) (lf 11879456909)) (node (lf 12282388627) (lf 8486529189186280128556) (lf 12282388627) (lf 12282388627)) (node (lf 104576584825608357357961290) (lf 1103496269726875696) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 3260721) (lf 7969732112650693017622) (lf 3260721) (lf 3260721))) (node (node (lf 85232590831888008332066826) (lf 8412490002516081475612) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 106115691389105) (lf 6040502330) (lf 106115691389105) (lf 106115691389105)) (node (lf 1892455) (lf 101165404733448) (lf 1892455) (lf 1892455)) (node (lf 3506533) (lf 936856480001851424) (lf 3506533) (lf 3506533))) (node (node (lf 11476967587) (lf 94563771711528) (lf 11476967587) (lf 11476967587)) (node (lf 12101460469257547055112) (lf 1035937872572366920) (lf 12101460469257547055112) (lf 12101460469257547055112)) (node (lf 130857723101360) (lf 1071978764487606280) (lf 130857723101360) (lf 130857723101360)) (node (lf 1008892084880637963) (lf 936856486981271620) (lf 1008892084880637963) (lf 1008892084880637963)))) (node (node (node (lf 614411) (lf 9328836666) (lf 614411) (lf 614411)) (node (lf 8707655931444491223180) (lf 819749695953223724) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 9003002018649834291348) (lf 134703462531080) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 3178761) (lf 882786895388737556) (lf 3178761) (lf 3178761))) (node (node (lf 14161207443) (lf 1117009263874179083) (lf 14161207443) (lf 14161207443)) (node (lf 105015777091751) (lf 116560447045686) (lf 105015777091751) (lf 105015777091751)) (node (lf 53332690034775) (lf 1103500669920936016) (lf 53332690034775) (lf 53332690034775)) (node (lf 3211583) (lf 999900282413105174) (lf 3211583) (lf 3211583))) (node (node (lf 10478164982626875768844) (lf 864776897476165660) (lf 10478164982626875768844) (lf 10478164982626875768844)) (node (lf 14161584323) (lf 116561118134336) (lf 14161584323) (lf 14161584323)) (node (lf 131407143526599) (lf 765702099425329160) (lf 131407143526599) (lf 131407143526599)) (node (lf 3506547) (lf 828759099465662500) (lf 3506547) (lf 3506547))) (node (node (lf 6778363941) (lf 1116992771199516712) (lf 6778363941) (lf 6778363941)) (node (lf 1695823) (lf 15301640282) (lf 1695823) (lf 1695823)) (node (lf 2023635) (lf 8781316788803793485836) (lf 2023635) (lf 2023635)) (node (lf 1105960) (lf 8781560015069509140550) (lf 1105960) (lf 1105960))))) (node (node (node (node (lf 1597573) (lf 11543863340) (lf 1597573) (lf 1597573)) (node (lf 1035927981061849222) (lf 954873077803057192) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 16040845519) (lf 116555346821204) (lf 16040845519) (lf 16040845519)) (node (lf 16577781943) (lf 765688905285763084) (lf 16577781943) (lf 16577781943))) (node (node (lf 647179) (lf 1026926277217255488) (lf 647179) (lf 647179)) (node (lf 12819226795) (lf 900814489246040108) (lf 12819226795) (lf 12819226795)) (node (lf 66526426882121) (lf 134702523662358) (lf 66526426882121) (lf 66526426882121)) (node (lf 3244315) (lf 891813891221798932) (lf 3244315) (lf 3244315))) (node (node (lf 5838725143) (lf 1035951068658057312) (lf 5838725143) (lf 5838725143)) (node (lf 34638576050203) (lf 8486511180285328752694) (lf 34638576050203) (lf 34638576050203)) (node (lf 123709890961617) (lf 81366008102920) (lf 123709890961617) (lf 123709890961617)) (node (lf 3277139) (lf 6272640667264605274138) (lf 3277139) (lf 3277139))) (node (node (lf 4228112411) (lf 954848888949997596) (lf 4228112411) (lf 4228112411)) (node (lf 1026937276696404100) (lf 1026926275271098432) (lf 1026937276696404100) (lf 1026937276696404100)) (node (lf 109412288176133265261609002) (lf 882802288551657480) (lf 109412288176133265261609002) (lf 109412288176133265261609002)) (node (lf 85770966892555) (lf 882806693175001126) (lf 85770966892555) (lf 85770966892555)))) (node (node (node (lf 2483134469) (lf 12214919222) (lf 2483134469) (lf 2483134469)) (node (lf 90068884532267569981440010) (lf 116554004594728) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 5839151171) (lf 126450951569494) (lf 5839151171) (lf 5839151171)) (node (lf 2007277) (lf 7969885229540465754124) (lf 2007277) (lf 2007277))) (node (node (lf 7600842271574581133446) (lf 14227767307) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 106114751766673) (lf 9150539918246993887276) (lf 106114751766673) (lf 106114751766673)) (node (lf 136904298930377) (lf 1103496268921569316) (lf 136904298930377) (lf 136904298930377)) (node (lf 3408169) (lf 101165136347158) (lf 3408169) (lf 3408169))) (node (node (lf 5972959253) (lf 85767678656540) (lf 5972959253) (lf 5972959253)) (node (lf 12953575583) (lf 1117002666804314170) (lf 12953575583) (lf 12953575583)) (node (lf 59930162274341) (lf 747680004065902600) (lf 59930162274341) (lf 59930162274341)) (node (lf 3277151) (lf 891803990382395424) (lf 3277151) (lf 3277151))) (node (node (lf 53330676293661) (lf 9150593952646429409308) (lf 53330676293661) (lf 53330676293661)) (node (lf 1035941177349128326) (lf 1117002666804428872) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 1958095) (lf 936856480001851400) (lf 1958095) (lf 1958095)) (node (lf 10469212171) (lf 891813892698193962) (lf 10469212171) (lf 10469212171)))) (node (node (node (lf 1237127) (lf 105562176487482) (lf 1237127) (lf 1237127)) (node (lf 97318390292621) (lf 1035951066443415592) (lf 97318390292621) (lf 97318390292621)) (node (lf 119311307530389) (lf 81372115009544) (lf 119311307530389) (lf 119311307530389)) (node (lf 3162371) (lf 6272586620770541846548) (lf 3162371) (lf 3162371))) (node (node (lf 1204243) (lf 16644104312) (lf 1204243) (lf 1204243)) (node (lf 169328146415636) (lf 864791188308705334) (lf 169328146415636) (lf 169328146415636)) (node (lf 104576584825607806998102042) (lf 134703463465030) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 3424565) (lf 7305658333195195957270) (lf 3424565) (lf 3424565))) (node (node (lf 711654513434574986) (lf 9150404801462079504412) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 106115624304816) (lf 136347495612474) (lf 106115624304816) (lf 106115624304816)) (node (lf 13208400242012121219142) (lf 90162369658888) (lf 13208400242012121219142) (lf 13208400242012121219142)) (node (lf 3457383) (lf 936857579513495584) (lf 3457383) (lf 3457383))) (node (node (lf 12013854883) (lf 1035922479140667432) (lf 12013854883) (lf 12013854883)) (node (lf 119311039013063) (lf 123159530176596) (lf 119311039013063) (lf 119311039013063)) (node (lf 974899) (lf 6051198665889813790732) (lf 974899) (lf 974899)) (node (lf 85771235967004) (lf 972886383511928902) (lf 85771235967004) (lf 85771235967004)))) (node (node (node (lf 1663115) (lf 126452897726522) (lf 1663115) (lf 1663115)) (node (lf 1433647) (lf 864785690750566444) (lf 1433647) (lf 1433647)) (node (lf 52232641470535) (lf 1103463281961631756) (lf 52232641470535) (lf 52232641470535)) (node (lf 3178765) (lf 999880487445200916) (lf 3178765) (lf 3178765))) (node (node (lf 1946329107) (lf 123151745466379) (lf 1946329107) (lf 1946329107)) (node (lf 135802102669479) (lf 125356540198966) (lf 135802102669479) (lf 135802102669479)) (node (lf 12913153249393756454942) (lf 675616911396012040) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3350935) (lf 7969876227838769135638) (lf 3350935) (lf 3350935))) (node (node (lf 103914386186381) (lf 900805693153017884) (lf 103914386186381) (lf 103914386186381)) (node (lf 15235342531) (lf 12885770304) (lf 15235342531) (lf 15235342531)) (node (lf 1892581) (lf 891802890870751240) (lf 1892581) (lf 1892581)) (node (lf 3408249) (lf 7969786163542802956324) (lf 3408249) (lf 3408249))) (node (node (lf 125905692565637) (lf 116553870164008) (lf 125905692565637) (lf 125905692565637)) (node (lf 7449747535) (lf 125359358771296) (lf 7449747535) (lf 7449747535)) (node (lf 1728691) (lf 6272568601973985820684) (lf 1728691) (lf 1728691)) (node (lf 116553870016523) (lf 8191327257303536304202) (lf 116553870016523) (lf 116553870016523))))) (node (node (node (node (lf 1204363) (lf 94563771711499) (lf 1204363) (lf 1204363)) (node (lf 22542605918217) (lf 1026930672914726952) (lf 22542605918217) (lf 22542605918217)) (node (lf 123709085573321) (lf 9150611997831264501844) (lf 123709085573321) (lf 123709085573321)) (node (lf 206716307161176) (lf 891789696731185164) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 1302673) (lf 13422878792) (lf 1302673) (lf 1302673)) (node (lf 16040583343) (lf 8486403088396713525292) (lf 16040583343) (lf 16040583343)) (node (lf 66526963769429) (lf 1071939182941552662) (lf 66526963769429) (lf 66526963769429)) (node (lf 3391773) (lf 7969876226739257507860) (lf 3391773) (lf 3391773))) (node (node (lf 819742003734659206) (lf 1117018060974129252) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 12953559213) (lf 1116992771199942710) (lf 12953559213) (lf 12953559213)) (node (lf 123709958062288) (lf 101165002031112) (lf 123709958062288) (lf 123709958062288)) (node (lf 3473749) (lf 7305676349792728727578) (lf 3473749) (lf 3473749))) (node (node (lf 6375858207) (lf 9150539909450900865052) (lf 6375858207) (lf 6375858207)) (node (lf 56630151028807) (lf 13422510152) (lf 56630151028807) (lf 56630151028807)) (node (lf 7315742765) (lf 1071953475719790600) (lf 7315742765) (lf 7315742765)) (node (lf 9328869383) (lf 972878685722574886) (lf 9328869383) (lf 9328869383)))) (node (node (node (lf 4630814725) (lf 100064618528822) (lf 4630814725) (lf 4630814725)) (node (lf 94569476931722) (lf 1117009263874179112) (lf 94569476931722) (lf 94569476931722)) (node (lf 14295916691) (lf 1035953265466703962) (lf 14295916691) (lf 14295916691)) (node (lf 1941693) (lf 6051207677487115059220) (lf 1941693) (lf 1941693))) (node (node (lf 3288473613) (lf 1106010) (lf 3288473613) (lf 3288473613)) (node (lf 864788446912544912) (lf 1035922479141011500) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 136354006204616) (lf 134702523793446) (lf 136354006204616) (lf 136354006204616)) (node (lf 3309867) (lf 909809593067241494) (lf 3309867) (lf 3309867))) (node (node (lf 1261056275651919880) (lf 1035913683047612444) (lf 1261056275651919880) (lf 1261056275651919880)) (node (lf 1581121) (lf 15033172026) (lf 1581121) (lf 1581121)) (node (lf 13134568224772871192612) (lf 882787994900283400) (lf 13134568224772871192612) (lf 13134568224772871192612)) (node (lf 3408225) (lf 891809487940616224) (lf 3408225) (lf 3408225))) (node (node (lf 87046201075363972919820304) (lf 1035913683316555804) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 40136939708425) (lf 109958277054536) (lf 40136939708425) (lf 40136939708425)) (node (lf 1958125) (lf 936857579513495560) (lf 1958125) (lf 1958125)) (node (lf 954848892238331932) (lf 972878686393663536) (lf 954848892238331932) (lf 954848892238331932)))) (node (node (node (lf 2751602697) (lf 109960491499578) (lf 2751602697) (lf 2751602697)) (node (lf 130303739125901) (lf 1117018059967332392) (lf 130303739125901) (lf 130303739125901)) (node (lf 121510599237829) (lf 16441933832) (lf 121510599237829) (lf 121510599237829)) (node (lf 3260675) (lf 7305604288900155785236) (lf 3260675) (lf 3260675))) (node (node (lf 3422740499) (lf 116554004594699) (lf 3422740499) (lf 3422740499)) (node (lf 30239992635415) (lf 1116992771199549494) (lf 30239992635415) (lf 30239992635415)) (node (lf 6241869853) (lf 134706147819630) (lf 6241869853) (lf 6241869853)) (node (lf 3359031) (lf 828755799991205910) (lf 3359031) (lf 3359031))) (node (node (lf 18143888236565) (lf 1026906483658801180) (lf 18143888236565) (lf 18143888236565)) (node (lf 4765294659) (lf 1035953265466703930) (lf 4765294659) (lf 4765294659)) (node (lf 16040911075) (lf 104457765650440) (lf 16040911075) (lf 16040911075)) (node (lf 3457387) (lf 999917870841004064) (lf 3457387) (lf 3457387))) (node (node (lf 8338730055520019054755) (lf 864791188308672552) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 14564270277) (lf 136353669906516) (lf 14564270277) (lf 14564270277)) (node (lf 811091) (lf 828743704692031500) (lf 811091) (lf 811091)) (node (lf 94560953106443) (lf 972891881070067792) (lf 94560953106443) (lf 94560953106443)))) (node (node (node (lf 80999653353768227677749252) (lf 136348502523962) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 7449485359) (lf 1026915279751823404) (lf 7449485359) (lf 7449485359)) (node (lf 103367511432038939215151174) (lf 134702523580428) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 3162383) (lf 7305649324896429572116) (lf 3162383) (lf 3162383))) (node (node (lf 5704491029) (lf 136348502523990) (lf 5704491029) (lf 5704491029)) (node (lf 9076653869361651925158) (lf 954863182601158710) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1843297) (lf 747674506507681800) (lf 1843297) (lf 1843297)) (node (lf 3522881) (lf 7969885235038023893014) (lf 3522881) (lf 3522881))) (node (node (lf 846763051944411276) (lf 8486403079600620503068) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 1613893) (lf 8412670166292385923136) (lf 1613893) (lf 1613893)) (node (lf 1892553) (lf 792724797103849480) (lf 1892553) (lf 1892553)) (node (lf 3506553) (lf 999900283352629284) (lf 3506553) (lf 3506553))) (node (node (lf 125355399856260) (lf 126450682773544) (lf 125355399856260) (lf 125355399856260)) (node (lf 6375989319) (lf 126459138850916) (lf 6375989319) (lf 6375989319)) (node (lf 2007253) (lf 7969669056758351577100) (lf 2007253) (lf 2007253)) (lf 123154362794024)))) (node (node (node (node (lf 1597587) (lf 1008900883591462956) (lf 1597587) (lf 1597587)) (node (lf 1333088032240467976) (lf 14227767336) (lf 1333088032240467976) (lf 1333088032240467976)) (node (lf 123709085524113) (lf 125351037190230) (lf 123709085524113) (lf 123709085524113)) (node (lf 1121531563521802424) (lf 828753600296828940) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 1433739) (lf 109960223178824) (lf 1433739) (lf 1433739)) (node (lf 26941055115281) (lf 11543429164) (lf 26941055115281) (lf 26941055115281)) (node (lf 8120901717) (lf 134704670638112) (lf 8120901717) (lf 8120901717)) (node (lf 3277089) (lf 693636808134836246) (lf 3277089) (lf 3277089))) (node (node (lf 819742003734659206) (lf 136347495776263) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 1564735) (lf 105559156588602) (lf 1564735) (lf 1564735)) (node (lf 7181475939) (lf 909808493555515400) (lf 7181475939) (lf 7181475939)) (node (lf 3408215) (lf 7969885237237047148570) (lf 3408215) (lf 3408215))) (node (node (lf 12819095703) (lf 1116978477548617756) (lf 12819095703) (lf 12819095703)) (node (lf 98530627489893313900199942) (lf 136352864600136) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 15906676909) (lf 114361557975048) (lf 15906676909) (lf 15906676909)) (node (lf 774704907143184412) (lf 7674728331454972461094) (lf 774704907143184412) (lf 774704907143184412)))) (node (node (node (lf 11074183301) (lf 100064886997046) (lf 11074183301) (lf 11074183301)) (node (lf 26941055131661) (lf 7114244136) (lf 26941055131661) (lf 26941055131661)) (node (lf 46734814781461) (lf 136347495776346) (lf 46734814781461) (lf 46734814781461)) (node (lf 16577847487) (lf 828744804740546580) (lf 16577847487) (lf 16577847487))) (node (node (lf 5435957257) (lf 15033524320) (lf 5435957257) (lf 5435957257)) (node (lf 417827) (lf 1035922479141044268) (lf 417827) (lf 417827)) (node (lf 51133398278171) (lf 1103503965637296166) (lf 51133398278171) (lf 51133398278171)) (node (lf 3457325) (lf 6125057705276382412822) (lf 3457325) (lf 3457325))) (node (node (lf 32437539397651) (lf 94568469331996) (lf 32437539397651) (lf 32437539397651)) (node (lf 175926223028256) (lf 16643981370) (lf 175926223028256) (lf 175926223028256)) (node (lf 15906676933) (lf 999881586956746760) (lf 15906676933) (lf 15906676933)) (node (lf 3375461) (lf 114361557975072) (lf 3375461) (lf 3375461))) (node (node (lf 2886000675) (lf 864785690750451752) (lf 2886000675) (lf 2886000675)) (node (lf 48933703852101) (lf 1008916274808094792) (lf 48933703852101) (lf 48933703852101)) (node (lf 1941713) (lf 972891874627551240) (lf 1941713) (lf 1941713)) (node (lf 85770967400476) (lf 7674737344151785357360) (lf 85770967400476) (lf 85770967400476)))) (node (node (node (lf 1138699) (lf 116553870163979) (lf 1138699) (lf 1138699)) (node (lf 103915460010125) (lf 7084369473998944649260) (lf 103915460010125) (lf 103915460010125)) (node (lf 9003002018649834406084) (lf 134701985955848) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 3350935) (lf 765693303332274196) (lf 3350935) (lf 3350935))) (node (node (lf 12013707411) (lf 116557561413716) (lf 12013707411) (lf 12013707411)) (node (lf 11437512784544503578662) (lf 900819987072614454) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 15101305045) (lf 1103496271203270726) (lf 15101305045) (lf 15101305045)) (node (lf 3391803) (lf 882806692101259286) (lf 3391803) (lf 3391803))) (node (node (lf 10477894764999764770828) (lf 7822284264148849655836) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 5570617411) (lf 900825484362317888) (lf 5570617411) (lf 5570617411)) (node (lf 16040911047) (lf 114354578259976) (lf 16040911047) (lf 16040911047)) (node (lf 3342703) (lf 7969741127546529169444) (lf 3342703) (lf 3342703))) (node (node (lf 3020234789) (lf 100061329932328) (lf 3020234789) (lf 3020234789)) (node (lf 99740291233317385788735498) (lf 15435874390) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 2023669) (lf 7453151215494289850380) (lf 2023669) (lf 2023669)) (node (lf 105557411561479) (lf 7969930296323065118788) (lf 105557411561479) (lf 105557411561479)))) (node (node (node (lf 95118293049477) (lf 954868683179196480) (lf 95118293049477) (lf 95118293049477)) (node (lf 4228243495) (lf 7379562415175108132908) (lf 4228243495) (lf 4228243495)) (node (lf 1777753) (lf 134700106776596) (lf 1777753) (lf 1777753)) (node (lf 3293455) (lf 8191093040436098662420) (lf 3293455) (lf 3293455))) (node (node (lf 954848892909928580) (lf 123154631229530) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 9076653868811560468630) (lf 1008906378532274230) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 53332287299617) (lf 882782497342062600) (lf 53332287299617) (lf 53332287299617)) (node (lf 3342663) (lf 738675003700281370) (lf 3342663) (lf 3342663))) (node (node (lf 8117414155484147122316) (lf 10469687324) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 125908377182403) (lf 1008911876090413120) (lf 125908377182403) (lf 125908377182403)) (node (lf 16711983305) (lf 936839987327189000) (lf 16711983305) (lf 16711983305)) (node (lf 3375485) (lf 7969885242734605287460) (lf 3375485) (lf 3375485))) (node (node (lf 56628540203047) (lf 954868679756480552) (lf 56628540203047) (lf 56628540203047)) (node (lf 14027448519) (lf 136354877866086) (lf 14027448519) (lf 14027448519)) (node (lf 8121147447) (lf 828747003226963980) (lf 8121147447) (lf 8121147447)) (lf 126452897726504))))))
set_option maxRecDepth 524288 in
private def p24838 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1bbc3af47338dde1cca386c6ef0e191cc6398875c8d4b1cc435244338eb610ca397c75b0e5d1a7e3ad869e8ca71df432946a18efa1a82316c78b0c591e063c4862c8ed31e0431647678f0e18b23b1c7850c5917763b485dc8e1f1d9c2ee465d8ec61772219c70f0865001632e80048cb3196400246578cae001232ac6550009194e32980048c9f193c0024677809619da853c051214d42ce31190b2a03b00fc80e423180da08c2044c0690111082e028820a87c701bc1f1421380a2084a107c051041d0836028820c84230144108423980da08e2119c06d046508d60368234846f01b411b44618bee11821d4c0530751047e027811e810301a4040408780d2021a08cc04f023115162fa854488cf17dc23344638bee118a22fc5f708bd11962fb84648c3f17cc30f414f80d6053a1d5c05307550eb602983aca02b0dac80a4ff380a23fca871c29721211afe3b086be8ecb086483c4179862e09920bbc1790c7205da150c27501820ce415044ed89da1d9419443af80a60eba832c61d09711bb639886ec8d531aa43b586e88e131bbc384468b8ef61a2a33ac273016e419411f8674a1c3007c1c65003838a0a54382c0510e091ad635a822ea00301b480044c5898a1304801467d8802171a048c67d0121437e0658401015d43762398bd8a1b741f403d50d9815e005c08c47058ac2083233cc09106ba19e43be870507b90f7e1ae83de840b0814048467784f24192000c047012219dc3bd866700ba000483350d7856602ba86ac04307110f9603783e487c301bc20383e0a1a70ff4844467f804a01ea2d5c0910cfe1cc43ae85aaa1a3011c1dd83a08ca302443288676a19f01b41488239004210241f246818d020242866c45b09750f7e2c483de8107025c04e8082882b13f420a50c78cee0242833d06704051d9686380908d571e0c3b285dc8ceb01dc33a86aaa19700fc07e50c985620d3a83cc339054d081683c8204a18f19f4375c75b0dd541be002809120de194a35bc7310d6d41c60369070a18b036c86150b9838e42e208dc04f0235430e02781a1023105160c7806302891bee3b586faa183071c13446ff8dde1bfa191c3d7096d051619181450dda1cc434950bfa0a6424a83ed07d0121403633c8090882b024420a900d0ced42f68548340a177031c15b50b980da092c11b50b7868e0bfa08bc04f033e045a85ac611061908ae187822aa167134c21684e7099142c6032822aa08f0a741a046b1a08e1ac236fc7830dbd42be15e9054a15b187418650ab8d6e19d63988674a1531dc437950a7850e082a852c615214718b43b787830f01428636886b38ec21aca84fc04f01b6046a393c7830e4d42762ff86148ee31dcc3b8509b8cfe024284cc41d0a31425e82990968e271e0c389509782420b3284ac2bd0599424e15e82ca82a706640a95091880602ba847c0dd20d5422e15e908a8d6b024483786b4a11b1dac3544683833e0ba408e466b8ed619aa08ec04f0239044e02480910d06044a845c2cb208a0c4a36ec78d0db9422603783e0a10f0b2c842d0530c29021603480848ce31df43385063a0c60a8a801c5dd0c5a400c3b150838a6641a62ee90690e7d42063be86b4a0f341e4354507f812201e483ec6770ef619ba32fc6ff0122197c340467b8cf6024237ec76b0df941ee03b82a10ce21df436246838d0641e63b5867aa0ef0a4c02882e704151a463ad8690a0eb078c613507380d2020a346c77d0d1941c60e38238a0df1df433c415180d60542836c097056d41ae0cd905aa0d31e343b141f980da07e2809c06f2025196e32d86aa8ea71e0c3a950678d56024432d867e83f30a3c11a41f383e600340fc415380d6054a832c1bf0401054e0718152a0c70244361877b0ced418622d8102a0bf014c1b183aaa0bb003c01081f08eff1dfc316505b80d6054a82cc40b0a211b6e2d686468ccb199436d5045a08a1b720e7c1cf03a217c2331c4450e32185c3318776a0af17ec3095033a0661b7282ac2cd20a71dbc366c7830d9919863b886610de60cf2385c76d0c2d1946328870b08254146300839908ed413e30485f30602187a826c1c90045412e0d9833e8daf1e3436b5049835e0cfa367c6cf067e411e33086f2a08b1e34365504382220b82820c2bb207f07f416f503d8d321c563b987148e4b1c943c68694a077181c32346898cc61a2281cc05b092234f281bc3470b8e18d430e8518a06b1e3439250338f1a1db238ec78d0e3940c634c902f8ee61b3a156c2b5055a02ba816c5b70c7514ae00e801f0a5540ae302848d022211e2814c3190c75409e30990258a021dc43b98738a047120c810c4290885407e005801f070d094e020838e8463071c1298230a03b037c07e501b80de10141b583e4a03303f400e81f6a02f025c04d84f48ac70c5c31d43a780a60e9a2acc5590ac617c20e5c62d0e861dcc3c241c98392072c2f8501580a610141d35013880e0f92808c0e10871403e2f986070c3d40363bd870aa017142c31d43c987fe014c1e4836307514026316833d0f021e0c37850078bfe129430b5005863618ea801c78d0efd400614882349fff185429987418ede107e3c18740882f105c20f80ae9ffb17f424986169ff717fc30b4ff9886a10dc0114ff78b9e0b2a7fac62505860c841884ff3839a0a3410944c789a6188c273842d098d) (q (ReplayFast.packedGroup 6 0x39840d58127108612ac6914e65825239860b08141107d218646c886110521e8c41a82bd059a1b4c38c84dd236620ea46cc0f101ea1eda430c8611cc213743d84861802e002407e91a900da01ac43082c3059a1b2c36b88d91c7718140888e3b05c1398600b800901fa027c00c820b235201b403591b90f4e1e7416182cd0d961b4c36b87191cc2399468581110f7939961618127026638ec17085cd0889398672e8d0f1c6a0b6410c8e65068e39828dcc017001203f48d491b500d201ac8dbce330222219a8dac017001203f48da4e339c6637240ac8e34a36b46a404f801904160b0c036806b059a1b2c8da8e3b02220b6447581411c9938ee71d830f1c6546d616186d70dba0c4c0a088eb2087181482151b38852121c22251b1888a46be16691ad8daa1c6a88ac069002e0024035911502ed46ae004801903e1469e8d382d91c663a7c0ae8de8a353027400b811e8aaf155c2f851a780d201ac7808e4d02ba37ea8d2c59d04d146863b387450a61393e034806d00d637f4781815d1c9d394e004801903ed199633286149c2701a40358e131ca546762ff91a09c274674732815b1c25394e7298f06a34701a40358f051bfe057472851a185c2185c332c6650ef1212e2cb884aa2b7456c221519f8c720d4a729ce5302ba38028cec15702b2376232fc15b1c310e7e32f839ea3370a340e6820ca3330a1c8ca41d58b96175c23b41d383a607542f851978e4e1cdc2815195838a08328c9d019063641ca327c04b0376193a8c8c06707e61c0a8c7c0b7018233ca8c6c4fb09fe37028c5c0bd017e3db28c4c40d07590e6e06a818d0092403433d81130ca642341cd8206a30f1d0430a51858a3e14da8c1d0a31ff546066f1812b1b9145fe181861ea2fb130c1ee517b878a0f047775179807e040a3c0c73b0f0116a62c485a8a2ef01b414780aea2eb0a4c10551738b3a0212074c0e920b519a63298668a2e3010c2a181f6a2df0664071811e8eab10143aa516da05e1bca8b5c51d0a6545a621484810889459e3a5873ea1071474841516589be18ea083c4df08bd0406083800b02011d561b583a88e871d0c3aa5163859e176429b51618b3618ea8afc5f3071f0c6c2ce863a870b0e14007838ea2bb0aec36a82caa2b71c643c051598b2a44c28abc1d9059545561c084668d771d4435d5153a29a1b848179094a2a3176c166514f890a198a8a6c06300ca44ca8a5c37708bd45260318067224e10ac3948715088945168a282cca28f149c2928022a25b136c89651458b9e185a86bc2ab21ad449e26a9126a28716c42d780af084614528a0c5b1015d42a6854833ea27f10b4267513d81ee059289dc485225d44e618f833ea26f18b42e48616a26b0ac42e35133857a0c52898c06700ca44a2897d0a30c2d44b60318061035e058a895c401084602ba894c51f0b21449e21584cca24b002c0f843cb86c60f2c1d35123807a41ca890c30f0651447e01f81f6a23b17d40fb4fbd89c206027ddce311f820f0c7dd4e31876e0ef47de4e2d9c62152c716511b8332038c0a746678cce017288cc03d010915a60cf81188acf159c2b485f084bb097431d511789c618ea1b7c36f06da17c235ac06504f60c3c35a46a58d4a196288ac10309c605f2889c5af0c89444600e80fca21f0d2431d510d85a60472885c5c10c7544262bd830ca20f067c144834705d20cd22e1c5c30c7544160568424a207068c19a5101807241ca87dc0c7007643ea87fc31b0b3a09aa87ec2890346437a87dc25b010943e61ab839ea1c7067c02790e2a1ef046400f83a6a1eb102c1d750f388160eb2878c19f0f0943be1b18ff188160e9a7f7cff107f63fba876c2bd062143ae8499045062143a61ff83a6a1cf157c1d742618b7e18ea12fc26104be18ea872c57b03e5436e0108388a1a317cc31d426784ce0cd2863c01303e1422e01d9072a0f719ac02e50798cba1b2a133c2970c89098e133863704c51c8e1d884248e1f1c8c3875067833e0472832c03b203b032483942eb8ec2407407e853d01c217c4175861b0611406606480848f1b0d8c1c5478b807202223c4c62d0dee0cfa1b4c36906ce17c23c3c6d70d951dee05b802f04861dea3c2c0db02311e0e3b1902f21251df61e983ac85fb0ec483242f585ea17a417e477b80c241ea33ac0610ce91dce03090da8ed7012c833420580960812115c06504551da613a907887bf019c1ef4761807e40623afc3eb21a119fe030867e8ebb1894845475b807e07c202ec04700b9164631085908b1f18842c7458d8c421632267c623099d132e31184ca8403012c100407b80c201ea116c0650459051e03181468297018c0a543a1809a0e8203bc06100ed0e7e026839e874b01341d243a3809a0e8a0a4c0630291081e02582068407012c10143dd80ce0f7203cc06100f108be032822e8623189418844cd8c461332264c62309910c5631283148627189418947218ee61c82343c7730d0d1d0e3b987428e7b1e0c3b446978f061a5a32ac76b0ca91a8e3b586a28e071dec863464f8ef6193a37cc77b0e051bde37c86f68dcb1be437246d58df21b52360c6f90d811a7637c869c8e771cf439d472b8e7a1caa391c73d0e451c6639e87188e031cf4380469b8e7a1a6a3abc7610ead1d3e3b0874e8e8b1d843a2465d8f1a19723a8c78d0ea11d2e3c6874a8ddf) (ReplayFast.packedGroup 6 0x43660278efb024e3d526c1cd831da7029c05184f49b074364769804f1dfa360c7518f57824e3d5a8e9c3990ffd3b4e86c8d831da63a8c02781331d793b4e6c190d902563a8e029804f1b8634fc2368dba9b0743646c18dc3009e34fc0948d629b0743647518d831da60c047d4c7f1106e07f42ba88f29da723b44418ed3009e06cc75e4ed3a1b2220c47681b302563d5a6c1c04f00a23ea46c1812b1da54746479883703fa1fc28e7cda1025234ca8e5d1c72396345c02791cd824234ca8e5c04f1aaa471e8e38127025a38fa8e3ce6302463aba8d8c011000e040a8d4c123024e39ba8d3c04f1a7e358c0908d24a3471b341665163914a06cc43e513b824e04b472250e191da06cc44150d98c3a3a8a7b0c4f50c9120960ef81e310493a8e2c080a7012a10947514f3f80a6013c78ecee11b36049c79e4ee38fe204443ed4ed780a235e47c3821b1eb53ade10c82171ecd3aae3f288a9905a07f44544ea3809e3b8c6cf81271e7d38ce1cc837b1f89383e003801303ed1c3e300870f20a126462bd81f6920b0144027832b05e923fe0538095084923ae07a916891cb123c24587e5083a1fda470c2730ed5237e2f585ef03ad232e0dd88c38502080a42ec4e308bd20c60078015003600847fc8462904710341d4481d86ca0f92398c60d0c8d1ae60e7820a8b4f130c0a5437386e617c214fc279040d08b6026854b00ce16240df822d0406169c356422d853e08b435c85a78dde169a14fc29f0e62169a40cc383007e1512409d0a90c311ff618d817d1f7a037482d47518ea21b2a3f5c0f101ea26423e7c015000e42641c447b381e203d43d947c9809e43623e1c051041a006405747bd8ede107c29847b789921c9639281628f4716dc81d47178b5a182c32245d786f61c5c22385d70bb614dc8db82cc8e2f1c5c38d87450daa458a3cbc37b0dc3147c29845cd8b9a173c8d846db89c2145230fc60d06561922274c00b21c1089e01e8088827f35e47c783b71f2103ce7c18f930b123e6a037d1a500bf21743e591a91062017c421813f00de2064807879f00d2005c004806b095603fc40980f31c6501be3e58843235201bc3de87cf045201b40888ed680df1f2c421806f0282403c00b8009095603fc8d1406f8f9646a4037822704522412037c31f1196210c037422785860c4437087150c0e187c47584ab11be089626e80f3236504fe3d188d280eb0c7c039c60b0db5017e3d188d3116a017c18c87cb01420274303861f09ea191440385f309c640b202fc60700bd01be00b800901fa383a02fc0a1013a13d441887cb2352006c035861f0f6e12b41d387eb02223a8c02f87c909ce1f0a02fc19100de01a402f806d028204fc40e879711fe13a40d58eab1bd63adc75a8225044e01cc03a835d20dd1fae0888ee68f6f1f2c050809d09ea01ac3f587b711c2230c46f47eb8f96208c3fe87ea9197027c00c820a9047028404e84f500d6208c3cf881d118705042738f1c8ffb005c00480190afe07d407f88d90ffa39d23f5c01b00120e1c0368019113215ec46588c303ea1fac11488e49cc30b242f848e586f607847b047818f02140a403c58109651f362fe913a8f47201c3d187cd0f6221848d3884b8c4a18b436a80f1212920ee3b78614906b18b436a883e8f9b210c45f47a3900e20ec3d188350f9920fe0f39092906b189441a87c309a6401c3b7873d0b2e1f3a41ac06900d60c6427191c702fd1f363d187cd09b2134c46f47cd89ee189441a84970f9920d641a859711c91f363128ffb0ede218439e47a389ee1e8c18c87cc9077201c31284db1cc2212c3bf9035107e0504859883a9cc3398440351c989ea192a730c4db0c4a21847304e3b8b420c7c3234807a352201c8e48e3a9ca3398c72881591bad472640387cb235220748e484e309be1e7c0a091caa393207403591c90f3e050475181111031472e3cf806b104606ac78251c980d201ac18c884302fe208c8e3c0ed215e401a8e2c6cd212938ee1618017001201b40358813020603d416686cb0dae38ec40c51c3859a470636a87790c2d46fe2d08646a34f135c45d4e1380d20024036801903ee09aa707ce0f1c260c3c8d351bd80d201b413482630b3e394a8ddc4a908bd46e629991b78e8a1b428d2c31700d201b415891a4a36b0aec07882cc9ccb0aec1664843863201a40358e648f9b189442588430f9a425436a862d09a620fa398c7312135380672d81591b9d37a66f48dfb05b238028d3c06900d6469c70950398d9a424a3fec1df03ce1ff272fc51f0a65393e1148e0e8f971f2c1844e0f80da393c707815902b6397a707ce4f00d201b46e981571c1d3996270817c906b20d44708e61a146401a430c59711951f2e3e58319222920a624c842b08891f36034806b01da03d40bf84e310691f2e8d48861105203c400b800901fa027c00c820b0f461e7473087bd0222399426f90390f5a45542bc87cb03ee1f340f181fd1d7d39963de87c3014202743e484f5091a139c77e4829802e002407e91a900da01ac41487a30f4e0b0c16686cb0dae1ef471dc2c31c7539863e180a1013a12b425587ad0f7a13d43e4805b0222139c69f48299052005c00480fd235201a40358e61236d38ce0888e329cc346d4414c861002e002407e91a900d201ac4148e33057a0b34369869b1cc2135c41f4e619cca))) (q (q (ReplayFast.packedGroup 6 0x47b47d149179efe0f147be4003800620760298d1d009e390c0938e6885af464c13040038006023c1d882d711fe2072488c2190fed20761db83bb1d2a20747858e7a903b0144743854d842e1fda16bc003077a0eec02782d71cd6013c2868e47024e39b21b0c0a30022416a16bc04f038746a472440039a4a0ec400186cf23ae12e4691400380a2344c0278d0b1a2e029c0228d0f030e04a4691850d1a42238c1f583b301861874001839908e211d40e182d701b2019c40e8d1e85af0144689828104e6349c2dd8d1481b3061c84d865b01b1070e6918d170c3a313c0288d130376070c06b8d110e7e1db42a185350c26245a06cc111040d035e0e181c10cb9000e62780511a26013c68580450f2a23dc16b836104fe0b6433d81130dfa000c06b80d9074a15342a48e4486c3244469342d78a960a0433d86fd074a000c1b0835f02260b7416b8e458c2619743b64d199a460ee469049118c863462486c3770a3614ec48689110b2a14c2047c3b1014e025427b90e11c8a023c2128d20811f13dc72290e10762014c04788ff1b6d353600880070c760c6407e4d0583fa200a047c6cf23fa023a39cc6d10d66087a047d0e11c8a023c1d88011000e004c47f8c691ae236fc8bc845901fa07dc3ad854120091c062128dbe8d0f147c2ca8532811f391487086cf011e47f428287390d0e04ea047c3b1014e02547228425011d05a63808776811f4384367808f23fa36fa047d0e11b3e31a41d886cf219a36bc25d8357006e11640b4808f1b261e3e2e0863b06920c32047c04f1a76061c0288d7f03760854060808f241105a603080631a0a35340d581690f1d482613980452136196c0848200811f01446bf8273009e34ec05180450022023c1cb82030d4e194c06a905b1a99481607e8fe386320c32722c8a921c20ec490283bd1c8a18643bb873b0a0a029c04a8425009e049c77d4e45a40a0ef41db8e4521c21b3c0288013241e246c9048fe3241a48462a1911e9fc73f7c2dc8fe2a41f0144009856f223e4836401920ba416085c10d8fa70b8a3e2a905cf5f1f0208642e28f6ea4130ef41d880a7012a01442a584251f4d481636791fd21c21b3c02980511fd23e942e28fc10432200c029804f240a3bda903c4251fd1480e36682d09c8b43841d880a7012a014c72284251d31391687083b1076e0ef447f8e95240639147078e7a9c8b0144743804f1c8a1b3c10b8803240b18643bb873b024e1412735d13b1cd5480e0288e870a86480c73d4f3b9dbe049c79d51f79f9a3f1e1db8fc682e705cc0404f0b8a86383a702ce051e16056c70b4e0582ba055c70250e1a3ee0f041e290e107621b3c02984b91fb6014c0288fa5002a001c1c485431efe480e10b87e6a403176c2e784769e8b049c7a251618bea45828ffc053009e3ad40918e68a3ef1b3c8fb91fd8942122447b51f980a2014c6be828104fe36f43218da6a3ef014c87088a91b714796053801507c943861dc80a7014622a427a91f88b5701446c080451b8a479414085aa8c8301446c0804f1a7a183431e860b0c8247948708da8a3e70c6418351ef8ede478e36682ca918b22c41cc88c4a2c7078c84950afa15e18627d4cfa91a1e33b40ac8d0c9f533ea4679815b1a853ea60ae815719e13b9e00a80071b0714fc1c448a987621b3c25c4847850209cc6d285bb1b191b3e6c188a90c3a1b3c4238ee707760ecc6cc845b100d3b9e30e8f3e908f0ec40298015000e211c7d48d9a908f0ec400a800707760ecc77347eda3ba366a367c8a90c3a1fb4028804f0022001c40380ed108e0bd4081831f095a214c43e91630d9e42528e5c31705620d4a7d4c3bb078215ec1c58fc49dcf47bc6cc48e380a6238c1dd83c11d25238e0298d1d0766346a403c04f23951fb6454861d120a22a430e8d830fda201c42383bb0782014c0278ee11f8a048c22d8e8e908f22a43f684ad0c3a029c051804f105a227c08884f51dcd201e454861d00a235e445487ed095a211c4168807113d211e454861d00a63ea44038575108e0e646cd4807822222a430e804f1a651fb640388a8821b238c3f64109821a042483751dd87760f047e250e185b2211a771c1f71323167c31d48a9915243848ee91f3000e004c8ed82171322478a454d0e123ba403c4548d610b02458a454c04f1a7a413c771904f00a236040278d3d000e004c45481f71ae608546ca83471b520b640f18844a1c347746c18051009e001c009900f21c2413c8fb8d3d1b023b8c2bd81f71ae608546ca91fb868e16ec81d47db85b21f6a870d1f71ac2014c6dc90e1073247ec2ba890ea3f706cc2ba8890a3f3014c6e183bb1fd547de029804f077647d677b81271ea147ce2c087e4a3e30144027812b02663aa28f7c57b07153afe2368ebe911f078c4474f8980a601446be8f5d9eba086c7c451ed80a601441dc83c51af922968f688a5090623b28f6c481092a227a8f5d079059522a62b8857f115147a610a82171b29479e8db82ca8f371e6c0d78f50a3cb014c6e2854b1b71478e0278ec71ae6049c79451e1843204c473951df9a62049468a51dd8b02475a8edc051009e360476881271e614766028804f23b234bc0988e38a3b3014409581251a25475e8eb88ed0946227a8ebc48d09222292471c8e303fa20ca6a0c053009e34e46968d411a6247562a582150ffd) (ReplayFast.packedGroup 6 0x21a447f84f911da144406c48ed89ca0ec428891d689f3014c272804f1b6e36e469c84f908d6144447648ff80a6013c68c8c4f1a4a0f1477a8fbf08d623fa692c053009e47d268cc3bd07764362684d0550c2923fe10c87f090d321a4472c3b111fd21a600187cf89ca144a3cdc0511a26014c68e8015000e16e41c48d270ade21a2116c22d0b8a190602986410f363a6c1e28e988f370ef41dd8e9c8c83014c68c8d1c845b000c2728013045a239432085110f9e1e6c04780d908d20ee447684fb1abd1e6e028804f0f360ef41dd8efb2416245e23987f08f370d24052809500a6313c48b8217056e1fc43f087f7063612243cd48e589ca0ec405380950a261092434c54b11e5190602988690c820ef43eac3bb1fad19067e78397878a3f32116c3b100a6442c1c58d250b8a08b41dd83b7077a3f7a116ccdf0782336206cc04f1ac236fc69e84fd08e623b2047c4e500a6013c6ad8db9231a34e423588ec80070ec4001808f01b20e5c32083bb076e0ef411687d50b8a1462116c22d1fc2142c7ef47d5811e036428c80d9072e19041de83b7009e1f547a481271ddd1ffe0df876a8fab000c06c83970c820ef44728051009e004c3ff8edb1da2484410c8ec719ee05cc6fb82430fa933de0088007063603f23ffc0d9072e19041de87ff024e3ce23ffc0d9072e19041de91db01b20e5c32082190ffd14e62cc81e705a246dc29c47ff877a0ec400a8007071216e42b787ff0a96049c7ac48e587620edc1de8cf704c2239267bc38b19b923961de83b707760ec400a800719ce3f7c6c1863a8c83000c04780d9072e014c027864111ca0f140958ef491cb014c1d88fe9078233dc7ed47cf84b21d6a320c39701b2013c02991f5072e0f0c047800301b2190428580131a821c0490887cf1a1215ec40188e50fe11c06029804f0e0135062e28053009e04ac76c4d09853608647c446418762014c7f583c30c823f721cbc0d9011e000c1d88053072e34246dc8db7077e33dc6d54d09876234246df83b319ee36c2684c3b107720ed46d78cf7845a1462434c0531b3636841dc8d9e8b5704a46aa4397811e000c06c88690b560ec42858053072e33dc69282d71a020ed467f4cf780a6014400a800700260e2c1c482d71a0233dc2e285b9242215bc67d8d0923aa33d21cbc5ab00a2013c1cb8d2f025235421cbc5ab0762014c00a8007002635241c4852d072e356c05a92110b8a35bc6c881bb005e0854121827303d60a8c35086c4872f0ec400380150712004c90885c50b7215bc6a0846d11e6018402283970a9635946cb8d75030e02d413982150486418a6a5c3b51b2135260278d491a6e04a46ac4d4980a6013c1da8d390252356a2d5c50b00a6013c6dc8c6b1a7a35840c382d71a0e018405a85b91b8a0fe42d542d7812a001c16b477384e606ec121877282e7025400381728ee71dcc03d83970ce642341014d2580a631ac63383b518c9347e10a88e0920f0294009823b0466241c67a823d19f124468428e64920f08fc1218d66915309046c2438b802a001c2fb85f5071521a61d880531b8636ec1da8db30c83144c116c015000e11741c340d9811e000c32080d90a1a143c6d18c6d215a044e2df8d4c81b3190400180d9022637041d9890d1b65044e001808f0c8203641d8850902260ecc434822d121a3662434c051121a35ea116c22d10c70b7400880070c761874902422d87d6013c4318d371ab2061c4348d8904f216dc8f285c11b6a36b41168d8e90d30294009859d0465218e22d88a885bb004400382dc90b302940088007002646c407e845b063608cc6c4416b837e09e4032804f0022001c08180fd0bee116c31d8d3702d647cc6a482d307351e5605280950022001c15b8d4d05bb17dc08141138c82367c30e847f119e22c42fe86130ede471442c40d98c82014c6db81130c82014c6cd861d1b76356c06180511afa013c69c847f008a47e416e8799120e0444216884d0c1a21dc84a82bd0d961b7438e905112361e542d083ef0c8e036418f81bf06211e5602985ad1b790b762fe86130ede1db4366871d08ee10b484a886883ab07542a741138c82014c6cd861d11ee19040298dbb00a235f40278d3908fe044c16e86130ede1b3484a88628227014c6ad80c3009e34e40c389111b4e014c0278d39014600448fc86430f2a36f41f7905b022603546a5491180a6029405180110026218c82d8d4b061e08e46c54641811e014c027864107820edc48889139dea049c7a7491180a6013c2868ef9024e3d4a320c0030c82023a487d1c12129243622d91b09153005400383868c830044003906100a6013c32083bb0e033d1477546418c823bb40938f468c83143477881271e95023e4548d1f011e000c32083bb077a39ec48846419a3e023c3678913009e34946e18d3d0e0238c448788ed08ea1904309805300a21dbc20f890d0b5a15b2718c39911d91c061d880a7012a36c41d9870092230edc1dd80511fbe3e842e289111c61207e18d881e9a3f22a40298d1f1a4a36e268fcd1f0762029c04a80531a4a3f6c1e092069a3f023c36789131a3e000a73dc0510026484490587f69cd7173c1664d25811e1b3c69289129c931b347324d1f9a3e349624788ec9a3f0ec40538095084a0054003838708b6313c02980131b721536908854d122d313e02980511f4a)) (q (ReplayFast.packedGroup 6 0x18cc31b804f04ba05cc677831b02ba1f12045c04f01da0eec4728360805b023c3bd8113000605a4045802c816b013c1c58c9281170edc013850d076202d4096808b009e028c02880111d663aa475e87230c3a171478581911bd63ab47538e9f0432053c0aa8700816b0edc013850d009e0ec40288045025a3acc7548ebd0e4617141fb8deb1d5a01840598273201a19c47858ea701e219d2016c169009e023c0898c510726238c43488a519de013c04781690226143469f864107ee34ac001802d016a057402780511a5e01142e28d3104e64034338867500ee34b411d822c87270ec431b8ee70735080e33986a303d505a60478815009e044c17e81691e1634b20b4c04f011e205469d83b10ef6044c17e838b02d21874001878f1a6203141f580511a5e11fc02280330376085440187910fe209cc1cc83930bfa238410186130d4e1db43bb86530e3a1a240698139031611e240ac113011e013c00180ed07760d8689d8eb885fb013c42c83b707763bb2047c0030246231440a80030ef6044c09082fd011e029c00a850d1ac611cc47483611a86130c1f28d5c921b1354215844290c713542158862920f06ec68f48ff870e0e2422b853f0c75231608983b1002a001c1c4856f118923b6330861891c7143c31d48a98bee17cc25848a580c6018403280a501460044009886919e233e4119831b029d21a604a800723251c8e1c5872290c71c4c2214847887217c240ec15d02ae382240ac0030246000c0928003024235823cac5e70bde0bfa3bdc00301da201a391cee7014e02540038425232605a431d4701837609cc3bd8675066e19cc846820105a60c1a33ac24300ed116604a80070109044e001811308b203b48ff4459800604b4089416b89ee05aa1e3c16b0f890e96051801102de053a16bc2171ed508b600390c682e7029404a910f056d05ae27e90e082d3005400384df070d044e0298003009e34e40908d5a821317ac23240318c2605a41e340038762029c04a8003084a044c11680530062366c6cc83b31b3d023e0298d591abe0ecc6ad4031811e0bf4001c113045a023c00180530e0200c40b58d5b1ab20b5c08485c51aa504260278d2b08e6343c1fb881d102a09cc1d2863b08b205cc483918f02110e96272872285af0ecc6af416b8062044c6aa40318e02044c116808f0006014c0c5803118c2366c6cc83f707660d5c6cf850f02d60e9416b8cfc874b011403080b5108e1a020b5c0531b36013c699847307ee1bfc1d2854b0b723692018c701022608b40478003014a014c0228013102a20740b58dab1a3a18744318d01006221a431b8cf708b223fc3ca8d6f02aa47cc6c8823305a6085433a8d8a90d31394130851490c7139416b851482e733dc0b9416b811e000c272822d02262074391816a903b0044003850f09be138407f881c90b3013c69b83b31a7505ae1168113011e2054001870102d618ea40ec8e31a41205600880070bee040c62647238c6a16fc28a439b809e314469b83b31a76143c130416b809e05ac68588ff0c3a3f8a0b5c16b0c7218cc31b8007002618740f88563061905ae23984e50c7214541fb8095000e464c31c85150c3a05ac2e280a5002634546b48cfb19ee205411988a882d718e431b80c104e6241c0848d1b19fe35b442c802f02d50426051804500220d5c40a831b11fe053c6888ced1a1a06ec01b806102120e6a380c113045a023c001805300a2013c62d8d7d1af234bc6898d7b08e60ecc6bf850f0e0218dc67b845902e61e5440a89071aed1c060288c5b04c1044e0298051009e044c3808ecf024e3cba380c7010056044c047881d10d21c8c28788a510c623b247fc011000e03f2476c04f00a6049c77048638a1e014c0278863024e390a452c0a500a601140088007002639a479e8c9d0c3a116431d8f2719ee085c07e81730f2a05548f98e171e6e08cc16986751e691c8e0538869012a1c8a434c7010782044c02780531225116630e8011000e004c081830d0eb611642b1481d903a1c041e0822d00a616fc8fb481d811e000c1d8861d0b7e18d4272851509711e6e121807a8e0308b4089870088bb1dd430c41138762000c047822d076e0eec22e879b0c3a12dc22c82dd07ee0144027805b00b220747768ecd0b72044c16b8ef31d6637cc140854b03160c1c03082d30409207602d891700051e6e1db822d009e3cea22ec04f1c82049c733422d87620054003838908ba08b42b7805b23a61fc2116c08f045a18741d884b9000e00541c3845b08ae117400184e5009e342c239879b0a291906027818b032a34aa12ec0a5012a443c12e82b68a9b08a47fa445d811e243440e422d876200540038387011e116c731804f1c7e049c68b4105802a001c22b838681b303646cd83c31f8903661de83b51b31023e11683b1002a0044003808f09c2137c1c3845d020a036227cc5fd0c2d11760088007020a014c22e8d1d07863a4a22ec3bd076a346a047c8e5011d03660298d231d360edc74b408f845a000c02980130c8213e406c808f189e11747f48f51078213f42a68fda88bb0ec4029804f114a0f0c1e28fd91dea117423588d481b313e41d880d9114a0ef41dc8469076a235422e8dae81b30144027801301b20edc1dd8fdf1f4e3bec90884731f02085c3f844f98022001c27084df01fd08b600184e5045a) (ReplayFast.packedGroup 6 0x3434355518d8c46188461c4deb89a637aa8c3c291207545b6825916d0599461616886858d9a1a128b9d03b081e20a28b4c40709e944e68dc82ca8e67139489c8828800b1ccc0024d898c0e45fa6c1cd831b1145761b783aea2b703d48d7515782f605f48a8c0390205453e251848d1741452e24e8487174d45260558424a27702b414891c8a26f039c08d4deb836637ac31644c9a06a132289ac6230c422faa899c01d004210e26e0c0f51b811ef607a87bca263127c7204e9d89ca1922721ce431d3944a62728716a24317fc852510b95e243862cb8a62a1b32f542cb8a9c9fc70034010838690c7218c86c4fe19fc61b547f082caa1b32fac2cb8aa0a19b2fcc2cb8aa2912f000c44b50c78c4618846074dc58bfe17ec57c4c13857617fc16f481f853a0cf2247c48f103e129405a8c0a891f123c6e290c6891f3014609848f1745431e5e08483185542f608c82f4a0c3422482ac407081236f2822c4b908bd401624984a7174d05fe035806902fd3ffe3118621187d2c36311862116193f8e3bc91369fc317542e7912e9fbb17f42ff8afe9faf02b427a4fc5a2a213227dfcc010b2e2aaa7c4c47f08cd343621385db1a193d760ef82ca9eb303b48e14d0d9a1a11925bac1c903e11af65ba86bc9e8f077c6cb4e7b8c4639ea38fc6cd0e3d3d167ff876f0bb2478a79dc5cf23cd245e48b86189e6f06ac0b04d8b8b32362a79ac4d317cd272e0f381e313953cbe5f684d317e93c9e2be84b89b17079c6c54f0d856e171a4e9c1e703c6274a785c05b02751aee0f389c882cb0aec07886bb02c93be63a086129deb01041c44ef381da3992778c5231c112ace549848f15653bb60ef8a4c9c6316547184eeba3720b42773c98b09b62fd2483c0c1120d3b665f784db13093a7674e8bcc9d9b167489a46618cc2185275cc595230e1b82759c42d18153a762698bce9d331d142d54e9588523092749c1e703c626fa743c42b057620ea740c4d517cd072e0e586e0892b1b547fb4443892a0dec2214e7b8856456a735c2bb1c89390e26a84d917c9390607a85cc9c7f39c4740854b1ced38c62cb8a86889746bc2254e098732123c30b87750e9e153a6f9c2bb0c0619726f5c6f7208d3716242849b174d370e0f38d279a4e3fea6e0d1af0ca536f630386449b6b0aec6d9cdb30da20b2a6d9c51f0e8a14ca6d6c5fb130d369e01d80889b47079c6cbc2bb05950dce1b883729b0716546c14d8ba2ba18b26c4cbf90b322aa26c1c597154935de2a2857d070d35d624b8d6581ee17324b2c2bb22ad20760d7878882e705cc5bf45cd8b9a207249ac93512c935762ca8bfa9ab316544c24d498bf618526a1c0f70b9a34826a0c3fd07c934fe3068648889345442244d3b8b2a1cf269cc42b0852307a69bc1e31a53188428f8595039614ca693c2bb23dd34962dc86449a43245c30b4d1f8356258a68ec47f22951dce05b8772918b0c844624d1b800622aa43ec00310f91ff62fe87fc9a33007c00781029a1b03b41664d0181ea0b3267fd0bd0c2d33c62ca912899df0c34653483b8c42148c2fd86ab1075207630b876f0d9a1c4c40e4c9da3de1862649c73d0ec61dbc8178e6b0c29313e30e8d5496eb40bc16849a78d960b2a49ac1fd05c5245e901876e9227181c88948ff81ee269a475d16d0681232621488c891d3003c0fb48e5855e09b2471d133208a424a464c0f7119123861cc8e9a919317f48a748c5a1523fea0f7c1ef0a89230e37283149183000c3d548a5889621a68d682d090b3000c44d48298c0e192240fc495092e12045d7481da2a2111240ad0a30c3120362fe912e8ffb122c89747b789ae1eda3fbc4e10ff91ad60c786b48fe309ec890479b805e1e6a3e2c4d911d51ef626a88288b4f06442d347978b2a1e5a3c8c0c922e508ae13d822a8ed303043b443df87e20f7a3c7c4df23750c961f483248ef716548c2472389b245a233fc4d52291156e059867e81d70674075416b8ab605aa118c28f04611c062078291015d1aee81882cc8d47079c12446a18952144233ac1c50415197e2cd88c10b3a164c0308065101a079c46482490d7644c2329c0f52365190619587308b5707842cc916a88b30a1c10843dd803a002c0fb43c7838a083a1d2c0c9010d0a7e0df829e8737135426e89808727207432f8f0c871f137c230438ba38e34cc8e385aa86c30dec50640eb81d6416a100c1bb04fe0802192c35907b90bf62af882285af3d7410c82d684bb09740ef81e3128d097649181e7126908b6270838e82e705cc5ba8485171905ce240848b16f505ae2f285e10bd6073c143820c82d3189419241138d421a9a06ac06301aa063483740b5890e12342498c12811f17ec28e87bd0c2900b62a588c28007013c016808f0226000c05a83bd020b04b475d40b5809e34f4045c12f1a5500b6027808f022600b404581051a560ec40538095002a001c1db80b5084a23fc17e4105800604b4047804f18a2022c01681130762239417e8d3b020a05ac8858d31009e014469783b1002a001c1c485431a5a08543fb408b805a023c08983b1014e02540458377076e109442c408b805a013c047811300060ec40538095011634ac69b8169084a34ea0b4c08f009e1dec001816b1e1634b40b48d3102e633bc1d284591a520c6c0ab87c482e705ac001815d0486207c1e341698c72)))) (q (q (ReplayFast.packedGroup 6 0x8643ed4169864205a20ffc053009e3b742398fc2836b1de437b87770e7606d428280c50681009e05380a309ea009a06ac6250c4221ca013c573117a0c4c01385f90c1a185c3b78727012a001c06a8317063202040ff8837107a209c3d08141216507fe2fc86170eee1cec23785030146004482d876d0e3a0aec8e181ff063e11dc3df87b9085a40aa23bc051009e055c0ae8de888df134c26d87be83ff0aec2fc86170eda1b5c84b82e081ab17e4305860d0c2e1ddc39d876d0dae1dbc0ff831f0c7e11bc2808503018613ac06a86230e4e1b7c2fc8837104e10b426382bd21da1aac2c5884881ab188c38e86d70e4e1b7c366804505760b7c170850711e621bc21684c72166425484990ed08ee035c1ae83f1006609e406a4507824e014c6dd854b1b8d13ae41e890305761fd416f446f89a622da0ffc1ff0c950c4e25288bc83ff16ec1a74027917a07fc013420181ee39920ffc60d03fe20dc273883c83ff04444584169857a0c4a013c5730bf2182c3068027106e0aec8e8866505c5009e30588bd09ce240c45e84eb0ae6122c19b85f9009e11bc30b876d0eee1b5c38e873b08f60e640b482bb05c646742a481fd03fe397c312862918a6470c19380270dd219ac02e812d017e141a0b4c5f90916183430b876d0e3a11ec1cc876f0d9a0cdc4168905040217e4027854b0a9205a432e863f192d0806028804f191a197428e857d108905a602785490cba324462982cb02d2085c3548200920b183415e882688df22f4273846f00a6013c0288ecf0c1a20f43fac1fd0fe922ae07a8e468ae7181c028804f11ee49dc2b98ecb0c1a04444264573a4ee200c00188ab009e001c00989051a66183410b884d1d8a07f40fb85731235241647b8111120a213293cc4e3205149de30683088fa322f40278011000e1f4407e81ab01e238d293ac625057a1972333c6cd0c4a0af432e873d09a23432327c0290c9e199a334c66900b949ce161832105bd04260848544a4e315ac90d47f1831e1fc22c6c5950b191af62ca86bc8dc31654370479b816e1e6a3b9c04d0ee5131631184c4a3c3085c8f048eb91d64252157c2af055202ba8adc653057a456a937c041203e03fa14bc6070c8a0a5c414526d896e33522dac60b0b6a191a935c0f7212949a615691d30c6e171a933c041070d49962798514a4c740c484a50a9a1521852930c2bd24bf03c48e151418b5e450292ec4f12225496e197832d015d49660d784db0a053a467488da102463b9292bc26d04d60aa411c48e580fa239292ac22921d939ee26a8e7aa4a704b40908d309143124c25388a09f7b0c647de48638ede218c86c5251830205f406e9178858f0b1c82d524f8a4e38a2155c26b04da0aac11c42478452091a8e6d1eb17a9471e2fd90849a2f471c6aa91cd1a2d493611492270ea31d442c7524b853a411c924c12d0445207e0ef881ea48f08f419e47838c4a1e0a91cc59716793eb60ec90929ecb424c11e90ec9c53166c91c4e27a47a171a70ece1d1f5a38a41208f6e9c3b387411e82431c4d387670e823f1ec9491601f8180a487024c04f82b6a4830a1411a523d815a48f291fc2290621452604b9148a0db02a4836523d81360ada0e3c1c7046d48ee04c80ad2429449611488e287c70074892436587c614941b28544a47300340108d76a46f04147368d23024e391a91ac2b104d9041691981051a7948ce09081231ac148c618491caa45f16e428c522d856248ae132834f051e08e281fc2bd207d15a617d856905ed411627190449e8736847db82191f2d3ade270851281a309ec0684eb385260832068c30f01a10ea620583a8829b05340bd481f9d6e207a6d4cda91e86049c7744e959d663a546084eb7a0721bc25bdcb7b1ad63adc7ad5005894a4012914c1df0439489e0ef9092a44b0bec911c0e70be1008e1628022a44300f480c4d8d857a20ea5bdcb7b1b19008e1638022a43f1004212521d80061f9290dc295041948667cb8f75242f085c6d05215884a171a5bdc21b042a35e25b9cb7316f5484e2718ff9004603e4230514f8932453a6c6cf871d6e3632908c2c906d1483e0208102a41b138486840df81be03842f8520b858e0bda904c0af00fa1fda85ec30d2179481e6d08f41025a3a42902c4e10c7547fe03e8268a3f30c6c03e82af04d12ac6558849115212dee8fc8b7a96e7127c5b951fd800e0054029838d07b12dce2498b72a3ef47dc24e8487175d47e62438b828a6f17fc29b51f7981612445d251f58006202a8f9c1e703c6270a8f7c30d05e9163628f858ca3db13545ea51eb89aa2faa8f3c41b0a311326264877ea3cb2fb426a8bd6a3c713c4325514389c2450c3224eb388563aca8ebc4e308c147562498c26a13b03b423041458daa1de484e40d181a205128e9c2ad06a53cee0f38db38b2a36ca68ecf3b0a65117622e85328a6f079c2cc91a9084e079c2ff82bb05961b4436a87450ef214dc68e86168ef7479c3bd51c58366044475751bb80b635aa3a0c5950e8146ce2cc8595159939ae0f38fe08df31be4337445d8e8a117272fc5ff1cd51d0630987411cbd46be0d98d6102463aea38fc4c90d9511e6166871f08f146a615d91eaa32f20a48b984f49a030aec68046bb83c61aea8c9c4d3091a465c26346bd8a3e163a124c1e70d7a09226dac1e31b69072e31081caa31f) (q (ReplayFast.packedGroup 6 0x49b263bc5f3061a31da668c5f3061a3342726c043071933be1588e4d140a0ac42f98cef0bee04b48bc8e4e9c9b17cc1868c9a940b17cc158830d1c9a281406d8c8f1cb3049c64d4e578b8a334a502ce4d056217cc5024e558bea17cc5e281e31439393e2f9830d1905393615889969c7b10341d74e15a33646641354e11870a336a706c78d096e337263cc38518f11e3601e878c9c1717d42fb83849c0717dc0808a05861a326c0968c828b5309f42d44933926606cc0d58926926728140d4893290eb3a4c50348018a3e17fc8d447d98c4a188443a479d80d201ac0bb879d0fb2393c40047939ff640cc7fa439387261e4a700c4a9213122fe26f84a922a922ee45f84d3117537fe034806d21fd207626d881c9bf738047254de99c163bfc0ad8e5a9b8f056c7064cfba142424a37dce050df533e6034806d19eb33e46e38cf5047a33ea6e3c23f048235a26ddc09f013a017c19a4d85803600241c44d6790020b6411487dc99f333e46b382431b091ce639c82ce8593008400f82c89ae316748684d638b2a36d2699c62b109107be2cf838303dd34761358d0b818e41ca077c2c101de0b32682c4db0e79096e2fa825a998f17cc2fb84b6992f02fc05e8cc6838306ec0e082ca992317fc8428d969397272c7768ac2991b41d451d425b84b607ca629c5d90595265e2f9830d18c1246e8518d48920b166443b4903a0d214c247bc3c3078a336a0e5c595039523ce2ff90a88f1b17d42fb878c91b303d44cb417f81da18c431985f702fe2362475c0a109e90c5615e82290629236e8509228916f01f413648b18bee0c6c88b437186e20f92451c5f7110f0bdc17d819f244a046243bc1e708e921ce6b883bd1ef921be00690da909b05043ae484983c611d2422c2bf059920f66de90fd20751fd62fe84e7204d053e270814e88df138c23747978f2e126c77c46d98082117a367c7f50d9e1b62417c4e308c91fd60ae86d88fb705740ab8dfa8fa3062406186808f8b0a4411c47bf8c0607f493947b987fe0eb23d0d25b0c911e6e2ed847a8f331e640ad81571c291e66701815d1e111bee37d8ddc8dd31ba46e847939bc639640ac8e6c8e4f39540ac8e668df739a40ac8e568dd339340ac8e5c8db338440ab8dfe8d9f056c78246c983c6077c5344203805e090c101879a8d3f086476841b7836e1a7c36346698cd2473a354c6a90266049c76d46a98d9234c2022c6a902660112364c1291b291aa66b981291a5919a609981271dc90bbe108820d05de073a332c0df01f9193e18c817c8c7f04a4685458b83123a922b9c389003e03f22aad12f0a9317fc2fe8adc8a0f068408e41c38386494c68a450580ca018c6fe45018042007c908428d8c82017a0e6c1cd051a082a189c3130422039c054811e89fb10141b583ae82d705ac8cc854489f7012402582e282f316740bc44eb852a084223bc0f5234511d623a85cb1a3911d67a2861488e303dc26e85cc88270fa4209446f9ff2117a235c1e521250c9e18b90c88627073c10742d980da01a413187d88547031415184130e1a1b220e1c12d024e38f2082c1fd0aa9009e01388b081af0cac1844045824e3b1a013c027117a014c027804501ae070c36784e50c8a0b6436788bd020a13f4088804f0b723bea0e1c8bd008a123408880d7008a0b4c02783091dc9035e02280d70222009c36784e50c920c7c45e84e70c0a000c15d82e10db21c4c3e288a3095a236a0d8c59d0ac5069e18f8e9c81af011425a80d702220b4c0d381b100a2013c18488031a66085c76541b182221f4427185f7063218ec169804f000e004c1848ec50a8207da0d3c0450576044423f8027014e028c8ce831f1ec1035e088847f05a6000c45e8051009e0c1c4038eaf1a663b2c076845b057606cc0d381b11dbe22540158ffd233a07fc3b7827f0d9a0c9c16786e9042e41ea022ced3117a011427380d70c3e20f206bc045117a139c06b81b3110d035e02280d7038611cc8568f3e8387011406b804f215a3aba06bc0d70386187c41341c3917a123408281b3109d0416029804f0625035e45e848d00a6013c06b81c3020a07fc44a81b306273aec2398f5083ff17f448741c3809e187c42685fd020a243a06bc00310520c7c06b81b5209e160441641b58b0221f206bc2bd117a013c8d7916c808b22f4027848d008a07fc75140458d9e000c45e805300a2013c02284b5036a21343cc861f112a0c4c43b81b301da116c31288eb1d7a358c7998f531e96425410c80bd08e2042c23a802b06ae1b2c06b8668836b22f424684f90bfa20bc3b786cd117a000c02980510c3e070c076845b121e213c3c981b3036a0b341688cff1ac63ccc7a98f4b0582086c1ab864e86fb1bec1be44698af247420e1c04f234e070c091812d1d790c4e45e804f112a469c0d98e6f02463af216cc46b08d213ec75a41ff9eae3bf2013c607004e0c4c01388f7091a22f2013c02708de11dc0ff86cf09d6183442688bd009e0b62275c46f03fe1b3c47b41ff88de07fc30388f685b30c1c8e241ff8c0e11bc30680270c16246c182884d014a028c0298051009e13ac7708f9105b20cd40ff44eb80a2013c2398d051d9511de303889488df009c23786110bf21834415830705763d64403446f8c1a17e445e86170ef21bdc308802700a2013c0d9904b06820c1c6aa8f2d1d5e) (ReplayFast.packedGroup 6 0x1942000c2a1003e00041f783f91bc20f3c6ee40019cae33b404880e31b96018c137808d015a007c0c180011bba152c886820480030ebc1d3854707620002048c0e30322372a046c0e701ca007c6378091011a37742ac83ae811b033c6f380bd002e00440c18091015e02c40468dd904f237440718dcb04de152c1fc8146835b0f946ef4147828e06460c28dcc828f018c10282d320cd033e05e80170022060c04880af016202346ec82791ba2012c0718dcb00c609bc00f801d0c8637940c883e51bbe0fcc8c8909b0d86196c11c8dd30cee0b4c19a8337055a0a9c6ea4091812202f613c8dd1011a376467682191bae441c6ea4091882a374c0718dcb012237742058405081a37946ef8de7098616245244091819e378413c8dd1017a10546e983e70096038c6e5806304de02446f3840f081237946ef8191098619e2048c1bf07ce038c6e5826f005a152c356855d0dfe06440488de506ba101c6ef40cf817a10546e983e7013602346ec82791ba2038c6e5826f002e0ffc87184011bba379c6f2854b0322157205ec0bf1bc202f467640918ebe33b2046c0e31b96033c00e808d01221a440d6840f0812051c6f241ad811a039c0728c6f0aae007c19281ad2026377a0d6c01f011a0c940d680e31b96018c137818f04f2374402580e501ce081c84d86b701221bac34880cf003a31bc11c8dd30c7a06fc18787f1045617c435a814b05b60b5428d859709890c960718dcb003e024434880cf003a37941f281479bbe169c1878146840f081c6f283f7053f38f46ee42079c7a377480983f11bbd024604681ad01c6372c0c782791ba2012c03180e701ca09bc6378091040e0fac1f48ddd1bbe159c27e4207803e0394073808d01c6372c0c7806304de09e46e8804b035a024400b80110306081c6f286c71bc2437c6e68dd50eca33b2103cc6f07da0fdc6ee85670e06208a0d6c011002e060c05880bf015e100c6f0408d81c6372c0c780cf0022005c00e81831bce081c05880bf015e37841ff840107fa37746f28ddf0986023438383df028f08e46e9408d817e37842008de507fa377c261808d0d221cbc0a384ef035a3732103cde70c1e038c6e5806304de063c13c8dd10096193434087092136196c00f82071bca0a7c2a58ddd09fa0eac1e78ddf079a378426183251bb50a7e13c8dd1003a060c11c8dd3221a0a7a103c64d003e43d46ee850704f237442a5804b01c6372c031826f031e426c32d82d3053e081c1028dd303760a846e790b91ba919361fc83f51be1183e0c1864d0c1e0472326cde701c6372c0c7831f04f23744025826f003e007411c8dd3037e0c3c382822f0b12377c809864c8e0b018c1379081201a0fe41fa8ddd2036377a13ccceb04f119460c1811c84f30074105426f84f209bc00e820b04f219446f382830ffd194613c826f003a1c1213ccdd104f2374c1378415803a08e21fdc18b08290f3e1e890e88797060c08c43a1851642420c1cced03060fec6f08dc91bba02ac1e283c10796378a0c1c3fb1bc2060c6e48dbe830733b46e6818300c6372c0cc8cee830738d46e883a11bce38a41d08de707f6378405f83cf1c6a37440c180010432385205fc0bf19d90f3e67685471b9237741fd8de11c6a374402581831c060f3c3aa8ddf00ce1942701ce351ba209fc72743cf879e37241e98ddc9b930fec6f08e351ba2012c0c18e031b92067c0cc81a11bb2372c6f28dcd04fe018c0618ced0776105272ec3b321f10fee1fd8cec9c9f393c6ec43fb874216e46f340bd817a0fea727c19f1c9d0f2e1e58dda9cb7074c11c4e57817a33b271ace55015238d46eb47ff8ffe376272acdcd19da33be0938dc887f717146ea43a187420f3e6f181331b990e866e680a9024e37246eb83a11c6a37421d0c0ab079e049c6e48dd70c3a39546ee80bb0306011c0cf8dd9050606646e5806301221cbc33d86fd03420fec72b83b107ae33bc1d04e579bca372c0c180ab097213dc27784c32112377a72ac3d307960e9c25c84b706da1df626f846487f7151c2a5877d1bb90f3e1fd83cf1bca06848c04e3585da38d21e7c3f907de0fd46ee8de11bbe0f3c80a4e518b8a3782727cdc9024e373271ac20b003a046a714c2731c2b16ec6ea4e1181ca488a701cdcd024e33b26f8cddf09fa377220ac3ed08291c0e1e88de08313062413a87029bdb019413d867a9b7f0fa41f78ddd1bbe379c2af84fc99df0d5c6ed4ceb85da375a1b8c40706e11ffe1738dd68abb01943ff42a1843233b20dbc2a1067206240db45578aba155a66bc3cd05f919f605791410cfa444a667cccf1b620eec7ef4ccf87660edc6df46cf8d9e394263bcf411aaa04ac7574a05825604c40998e3492832504120823d1be125066f6823f1d8519c662f833918c519ae07880f51281074601081d11c520e321d1c2b10746265a2b5c40d24e215ac01083ae874717cc158830d074628142fb82b122a2326c0968e4e874733ac05f86710b3a18cc67780290be617dc158823b061a31dc70180770ce61bf4335805d042e32dc2dd8e150aca335c2a38577199e0fbc72a83a3092649b2701c5f302aa380a675c5f305620c3472b467199de17d42f985f704760ec42e285bb0b06151c72d8c7b19d619c465d85651197337c1db8e108ce3085c46586a70ce2156a72dc5f3076217dc15883c5061a))) (q (q (ReplayFast.packedGroup 6 0x352c6ca40d590fa03542bb889081ab06d4029805101aa1a843f08f711eb61fc62a58f788fc321f42be888f0fc11a8600380130fe221f206ac8950bf606d4028804f1c0e20ac17a8643109e224c06a82bd0a46220c01388bd10fa225420e86a110fe10a472246a189be1a8245ec87d112a11fc2458485117a21fc20e84df0a21381e43e81b50fc207f42be85bb1c1e3b5a44ac87d0b022252700c0ed08cd1cfe10d8d80836b06d418646c189be3802102c73f0e921b7436086d50409380e2fd85ff13c937ee7b3861d1edd37e628390671051229631588a49be3138c2334def8f0e0b8a3a1c7430b1905760ae8dfa9bd316247da415d9bd205740ab8df89bcf1b04123497d80c2019c70347f18afa07da373c4df08cd1a367fc84648293063c3f8830f0dce1a340a447cd92fa262c4bf839b0f993796242849714750fbe1f583ef07d23f9a6f1c4552021378601d81f69bbf124c857458b8846171a0c3c12b1e6106160c2818d030e064c78341858b1606140c78eb08b17162c74f470180da1c026eed0bf0c25376e86182fe9bb341ac0bb4dd780ca09c433d4dd5a00a12345e04dd383ce0fc2059c0bb0166385a6e8d0a10445373e8028baf094630aa6e6d1b31592165c6234dcb8636262a6e4c3310b691c3e244842d09ce1c3a6dfc6cd0e6d1a160d580f1212a1a146dbc4a31e1536be324873b09ca496239bc7370de206cc82581a70a0536ae502812f0c7d35de034826287ff18e41ff90589aeb06a45028d0e85330f1c14c471f82821c7c84a4d4d837a06ec7c2469989ae058434c8695205e40d47e24d4389ae0504078926302c11bce19f86f10de61b343b8914491b303c446c4d41966e136c4a84d078bda0bea677c2bd19db078c6d94ceb857a36ca66bcf031d42049c6a24b8b88e2254213dc27f04f63e0a4d6c31b0c6607bc33247558eaa2e2c0d489ac999f25740d98972859f46b41674c778bd2178c2f78e5a8b530fd42d4444389b2110a123c597048d239618c88e492cf02a44b34c6f89ba44f2363c4df0d8d0f7e1f58e5c85e70bcc1ef4179856205e2475c09d11d525062ce89408a0b01842824c538b3a48b23b9c2150ee50bae01f82ea98430c5c92b4c058b3a0aaa5d1c59b1aed2e862fe8e08932313746a146a38b321a8a124c5990491259e196913a85bb0b746a6495f824a48ca4a0c3172469232632691f6904713746ba47ff86c60db423247ed807e41321a2c3450c7508be1178ccf077a0ee41da8dae845f08bc3f683c3077e36da3f6cfd9078a36aa117c22f1fb51d9e3f68fcc8ecb137c25585108ebf0a4c1084755835606cc4b3474b882a09b2397c59d11611c2619086ea8e0f180c81f47058b5a1902381c59d0562105491a46ff885a4142082c60507320412375c2c320851b1e255846081cf12ac08c80db01ce0e3a264c4d702821322087c4e10a31042e087810b20dd1ad62fa89908d5b192c2de834e8d4f18748e5469189ba232233cc5f722c908be1178fe884df0c5c137465b8b2a166454545698c1a15a2294c529047119463e282628c9b129c307c493093e2e822e8d14f22962e8c2488c0484a7116c129407180e225046f745b385920dba2d3c1fd02220b8a1aec11106b90bee17c82fb052602f22b3cf2d1d96049c6bc455d8526084a2acc1e30989155e31282c30d5513163b3862d0e8a1b5426245358b32079c20f86cd098b314c29941398092011c09c4499891613e223bc2ad01c510560f981f70b3a4302204c1270252341a203c0f101ea257a202c51d0c0217721fec56109d50fe630584f10b6619121f8c5fb210d0756300871d0e9607521b0c361144d01c603889411d82090c76a43e786de0e9a1b0c361143d099e133864887bf067c1498334879f0fcc8be43cb82fa00e40bd43a18ec61744298438b807240721aec0f1026a1a14732432586de0eaa18ac1e31dd50a9e0f182a705a10bde17b83151aa6085c7954315843608546a842f79e46353c10c8f2085b7068c03942d58b2a2faa150c5fd0bf63084150856f183d0a862fe82a11092165461142a7a36e14d2150c5fd14710a7e00f800f01f90a1607a80f1131d02d605a8285093e1294602429189ce464a142c0b5185602d424c8c0a84f306748b4427787163a42137c2b1069508be66783c11b71081e3348c76840b0af42ca81e7062a08a4351815b059d073e15d925e837f12e423041ad810a05da0c8c2bb08ee1dbc7fe41838bda179417b41478202345a048c0c10121038e18c834e819f130c86e40cba032003c6a040018002395205fc55f231102f60e7820c812309dc33d408d86c6335a000c0010795015e06583a0805b100428684f48003395400f80011bce00b414f808d0002379c14a8dd100ae0a446e9828b1baa0a8433b82d30ca1015e04680011bce0a546e8804b01c6372c1458dd51cae0244056806304de007c846867b07e206b2016c0011bce039c0728c6f0aad0006048808d01c6372c03180e701ca09bc63780011baa0a1c05e802d00ae15646ee40579ba2012c1fc900d017e3942016c0bd0d4e02340008dd5050e374402580e31b960a146e981bf0122018c137864d201a033c6ee802d00ae33b2067c08d015a007c1d740bd81c6372c04680011baa0a246ec82851ba60c3c1438dd1037e02b4137801f210208bc2c481ac800300046e88dd705da) (ReplayFast.packedGroup 6 0x3ff4264478780262d845708bbb0c1a1cda2aac83512d6053c2fb822d17361e1c0ff85548f0f17dc116878709262d9454d8da30d961b5c3848b2e8f0f004c6c58a8e8aab08b41698787101a004c2aa8bae906b25ac0a785f7045a2e6c0ff883515ca2b742498b92906b2e6c0a785f7045a18345d386490c8e13cc2d88834974f0cc41998835906a11fc5d388a111592e9e19d86a1021d20d63c3880d09922eba406c013106a004c4068a9a9727004c2aa8ae48f0f004c597880d16490d760d5848d06b91bae3c386ea956734cc4944a1b86ee03b47c449a792ea135c5d949038ba6118246ac97b094a25ca467cbc5094a2eea460c96b09b62e6245ec045117a3ca40958ea6917b01146a748a7942e27ac50d82bd1e75227e5cd8adb1b6a2e7244dc32b1b76209244bc4f30c910d4e07180d706a5225627884f311270cb43d9489186ee343472f488f89262e52441c0130e6f1cf439b453988c2117c0768a8d06ee14e2202c40512061b541bb8e01212921fe2558d88821b181408647f589a61fd2434cab309162a3a1f3c2c907cd21660f38a9a90a713cc1a78837856a20da427c5bd0c9520f60398582906f0ab43f391e28cc73adc08784f30cc51a362fe90a4818f031c043400380061a32380c0030e011fb600187ec88ef000c23b40578006015a33ec0030cf920ce00191468f43000c3d0482d800620f2237c00308dd0abe00182ae904b000c92d480b800649a23f3c00322811f9600192128fc3000c8a140238006008a3d9c00324111eae00191d28e07000c8bb46a98006435a350c0032255198e00190de855b000c15640af800602ba20bc003082d174e0018ff88b7f078c506456390d2194a264ce6b151d11e627c8ba688d316545ce433b80061834324833322850bde0f1851d05bb0aec6f989a6859b0c7c19d42b78b5a160a147d129099108ae11c87c5051e191a0ffc5990b2a2a620e1c1c30d0d053e5cb8b2317262e6c5ce8a0d0b2a13540a741f58b56078414e81c39bce1d220a7c01301ab1d8c8179162814b0c5c1a9404f87062064232402783ce25d200acdd51b9d004e3128b22802300bc12081bd00ee42ac11540079c220462001c027014a001c0088015000603f418c920d01aa137c0e185bf0a31000e0a78003014a00541808013059a47640fa401383ea00540a791d90026160400180a5002a0c047554013a3b2000c05280150602004c02785710af21f9441688a7056e04440f18d2c81ab070c0a78003014a00541808011000e040c0ff91d9059a121c06a857911350b3600a8469113d07fe0038011020607d60e1804f246d070e0a7861d0029053e0ff80270d420052009c0150026001c0fb857f112d03fe26f84b6819f17242e98662814f0af41f84015802a1f9a04ac31906a5005600a8d1b000600540528095113e3ff43b786cd004e214c26f9093244e078c40588a701470c5c35a409590b2127c25b804f0022001c081923680a7085462d40518b82443a00ac027014a014400a82b10b3a014c35482dd0ac6070c17b4053814a15f418b8095000e13848398702802b15f40088479083a137c166850909c2028c0a78007002a004c0fa801101fe029c1f28053009e1ecc4128e371cee39e472580cf1cfd11e63d58479000e004407e801303e202942be85c1104a1b043d98c81221e39d223cc00700221eac07e801303e215f441284790d821eca3d5c0a5012a004400386c1020602147de41c380a2013c0e187ab1916086462847ab824e048462646a9814a0c5c0038013223a3b8a34fc49f1ac912a60788d0888f301447388d11043239ca19fce831a2a085c73941ff809e081a086c111057611e206ac10d11aa20cc028804f02223b44028804f022247c469740a583fe42b4052833f0fc21a7c6b984a901aa365234fc69f0fc2086406a88368d3f0cfc8ed46699a5e085469642b7826204ac10b8e36814b004c052800703ee0adc0ff433f814a07fc02780130cd20cfc6d5884e8cd303543f08051009e0bdc35481330252011410a8d2e867f447c15bc57f0619035601380a50b8a15f436091fc814b009c00180d5014602540088007014a0adc1d185c5045a1eac28c81a909be053c83980ff109e0e4a15bc2b7132e02941168668856f02943f081ff0022004c15b869f024621fc41b8e8d2196447c19f830c90ff02943f08051002212a410c8f5f197a3a242ce8cf7240a432a34fc051009e1a7c76d42b78fc20adc10c91f0856f04ac099804f1d5902963f080d5014a025402782b723ea0a7443ec6a91aa63ab40958f38906f1f84028883702563dbc10b8f8a906f01440278ec31007085c764407199ea387409580708fcb15e43f247e18fc220dc401484f809e281469581251a1d20de2c0921c8cd303540278011000e19a2413c2bb1b81201e19092471fe91f8685a81fe8cd3230407e80f11aea48da254c051043608546c042a78a3a0a9a19fc31b0b3e4832166c57d23f907fe0278011000e201c3f081ff01aa013c254827701da0b342ff8910859b013c13b80ed0cd20144008833f212a0b3441382b90ad10cfe028804f0daa1b343bc86f11ffa0cfc41b831f05e912a625480268fc31f8446748078206345a0ffc7e11a36201c0768003009e081c23f889f03fe214a415c45b241d1fc63f88f708fc3009c80786a1895646c440341b59b1e)) (q (ReplayFast.packedGroup 6 0xddc268846695cb127c2498b4095c30dec5708ae6819f205406790c695c304445e54adb9e6a2fba568d1351c862052559c5f106d211549334a999176205232ecaef02222f7221ec51f1d7210f432e479b82221e6c8214a979312135c5f54a95902a42942528fdc952712948ea46bd8d7a287a546c49317950e3e08d909f086e0e3a4efd0670699233e2ff89de8c53233c4c2439b873618a426b8bcc94ff134c4c146298c521f32519c4010806191250cc5fd0bfe2c0250bc5ff0bf62c423edcb5109ce2d2a374c6e90fb6371c7804a138c4a18844fc4a119d022f42429c64310a524f62fd893c892f2c3c24b8af893ef166c2fa902893d73d1c54344d995da136457349d986120d2a4e0c94b09b62bb24d3ca2509b624aa32dc65b1c622e3a4bcc493169125d657384dd129525ce50f84dd125525762cb8a2a927b17f42ff8b028f2729644f289cf13ee1e4c50447a38f460992225c4dd01ee112a46aca8d0b2e2e72134c0c904d1233e26b8be69187077c693479384521e4a453c0a91fad227e312862114f50b1e0a982c705fd1ad618d86b4912f38f487a8644907b466c41e48838c1a376c30f487f855e0c5c1a7403b8076491243bc0a9000d216619885b10e610bee2709028830717942f685eb0bea0bec06d81190152067c0c1483f8132448a41ec20d050e09922dfcde50b7d20d61a1863a8283054c0a041838a4e08340c14801a19a125c86c47a3a11609a23c3c52b01bd1d963068333112d1c7e2498b4a8e17124c24f8c068de3109c84e46d98b2a2ff20d3d259034e412235ec4d914491a6630884b88833106421080ae8b7f28bc2458a328b6f06848f74549866202ba29cc493094e2c92260c2651bc209a223cc00b00fe3762234c6d908c111166c1873c882f13748984405882e14620e1cdc903850b3e30f840f0c810b36216828f89ae1c7a0ffc4dd09aa268a0e1c4e1021e144c2798416829f1364898414181b60e4a03ac42901ee0b3c2224045804617c2013c027008a01d406ac301065619042dd835080eb01d40e1814f004e01140f080d503fe05020f0c5f709be12ac80781e1068607d6917903a83c3403c86882610b6e40dc3d141c3829e011418b80750b3a19e406a846902832e644b5889f13b20d745084075829e2e6c3978a8d141a2b6c7a382bb0da21b2c3a286d70b56358c03a40d595c225d45dd835d17510116013804508f20504303857501aa2c647498ceb16c503560ff81e103fe07d40e1801301aa134c26041f5942a284c50884d3091a220a0f0c013165227ac5388deb164d070e5498bbd03ea2efa022c4790282053c013860709be12ac14784f301ce15240f9804516ba009c2ba82cd0a72078414e81c3178e0af4202453999de2a62166c8a71381011658c89eb14e2079c29a8539053a1abc37885ef245207ec17f804505991526013887f029d11e65b08141152a285c14e8b2b03be489c36886bf048e2f0a0a0c02708f20502260ca1319de2eda23cc57516460af42028a1919da2f1a202c4690a3a16fc89c428f9b7a16e43b24141829e1cbc013860716c2269c595897502822eec5d480f1091a1af20a0c14f0e5e25d4595802709be12ac2898bb309ca050407881a90d31009e5cf8b9b08d210141478027173611e400984c10a922ec426d8adf1b162a422a4c14f0bee004c0d88adf09a24482260c28f004e2e6c0a7801309822b6c2a4893d1182362a2a4c01309c62a3429b8b9c89831cbc4b8428f851e101641e8478851f009c14784d317310a3e0138adb0bfe004c00a912e804f2e6c23c8835004e20f40a7828f15be0b0c0f382cb07e21b2c36e8bb500e60c7c92a8bb6851f17dc26f81b11521009e23c883d17361e1c41a814f0bee11e426f81b10a921014385802702820a3c2168bad03ce4492147c1410586004c14784c11ba62f1a013c01312de009c4bc842d10011c2e2a4801312922b7415e81e7085a0a3c8418ae2880b1524009893d151e2984216828f152e14742028df308fe1c2a260c51f0452130241ac14f0bee11e426f81b1173620d441ec32b10791e1e0a785f708f2137c0d88b9b0f0e20fa03acbad178e01d4821483f951a2e5456d84931b8520d60098b2514e22c9c5968ad1085a079c40047878632210c19588530c3d1c962fb9278880b17f415e851d08091af66df909488f32e7c23c8b23172a17760788dde89931c9426644c19186177223cc4c90982230426084c9029e2e6c23c8b9e8aab08a435e44798e5e00542aa8787106a1bc43b78ffd20ae11e45d58073063e412c5af48358d9a20fa3c3cb2909a62c9a2aaca9309a62a42260c4c9098225ec55989748a6f147c29b44c19736053c2fb822d0aaa2a6c42c8b2f17922ee484982290da2238c3ab84c119e115560a785f7045a1e1c2aa480d8b421cc418f90ec8f0f18ac43b455580262a3c54c8a710bfa3ff428f82bd0eda19742168a9089931554264897512ba235466789730f0e183418384b91e811e1e00987370b2a25e2264c14f0e5e13243c3880d119e16644348a9a901b20d42cc8a7f15362a4c4068a70906b2d845e28bbb165620360d988c48f0f132400a814f0e5e004c3c3862d0e7a1b543b78ffb1b462a6a3c3c01323062f12264c14f0e5e13240ff8a950b2e2f0a264c015029e1e1c39780130e7a1dbc5c9860d09922d944418bc08993) (ReplayFast.packedGroup 6 0xe3e036806904d50d6e2ce8e12868337fc35488b7015d0c86315839a821318e431b8108861736746d285891b0d0c1e4c68993073225b2170c6a503d50b0e3a78552829f188453f40d38c4234ea002c00501a6053c2498b04829f0014252849f0926034c2ff847f0c2230a4604838f0c2a1dbc366847f060e39940768276824315f456e40d3800a034c2498ae881a7053c06980050242127c24985ff0c2a1dbc36f84308243001424f80d3029e17fc54086150ede1b3409040d3800a0b8416185390afa034a170c0d3000a1294253849316fe17fc5af88bf01da2442069c2e109be00142538493029e18840698a8f0a6e2ea2069c00505c2124c5ee85ff0576034a170c30b0009053e0a780050642124c24f85ff05c22632190c321000a129c249814f0bfe11fc30a876f0d9a0d042be91b512dd0d0626f85ff0c2a1dbc36685a31d720ddc779846686430014252814f0bfe18543b786cd236a260a170c2bb0951053e002814f0e5e0d02161c5ff0c2a1db436b82c306420b8409488f28683127c24985ff0c2a1de437b876d0dae1dbc36682bb1b2e3994092812f05c60d0410a8a2e8617129424985ff0c2a1dbc366841f0c4211fc6138e6501da2a520a7c0050c222dcc21e82bb000a129c24985ff004e053c00284a509262dfa0a7cb8101a718543b786210a3e3ae4355837701a500160028af1029e00144be414f86b60c2c2ff86130ef21bdc3b686d70ede1b7c36680051b2e11740a78f4715f111764e8880713f10d6e2ff86130ede1b340028d0106b610f45ea435b8bfe184c3b786cd1a0200143978c1502ea28d2185c5ff0c261dbc366800514160c2c7a38a8a861700142ff86130ede1b341858b8f087a34045bc430b800a282c2ff86130ede1b340bac1e31b2d00c6078830b05a100160ba800521c200c20cbc6190ef21bdc3ba86b308f500c622e8031032e18643bc86f70eea1acc1ad847b853a411c0ef8223025a245a1adca6506b629720cbc9d506b62772018c19708ba276c30c87790dee1dd4359876f0d9a00c448b909324962972018c6190eda1dbc0ef857d0ade29ac52e8a610bf6148c02d866714ce0ddc1cc803088bb275c52f86190ede1b349138ace832f065c30c876f0eea1de420f86cd0d661bdc22e86c90d0e29a414e904724920b4222ec9e3120a26ea0cbc9d7032e2b620bac00502ea252c07890af15a50c2e10d813a82eb0c2c0028175087a13648988ae6861700144ed8aef032f147c2ca81e308b9053e2ff8d970cc2085460941219e8e27fa069c4270f1d001600280d3029e17fc309876d0dae1dbc2b781970d9a399415d85ff236a0c2c0888121118a254a185c2e105c60c840fe8958832f1b348da89250e1224ba0a7c5ff0c261db43b786cd029e15bc36b8961057646d40888934829f46d449340058bfe184c3b786cd12ca034c0a78611061605d42ff86130eda1b5c3ba874f0ede1b7c366856f0afa065c00284bd096e11ec7ba9217053a3e5c22c8fb6897b34044e2854d13dd0016069814f02ea15f42b784f70009065e069814f02ea15f42b784f70bfe184c3b686d70eea1d3c3b786cd000a065c7a3847b88f629e43848ab688f7148c0fe87bf0aa629c41cc8a74832f053c0698611061605d42b787930a4613842ff86130ede188425e8383035a065a235c45909d6171a0cbc5ff0c261dbc3668e6501da345a002c5ff0c261db436b876f0d9a001415d8f471506169c54440058bfe184c3b6871d0dae1dd43a7876f0d9a18843ef87e313d226fc50489fb1402365c0ed846b0a4637cc1cc839d085e00120bac5f50459053e0cb817501a611ec2be8611061612ec7ba80d30ade1884927820f1f2e485c35e9183029e436207cc0fb01f220ca23dc0d30afa1844271856f0b3605d4185847b1eea12fc90b8f9709df116410884eb247512fe2ff86130ede1b343b686210f26148c6f986f11cc911ee069857d0d3105d60698611061610f40cb831b0afa458425d924f180a05d4903443d8636101e2719160832f0764648414f829e2892069c19701a617fc30982bb0eda1b5c32e82e106422ce20b4c4db1029034e0cb85ff0c261dbc20f86870dc21d4c2ca876d0dae1b7c3668621225e078c6d1816901a61c244f641978bfe184c3b786cd032e11ec2ff86130ede1b340cb843d080e399225ec6cd0576463a21ec43d09a2224221ec5950c4220520cbc5ff0c261dbc20f86cd032e10f44f58a06887b3a4c34341978bfe10f43978196887b184c3b7841f0d0e10ce0f189fc832f065c5c0435b81ea42ba0b4c5951ff61db431085ff057610f489740d3806e456428f86210bfe0aec73281dd1cbe13ec1ad80d30cb2195c35b8433097a12fc2c68cf102d209f4858447ba36a258a223c37b088d10c6556854d168106b608e916f213e025c0d6419783222dda002c1110f3611ec23e8431085a065c00284ee94ff165c6824961a36a25822d1d1b513350e7629185a3073a153a0a6c11b029a04724d5ca7f130125f60c489888feb26ac0d48d1f17110db61b6845e83a307140e8477389161fd21b3c3671bc514c6031897c821701240854521862e314a017c02f0ee506262ff81ce818303040c441d1801a07420dbc0c1036d0de61bc85210a612be61908a7a9357258c0d989aa912318643b786cd083e188428f88910dc12a562ca86e1152a))))) (q (q (q (ReplayFast.packedGroup 6 0x473e8e8b1d1a06f413880b7054a1b1484090af216110fe26c859b087e151429384fb062e48aa27dc43f0c2200cc2a28527046e13ec0058089096e216410689b089f710fc01985450bda149c42c832b041a275a21fc43f09b30c64082443f8b363f8c21f8317121a099221fcfe30066184411388590c821d94119820d096e27744c9434d894e223a0e6c57d119105e621180cc82d30cac1a6412187ae23ca019c03302420d7c002412182d2001492781cd024205e20e6c1cd161a15bc0b484d9221602120e6c033039a0c6c2038005039a0e6e9278520839b00cc00281cd06bf0c6420342e192ce08d20e7d1350f3242920e6c56f0b3605a472191350bfe185404289110ede43644f788010e261c9c1bb843f073505a6019810506320012090c967047104162cd85f5240900ce019810515ce15f409080330c9904860198105249e04840e6856f000a05a449641cd8ade00cc0828dc5039d05a6158820f0c2205a2090c033020a287c4618a9c820b0734242849b020a04820e6c033020a25d42e680f7129506ee20d85a6820b17fc15d86150ede1b3468480f70ade00cc927820f000a18444958f47127e0ac40b440338afa04140028611006605e415881cd02d30c245bd403393b615bc70186150eda1b5c15d84fb0ede1b34082800502d208ec2968e651b2e00cc4958a29144603bc0dd8ecd08221dcc51041bb8fd218543ba874f0b4228ac291883b0aa2153c1af81bb05c105a64278a24820b213c4ae856f020a05a446085850b9217ec2ff89c11415161630a876f0d9a3d1c7ae89c10baa42920b4c1050b0a21a449f889f02d121a64278aa28b0b04144ae884f0c32414c52841058ade257442781050b0a129c43445858b0a128625088d48b0b2bb45f891c71e8d041646a895d0c321dbc3668a5d0eea1d3c2b78aa714c617ec0fe8a9f020a0e642a98585155129767a3922715a5230655184a1002623048908a6094a3077c7a389c11fc12576427856f1c06269c4ae8a13214925764ae89c2946b148c83c484f89be00140518a35000a166c2fa84df00be0d1441bc83724ca13cc4274a358ade28d426f86110612458434c81090fbe083c49e80ed0bd62dec22f847f0c26243c3b78e4913a928d63088309000a166c02f822709be28bc20d8423104a0d42517c5c724ca264a505d121161e12845714891a26a224439e426d8c7209b24ffc57d200927f645f9101013208e2486cc21107f20fc11c47278e4e43644868aa093f7166453149f98b32270a4f7d23914e527ae2dc822e93bb01a439f89dc8f3b1e743ee49dd9c3a0b624c9c5bb1325275e3068ddb1a7d26fe4df85f0938b1e1417f49bf83ae174a2a4c3330a9118de31b85c7083a160a4d8c73f1c3a270a191c5eb0a8a113419149af88061004325499b85ae35f410a8d90932716e406687e6931b116407143418b3a0d023ccc799144902160428814930716b42bb92148b6b0cb42da4085810a42924bcc98b09ae2fb2252c4a512f1233e2fe88ce92fb419c1934419865a0cbc20c8ecc8c07180c58386011629180e3018605186125be252849314751e662698a228b7f124c55a44818b7e29445208481146d1c9e86c8597121a2faa01ec181007a05ea112d03d04491c8e6128723186914ce1cc85328abb302c60c839917490be630682f921861922133c50704cd10f63cc87270001084e109855d08790e2e1c5851892db349428a4969a00207e432349658a0e19224b1c1510336067432445398a722cd24b0c12300010da61b4884692b317f4493c5fb17bd1a2e2fe85fb1859125e345814a810b17ec2ff8496807b00f404248b7916e249c0d989ae926b35746004927916e25a2094c927026604a469a49279aae04ac758491793360e644d848f387aa14621ffc3ff075902160c08085012e416a299c51d0a9e459c29948c597a2166454e48bf9a3a0992430c8bf118a305a407c861101d23161bd8bfa917f0dec5eb48b7835606a45c6489189ae201e26d8be4893f127c54647e3892612945ed47df8b361512185c37b179d03ce18580f28e13150c2c143bf877e1c222e1c5c30a311f5622d926e82bb05747d447bf9a22085468947939df645ec69e44099bee102470c46e9881a1912356c4e307091a662cd85270a89169e41286ac82bb057410b86e8872f0e5c3c94015802a401434c40d981b2169a3cdcd7d076a35ea1dfc3bf1afe0f0c7cf43bf878a0efc6bd47939f9e1f546d0478fa14e45d41a7473f8e7e47a46b982191edd1cfe7c5873f1ebd1d9e6b98f8107763dfa3a9c543045d1c263848d808e873dc41dd8f728e133e841e08fa68de30cb433e430b8de2086418546f19f5637a47dc46e18dc235fc1dc8d7c8dc30ef41e28fa28d5f1abc6c046bd9b023e941dd8fa68d6f3eec10c86af9f420edc7d246ab8e861a1a352c47f07860ef47dd821b1ef5195e3b386571f8e367a34cc4a3092230aa1cbc3971b3e0ee46cd4397877a0e5a330d0f3231236f22d3c5a71f91197602d81368cb327740888a2e8caf47741d98d988b4f36841db8fce8b471abc111458d989e35822a6c49310cd12a62548bd88a732ccc2738b368a6f124c5ee44bf966a135c4a844bd8bfa0a84254c4d712fd11ee26b898288bb17f4778443d852a191a1cdc39b0aad0e8630a876f0ee2107c1d044318c4a44821cdc51b0a89) (q (ReplayFast.packedGroup 6 0xb3623084690ae6117a15cc0f50ac50a96300839c8503134c23d41eb812621fa0e7c4d7099106ee311870e83070cac441407589ba01d20c0c8430cc505460aa8284828b0edc66e40a7a11e0602025c04b014e02e6320832b0b76038a053c00100961844053859d0562469447281bd065e0cb43f3867d0832182c2c140a7814e00040a28d830172233c0e741458002029c89a8d8314322fbc79a90a481f3212448289c2814f012c42180a706560b3c3b28476814f00040258611014e210c18c885301f1029e42180a7065e0c6407c84f1020b0c243d540f990860c6436d84230375029e03983108097012c05380c786560c9a053c6112462012e00082f30096029c3828d830172269c50989051236273a05ccd831091029e02582f323e6216438287650c3e139405385350ede02e46d985cf057a184c23f8ae5054a15340a840b981720af41f88c2f136e30f407882cc81732d3415c84f8814f029c6d982bd14e5029e53d80a71595012e02582f30002031c07c89a70171031e0a28848817324144de84311375012e02f861108ca012c06382f301720c7c08281e71e760fc452c4105937a26ec4e386eb03d5031e15d82bd13a902e602f84048097017c308846505e6078c02f84050c220004197805f0b06012c2d782ad06120412025c41d07621d7c197805f0306031c1a382ad1eb63c9470d8f791ee613c4025828100c202e41fd8f76830718dc1848182880b184400083110b760d2e18483508623192c27884f3055a18dc4ec415189be10120a2c151028a27ea179c00105e60c443828a271db2360c8c690a50c5a173c2fd86d51eba2b1a188c00105e63b6418880f913ea10c44f1431180022864000831085e7000421f870505e62ce43458a2710b21d9430f834b03be377436082a485e7000421f86290e0a0bcc00087eb0e162564487443f8c22017c21f84658b6a0fe403987170b5a0cbc3508309101510fe0008a27142e0c46188834b03be14dc6ee434b928e16fc930431194ee2b5438f88c286171dbc3b683770ccd0bd66358cc9043632c2179c9570d3e2d0a15cc49316990a4e1848094846b1704392422b801a1e3a0f5c923236a26ea0dec31913b1060e1a5875f16f505460ba89fa82270c2c5f7410596f608441fe82930c6e0d2a07cc9f9144d033e1648372810f079c4e7403397ce166455040018ade15f40198105019e000430880870e5e123c397924f063608ec2cd860d05a614b441e84bb061a368490c8f751f2e00a41158d4d1f6207ac0898676810f166c08280cf02a2101c89a80870a8a042407c80ed1176203c6494087806605440828859046a40143088001061a0e0c1bf8105019e00cc30685f5010e008c25c87e50a7600740eb8ab305f20bcc13b4087901e021a0a8c1050b36184424781510a8a146c0c141518c22123c1bb8150830718640de8611091e44d456890cd11aa27bc2cb82bd153e2a9c3878aa082a318644318ad0820b15f401987650c1a033c42c810508fe22840c14105819e00cc308800105ea18643b786df020a054442c84e10d6a1d94186843f0032005c921820d0ad242f45bd82b9063e1f746b38310887f0dfc1c1860d10b21d942fa81830046113423242f580661d9430680cf000217d4308885924ba12dc0c180090036024c5d187c905e9060e27081830fc106f63b786cd226a2aa40de876f239a1cf21b2d0c30a25033e1b280cf13fd0e962fe85fb11e90d961b283a5019f00cc00080cf0b3617d4308876522ca05441c1831d061a10fc00b80fd0232345a21fc37f0706183492e876509be21642cd80af0d52008c25084230b1610dc22685110c860be21b2c43f0c32164c019860d000217d4308857d10b2136425c81a7061a0d947ea85871f6231dc11c919b0a4e221a26cc0cf0b2600cc30680010bea18443b2916502a20e0c1bf831d12c60c3426c844d08b6128403486cf0f6113662fa853b135a001c13b44a18c1a17d401184658a7617c222ac03913f90e9689a8619102a0e943b741a78ef21bdc3bb873b17e62dbc0d38988887f15f41a64151861a05421d2c89113550bd618682f4819f033c5e58b31179a10b45ea8d8d17a5033e3088321019e121459983a50daa1de44938614874b49ac4bf40cf819e167c5c586190ede1db438983a50bfa10a481083770a8a146c93a43a59aca25fa1cdc42924e9033e30881cd0c220c84067862b1c824362067c0cf102a188c31088ff218d0c8e1cc82fd85ae266c6b740f98bd603e441742f58bd6341a000c57d00010a9623f86111192228426f81838d421462000c34d0001057625090cc800300cc00085bb0c8100062b78000810f1f6454c400180020d7c0198087062e0a92043c033010e0cac1a841518fbe060c0844087806600042fa86110b3605440ae88590c3e0b3c25c84f5202e068404389b1246e0bbc10684550d310a96195834e82bb08d4800923a82a3166c01980010bea184426f8859065618343208765046a05442dc851906460bbc15285190faa089c0ae8a2f19ea226402d879c854b1f7c23285ed1389057628c82270faa28bc3cf815d05b106f64f78597244e28aa000c00100660cac071400187360002044d20b21860bd2000c611087e00cc25d8337249e08dc00088590c82089c1d28089041a003c39f82fd045e24a45078823142900060808e1d0cd6) (ReplayFast.packedGroup 6 0x14248b0831d02ee1fb4227843889db146411784d111aa40245ae44c38342022a19cc4f109e60ab2103c5a10b36171c2c5856f0836142c10380a3067200040e384f3080a226c14c86a08673166c2be85a10b8e15bc103850b014615ec35a8979167e3efc34f8782840f16842cd85c70a1a106c2b7857b0b1615f41f084c3060a00145ff84f30f72047c008854b1f663cf47e58b7106723f0c3818faf0b12296c0fe8af0823f15bc107801d023e081a261c5a10b36171c202c4f310b21a821fbcb2f17922a6c50e83cb8a4618da1e4c69f0fe10e7e3f3800111a50dae292854481ff145c07f851486ab3eb4000430f97fe29041cc8a1c830f085c3f841599aaa351c67e8d9b02b2061a178c6c91376079c4f142c9937226d44a78d63127509ee8338964829b427c0a6425582fa0f2c3c8424f835e204c30c831f1b5e1dda119c1fd0021067e0218389095a39320c3c99f073225ea0a4c1871aa104fe1e6905e827b0f0c1e28f6907923db2072c2110c161ae2070ce3d05924572060c76901821b0a05dc4df070901e60ac807880ef160c2e2873a802300447964039820203f4070845e804b06c40f940119af200440968e850ace036c2b4811a802304cc7cb870f1f3204b4742856701b602ec65b85ef0bd217b401c8e1f004a067c16982f1058a3e344158f8f027e00447c883f710ee1c7c7cc818b0176056409e8f8d004a3e6402380e500ee3e0c13d814880ef018411987c504763e6c03b828320f9004606d8cb70232054c04e8f1102b201e47c9836b09fa40543f684051eb61f140088f82827f036c4158f8f004a0ec409f83c1202a3e5487481531f260a7c788815500f1067e0968e85213e159a072c7271e223e3401280611f32011c03c90f91f261bf46f6867b1f060a0c8678f9a807304cc7cb870f025a3a142b380bb008e039484f81991e22018c0cf8f8d015200e40348f990316036c16982c5004603f4081835502aa116c1278f8304f60c3c0a48b4709863e4c1b58f9107ee04fc1cf4149861e018c2768148849f3e34119823b049e09547c3835116f60ce40db8a0309ce2802072c56701ca046239dc54316f51c3e796870f1af11c9e4158f8e8e3f054c788470f8ace04b48628e848e17025c6bc8f2d0ace04b43c28e848e03181c6de91030c8d1be682e83e308711bae11490ea8dc303c449646c58e061c04323449989b603c48da81ab09311af627283f31fdd1ad64fb85828baf03d445285d685af0b5c39f469f945a077c555468b8c1a00121e7c49120a101e61ac83cf0df201e233bc3b120be0eac3dc801f02361e4a335c61d1ded199e00691108773199c3358d5f07723582335c3bb077a3d52333cf4f1ab60f147a846638dc21af2316c9d314ae077c56444958c5a1254852463f9e8e0a7446d43a189ba0e8231bc597249918a60ec804a8c13165c1148751212917763b781d92071174e2b880268b9b1d9c43983c5077235ba2e5cd691ed60ef47b745c1861a195a2dfc0fd1a2d169e181860906190a5614a856105dd164e749887503be2a1a133c6070a0e099c414403d89c6475c6f884370079161e39780f98a5a360c07c45858e5e07ca2b9c29300090f9e1f383a689f721bc8b8424b849607ca133c19f04cd11b62bd8026839344cc0e442d789f60b5c2b98215133611b469745739ade11b469642d785ae086c10c8ebe826304c48f0812b1c71022e91b8a050ae6257c0454573940a18fc687436f86de225a27dc4fb08da3b0c4018d30825304a46d44455823644dc005801f08a9158e35284fb076a363a2a8cf491ea20edc6b0454f8b7a20b22a6d017243d14ce87987b90a2d0dce1b983e48a5f026404b8335232d14ae04c9104864b08bc30d83248a4f38bc7bf82431f811486144903a8a370ee46c944fb93363daa27cc75f09d640ea23dc47b07550136023804d1b35136687991890c89132600a84b9116e3d02230c5e708c10fde7c883f71f310eb63dc83ad2312389a21eceb3243640ea1c9c43d07260ed437d44bf8b3e466c106816b01321e8a25ec59f0a4e07b42a241ef8bd607bc2e940458c1a17d429d804483a3166c0b581d1041912ee1069133017901161c1844d06fe0112250c6dd10191266818816682d30c5c0b4448b83c6079c4e8447b853e1ffa17cc01d058a0be223bc0070a560462234c2cf09ea187a232c1e70a6511862f585ef110d11561c4846288932f8c1cc8bfe887f0dec5b3443180da35da202c3d30ad90aa61d390e908161b6a0a2c14519c1060620282a90301106601088e8880b210c75b889501c50a4e308840505620a4c18844058a5a0fee0f9804a84df0c2413743f183c624e21cec5951a090c8619084d309ae2512190cabb09b6250a188c52d000a069c308923103e5069e00081a7130a2f742ee8b388617115415541a78616069c42483110c4a0e74140c28106410e7685285fd14410c8640389aa8623350459e8b370c421ff459941a786160e7402585950c1a2f845f984990916069a185c32109be012c1f89135062212fc25e830a87e316545b78989167a0b540d48d42862320541888a1b05e50c8630883210c220fc44c486210b2a1f321f8c3f110920bcc07b8a1e87e316545ea869117c10e8607b82d10a5e1122185ca970c2a3ae428f830a873b012c00243118742172c2e491a085e7324c2e485d51a11))) (q (q (ReplayFast.packedGroup 6 0x9be1bd85d68447424c59b41b59f7606d20d9c29d00b606cc11186b1208d09662cc8464848f03b417941758a3a05d40f191b8807300e423342318c3a3dc2114c5f30b9a13ec1924207894612745e741f181ea1b820f6c3490b85037e020829f01fa3bd429d80de83d721648bf41d18b0228320e6c57f1419071e2fe8796836324f4301418f833603a20c5c06d13b905e618d834082ef03c426d8f3682d716e42a6864482d3377459b415b860205a205bc7431ad500d60f3851f0b2e0af4114909311c61dec36886cb006a1afc3ab86dd0d46091c2c7859121da02dc0ad828307ea063c83f41438452425430484a10d9504ce2aa8e3b247d047e0ef8dd11eb903fe0ec81a681e7078c14e85350b45030e18f826e8167236418887ea813f30ec0f18a4a81230274234806e80f3102c37440558a023bd201ec31900790136833834e8007030c03c804d01222a5c00081d9000602cc0028d3f013e0c7c02a8d65168a213460740b380f2000402680c303b2187c57885ff1b2e01548e0404d80aa01e400081d9009a173c64e404d80f2184c3b786cd00020764001804d1322424c598404d8ade02444c3857d0ade01e40488003009a0c1c310809f0166148c026839900f202442fd849b0c2626643b6842b1be6252a059c97112ee3a1c4a4409f812215ec03c80010a8601342be80c30c1a19142dc896b0c3e0e442e0409180f215bc2bd857d0186138435a868b12d901e6026856f0af615f42248b9e80ab15ec00181cc809b030c02680550b8a15f42bd80fe80ef42dc184405580aa15f42b7859b0f72171a02ac57d017d013e2b79003249e486a026c0030af615f4061852d009a145c28990d30b72171427080770002150c832809f009e02cc04884a700aa15447ed8e2f1fd601e40938f1f22363bda048c04f00ce011c3078fdb1fd63d447f68fc100560d640c586bd06fa024204fc64d1b7101de03b88c91b7101de5cf805b1459013e7a681331fc901362be857b096e000e2b7857d0186137c28a87b921a61714001804f00ee013204ac2fd145901360088fcb009a3cf46cd8fd11f66019c1f9821901823f0c0968e8f21e23c7203bc57b02860c22027c56f0186137c02740038186137c2b78003009f14542dc896d0c9618343af40038186137c28a85c50b72434c2b7857b0afa166c0018309009e01dc5ff830f0cf2192c118801101e607f458b407780ee15f42bd856f0186137c28a85c500060c240278005012a472c1a883e320ce16fa03bc57d0af615bc06184df0a2a17140018309009e002c08d803f1a2d013e0008b7b061d000e03b80c309be166c00185450bca25b2001c0030186137c2cd853d02d6013a001c0770186137c28a8423083615ec2cd85f5000605dc00c8017013a027c3e4867902f21df4230811f0f2905e60f8822d01f905de001853d00ee030c26f851521a615bc2be87b90bea050c230837500461834451416b8bce25b20a1c0c30af6187c186400380ee030c26f85150b8a15bc2bd857d0b3600040a186990a8a0c3c41980030bda17945bd80db0cf20bfc08fc343061901de06184df0a2614542e2856f0afa15ec2a1800102860c3c08f8077008a0c2208fc0c309be14542b7857d0af6150c2e281430a2616e4022875f0c95030e279856f0af605dc0b5859b09e21aa406185c70fce18f432181eb023e0c3417c921b0111047e002830509d61c2c5ff8af303fa28b2061c16b02ee15ec2b7857d21e6030c2fa850d0a1610142dc81b1000a2bcc182811f17fe3f4c00881fd061d05de2bd81770ade2ffc0618a2d1802148c59f8637155505de0bc80050ade0004308816b0b3613cc2028859232a071c32181770b8d071e1f190bc82f315bc000816b0b3617d40e384f109e60ce417d8da702f21f9c44d80af0c820a620b5c16b03a2190403741d18afa15ec2b780090032074492181f1028507462bd816b0afa15bc272859b03da171c0a191bd0a8614340ec81d083db15f42b784e5040e17d4050822d0afa006c2b783af001201b42cd863b0cf2402c45f85090ea6234c5ca87ad0d2222720b5c09d0af600642b780930012030c272839f03b207c42dd857d237a05ac0f683a5210907b616590930bb2215c4338ba110e1030e2bd80c303da168412c828d2485096606180a103da15bc00d857d074e002403684e50b3617d411682070c76402c45f85090ea62262103c259000205aa0f6c0c30ade002400c85a10afa13942cd85f50b8e15ec286850b04c2050c0ec854303e2074618d801b01420e9c034806b02d60e9430a876f0d9a0b4484980ed0f4e0e4c42b416b803602841d3806900d6247448588fb115a372c43d842d073238141474143813e0064106801b01420e9c000891d11f6201419188ac818707b42d0820702ee15ec2cd83a90ade2ffc2be83e121e613c427986a9089e1464061854b002205ac2358287008a0742061c5a11f9a3cf47e583ef0186019c9208faf04fa16242d4891f187e296c5ad8acd0dde077c3e8868102861d72227c56f0afa43cc5ff84df0a12113c008854b23ee3f3a0f6c1ed2211113e14381d08753171410341ed8672081a0bbc57d000218442fa817704b20ac411681ed000a15bc2a184bf0752068c2db43a989e21aa20bbc00121f60a6c2fa8339000a18342b785c50a860f8c82e83a90c8e0c7c835913509da) (ReplayFast.packedGroup 6 0x84401e85c505ad038608e8581229101462c08050810f0f748bc808a80a3403c30d904f0be6009c11785b3075501362ba808700a2013442e8df101f60c6488a846f209e098446f8725086a179c02a84e3029a00f40fc8251112e0b5a026c051009a14fc392404da09e0384028804d0af20982026d04f01c221bc02640e18aea021c028904f00aa0c64271814d007a04fc11a82d6810f021c02880dd8a821c92043c58500a1010e0218543083216041c440518af6413c02885810ec211540454079939606ac12e405180a200f402a900f209e17cc30388291b7a09ec1a383fd05ae01e42af80e080a3028c82785f300a2229c06e808709f2159407285790ba611442a6822e81bb014480791fb201e17cc31c904f0a0e0d3c175808a810f403c02880a3202e181c31c904f0a0e03743e5808681bb47ec8074051a01e17cc02880a3048e229c21a904f021e19d410580dd0cce119a087c247086a10dc0978307021d04be02a8083209e141c16b803c8107020c7f840dd80aa413c283803d01ba0b5c27c85710af216d4437820a821f07cc865854308cd03761e68ff08147078409784e1209e403c02a80a306321604087803d0be605ec68c82fb03da0aa412a80dd22f2040c11582d6825f403c827810d0d06141c05185170c7217141a7411b80b61244691410d8202022a051c5070a25021e01e8055069e0b5c03c8824810715e487a404d8aea083a01ec08300aa00f42488a0d091a1b04512403d81060154827804d01da00f421384530236276c3e7810c807b00f40268083014615fc3b080870236137c1c58940823706b402680ed00aa413c08d40a3809a03b40d68055209e028c08dc9db05760d747328a430d9610b436b810d2086139418f88288147020c043803d09be028c166404d810e0c5c0d6803d009a022a043c1ad010600f402a904f010e046c0a080f105e215c42bf89e5141a04bc4704141a09e015401e8083035a021c08d811101e2391a08dd137023605041138462810f06b4041803d00aa413c076909f0cce0a7c3ad81cd067e18140888ec70b0228340438d3d0a8e01640e887d7139a0aec1ae8e651396077436584df0dae069417141d1a09e015404181ad213e00f4333829f0eb6073419f81111d8e03b42c08a0d010e34f402c85470c0a3aec0d581e713961fec26f82bb1cca076c6f781a5a01e28340d680551d76479c0d283a70cd60e543b5890704fe3b6c1a38ee8839b03b42b8857f141a276c1888a28835b00f4495408380aa413c01e81ad010625cc329871b0daa07c473289da809b413c08d804d0281020e0f88101125a1964723811b023a05040058082835b06b402a403d80aa00f40d6c49103a100f601e835f007a15c402a904f13b628a450f80f50622073201ec31900aa413c01e9137213e05348eb84d113da456c50f403d86720d0c0d6803d0e5e0d021a1ca2703e6270c0f38ec68683040c4558a1e807b15d4514833f00aa413c01e8a1f01ea0c440e8403d8e5e03ec01e40878622021c52941ada09e06b419c8319222a0074005801f0fca13a4777858106c106b608d897d03590cfe82789da835b002c0d6433980aa413c08889da86471f9c81d41f983f2490407142f183e6391c73e811105e1015651085750b020152026c11b009a002c685431383c6077c552412f8756417c4184055972a2f7c02a904f00b60c4c19181fd01da413c097820f003a046c045412f9b0204bc6a8432381e22532189cb9500b62f7c02a900f209e0c8c189829f0756199c107833903fa253457f84a30356358219ccb950be60a6430d80de8627016c2f98d230946186c57f81fd1a260c4c0454323972a016c5ef8055209e0c8c0808d23093a2bd40fe84f91a250c8e5ef904f06460ce453381df05a2000c3688e9916010ce626f904f160a0cfc16886d10e8a1a1c19c433f89be413c0f1833981462c02191c4df17be0c1c15d8b9500b607f439c800303850c560d58db680ab01542ba8bde8387078c0e142618ebe263202ac5810a8e0c5402a8315209e151c010820f172a417c3dc83bf03fa2ba202ad00f209e2e5418c85f3064627dc8af8261070a00f430d80548647413c010820f09c613842e88323064b15ec1c24323845e15ec2e284190e7d0c562bd900f0a8e2e541d5831509c613842e88319209e17cc356822f0c361714295804d09760a6435b81fd1b6234f45708b00862b0c642f989f722be09841c28ef500790986130822e82f70c6482784e102f645bc045431182220e6424886771dee427c74d430f87ba45e2183c3171ae10a66357879b07860ef47ce428f8b020e12123c5810af60b320e5c5c504c5070e0ef8ab4826304c40e189ff1525070e09880030a6d04c62498be10262129415e8db303c625ba098c595093e023c23f81cb06ee091c373408f853215cc147847f0fc604c4315834d092622d45f0851f060e0ddc04781c2860f37c4076831514410a661a6828f08fe1f8c09884d10a6e00048aa81d901da324416886d50ef218542fe85fb15d222d40e1c1c317bd0a3e14787e300062842147c28f23da308c2428c0e851f2a3422084d505423ae2098c4930951049614c8131051e04943344299867e1efc10d82191ce10a3e09891de851b157c7f88dbc85170a2c290414982923aa2144c2151ad90a0e2dd903b05121c0213ec05b1485)) (q (ReplayFast.packedGroup 6 0x195c43791230a02067c32841ad804a15d41d88607035e17cc41490f30342073439781ad0cad02262ba8333011106be29681af039b00941d8852d070a15d43308bd9179a38cc5f441af804a15d41d886070be61cbc23b86610cae0ec40d6c0df1a2d067630e803c83370b548b58be880af015c41641918c3a36e20c7c301065602220bbc03d1b11009601280c38186009c2c08bec82e3244c44d882882c70b6c38b40c38afa030a082cbff135230945aa8c111d2a180407b92750e221c8a061c57b177100963088163004a04142b78bb50bf605c45068d490eda1b5c0638adf057607f406182de82e300942b78bb50bf62a4430a8a0d0ede077c3669093164d04160b1857d004b00940828be70526031c4828321139234dc5604105820a05be0b6804a820b0a4c5858a4518660aec8038c1f0ede06443668c0d1eba1cbc55e40258c22000c013841d004a0c6442184e10db6214c93284f10c820412012c1a700060094149816d818e07ca012c1d900062d444d18c1f057a0094606848500e9009600185f709be00920b1cb9702c605b42be8b5082db058c0b681d900022f9a0b6d0930daa1de4150861482cb0af40988c9c82c72cd40b18625120a0b5423a81d9034e2a843978e43054242920b1c905054218543b786cd212607640d380051542183442c87651bfe49743d9415ba1262cd2076c09901361eca075cbd915d6209c5e640898c0e192417c843d011103a611f82431ec50386070824104863302070cca3047e3292067d157020101963068af2806b018401a4063861a040445b80e080c3033c03080e90ede18542fe806300ca21943f980ed11e1033e06780eb00c103b60f188e281d715bc6a488c681d31b7c0e640cf90b6033c3b740cb820217dc332406782621862030c0cb0f5e03a40ad806111fa222489686950dba05ba030c15b01d2018c0308067111a2214273842d03561eda033c0e911a2018c033806101da03ac47740ed89ae018c033912d035e1a5434d90350dea1ccc26540e9819603a407681630f8213543da416389ae137446e40ed91a203a426884ab0a26139406580ed0f4a135c43540ed91a2032c0318067229a454c37180ed0e561b1c21384cf01e21f02074c8d10196018c033816509be12ac28984e502c61cb426587c101d221aa0b1c0cb02b61a7437281ad229a018c03081630f490596031806702da1a5481a86dd02ca05be8a6886a82db032c031806102de05b43e08c6f11b905be065815b00c601843d48c6f110105b6065806300c205b40b1c1a902c505b63da80f50cfe121c3dd4165a24e133421688d681d710b40d481ce81d303c48a940cb91a2056c0b280ca819f1b7c8a640cb81d217cc30380eb20aa05b4065882912d205bc06783e482df018c0328f1505d2335a065c16d01d603a4031806502de14140b8837101963c546a2903b0a0a16c485d806500c63c4c78d85f30aea0bbc27e8f0f1e2e08642c083bb141905c607581a320aa13d20b7c60712d105b630380e912d203ac0b6827920aa181c2f9806100ca20a414b819b066a388c172837281d703a4303806300ce019407589691e3103ae07480eb02db17cc0b781710cbe18ea075c60700ce018403289691c4903a60bb806100ce03a429881531bea14c40308067063635c40b689611a0503a682a80e902ee17cc07585050c0e20a40c7837281d703a48678dbc81d305dc031806100ca03a40ce81a30a6237f4867903a81d305dc8b486070be614c482d80e901d600742f884f500c2019c0328e25015a103c2058529118e38b41068e2082ef05dc031806700ca0744458825720c23c620e8c8af1172018c03391270e5a1b940e6d14d10b506b68a6885082ef05c48af416589c2457c2c0816502ee13840e881ad039a2194248885483a3018c033881710124534371872b10361f3c89f41cd835a15d442a886500c6018446383ff073238bc0b78f1e835b018c03288e303ce077c00187fa82cb12ac0d680f522a620240018164835b018c032881110be238c0ef87ee82cb018403280f50492454c436415b82b605940d6831902ed06b60d6806300c21ebc459822518dd06b60ad8165007a12ac3da80f122a6217a0bbc65f241905960ad8165124245640d6875882cb000c48c415b82b60594484865f039a239c0bb81ab0e4a1f4a0d6c6e5229a21e20bbc15b02ca2424033829111f1059645c81cd0cbe00f40bb81ad095a05920d6c4d300ce018c0bb84cb09ca131c01e806109661c9430f81ad0f7505de03187290e5a1c8434e86e502ee45340e888c703b6219421684e7079e21520edc03d095a217a0e8c579007a12cc39287a4839b019c03191270e5205ee38a87bc82cb018c0339127098e235a0adc91500c601940b28b3711c605ec0ad882082cb23f40e6831902ca135c3e341cd91fa073432f90d0839b23bc216806300ce1344266872d0dca453459b41ad893220e20b2c06300c221040b287c6834b1a9c01e417b83be1fe20a6c32f0562167437841418d9e262a097c5cd0cc6085410b873f0a360bf208ec305021f2ffc516823315e503ee31a88bf0c6a20fc15540e58c6a07dc1c740e191b2398a051c4a30f01021e10691950d310156173839680a30fdc5ff404d990618ea01ec5750af60134147804d0146413c02880e1010e413c02a80a300a203842c087b90a56) (ReplayFast.packedGroup 6 0x21c031408f8af6021c182859f000615bc2be84ef000215ec2b7810e810f013c2bd923080bf1cbc009405199f6087a027c0c7004500d601a8142804715ec04a860d002617d4011804f0a7a0f8c82e8846809f000c42c80130afa123c2b7802300a2017c30684d90bea0244047832b0c8216e4043853b000e013c17f408f80be008c0018859002615f4247856f00a2166c04780a8810f021c117873f141902462cd80a901360ab404740518032005c8d5820d0306490c0c54023800618342f6805f0b3603f4054809b00a216ec01140518afa1834001856f09b204242a180d9141a17d42f781d90026123c42c80bd1e860b94398809100a1036630689eb01b20b9432341098b36017c00180130afa123c2f785ed0bea15bc3068859017a03f40548001011e28b415a873e81fb004c004801b23562e8a054c8590c1a02bc33e82cf2479017e30680030afa15bc009848f10b217d419987311a7e16ec0d084bb0f2a02a402f808a81531cfc0008a2c812b000c00984b480a316844f580508123004c2be80030af6123c72180670ede1b347fb8204811f0264009857d000615ec2b7924f00020834516848f09620c3490c408186fe0daa009c57d010215ec00a800f0b36000c2b783ad012202540ec816b0b8e004c25c89ea80272e540098f2f011e17f46ee8b22812b166c00780910af6000c00085450bd6411418684c88123003c2cd856f075a15ec040801500060e0c384800117fe02440549019223202542e38f2f202e13ac00980550c9102a62b7859b075a1c240008003173e2ffc5558a2d01522e3461581df033902a65f183990912149a04ac001173e025455c8a411706077c14e85ca812b0e6404a40918af6000c25c4081802a003c00185bb247a41b4011c4f50c89004e5ca801311aa1a345cf4015801e182c30686070b3615f41d68305000a00541e3811c802b2ffc5f18b9f145a0e647b88d9b042e086c00884591f65003e00783810706000c2fa856f0af614ec3848001002a008c2f385ef089a02a417088d3137e084430f84c308d1008e2bd800f0a7600541bf8383000617d4040863908ae03f430685f10122008a07ec30913be09da040c00f000615ec1c081bf002b003c1c0856f0af61c24000859b0e4a000c2fa845b0152199c06f820d0c1a005451683092431017e01f8b74801f000c00785af012203f419782ad065615ec02f8309233d017e07e832b0ade000c2cd857b036202042fa872512c6458441a8117050204240ec8da700be050208bc0fd0b36003c0018091065e1c943c5899281fb003c00180a90b5e020432484f5034215bc04380fd0af614f42dd834f0c72045c7938466822f166c39280810bea206433240fd8b3615142f6857b0b760bfc1a540818b361c94001800f0b4215bc2f285f90c0e15f43ef918903b20a0402f805100063c9c4f5405f82620812007c0030b3602043ef85f50c82017c2bd800f022e179c39283e301fa077208bc3e30c8202a4323864516ea0cbc08b90170cfa0d1422981f88103003c320805f0af6000c054856f010e166c39285f50bd617b42f28b7506de191c32289630afa0cbc80b80810cfa00041a38bff02b200440c38a2c801f07842f286450c8e0cbc007864100be15ec00180a90ade021c2cd8897202e19f41a3853d00022ffc1e4801083c31904005857b0b36000c2be881903da045c0fc85c70a9a07843224205a26a02b20fcc3471a2d07b6001859b103215ec32381e18bce07767938462815b37744f78814815302a4056832d0b6247220edc00103b205944f741d18bfa11f20e7cb8b1661030624a85c90baa421a030c0610181042e030810a839b018432a419f80c2418a0cdc25f203104f60018582812713c4362402d8a5a00b40f985750d7604f4049802d2486153c012819b016e153c30e85cc833700941d88660827b00940cd8093027a067c2488a38833f124402d80f316f9067614e83991ed504f601283b10aea00b435d813d0336198429681f3012637ec0cf819d1efd067e016852d03e61aec6fd8025076215d409e819b0cc2024c30e8f71033b0e6451c829d16f9066e0cd861d005a272435d852d03e646ec012419b805a066c4e486bb0a5a07cc012805b1ae5066e01283b1156104f62ba8093005a00942968b87157e079c0f98a4701e60a747b3861d1bf604f42e5418f8c020962049c093065e05c681d85bb0399024e016818f08d2024c0cf819d02e210040e74093833a0ad404d80930aea063c23484f9005a1aec3d5831903361a1c61e8ac10b5629220e7c575005a1aec29681f3004a0ec433080b70049063e2ba8607005a49740c7819f0126108c15a81cd033a467c405864312d9073601e861d06a1067e44d806f0645066e29681f316f629244e48931040a27ca0adc61d0cad00b60cf815b034a00b40e5819b0049072e3b28302833714b42ba85f3045a0ec4303866108ee187411780df0115056e0d2815b232e067c016830305ca15d401283b10a5a198451181e30c3a08a20adc1631446078c0cd87490daa056a0d7ce5b226608e20cfc19f034a00b20cfc0250a5a067418183b1033e06b62dc8dbc833f1534202806d00d2394c0e54089884a487c489402da01e02242dc903b1b7a068c0164089804a14b40d78097011206b40d18dbd0506073480785750c0e0ec42f9872f0cc2)))) (q (q (ReplayFast.packedGroup 6 0x7600e85f7020218c431985f30c5e009c63f804d024e0c241768c7c804f17d42f985f70166048c0968027193500762fb81010be601bc00e84b5016a327c0968c8480df177c2f185f31a2e01dc186401d8c6217dc08085c50a320f4c28a85f50be60684861809b003a002c88e830d00ea103c157804b11b201ba03ac5f7020217d42f085df0be615b41d1804b00e902166308c9b0c6218cc2fb862f010a04b40cc804d01b6033a04dcc9b0c6218cc3178c61010a04b43c2804c810f32642f983090c6218cc2fb812d010e32040cc8115019d02561d1862c8123021c09687851901021e2fa85f7025a049c63e830f191102160428c8e80cb18c42fa86330be617dc317810100c9021672c8c6080ff17d4125407597fe18b446c8e3e80df18b4640406581660132013c2ed190d00062368027173e019c3b786cd00023eb4591403b8076390c033876f0d9a1c4c037807500ca03dc1d082f280cb00ec027806f1c8601fc31083f100c901fe01d804f00de019c3b78e430e7a16544c4407580de019c3b7804f0076390c03a80d3132901be037807d80a20114011406f80ce1dbc027803b1c8601bc20b8075801e00ec00a8bcf16ce04c4127406f936618846ac873c80d7255c07f909280cb189c060404f80a20194022804e80cb00ec721806502c644d40358b39057a2f445fb8bf91a7220ea035c0670eda1dbc39e85950db22f545f08b3d0a3a018a032c04f06360d6c007859d10b2005403281790136029c33e831f0536019c3bc86f700de04c403588ed086501be19e8b6a80d7019c3b786cd2126019c3bc86f7067a2c6a032c04f06360d6c42c801520e201941d186a907ba10640e480a7087207dc3f6847880cb167418d91ff0cf9013e01d8e4300ce1dbc0118445113e24148c6403b80ca0144033876f009e21643b2801524ba000c270831b02f208b41ad83a3015e00ec03e8414809f01ac20f80031b06013c89a873c809f47ac740804f0d0d01ae00188c500d6431c39e406b942214d454e40658262069c0ec80670ede1b3484981ce809f284426a86ba802b01d4303860d00a201ac00a8b1300de078c4f34015802a177c11686070c1a01443058bff00d6013c7ff8e9500ca37cc3658201059101d6303860d00a2182c5ff806b009e3ffc74a862d05ba01be303860d00a2479403282b9160d01ae001801480cb005400186070c1a182c0358bff1d2a2bec60b8065146d005600a806b8c1a01460078004809f14742918c46802b013c00a86070c162ffc3068afb146e07f42fc804518362abc2918f470afa1b442ae82c2802b013c303860b17fe005430685f9008a15f40358a2d03fa01bc5a78b951572077c02d805080df0aec7ff842900de29f45ad8a351e8d01be21481fd00de2a6c56683990a46155c3a6855280df10a40fe82bb03be489c31f80750da21b2c35986d724ea0874820852305360c7c4dc81bd172101ae4f38b0715ae2c5c022852314da018c3659226809f013c3038bfa809f013c0358607145901ae303860b17fe0194035842917ad01ae3038be280cb0bdc3138174809f181c03240158c0e02d2007c06b010e01ac001806b002a003c2b7804f0afa44d4140800103b202140ae90d9015a11c46d6400f801e01aa00ac06b009e01ac000853d00d6000406e806b00020f8c00a85f503921be4730401580d6000c2fc813100d60054721913503b644ba035c06b065e0c9c1fd406b87f6024403f806f01c603b4519832d00d602bc03e80950c6a02f447240ed935e3d82072d0250c31038e0b7807f026217e40488411052618a4309876f0d9a05a479a902721261f6a05ec32d146641c48fc8824814f19242078646812301bc035809101361f9c76640958632029c327406b863201ac00c800900d203940be4091855e01bc308809080ff01bc18c884307f6025403f86db09e20abc449834e80ff01bc1fd80950302210c28680ed00fe28cc3d0407f80de0fec04a87f700fe13842ef819b009502562708843065e20dc071406f80de02f41498a1701fe025206cc9cb0445025609886130ede1b3404a40bd82da069a037c70500e601bc2d685b50c16069c1fd9071062e16741588ecd04d2053204ad0931a4e2b52048c31906a5023e6cb909315a50206022801280c718041cd404580c6019c3b786cd008a07648498003026215f42b780670eda1c745918b350a722cec37f8b3280c715ec2be856f17fe30040018bf5167e148c15e8b9f17da06ec5f14055817e171a022c57d0af615bc0018001011e011418d8407249e28b424784b10c1a216426c816b041a1cfc2dd8731173e17d411783970a76407c1728368808b15ec000800317ea15ec000857d173e15ec000808f008a2f8c69f84e50e6216840018ee70ade2ffc04383990912075439a88b70a0501162bd80010afa2e7c048853b011e18342be856f0b3e018c04083ab000617d404a804508b62acc0b582e5072d01162b7857b00022ffc6e58be3073218e4048857d0b3e018c04083ab011e0154022806b017901161c18045120502f603486fa80ab15bc2bd8001012214ec047860d0afa167c03180810756000c00c82c5008a05ac51680bd00aa075a05ed19b049a04ba04ac3830b3e17d48b080fb117e11440e940918afa167c03180030af612f43ef85eb0972117c23186390615018e001857b0002) (q (ReplayFast.packedGroup 6 0x124401b8011076200ac26f80f11472016c2ba8bdf08f6005c01c803f0af6307c0f182a7076a35ba00bc0f106ee0a9c00b4047806e0084023804909222df2024c6670042222c00884df00560ec4501805b1b42169c0248107007200fc6b981e303be2e140f78a848093003406f404781e200ac0108b7d0236280a01bc10101e200ac01b805b1a4612745e640378af60404078802b076228c4522849d06f60e1474b402b8022008423f84ab006e00ac0d48b671406011c2bd8b8480570044255847f1262263c023802a806f00442558101050a1874731402781e2078c8c28314802300442bd802d004a268c6198a450d0a009a008cbe517da00dc4c08beb0a5a019c3b7814f002100de033876f006e255489a8b53073a2d4201bc04903b2059401b4049834e012401bcee7006e1e0c61d8595187d01260d3809f006f15bc5ff8c3f0a4602040824021804200a60078bec804f15ec5a8402181aa009c0108bec804f069c0ec8c9115d5008601e802709560084000847f00522bf44cc8c03057615ec225837b183d00a601b803d0042000423f80290af62c2c4f0804783c609ba014c57b005100de01e802709560084000847f131e2bdc0a88111236a1b4c0238a30805303d42148d01104e1b4c0ff8719088d009e0108001007a11fc0148037004d011e344865c806f00b401b857b161500de016835d005715ec4d140298042000457e8c1d133246d40d580f10da61a246db8a38804f268458480f1236a0444369868904fa04da010c03d095a12bc72180ea802f15ec60f4011954201145f3400d8bbe003400885b90c8d0046024804b001a107420081a309e9003602480170c5e171c3218021002e17cc319834f001a33444cb830d008e334c6618ccd0022326c1f4821900c100861ed8049002e18bc2e3840f0b4200342fa86330be617dc01d83e50832433c01b826514ae296c31686aa801b17dc0258021083a10840248401002e177c31985f30c5e009c01d898304263fcc00681c504ca40640158aaa804f012c010841d0842012400b85df0c6618bc0138577233600a413288eb0152068c32340278b720086026804b002e17d431985f70c5e171c2bb9003243611ac8cd8265001a00840dc805318b232bc6528cad2316328c653804707d609c417682e7191232a40c98dd70dfa0e340138cab07be0d5c08540538bea17cc2fb8076809b013402583d318d60f4463480170c6218cc2f985f718ae146427f8053069e19c40b9405380960f4400b862f0b8e190c024404d80960f440258017079a0f4c2bb8c970c5e171c1d885f50be617dc037856b09fa1064013803700ba19b4386804d0902012c3189098809b012c1d88ce708263392025c04b00a6000402a83c30099012e029800100aa012c00b862f0b8e023447b405580a600042fa85f30bee382c632813110c1014e0298c6b009217dc2f9805518ce00047058c650766019463440538092014c03a805521de337202ac049002e18bc454850d00a901d62fb85f50be6000401d886080a7000402484e50bea17cc2fb838500a601341e083b710c2337c2868e4301ca044a026c0010bea17dc1c28053009217cc02680658a1a12c2029c14507860ef466c40498bbe3494024404b8be617dc05a841d11910126024804b0bbe014c66a8c950d061922029c6310be617dc28a84b4809b336466d83bb18c9012602480650be62f8a024c0170c5e171c2fa8053083201bc0f9823b200601246748c6d1996338c65f827307760fac10c82a2809301240ca8473009901be20690e6809b005c66f8cc518ce32e402683ed04e608640cf4053802e18bc2e385f50c6617cc2fb805300de00dc2b0919b0ad6099403a8077807618b203accb308e632b2037c5f3145a01962fb803a80a7005c31785c70b5a288400b85f30bea160c024804b0c5e171c3198037233615ac132805307ae019462c8caf196632946518cad1956325c0ca83ed1bae1bf41ef40658bea070a029c01705e9013600b8c97018a317a025c63108fe14442f985f7016900de01b804b18b20864650404b8436014a01bc01718be329410b8cb48053005c2fa86330c5e0714014402b802e038463a8c71047a31ca013c02718ca00dc62c4029898207ca00ec419074d005e1d1801d002e00042fa85f30bee2a745558aa51552071c54f401d8bea08ec0f9801c804f00ac0148caa803b08ec00e85c5004e005c2fa85f30b76160c2f085df18963164316804b0ada0a1c1fd90ba809717d411d85f7002e1e34632831306c1009e00b80010bea17dc0138c7b078231e2013c0170bea17cc2c185f7004e32bc02585650f1a32ec66d821706c1012e00b80010bea17dc4654027802e00042f985f707760f041e28027096e3382013c0170be617dc706401d8b8a007411d80170c6217d42f985f70a32390c2478c491962091440a862c803b331c00bc01d013a005c00485f702fe04640818c7f189a049c63e401d803a0134013804b18b232640438090809700742f985f5012a01342f9802700960c32026c6310c6617dc12d9250804f021404d401d803a01342fb81010bea177c2f185f3004e3184169830d066e0d1c17f8153189a315c6318c5502ae034462e807f18b20e8c12e404d8bee04042f9804d11b23132026c1fb0bee040414d80670eea1acc11081f11899009e2f9830900c9) (ReplayFast.packedGroup 6 0x444c20080358cae094c68b401982b600a200ac1e721261b4436587570dba0af40994013803e012400c801d007200d41198305009600dc7a386d10d961d1436b85ab0e0e002c18f8013001e00548df83ca806b007c00184eb04221d7c453864a8057000c721872f007d007e2b785750016003c003c01919de0072001c01f000e000c012c00b001e147c002802b006e00c400e8035003a10b40f3851f0072181493a86cb011d007e01280070086007c001800b001e1654425801c809f16743a5404b85620c9c06b80a48017002c5fd404980162ffa023c00b0c59010e00589788083002c7ff403f80163b9a01dc00b17ad00e60058af2806f002c555403180162f8a017c00b16e100ae00588cc803f002c4c5401d80162cfa00dc00b12b500660058a2c802f002c49a400f80163002006c00b00463732005c00f00fa00ec00b872f001a04c40058b6b032e2a9200bc07d00a2183401d861110b2005c3b2925d034e07cc729859d015e1aa42c586c1056d005e00b80670ede1b3407f8222802f01f401d801702620144007800b0e5e2dac00580670ede1b34306824f00d5005e00b800d00ce1dbc366800b1672489c5524017802600ea006c00b144e019c3b786cd06aa27b2005c00b007603e4599872f0bfa069c09881d90e822cf2005c00b034e1774033400b81f21cbc01d40098af63102003c007095e0004004800b02b6001c255800d095e3fc468c84f309e243dc30e8d16801b001c25784ab064a001c6de8009095e000430e80bf0cad002e00384af09560c92004c01d000f05dc00b8007027e0d8c1e6828c800f005c3b286070012039c08c80070016007c29d838c8013002400d903b0b7620a400b8765001a00ac018802f09be142c1138101019a0064025403189c200ba00cd03b22e6158400c402f803607d2015c01b2076403c00b8765001a002430384f7011601041b38031058e0bfc0c285ed058a032c11b815509c2146409092210b7a000401780468037160400d8dbd0662005c3b2857b006e3614350401b8c8616e428b4019887a08243e140178b020004006900f007a181c181876510b215d492e8661005227ac2e28423207602bc0da801900da01a483b818b00a60b6467c83bd078603a4715400da1ca0026004800d007a403c021801b00d2016400b401b809e36f481d81a3001200342bd83dd02321064021850b0c0e01541ee8419005600fc373843900360122015c1f70056009401c405587aa4352027c5b900850126083810c8087010c00480490832020c0378dbc809315c42bf8660808700240068043005308bc1ec8000801b003400ec50d0359006e18d9250801b12bc00686610ae20024257800d0cc20fe400e400d895612bc000857b070a056a004c049056601243038009007a403c2e281cb0af615d42c0925d0d52361426c822f000100260248607095e12ac00484e10a12143c324925d0c6a18e41c7828b0c0e1524014801b001a09aa00dc0012246056a004c009014202ac27880570a29002625780010956013c004801b074e0e1c0ad850d0b7a36f2027c28b015e153c9324049809e013430382630092015428984ab052e003202ac4f3012501262118055009e012202ac4ab0132013c02f8262809f0154807803d009e18d431c8265086201640e5806100ba13c428b4061809e18d431c84df04ca026402fc607001901760578703230d016630380c90a1619246de84030a920c0a02ac04f09be13842878575095e000430384d902b6448c80f8097023218740a3404f809e12bc00084ab0c0e15ec1c2857509b2056c286896c80a70a6439f82fd0ac61a941da8288809f10c428984f109e6146406480af007a181c0f5404d8c6a09b2025c1250e7d01260bb86070eca145c2788263019a1b12017c129117a21f403881b7029200bc20483bd19e5011e094887d00e206dc7a88eb50256356a01bc0bb0a31003600681ae806700343c34031801a0a52016c00d205900ae00681c8805300341f34007801a001a012c00d0459005e006825e802336e41d5813f06d90016002802d17ce15ec002c01117da0094027805f0e5e001400b85fb005224045858abd00ce21643b787750eda1dc4366874f0e3a00cc61c918d0ec6148c56d876502620cec2788c1f09ca02bc1cc845d079e0a9421780b10aa648040e885a503820b2c0f2810a80532fb4008804f0e5e2414550401780222fb4027858700222fb4027872f00be00a45c28abd186e019c039876f0ef20c7c36686df0dee0cf47b28b50800b2fb401482d3000900464c0801100ce1dbc36680f101fe0b42008c0c3002e00445f6402180b603ca008c02b01e20a842538037002206a469086f319fe185c0c4926124be09d43b78777057e0b0434b86cd0d1200c409a82030326057c0a586930dda0ca2008c0110042000c5c24037894e0a8401580f10042019c487876f0eee107c34b86cd0a6a480c34480ef108a07a401b81a9163d00de09c813b026a016401b81cd06f218ac0b3816100f6063424b866e806f19cc347855b02be06340a5402b926200ac00b89a90542129c30b876f0d9a15bc4d1916312a900ae00b83b1027a004200bc02b002e26642488011076215d429989a507323f3c498805b0321005e0158011006e137c00b86c7086e0d9400b802b0115005e00b80470352288c02d858c802f))) (q (q (ReplayFast.packedGroup 5 0x29dc4fa81df0365003e003872f166100360068003000a188c21d8e4302f61d8a006c003001615ec2c080050876390c0008113166e39ec3c184831919002e009800b00460092005c0070e5e00ec02080450016007c024801d0a3a00ac00b877f00c600c2004c009005e001c05c8012801300340d28007001a1cbc2c08001001210fc5b3915f09a2003c8118b68801f1c6c36a8b1b0866424a006c5810af6001c00f800300260354006800f063e164c32d801b22d61d2436a80d90b26196c8b587490daa1d1c38c81f30002424c16589e90bb6110c3308b6709c62c74251805b073208c4008401b96422a1c5c782bd0dd5003e00980d5001a15ec39885a1001e2c845438a0707962e3a007c0130af603542c9800d0cb645ac3a486d50e6216842c08001212629bc0c78b1c801b007c5b64009805e15ec5b540078026001c00f8023001a002406a858280130024007802d000e0c72007c00d0002001c01180031b060a040078037091644d4262400f800618340038023001a191439886410502360c272831f001e188400087f50f122e2431087f50145003e3108003000e008c39886410502360c18f8d291396164c40e825c801b160400380230016011c00f8049001a45ac3a486d500350026003802309a200242c0800f0066002a00dd09305a203c400d40098c6a001c30680090e621914199800309ea405c05080a88013001c3068009003e008c2c184d90002000c2dc84b308ae056a004c60d003e136400380230006009c2dc800103e600241dc40278c6a001c42c860d00061904322854d202e3c32004c0790b99001e003860d0025001e0098009007a0114003800a801300f42c080010006007c02280c709b2002425180390086009c3fa803f16ad009e2c080010946188406380030b2a009c01a84db1249009e2c08001004e2542021c95313e2009c5a540398946188415e804b0072010c1cc8b6900a21654676873709b624ba028c9170d0a28f2021c2bd0946010c48b868514a5010e310859519da24dc50484db0e6d002659b82bd0012012c0218c2719da28ea025c7f519da24ca004ca4f19de002201ec0c7008a007c001800f0b02000401b84d90eaa00f46228c290087124401fc399007100f600784a3007a00e41cc8b4d147e1a144ce403d94b2009c4db40399e7a18747a8403796b229546218685136500d659b873713d100ce0238d288027000c00980350a5e007c30385810cc200042bd8037201e099c68b8033105602240ad4037860600d600f80130c0e16043308df9000600dc0b8832f09ea19142dc803d0c3a00042bd8034806f00f430e8607003e160433080010af6) (ReplayFast.packedGroup 3 0x1c00f8003001a00145e7872f166e272c06c82bd0da21d140078ac3149a0a7402d811e801f45ac5628021149d001600585810012001c001800f0c4a00148af872f09a2000430382070e6d0016005857b000a289c005857b000a1604000801f002e417c00c800b0af600142c08017003e417c0f9800f0012000400a80108033077c0e184a300b62b1c1cc81911b35005e00585810002007c3308019001615ec0028009001e00562dc8731063e207c5524005801e189400a855909a6001200ac9c3001e002c30380151455003e00789ec8023173430e80b6801f002c2c08001001a0024007857b00b600440798a728023)) (q (ReplayFast.packedGroup 1 0x7c00180050cc212cc0144005800e1cbc005915f063616042bd80030b72171404480c92076013402783dd22f211e2000c01300161604000857b0012) (ReplayFast.packedGroup 0 0xc000800b0af6360a001c00b0b02001c397857b070a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok24838 : (runProg 6 (evenMask 217) (s24838,get4 s24838 0) p24838).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R1_H1_R1_H1_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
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
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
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
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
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
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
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
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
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
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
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
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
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
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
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
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1576 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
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
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2720 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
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
  have Z3018 := (m.sepC 58 (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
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
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3899 := (m.poolC true [13] [2, 4] 1 0 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3919 := (m.poolC true [28] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3942 := (m.poolC true [44] [2, 4] 0 1 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z4050 := (m.poolC true [13, 19] [2] 1 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4090 := (m.poolC true [13, 44] [2] 1 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4122 := (m.poolC true [19, 21] [2] 1 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4137 := (m.poolC true [19, 31] [2] 0 0 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4147 := (m.poolC true [19, 37] [4] 0 0 (by decide))
  have Z4148 := (m.poolC true [19, 37] [4] 0 1 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4155 := (m.poolC true [19, 42] [4] 0 0 (by decide))
  have Z4158 := (m.poolC true [19, 44] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4230 := (m.poolC true [21, 49] [2] 1 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [2] 1 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4326 := (m.poolC true [26, 37] [2] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4335 := (m.poolC true [26, 42] [4] 0 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4370 := (m.poolC true [28, 31] [2] 1 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4378 := (m.poolC true [28, 37] [2] 1 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4406 := (m.poolC true [28, 52] [2] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4438 := (m.poolC true [31, 44] [2] 1 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4454 := (m.poolC true [31, 52] [2] 1 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4519 := (m.poolC true [37, 42] [4] 0 0 (by decide))
  have Z4520 := (m.poolC true [37, 42] [4] 0 1 (by decide))
  have Z4522 := (m.poolC true [37, 44] [2] 1 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4534 := (m.poolC true [37, 50] [2] 1 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4545 := (m.poolC true [37, 59] [2] 0 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4713 := (m.poolC true [52, 59] [2] 0 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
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
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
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
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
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
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5939 := (m.poolC false [43] [57, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [60] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 10] [60] 0 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6183 := (m.poolC false [10, 18] [60] 0 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6199 := (m.poolC false [10, 30] [60] 0 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6231 := (m.poolC false [10, 54] [60] 0 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6678 := (m.poolC false [39, 46] [57] 1 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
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
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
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
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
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
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 20] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 43] [] 0 0 (by decide))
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
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  intro h12 h26 h28 h30 h38 h64 h68 h76 h80 h84 h90 h93 h102 h107 h109 h116 h117 h120 h127 h128
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u52 := (R u116 Z2666 116)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u63 := (R u127 Z3211 127)
  have u58 := (R u62 (R u57 (R u26 Z2972 26) 57) 62)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have good : Claims4 f s24838 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z4176 u84 84) u117 117),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z938,(R (R Z5118 u84 84) u107 107),Z938,Z938⟩,⟨(R u71 Z2012 71),(R (R (R Z5748 u38 38) u102 102) u117 117),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u57 Z3032 57),Z6923,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z294,Z4431,Z294,Z294⟩,⟨(R u7 Z1148 7),Z5237,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2243,Z6114,Z2243,Z2243⟩,⟨Z3390,Z7094,Z3390,Z3390⟩⟩,⟨⟨(R (R Z489 u76 76) u90 90),(R Z4628 u109 109),(R (R Z489 u76 76) u90 90),(R (R Z489 u76 76) u90 90)⟩,⟨Z1427,(R Z5475 u107 107),Z1427,Z1427⟩,⟨(R Z2475 u64 64),(R Z6724 u68 68),(R Z2475 u64 64),(R Z2475 u64 64)⟩,⟨Z3658,(R Z7294 u80 80),Z3658,Z3658⟩⟩,⟨⟨(R Z704 u80 80),(R (R (R Z5004 u38 38) u102 102) u109 109),(R Z704 u80 80),(R Z704 u80 80)⟩,⟨Z1752,(R Z5619 u107 107),Z1752,Z1752⟩,⟨(R u120 (R u116 Z2709 116) 120),(R Z6814 u68 68),(R u120 (R u116 Z2709 116) 120),(R u120 (R u116 Z2709 116) 120)⟩,⟨Z3874,Z7557,Z3874,Z3874⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4227,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R (R Z995 u28 28) u52 52),(R (R (R (R Z5139 u38 38) u84 84) u102 102) u107 107),(R (R Z995 u28 28) u52 52),(R (R Z995 u28 28) u52 52)⟩,⟨(R u120 Z2075 120),(R (R Z5791 u107 107) u109 109),(R u120 Z2075 120),(R u120 Z2075 120)⟩,⟨(R u62 (R u57 Z3129 57) 62),Z6965,(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨(R u71 Z326 71),(R Z4480 u107 107),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1203,(R (R (R Z5260 u38 38) u102 102) u109 109),Z1203,Z1203⟩,⟨Z2259,Z6350,Z2259,Z2259⟩,⟨Z3489,Z7176,Z3489,Z3489⟩⟩,⟨⟨(R u12 Z547 12),(R Z4715 u117 117),(R u12 Z547 12),(R u12 Z547 12)⟩,⟨Z1554,(R Z5515 u93 93),Z1554,Z1554⟩,⟨(R u57 Z2515 57),(R Z6743 u68 68),(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3719,(R Z7398 u80 80),Z3719,Z3719⟩⟩,⟨⟨(R u71 Z749 71),(R Z5029 u109 109),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1788,(R Z5663 u107 107),Z1788,Z1788⟩,⟨Z2825,(R (R Z6844 u28 28) u68 68),Z2825,Z2825⟩,⟨Z4062,Z7608,Z4062,Z4062⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4343,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1082,(R (R Z5163 u84 84) u107 107),Z1082,Z1082⟩,⟨Z2147,Z5838,Z2147,Z2147⟩,⟨(R u127 Z3256 127),Z7045,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u7 Z342 7),(R (R Z4531 u38 38) u102 102),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u57 (R u26 Z1245 26) 57),(R (R Z5288 u109 109) u117 117),(R u57 (R u26 Z1245 26) 57),(R u57 (R u26 Z1245 26) 57)⟩,⟨Z2304,Z6450,Z2304,Z2304⟩,⟨Z3534,Z7203,Z3534,Z3534⟩⟩,⟨⟨Z609,Z4927,Z609,Z609⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R Z5542 u93 93) u107 107),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R u116 Z2599 116),(R Z6763 u68 68),(R u116 Z2599 116),(R u116 Z2599 116)⟩,⟨Z3776,(R (R Z7449 u28 28) u80 80),Z3776,Z3776⟩⟩,⟨⟨(R u1 Z825 1),(R Z5061 u84 84),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1831,Z5691,Z1831,Z1831⟩,⟨(R u120 (R u116 Z2917 116) 120),(R Z6875 u68 68),(R u120 (R u116 Z2917 116) 120),(R u120 (R u116 Z2917 116) 120)⟩,⟨(R Z4091 u109 109),Z7714,(R Z4091 u109 109),(R Z4091 u109 109)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4384 u93 93),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1121,Z5210,Z1121,Z1121⟩,⟨Z2185,(R (R Z5990 u28 28) u68 68),Z2185,Z2185⟩,⟨Z3333,(R Z7071 u80 80),Z3333,Z3333⟩⟩,⟨⟨(R u65 Z422 65),Z4564,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R Z1364 u28 28),Z5448,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u126 Z2390 126),Z6638,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3593,(R Z7250 u28 28),Z3593,Z3593⟩⟩,⟨⟨(R Z675 u30 30),(R Z4982 u107 107),(R Z675 u30 30),(R Z675 u30 30)⟩,⟨(R u1 Z1675 1),Z5592,(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R u116 Z2646 116),(R (R Z6789 u68 68) u80 80),(R u116 Z2646 116),(R u116 Z2646 116)⟩,⟨Z3830,Z7504,Z3830,Z3830⟩⟩,⟨⟨Z877,(R (R Z5094 u84 84) u109 109),Z877,Z877⟩,⟨(R (R (R Z1921 u102 102) u109 109) u117 117),(R (R (R (R Z5721 u38 38) u102 102) u107 107) u117 117),(R (R (R Z1921 u102 102) u109 109) u117 117),(R (R (R Z1921 u102 102) u109 109) u117 117)⟩,⟨(R u121 Z2951 121),Z6896,(R u121 Z2951 121),(R u121 Z2951 121)⟩,⟨(R Z4138 u84 84),Z7812,(R Z4138 u84 84),(R Z4138 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4199 u93 93),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z954,(R Z5122 u84 84),Z954,Z954⟩,⟨(R u71 Z2019 71),(R (R Z5757 u107 107) u117 117),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u121 Z3048 121),Z6928,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R Z298 u102 102),(R Z4439 u109 109),(R Z298 u102 102),(R Z298 u102 102)⟩,⟨(R u71 Z1163 71),Z5242,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2247,Z6178,Z2247,Z2247⟩,⟨Z3437,Z7103,Z3437,Z3437⟩⟩,⟨⟨(R u12 Z496 12),(R Z4643 u109 109),(R u12 Z496 12),(R u12 Z496 12)⟩,⟨(R (R (R Z1444 u76 76) u84 84) u90 90),(R Z5481 u109 109),(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R (R Z1444 u76 76) u84 84) u90 90)⟩,⟨Z2481,(R Z6730 u68 68),Z2481,Z2481⟩,⟨Z3670,(R Z7299 u80 80),Z3670,Z3670⟩⟩,⟨⟨(R u7 Z713 7),(R (R (R Z5008 u38 38) u102 102) u117 117),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R Z1761 u102 102),Z5632,(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨Z2735,(R Z6821 u68 68),Z2735,Z2735⟩,⟨Z3878,Z7581,Z3878,Z3878⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4316 u93 93),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1032,(R (R (R Z5143 u38 38) u84 84) u102 102),Z1032,Z1032⟩,⟨(R u57 Z2086 57),(R (R Z5798 u107 107) u117 117),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u62 Z3182 62),Z6988,(R u62 Z3182 62),(R u62 Z3182 62)⟩⟩,⟨⟨(R u71 Z330 71),Z4494,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1210,(R (R (R Z5264 u38 38) u102 102) u117 117),Z1210,Z1210⟩,⟨Z2279,Z6366,Z2279,Z2279⟩,⟨Z3501,(R Z7189 u80 80),Z3501,Z3501⟩⟩,⟨⟨(R u12 Z553 12),(R Z4909 u84 84),(R u12 Z553 12),(R u12 Z553 12)⟩,⟨(R Z1579 u63 63),(R Z5525 u93 93),(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨(R u121 Z2548 121),(R Z6748 u68 68),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3737,(R Z7407 u80 80),Z3737,Z3737⟩⟩,⟨⟨(R u12 Z770 12),(R Z5034 u109 109),(R u12 Z770 12),(R u12 Z770 12)⟩,⟨Z1814,(R Z5674 u107 107),Z1814,Z1814⟩,⟨(R (R Z2849 u56 56) u63 63),(R Z6852 u68 68),(R (R Z2849 u56 56) u63 63),(R (R Z2849 u56 56) u63 63)⟩,⟨Z4071,Z7627,Z4071,Z4071⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4354 u117 117),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z1101 u30 30),(R (R (R Z5168 u84 84) u109 109) u117 117),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R Z2161 u58 58),Z5939,(R Z2161 u58 58),(R Z2161 u58 58)⟩,⟨(R (R u127 (R Z3260 u125 125) 127) u128 128),Z7050,(R (R u127 (R Z3260 u125 125) 127) u128 128),(R (R u127 (R Z3260 u125 125) 127) u128 128)⟩⟩,⟨⟨(R u71 Z364 71),(R (R (R Z4539 u38 38) u102 102) u117 117),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R (R Z1282 u90 90) u93 93),Z5301,(R (R Z1282 u90 90) u93 93),(R (R Z1282 u90 90) u93 93)⟩,⟨Z2318,Z6518,Z2318,Z2318⟩,⟨Z3551,Z7216,Z3551,Z3551⟩⟩,⟨⟨Z623,Z4954,Z623,Z623⟩,⟨Z1643,(R (R Z5552 u93 93) u107 107),Z1643,Z1643⟩,⟨Z2629,(R Z6771 u68 68),Z2629,Z2629⟩,⟨Z3783,(R Z7464 u80 80),Z3783,Z3783⟩⟩,⟨⟨(R u65 Z845 65),(R (R Z5065 u84 84) u109 109),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1845,(R Z5703 u117 117),Z1845,Z1845⟩,⟨(R u57 Z2938 57),Z6884,(R u57 Z2938 57),(R u57 Z2938 57)⟩,⟨Z4096,(R Z7744 u28 28),Z4096,Z4096⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z4390 u93 93) u109 109),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1126,Z5216,Z1126,Z1126⟩,⟨Z2194,(R Z6010 u68 68),Z2194,Z2194⟩,⟨Z3352,(R Z7075 u80 80),Z3352,Z3352⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4590 u107 107) u109 109),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1373,(R (R (R Z5455 u38 38) u102 102) u107 107),Z1373,Z1373⟩,⟨Z2406,Z6678,Z2406,Z2406⟩,⟨Z3609,Z7261,Z3609,Z3609⟩⟩,⟨⟨Z683,Z4989,Z683,Z683⟩,⟨(R u65 Z1695 65),(R (R (R Z5599 u38 38) u102 102) u107 107),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2656,(R Z6795 u68 68),Z2656,Z2656⟩,⟨Z3841,Z7514,Z3841,Z3841⟩⟩,⟨⟨(R u26 Z884 26),(R (R Z5102 u84 84) u93 93),(R u26 Z884 26),(R u26 Z884 26)⟩,⟨(R u7 Z1981 7),(R (R (R Z5727 u38 38) u102 102) u109 109),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u121 Z2957 121),Z6901,(R u121 Z2957 121),(R u121 Z2957 121)⟩,⟨(R (R (R Z4147 u38 38) u84 84) u102 102),Z7823,(R (R (R Z4147 u38 38) u84 84) u102 102),(R (R (R Z4147 u38 38) u84 84) u102 102)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4215,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z968 u84 84),(R (R Z5129 u84 84) u107 107),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z2030,(R Z5766 u109 109),Z2030,Z2030⟩,⟨Z3071,(R (R Z6936 u28 28) u80 80),Z3071,Z3071⟩⟩,⟨⟨(R u7 Z317 7),Z4450,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u71 Z1171 71),(R Z5250 u109 109),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u12 Z2251 12),Z6199,(R u12 Z2251 12),(R u12 Z2251 12)⟩,⟨Z3446,(R Z7133 u28 28),Z3446,Z3446⟩⟩,⟨⟨(R u12 Z503 12),(R Z4658 u117 117),(R u12 Z503 12),(R u12 Z503 12)⟩,⟨(R Z1469 u30 30),Z5494,(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R Z2501 u128 128),(R Z6734 u68 68),(R Z2501 u128 128),(R Z2501 u128 128)⟩,⟨Z3707,(R Z7322 u28 28),Z3707,Z3707⟩⟩,⟨⟨(R u7 Z720 7),Z5015,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1765,(R Z5648 u117 117),Z1765,Z1765⟩,⟨Z2744,(R Z6832 u68 68),Z2744,Z2744⟩,⟨(R Z3903 u84 84),(R Z7590 u28 28),(R Z3903 u84 84),(R Z3903 u84 84)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4328 u38 38) u102 102),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z1070 u93 93),(R (R Z5149 u84 84) u109 109),(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨(R u57 Z2099 57),(R Z5809 u107 107),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u126 Z3205 126),Z7026,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨Z334,(R (R (R Z4518 u38 38) u102 102) u107 107),Z334,Z334⟩,⟨(R u120 Z1223 120),(R (R Z5277 u107 107) u109 109),(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨(R Z2289 u107 107),Z6386,(R Z2289 u107 107),(R Z2289 u107 107)⟩,⟨Z3510,(R Z7193 u80 80),Z3510,Z3510⟩⟩,⟨⟨(R u12 Z561 12),(R (R Z4913 u84 84) u109 109),(R u12 Z561 12),(R u12 Z561 12)⟩,⟨(R u127 Z1597 127),(R (R (R Z5532 u38 38) u93 93) u102 102),(R u127 Z1597 127),(R u127 Z1597 127)⟩,⟨(R (R Z2581 u52 52) u58 58),(R Z6753 u68 68),(R (R Z2581 u52 52) u58 58),(R (R Z2581 u52 52) u58 58)⟩,⟨Z3756,(R Z7419 u80 80),Z3756,Z3756⟩⟩,⟨⟨(R u12 Z776 12),Z5042,(R u12 Z776 12),(R u12 Z776 12)⟩,⟨Z1818,(R Z5680 u109 109),Z1818,Z1818⟩,⟨(R u127 (R u120 Z2860 120) 127),(R Z6859 u68 68),(R u127 (R u120 Z2860 120) 127),(R u127 (R u120 Z2860 120) 127)⟩,⟨(R (R Z4080 u38 38) u102 102),(R Z7648 u28 28),(R (R Z4080 u38 38) u102 102),(R (R Z4080 u38 38) u102 102)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4371 u93 93),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1106,(R Z5176 u84 84),Z1106,Z1106⟩,⟨Z2167,(R Z5962 u68 68),Z2167,Z2167⟩,⟨Z3318,(R Z7058 u28 28),Z3318,Z3318⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4547 u38 38) u102 102),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),(R Z5419 u93 93),(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58)⟩,⟨Z2348,(R Z6546 u28 28),Z2348,Z2348⟩,⟨Z3568,Z7223,Z3568,Z3568⟩⟩,⟨⟨(R (R Z649 u93 93) u109 109),(R (R (R Z4968 u38 38) u93 93) u102 102),(R (R Z649 u93 93) u109 109),(R (R Z649 u93 93) u109 109)⟩,⟨(R (R Z1657 u80 80) u128 128),(R (R Z5560 u93 93) u109 109),(R (R Z1657 u80 80) u128 128),(R (R Z1657 u80 80) u128 128)⟩,⟨(R Z2635 u52 52),(R (R Z6780 u68 68) u80 80),(R Z2635 u52 52),(R Z2635 u52 52)⟩,⟨Z3801,(R Z7470 u80 80),Z3801,Z3801⟩⟩,⟨⟨(R u65 Z853 65),(R (R Z5069 u84 84) u117 117),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u116 Z1850 116),(R (R Z5711 u38 38) u102 102),(R u116 Z1850 116),(R u116 Z1850 116)⟩,⟨(R u57 Z2942 57),Z6888,(R u57 Z2942 57),(R u57 Z2942 57)⟩,⟨Z4114,(R Z7751 u28 28),Z4114,Z4114⟩⟩⟩,⟨⟨⟨Z247,(R Z4404 u93 93),Z247,Z247⟩,⟨(R u7 Z1132 7),(R Z5223 u93 93),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2204,Z6046,Z2204,Z2204⟩,⟨Z3373,Z7082,Z3373,Z3373⟩⟩,⟨⟨(R u26 (R u12 Z452 12) 26),(R Z4599 u107 107),(R u26 (R u12 Z452 12) 26),(R u26 (R u12 Z452 12) 26)⟩,⟨Z1379,(R (R (R Z5460 u38 38) u102 102) u117 117),Z1379,Z1379⟩,⟨(R u127 Z2435 127),(R Z6715 u68 68),(R u127 Z2435 127),(R u127 Z2435 127)⟩,⟨Z3615,Z7269,Z3615,Z3615⟩⟩,⟨⟨Z687,(R Z4994 u109 109),Z687,Z687⟩,⟨(R u65 Z1703 65),(R (R Z5606 u38 38) u102 102),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u116 Z2694 116),(R Z6801 u68 68),(R u116 Z2694 116),(R u116 Z2694 116)⟩,⟨Z3860,(R Z7524 u28 28),Z3860,Z3860⟩⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R (R (R Z5106 u84 84) u93 93) u107 107),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R u7 Z1990 7),(R (R Z5733 u38 38) u102 102),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R (R u121 Z2964 121) u125 125),Z6906,(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩,⟨(R (R Z4154 u84 84) u107 107),Z7839,(R (R Z4154 u84 84) u107 107),(R (R Z4154 u84 84) u107 107)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4220 u107 107),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z976,(R Z5133 u84 84),Z976,Z976⟩,⟨(R u120 Z2062 120),Z5781,(R u120 Z2062 120),(R u120 Z2062 120)⟩,⟨(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R Z6942 u80 80),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u71 Z321 71),(R (R Z4472 u38 38) u102 102),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1177,(R Z5254 u117 117),Z1177,Z1177⟩,⟨(R u12 Z2255 12),(R Z6294 u80 80),(R u12 Z2255 12),(R u12 Z2255 12)⟩,⟨Z3454,Z7153,Z3454,Z3454⟩⟩,⟨⟨(R (R Z541 u76 76) u107 107),Z4687,(R (R Z541 u76 76) u107 107),(R (R Z541 u76 76) u107 107)⟩,⟨(R u126 Z1542 126),(R Z5509 u93 93),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R (R Z2506 u80 80) u128 128),(R Z6739 u68 68),(R (R Z2506 u80 80) u128 128),(R (R Z2506 u80 80) u128 128)⟩,⟨Z3713,Z7337,Z3713,Z3713⟩⟩,⟨⟨(R u71 Z742 71),(R (R Z5021 u107 107) u109 109),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1773,(R (R Z5656 u38 38) u102 102),Z1773,Z1773⟩,⟨(R u62 Z2790 62),(R (R Z6840 u28 28) u68 68),(R u62 Z2790 62),(R u62 Z2790 62)⟩,⟨Z3967,(R Z7594 u28 28),Z3967,Z3967⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4335 u107 107),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R (R Z1075 u93 93) u117 117),(R (R (R Z5157 u84 84) u107 107) u109 109),(R (R Z1075 u93 93) u117 117),(R (R Z1075 u93 93) u117 117)⟩,⟨(R (R Z2131 u107 107) u109 109),(R (R Z5824 u109 109) u117 117),(R (R Z2131 u107 107) u109 109),(R (R Z2131 u107 107) u109 109)⟩,⟨(R u126 Z3209 126),Z7040,(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R u7 Z338 7),(R (R (R Z4523 u38 38) u102 102) u109 109),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1235,(R Z5283 u107 107),Z1235,Z1235⟩,⟨(R (R Z2293 u76 76) u107 107),Z6422,(R (R Z2293 u76 76) u107 107),(R (R Z2293 u76 76) u107 107)⟩,⟨Z3525,(R Z7197 u80 80),Z3525,Z3525⟩⟩,⟨⟨(R (R u12 Z571 12) u28 28),(R (R Z4917 u84 84) u117 117),(R (R u12 Z571 12) u28 28),(R (R u12 Z571 12) u28 28)⟩,⟨Z1614,(R (R (R Z5536 u38 38) u93 93) u102 102),Z1614,Z1614⟩,⟨(R (R Z2586 u52 52) u58 58),(R Z6757 u68 68),(R (R Z2586 u52 52) u58 58),(R (R Z2586 u52 52) u58 58)⟩,⟨Z3760,(R Z7440 u80 80),Z3760,Z3760⟩⟩,⟨⟨Z811,(R Z5052 u117 117),Z811,Z811⟩,⟨Z1823,(R Z5685 u109 109),Z1823,Z1823⟩,⟨(R u120 (R u116 Z2910 116) 120),(R Z6865 u68 68),(R u120 (R u116 Z2910 116) 120),(R u120 (R u116 Z2910 116) 120)⟩,⟨(R Z4086 u107 107),(R Z7696 u28 28),(R Z4086 u107 107),(R Z4086 u107 107)⟩⟩⟩,⟨⟨⟨(R u12 Z159 12),(R (R (R Z4378 u38 38) u93 93) u102 102),(R u12 Z159 12),(R u12 Z159 12)⟩,⟨Z1113,(R (R Z5183 u84 84) u117 117),Z1113,Z1113⟩,⟨Z2175,(R Z5974 u68 68),Z2175,Z2175⟩,⟨Z3325,Z7064,Z3325,Z3325⟩⟩,⟨⟨(R u1 Z402 1),(R Z4556 u107 107),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨Z1358,Z5437,Z1358,Z1358⟩,⟨(R u62 Z2360 62),Z6602,(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨Z3574,Z7241,Z3574,Z3574⟩⟩,⟨⟨Z654,(R Z4974 u93 93),Z654,Z654⟩,⟨(R u1 Z1666 1),(R (R Z5573 u93 93) u117 117),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u116 Z2642 116),(R (R Z6785 u68 68) u80 80),(R u116 Z2642 116),(R u116 Z2642 116)⟩,⟨Z3809,(R Z7485 u80 80),Z3809,Z3809⟩⟩,⟨⟨Z864,(R Z5090 u84 84),Z864,Z864⟩,⟨(R Z1866 u68 68),(R (R (R (R Z5717 u38 38) u102 102) u107 107) u109 109),(R Z1866 u68 68),(R Z1866 u68 68)⟩,⟨(R u57 Z2946 57),Z6892,(R u57 Z2946 57),(R u57 Z2946 57)⟩,⟨(R Z4124 u84 84),Z7798,(R Z4124 u84 84),(R Z4124 u84 84)⟩⟩⟩,⟨⟨⟨(R Z269 u38 38),(R Z4415 u93 93),(R Z269 u38 38),(R Z269 u38 38)⟩,⟨(R u7 Z1141 7),(R Z5230 u93 93),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2212,Z6070,Z2212,Z2212⟩,⟨Z3384,Z7089,Z3384,Z3384⟩⟩,⟨⟨Z473,(R Z4615 u107 107),Z473,Z473⟩,⟨Z1390,Z5468,Z1390,Z1390⟩,⟨Z2459,(R Z6719 u68 68),Z2459,Z2459⟩,⟨Z3620,Z7275,Z3620,Z3620⟩⟩,⟨⟨(R Z700 u80 80),(R Z4998 u117 117),(R Z700 u80 80),(R Z700 u80 80)⟩,⟨Z1715,(R Z5613 u117 117),Z1715,Z1715⟩,⟨(R u116 Z2700 116),(R (R Z6808 u28 28) u68 68),(R u116 Z2700 116),(R u116 Z2700 116)⟩,⟨Z3864,(R Z7530 u28 28),Z3864,Z3864⟩⟩,⟨⟨(R (R Z916 u84 84) u90 90),(R (R (R Z5111 u84 84) u93 93) u117 117),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R u7 Z1996 7),(R (R (R Z5739 u38 38) u102 102) u117 117),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z3018,Z6918,Z3018,Z3018⟩,(R Z4163 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),(R Z4182 u84 84),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z940,(R (R Z5119 u84 84) u109 109),Z940,Z940⟩,⟨(R u71 Z2013 71),(R (R Z5753 u107 107) u109 109),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u57 Z3033 57),Z6924,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R Z295 u102 102),(R Z4434 u107 107),(R Z295 u102 102),(R Z295 u102 102)⟩,⟨(R u7 Z1149 7),(R Z5238 u107 107),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2244,(R Z6130 u28 28),Z2244,Z2244⟩,⟨Z3425,Z7096,Z3425,Z3425⟩⟩,⟨⟨(R (R Z490 u76 76) u90 90),(R Z4630 u109 109),(R (R Z490 u76 76) u90 90),(R (R Z490 u76 76) u90 90)⟩,⟨(R (R (R Z1441 u76 76) u84 84) u90 90),(R Z5476 u107 107),(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R (R Z1441 u76 76) u84 84) u90 90)⟩,⟨(R Z2477 u64 64),(R Z6725 u68 68),(R Z2477 u64 64),(R Z2477 u64 64)⟩,⟨Z3661,(R Z7295 u80 80),Z3661,Z3661⟩⟩,⟨⟨Z705,(R (R Z5005 u38 38) u102 102),Z705,Z705⟩,⟨Z1758,(R Z5623 u107 107),Z1758,Z1758⟩,⟨(R u116 (R Z2716 u84 84) 116),(R Z6815 u68 68),(R u116 (R Z2716 u84 84) 116),(R u116 (R Z2716 u84 84) 116)⟩,⟨Z3875,(R Z7568 u28 28),Z3875,Z3875⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4228,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R (R Z996 u28 28) u52 52),(R (R (R (R Z5140 u38 38) u84 84) u102 102) u109 109),(R (R Z996 u28 28) u52 52),(R (R Z996 u28 28) u52 52)⟩,⟨(R u120 Z2076 120),(R (R (R Z5792 u107 107) u109 109) u117 117),(R u120 Z2076 120),(R u120 Z2076 120)⟩,⟨(R u62 (R u57 Z3130 57) 62),(R Z6972 u28 28),(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨(R u71 Z327 71),(R Z4482 u109 109),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R Z1205 u56 56),(R (R Z5261 u38 38) u102 102),(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨(R u12 Z2260 12),Z6354,(R u12 Z2260 12),(R u12 Z2260 12)⟩,⟨Z3491,(R Z7178 u28 28),Z3491,Z3491⟩⟩,⟨⟨(R u12 Z548 12),(R Z4904 u84 84),(R u12 Z548 12),(R u12 Z548 12)⟩,⟨Z1574,(R (R (R Z5521 u38 38) u93 93) u102 102),Z1574,Z1574⟩,⟨(R u57 Z2518 57),(R Z6744 u68 68),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3722,(R Z7400 u80 80),Z3722,Z3722⟩⟩,⟨⟨(R u71 Z751 71),(R Z5030 u109 109),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1790,Z5665,Z1790,Z1790⟩,⟨Z2837,(R (R Z6845 u28 28) u68 68),Z2837,Z2837⟩,⟨Z4064,Z7613,Z4064,Z4064⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4344,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1088,(R (R Z5165 u84 84) u109 109),Z1088,Z1088⟩,⟨(R Z2157 u58 58),(R Z5839 u117 117),(R Z2157 u58 58),(R Z2157 u58 58)⟩,⟨(R u127 Z3257 127),Z7046,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u7 Z343 7),(R (R Z4532 u38 38) u102 102),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u57 Z1248 57),Z5292,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2310,(R Z6494 u28 28),Z2310,Z2310⟩,⟨Z3545,Z7204,Z3545,Z3545⟩⟩,⟨⟨Z615,(R Z4929 u109 109),Z615,Z615⟩,⟨Z1633,(R Z5545 u93 93),Z1633,Z1633⟩,⟨(R u116 Z2602 116),(R (R Z6764 u68 68) u80 80),(R u116 Z2602 116),(R u116 Z2602 116)⟩,⟨Z3778,(R Z7457 u80 80),Z3778,Z3778⟩⟩,⟨⟨(R u1 Z827 1),(R (R (R Z5062 u38 38) u84 84) u102 102),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1833,(R Z5694 u117 117),Z1833,Z1833⟩,⟨(R u120 Z2920 120),(R Z6878 u68 68),(R u120 Z2920 120),(R u120 Z2920 120)⟩,⟨(R Z4092 u109 109),(R Z7734 u28 28),(R Z4092 u109 109),(R Z4092 u109 109)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z4386 u93 93) u107 107),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1123,(R (R Z5211 u38 38) u102 102),Z1123,Z1123⟩,⟨Z2186,(R Z5994 u68 68),Z2186,Z2186⟩,⟨Z3337,(R (R Z7072 u28 28) u80 80),Z3337,Z3337⟩⟩,⟨⟨(R u65 Z424 65),Z4570,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R Z1365 u28 28),Z5449,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u126 Z2393 126),Z6642,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3595,(R Z7252 u28 28),Z3595,Z3595⟩⟩,⟨⟨(R Z676 u30 30),Z4985,(R Z676 u30 30),(R Z676 u30 30)⟩,⟨(R u65 Z1689 65),(R Z5594 u117 117),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u116 Z2647 116),(R (R Z6790 u68 68) u80 80),(R u116 Z2647 116),(R u116 Z2647 116)⟩,⟨Z3833,Z7505,Z3833,Z3833⟩⟩,⟨⟨(R u26 Z879 26),(R Z5096 u84 84),(R u26 Z879 26),(R u26 Z879 26)⟩,⟨(R (R (R Z1922 u102 102) u109 109) u117 117),(R (R (R Z5723 u38 38) u102 102) u107 107),(R (R (R Z1922 u102 102) u109 109) u117 117),(R (R (R Z1922 u102 102) u109 109) u117 117)⟩,⟨(R u121 Z2953 121),Z6897,(R u121 Z2953 121),(R u121 Z2953 121)⟩,⟨(R Z4139 u84 84),Z7814,(R Z4139 u84 84),(R Z4139 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4206,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z964 u84 84),(R (R Z5123 u84 84) u117 117),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u71 Z2021 71),(R Z5759 u107 107),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u127 (R u121 Z3055 121) 127),(R Z6932 u80 80),(R u127 (R u121 Z3055 121) 127),(R u127 (R u121 Z3055 121) 127)⟩⟩,⟨⟨(R u7 Z304 7),(R Z4440 u109 109),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u71 Z1165 71),(R Z5243 u117 117),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2248,Z6182,Z2248,Z2248⟩,⟨Z3441,Z7114,Z3441,Z3441⟩⟩,⟨⟨(R u12 Z497 12),(R Z4644 u109 109),(R u12 Z497 12),(R u12 Z497 12)⟩,⟨(R (R Z1445 u76 76) u84 84),(R Z5482 u109 109),(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨Z2482,(R Z6731 u68 68),Z2482,Z2482⟩,⟨Z3689,(R Z7300 u80 80),Z3689,Z3689⟩⟩,⟨⟨(R u7 Z714 7),(R (R Z5010 u38 38) u102 102),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1762,(R Z5634 u117 117),Z1762,Z1762⟩,⟨Z2738,(R Z6822 u68 68),Z2738,Z2738⟩,⟨Z3879,Z7584,Z3879,Z3879⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4318,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1044,(R (R (R (R Z5144 u38 38) u84 84) u102 102) u117 117),Z1044,Z1044⟩,⟨(R u57 Z2089 57),(R Z5800 u107 107),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u62 Z3191 62),Z7009,(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨(R u71 Z331 71),Z4506,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u120 Z1212 120),(R (R Z5266 u38 38) u102 102),(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨Z2280,Z6370,Z2280,Z2280⟩,⟨Z3505,(R Z7190 u80 80),Z3505,Z3505⟩⟩,⟨⟨(R u12 Z555 12),(R (R (R Z4910 u38 38) u84 84) u102 102),(R u12 Z555 12),(R u12 Z555 12)⟩,⟨(R u127 Z1586 127),(R Z5526 u93 93),(R u127 Z1586 127),(R u127 Z1586 127)⟩,⟨(R Z2556 u117 117),(R (R Z6749 u68 68) u80 80),(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3739,(R Z7412 u80 80),Z3739,Z3739⟩⟩,⟨⟨(R u12 Z771 12),Z5036,(R u12 Z771 12),(R u12 Z771 12)⟩,⟨(R Z1815 u107 107),(R Z5675 u107 107),(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨(R (R Z2850 u56 56) u63 63),(R Z6856 u68 68),(R (R Z2850 u56 56) u63 63),(R (R Z2850 u56 56) u63 63)⟩,⟨Z4074,(R Z7633 u28 28),Z4074,Z4074⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4356 u117 117),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1103,(R (R Z5170 u84 84) u109 109),Z1103,Z1103⟩,⟨(R Z2162 u58 58),(R Z5954 u68 68),(R Z2162 u58 58),(R Z2162 u58 58)⟩,⟨(R (R u127 (R Z3261 u125 125) 127) u128 128),Z7054,(R (R u127 (R Z3261 u125 125) 127) u128 128),(R (R u127 (R Z3261 u125 125) 127) u128 128)⟩⟩,⟨⟨(R u71 Z370 71),(R (R (R Z4540 u38 38) u102 102) u117 117),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58),(R Z5303 u117 117),(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58)⟩,⟨Z2319,Z6522,Z2319,Z2319⟩,⟨Z3563,(R Z7217 u28 28),Z3563,Z3563⟩⟩,⟨⟨Z625,(R (R Z4955 u38 38) u102 102),Z625,Z625⟩,⟨(R Z1654 u128 128),(R (R Z5553 u93 93) u107 107),(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨Z2632,(R Z6772 u68 68),Z2632,Z2632⟩,⟨Z3784,(R Z7465 u80 80),Z3784,Z3784⟩⟩,⟨⟨(R u65 Z847 65),(R Z5066 u84 84),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1846,(R (R (R Z5708 u38 38) u102 102) u107 107),Z1846,Z1846⟩,⟨(R u57 Z2939 57),Z6885,(R u57 Z2939 57),(R u57 Z2939 57)⟩,⟨Z4100,(R Z7748 u28 28),Z4100,Z4100⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z4391 u93 93) u109 109),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1127,Z5217,Z1127,Z1127⟩,⟨Z2196,(R Z6014 u68 68),Z2196,Z2196⟩,⟨Z3353,(R Z7077 u80 80),Z3353,Z3353⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4592 u107 107) u109 109),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1374,(R (R (R Z5456 u38 38) u102 102) u109 109),Z1374,Z1374⟩,⟨Z2408,Z6686,Z2408,Z2408⟩,⟨Z3610,Z7265,Z3610,Z3610⟩⟩,⟨⟨Z684,(R (R Z4991 u38 38) u102 102),Z684,Z684⟩,⟨(R u65 Z1698 65),(R (R Z5602 u38 38) u102 102),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2658,(R (R Z6796 u28 28) u68 68),Z2658,Z2658⟩,⟨Z3854,Z7515,Z3854,Z3854⟩⟩,⟨⟨Z887,(R (R Z5103 u84 84) u93 93),Z887,Z887⟩,⟨(R u7 Z1984 7),(R (R (R (R Z5728 u38 38) u102 102) u109 109) u117 117),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u121 Z2961 121),(R Z6902 u80 80),(R u121 Z2961 121),(R u121 Z2961 121)⟩,⟨(R (R (R Z4148 u38 38) u84 84) u102 102),Z7827,(R (R (R Z4148 u38 38) u84 84) u102 102),(R (R (R Z4148 u38 38) u84 84) u102 102)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4216,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z969,(R (R Z5130 u84 84) u109 109),Z969,Z969⟩,⟨(R (R Z2053 u38 38) u56 56),Z5772,(R (R Z2053 u38 38) u56 56),(R (R Z2053 u38 38) u56 56)⟩,⟨(R (R (R Z3092 u52 52) u58 58) u64 64),(R Z6937 u80 80),(R (R (R Z3092 u52 52) u58 58) u64 64),(R (R (R Z3092 u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u71 Z318 71),(R Z4454 u117 117),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u71 Z1172 71),Z5251,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u12 Z2252 12),Z6202,(R u12 Z2252 12),(R u12 Z2252 12)⟩,⟨Z3447,Z7145,Z3447,Z3447⟩⟩,⟨⟨Z519,Z4666,Z519,Z519⟩,⟨(R Z1470 u30 30),Z5497,(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R (R Z2503 u80 80) u128 128),(R Z6735 u68 68),(R (R Z2503 u80 80) u128 128),(R (R Z2503 u80 80) u128 128)⟩,⟨Z3708,Z7332,Z3708,Z3708⟩⟩,⟨⟨(R u7 Z722 7),Z5016,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1767,(R (R Z5653 u38 38) u102 102),Z1767,Z1767⟩,⟨Z2772,(R Z6834 u68 68),Z2772,Z2772⟩,⟨(R Z3919 u93 93),(R Z7591 u28 28),(R Z3919 u93 93),(R Z3919 u93 93)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4330,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z1072 u117 117),(R Z5150 u84 84),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨Z2105,(R Z5817 u109 109),Z2105,Z2105⟩,⟨(R u126 Z3206 126),Z7037,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R u7 Z335 7),(R (R (R Z4519 u38 38) u102 102) u107 107),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u120 Z1224 120),(R Z5278 u107 107),(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨(R (R Z2290 u76 76) u107 107),Z6390,(R (R Z2290 u76 76) u107 107),(R (R Z2290 u76 76) u107 107)⟩,⟨Z3512,(R Z7194 u80 80),Z3512,Z3512⟩⟩,⟨⟨(R u12 Z564 12),(R Z4914 u84 84),(R u12 Z564 12),(R u12 Z564 12)⟩,⟨(R u127 Z1598 127),(R (R (R (R Z5533 u38 38) u93 93) u102 102) u107 107),(R u127 Z1598 127),(R u127 Z1598 127)⟩,⟨(R (R Z2582 u52 52) u58 58),(R (R Z6754 u28 28) u68 68),(R (R Z2582 u52 52) u58 58),(R (R Z2582 u52 52) u58 58)⟩,⟨Z3757,(R Z7420 u80 80),Z3757,Z3757⟩⟩,⟨⟨(R u12 Z777 12),(R Z5043 u117 117),(R u12 Z777 12),(R u12 Z777 12)⟩,⟨Z1819,(R Z5681 u109 109),Z1819,Z1819⟩,⟨(R u127 Z2868 127),(R Z6860 u68 68),(R u127 Z2868 127),(R u127 Z2868 127)⟩,⟨Z4082,(R Z7690 u28 28),Z4082,Z4082⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4374 u93 93),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1107,(R Z5178 u84 84),Z1107,Z1107⟩,⟨Z2169,(R Z5963 u68 68),Z2169,Z2169⟩,⟨Z3319,Z7059,Z3319,Z3319⟩⟩,⟨⟨(R u1 Z396 1),(R (R Z4548 u38 38) u102 102),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨Z1341,(R (R (R Z5420 u38 38) u93 93) u102 102),Z1341,Z1341⟩,⟨(R u62 Z2351 62),(R Z6550 u28 28),(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3569,Z7224,Z3569,Z3569⟩⟩,⟨⟨(R (R Z651 u93 93) u109 109),(R (R Z4970 u93 93) u107 107),(R (R Z651 u93 93) u109 109),(R (R Z651 u93 93) u109 109)⟩,⟨(R (R Z1658 u80 80) u128 128),(R (R (R Z5562 u93 93) u109 109) u117 117),(R (R Z1658 u80 80) u128 128),(R (R Z1658 u80 80) u128 128)⟩,⟨(R Z2637 u52 52),(R (R Z6782 u68 68) u80 80),(R Z2637 u52 52),(R Z2637 u52 52)⟩,⟨Z3803,(R Z7471 u80 80),Z3803,Z3803⟩⟩,⟨⟨(R u65 Z854 65),(R Z5071 u84 84),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u116 Z1852 116),(R (R Z5712 u38 38) u102 102),(R u116 Z1852 116),(R u116 Z1852 116)⟩,⟨(R u57 Z2943 57),Z6889,(R u57 Z2943 57),(R u57 Z2943 57)⟩,⟨Z4115,(R Z7753 u28 28),Z4115,Z4115⟩⟩⟩,⟨⟨⟨Z261,(R (R Z4406 u93 93) u117 117),Z261,Z261⟩,⟨(R u7 Z1135 7),(R (R (R Z5224 u38 38) u93 93) u102 102),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2207,Z6054,Z2207,Z2207⟩,⟨Z3375,Z7084,Z3375,Z3375⟩⟩,⟨⟨(R u12 Z453 12),(R Z4602 u107 107),(R u12 Z453 12),(R u12 Z453 12)⟩,⟨Z1384,(R (R Z5462 u38 38) u102 102),Z1384,Z1384⟩,⟨(R u127 Z2437 127),(R (R Z6716 u68 68) u80 80),(R u127 Z2437 127),(R u127 Z2437 127)⟩,⟨Z3616,Z7271,Z3616,Z3616⟩⟩,⟨⟨Z695,Z4995,Z695,Z695⟩,⟨(R u65 Z1704 65),(R Z5608 u107 107),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u116 Z2695 116),(R Z6802 u68 68),(R u116 Z2695 116),(R u116 Z2695 116)⟩,⟨Z3861,(R Z7526 u28 28),Z3861,Z3861⟩⟩,⟨⟨(R (R Z912 u84 84) u90 90),(R (R (R Z5107 u84 84) u93 93) u109 109),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R u7 Z1992 7),(R (R (R Z5734 u38 38) u102 102) u117 117),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6909,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩,(R (R Z4155 u84 84) u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z4223 u109 109),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z982,(R (R Z5134 u84 84) u117 117),Z982,Z982⟩,⟨(R u120 Z2064 120),(R Z5784 u117 117),(R u120 Z2064 120),(R u120 Z2064 120)⟩,⟨(R u116 Z3106 116),(R Z6949 u28 28),(R u116 Z3106 116),(R u116 Z3106 116)⟩⟩,⟨⟨(R u71 Z322 71),Z4474,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1182,Z5256,Z1182,Z1182⟩,⟨Z2256,(R (R Z6310 u28 28) u80 80),Z2256,Z2256⟩,⟨Z3456,Z7154,Z3456,Z3456⟩⟩,⟨⟨(R (R Z543 u76 76) u107 107),Z4702,(R (R Z543 u76 76) u107 107),(R (R Z543 u76 76) u107 107)⟩,⟨(R u126 Z1546 126),(R (R (R Z5510 u38 38) u93 93) u102 102),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨Z2507,(R Z6740 u68 68),Z2507,Z2507⟩,⟨Z3715,Z7338,Z3715,Z3715⟩⟩,⟨⟨(R u71 Z745 71),(R Z5023 u107 107),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1779,(R (R Z5657 u38 38) u102 102),Z1779,Z1779⟩,⟨(R u126 (R u120 Z2809 120) 126),(R (R Z6841 u28 28) u68 68),(R u126 (R u120 Z2809 120) 126),(R u126 (R u120 Z2809 120) 126)⟩,⟨(R Z4050 u84 84),(R Z7596 u28 28),(R Z4050 u84 84),(R Z4050 u84 84)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4336 u107 107),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1076,(R (R Z5158 u84 84) u107 107),Z1076,Z1076⟩,⟨Z2136,(R Z5826 u109 109),Z2136,Z2136⟩,⟨(R (R u126 (R Z3210 u125 125) 126) u128 128),Z7041,(R (R u126 (R Z3210 u125 125) 126) u128 128),(R (R u126 (R Z3210 u125 125) 126) u128 128)⟩⟩,⟨⟨(R u7 Z339 7),(R (R (R Z4524 u38 38) u102 102) u109 109),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u57 (R u26 Z1239 26) 57),(R Z5285 u109 109),(R u57 (R u26 Z1239 26) 57),(R u57 (R u26 Z1239 26) 57)⟩,⟨(R Z2294 u76 76),Z6430,(R Z2294 u76 76),(R Z2294 u76 76)⟩,⟨Z3527,(R Z7198 u80 80),Z3527,Z3527⟩⟩,⟨⟨(R (R u12 Z572 12) u28 28),(R Z4919 u84 84),(R (R u12 Z572 12) u28 28),(R (R u12 Z572 12) u28 28)⟩,⟨(R (R Z1627 u28 28) u30 30),(R (R (R Z5537 u38 38) u93 93) u102 102),(R (R Z1627 u28 28) u30 30),(R (R Z1627 u28 28) u30 30)⟩,⟨(R u116 Z2589 116),(R Z6759 u68 68),(R u116 Z2589 116),(R u116 Z2589 116)⟩,⟨Z3762,(R (R Z7445 u28 28) u80 80),Z3762,Z3762⟩⟩,⟨⟨(R u1 Z814 1),(R Z5058 u84 84),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1825,Z5687,Z1825,Z1825⟩,⟨(R u120 (R u116 Z2911 116) 120),(R Z6866 u68 68),(R u120 (R u116 Z2911 116) 120),(R u120 (R u116 Z2911 116) 120)⟩,⟨(R Z4087 u107 107),Z7705,(R Z4087 u107 107),(R Z4087 u107 107)⟩⟩⟩,⟨⟨⟨(R u12 Z161 12),(R (R (R Z4379 u38 38) u93 93) u102 102),(R u12 Z161 12),(R u12 Z161 12)⟩,⟨Z1114,(R (R Z5188 u84 84) u117 117),Z1114,Z1114⟩,⟨Z2177,(R Z5978 u68 68),Z2177,Z2177⟩,⟨Z3326,(R Z7068 u80 80),Z3326,Z3326⟩⟩,⟨⟨(R u65 Z415 65),(R Z4558 u109 109),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1359,(R (R Z5443 u38 38) u102 102),Z1359,Z1359⟩,⟨(R u62 Z2364 62),Z6610,(R u62 Z2364 62),(R u62 Z2364 62)⟩,⟨Z3579,Z7244,Z3579,Z3579⟩⟩,⟨⟨Z657,(R Z4977 u93 93),Z657,Z657⟩,⟨(R u1 Z1668 1),(R (R Z5582 u93 93) u117 117),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R u116 Z2643 116),(R (R Z6786 u68 68) u80 80),(R u116 Z2643 116),(R u116 Z2643 116)⟩,⟨Z3823,(R Z7491 u28 28),Z3823,Z3823⟩⟩,⟨⟨(R u26 Z869 26),(R (R (R Z5091 u38 38) u84 84) u102 102),(R u26 Z869 26),(R u26 Z869 26)⟩,⟨Z1871,(R (R (R Z5718 u38 38) u102 102) u107 107),Z1871,Z1871⟩,⟨(R u57 Z2947 57),Z6893,(R u57 Z2947 57),(R u57 Z2947 57)⟩,⟨(R Z4130 u84 84),Z7799,(R Z4130 u84 84),(R Z4130 u84 84)⟩⟩⟩,⟨⟨⟨(R Z270 u38 38),(R Z4416 u93 93),(R Z270 u38 38),(R Z270 u38 38)⟩,⟨(R u7 Z1143 7),(R (R Z5231 u93 93) u117 117),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2213,Z6082,Z2213,Z2213⟩,⟨Z3385,Z7090,Z3385,Z3385⟩⟩,⟨⟨Z484,(R Z4616 u107 107),Z484,Z484⟩,⟨Z1391,Z5471,Z1391,Z1391⟩,⟨Z2461,(R Z6720 u68 68),Z2461,Z2461⟩,⟨Z3635,Z7283,Z3635,Z3635⟩⟩,⟨⟨(R Z701 u80 80),Z5000,(R Z701 u80 80),(R Z701 u80 80)⟩,⟨Z1726,Z5615,Z1726,Z1726⟩,⟨(R u120 (R u116 Z2703 116) 120),(R Z6810 u68 68),(R u120 (R u116 Z2703 116) 120),(R u120 (R u116 Z2703 116) 120)⟩,⟨Z3866,Z7539,Z3866,Z3866⟩⟩,⟨⟨Z917,(R Z5115 u84 84),Z917,Z917⟩,⟨(R u7 Z1997 7),(R (R Z5741 u38 38) u102 102),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u57 Z3020 57),Z6919,(R u57 Z3020 57),(R u57 Z3020 57)⟩,(R Z4167 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R Z4184 u84 84),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z942,(R Z5120 u84 84),Z942,Z942⟩,⟨(R u71 Z2016 71),(R Z5754 u107 107),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u57 Z3034 57),Z6925,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R Z296 u102 102),(R Z4435 u107 107),(R Z296 u102 102),(R Z296 u102 102)⟩,⟨(R u71 Z1158 71),(R Z5239 u109 109),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2245,Z6154,Z2245,Z2245⟩,⟨Z3433,(R Z7097 u28 28),Z3433,Z3433⟩⟩,⟨⟨(R Z491 u90 90),(R (R Z4636 u109 109) u117 117),(R Z491 u90 90),(R Z491 u90 90)⟩,⟨(R (R Z1442 u84 84) u90 90),(R (R Z5477 u107 107) u117 117),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨(R Z2479 u64 64),(R Z6726 u68 68),(R Z2479 u64 64),(R Z2479 u64 64)⟩,⟨Z3663,(R (R Z7297 u28 28) u80 80),Z3663,Z3663⟩⟩,⟨⟨(R u7 Z707 7),(R (R Z5006 u38 38) u102 102),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R Z1759 u102 102),(R Z5626 u109 109),(R Z1759 u102 102),(R Z1759 u102 102)⟩,⟨Z2720,(R Z6818 u68 68),Z2720,Z2720⟩,⟨Z3876,Z7574,Z3876,Z3876⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4230,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1025,(R (R (R Z5141 u38 38) u84 84) u102 102),Z1025,Z1025⟩,⟨(R Z2078 u102 102),(R (R Z5794 u107 107) u109 109),(R Z2078 u102 102),(R Z2078 u102 102)⟩,⟨(R u62 (R u57 Z3131 57) 62),Z6976,(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨(R u71 Z328 71),Z4486,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R Z1206 u56 56),(R (R Z5262 u38 38) u102 102),(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨(R u12 Z2261 12),Z6358,(R u12 Z2261 12),(R u12 Z2261 12)⟩,⟨Z3495,Z7179,Z3495,Z3495⟩⟩,⟨⟨(R u12 Z550 12),(R (R Z4907 u84 84) u93 93),(R u12 Z550 12),(R u12 Z550 12)⟩,⟨(R Z1576 u63 63),(R (R Z5523 u93 93) u107 107),(R Z1576 u63 63),(R Z1576 u63 63)⟩,⟨(R u121 Z2541 121),(R Z6745 u68 68),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3733,(R (R Z7401 u28 28) u80 80),Z3733,Z3733⟩⟩,⟨⟨(R u12 Z759 12),(R Z5031 u109 109),(R u12 Z759 12),(R u12 Z759 12)⟩,⟨Z1791,Z5670,Z1791,Z1791⟩,⟨Z2838,(R (R Z6847 u28 28) u68 68),Z2838,Z2838⟩,⟨(R Z4067 u93 93),Z7614,(R Z4067 u93 93),(R Z4067 u93 93)⟩⟩⟩,⟨⟨⟨Z88,Z4346,Z88,Z88⟩,⟨Z1095,(R (R Z5166 u84 84) u109 109),Z1095,Z1095⟩,⟨(R Z2159 u58 58),(R Z5843 u117 117),(R Z2159 u58 58),(R Z2159 u58 58)⟩,⟨(R (R u127 (R Z3258 u125 125) 127) u128 128),Z7048,(R (R u127 (R Z3258 u125 125) 127) u128 128),(R (R u127 (R Z3258 u125 125) 127) u128 128)⟩⟩,⟨⟨(R u7 Z344 7),(R (R Z4534 u38 38) u102 102),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u121 Z1276 121),Z5293,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2313,Z6506,Z2313,Z2313⟩,⟨Z3546,(R Z7205 u28 28),Z3546,Z3546⟩⟩,⟨⟨Z620,Z4930,Z620,Z620⟩,⟨Z1634,(R (R Z5547 u93 93) u117 117),Z1634,Z1634⟩,⟨Z2611,(R Z6767 u68 68),Z2611,Z2611⟩,⟨Z3780,(R Z7461 u80 80),Z3780,Z3780⟩⟩,⟨⟨(R u65 Z840 65),(R Z5063 u84 84),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1836,Z5696,Z1836,Z1836⟩,⟨(R u120 (R u116 Z2923 116) 120),(R Z6880 u68 68),(R u120 (R u116 Z2923 116) 120),(R u120 (R u116 Z2923 116) 120)⟩,⟨Z4094,(R Z7741 u28 28),Z4094,Z4094⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z4387 u93 93) u107 107),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1124,Z5212,Z1124,Z1124⟩,⟨Z2187,(R Z5998 u68 68),Z2187,Z2187⟩,⟨Z3339,(R Z7073 u80 80),Z3339,Z3339⟩⟩,⟨⟨(R u65 Z427 65),(R Z4576 u117 117),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1368,Z5452,Z1368,Z1368⟩,⟨Z2401,Z6658,Z2401,Z2401⟩,⟨Z3596,(R Z7253 u28 28),Z3596,Z3596⟩⟩,⟨⟨(R Z677 u30 30),Z4986,(R Z677 u30 30),(R Z677 u30 30)⟩,⟨(R u65 Z1692 65),Z5596,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u116 Z2649 116),(R (R Z6792 u68 68) u80 80),(R u116 Z2649 116),(R u116 Z2649 116)⟩,⟨Z3835,Z7508,Z3835,Z3835⟩⟩,⟨⟨(R u26 Z881 26),(R Z5097 u84 84),(R u26 Z881 26),(R u26 Z881 26)⟩,⟨(R (R Z1923 u109 109) u117 117),(R (R (R Z5725 u38 38) u102 102) u109 109),(R (R Z1923 u109 109) u117 117),(R (R Z1923 u109 109) u117 117)⟩,⟨(R u121 Z2955 121),Z6898,(R u121 Z2955 121),(R u121 Z2955 121)⟩,⟨(R Z4142 u84 84),Z7819,(R Z4142 u84 84),(R Z4142 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4211 u38 38) u102 102),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z966 u84 84),(R (R (R Z5127 u38 38) u84 84) u102 102),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u71 Z2022 71),(R Z5762 u109 109),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u127 (R u121 Z3057 121) 127),(R Z6933 u80 80),(R u127 (R u121 Z3057 121) 127),(R u127 (R u121 Z3057 121) 127)⟩⟩,⟨⟨(R u7 Z306 7),Z4443,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u71 Z1167 71),(R (R Z5247 u38 38) u102 102),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u12 Z2249 12),Z6183,(R u12 Z2249 12),(R u12 Z2249 12)⟩,⟨Z3443,Z7124,Z3443,Z3443⟩⟩,⟨⟨(R u12 Z499 12),Z4650,(R u12 Z499 12),(R u12 Z499 12)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R Z5484 u109 109) u117 117),(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨Z2485,(R Z6732 u68 68),Z2485,Z2485⟩,⟨Z3696,(R Z7303 u80 80),Z3696,Z3696⟩⟩,⟨⟨(R u7 Z716 7),(R Z5012 u107 107),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R Z1763 u102 102),Z5636,(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨Z2740,(R (R Z6829 u28 28) u68 68),Z2740,Z2740⟩,⟨Z3881,(R Z7588 u28 28),Z3881,Z3881⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4322,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1046,(R (R (R Z5146 u38 38) u84 84) u102 102),Z1046,Z1046⟩,⟨(R u57 Z2095 57),(R Z5802 u107 107),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R (R u62 (R (R Z3194 u30 30) u58 58) 62) u64 64),Z7016,(R (R u62 (R (R Z3194 u30 30) u58 58) 62) u64 64),(R (R u62 (R (R Z3194 u30 30) u58 58) 62) u64 64)⟩⟩,⟨⟨(R u71 Z332 71),Z4508,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u120 Z1217 120),(R Z5268 u107 107),(R u120 Z1217 120),(R u120 Z1217 120)⟩,⟨Z2282,Z6374,Z2282,Z2282⟩,⟨Z3506,(R Z7191 u80 80),Z3506,Z3506⟩⟩,⟨⟨(R u12 Z557 12),(R Z4911 u84 84),(R u12 Z557 12),(R u12 Z557 12)⟩,⟨(R u127 Z1588 127),(R (R Z5528 u93 93) u117 117),(R u127 Z1588 127),(R u127 Z1588 127)⟩,⟨Z2560,(R Z6750 u68 68),Z2560,Z2560⟩,⟨Z3741,(R (R Z7413 u28 28) u80 80),Z3741,Z3741⟩⟩,⟨⟨Z773,(R Z5038 u117 117),Z773,Z773⟩,⟨(R Z1816 u107 107),(R (R Z5676 u107 107) u117 117),(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨(R u127 (R u120 Z2856 120) 127),(R Z6857 u68 68),(R u127 (R u120 Z2856 120) 127),(R u127 (R u120 Z2856 120) 127)⟩,⟨Z4076,Z7639,Z4076,Z4076⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4362,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1104,(R Z5172 u84 84),Z1104,Z1104⟩,⟨Z2164,(R Z5958 u68 68),Z2164,Z2164⟩,⟨(R u127 (R Z3263 u125 125) 127),Z7055,(R u127 (R Z3263 u125 125) 127),(R u127 (R Z3263 u125 125) 127)⟩⟩,⟨⟨(R (R Z386 u68 68) u80 80),(R (R Z4545 u38 38) u102 102),(R (R Z386 u68 68) u80 80),(R (R Z386 u68 68) u80 80)⟩,⟨(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58),(R Z5308 u117 117),(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58)⟩,⟨Z2320,(R Z6534 u28 28),Z2320,Z2320⟩,⟨Z3564,Z7219,Z3564,Z3564⟩⟩,⟨⟨Z626,(R Z4957 u107 107),Z626,Z626⟩,⟨(R (R Z1655 u80 80) u128 128),(R (R (R Z5555 u93 93) u107 107) u117 117),(R (R Z1655 u80 80) u128 128),(R (R Z1655 u80 80) u128 128)⟩,⟨Z2633,(R Z6774 u68 68),Z2633,Z2633⟩,⟨Z3786,(R Z7468 u80 80),Z3786,Z3786⟩⟩,⟨⟨(R u65 Z849 65),(R Z5067 u84 84),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u116 Z1847 116),(R (R (R Z5709 u38 38) u102 102) u109 109),(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨(R u57 Z2940 57),(R Z6886 u80 80),(R u57 Z2940 57),(R u57 Z2940 57)⟩,⟨Z4104,(R Z7749 u28 28),Z4104,Z4104⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4399 u93 93),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1128,Z5220,Z1128,Z1128⟩,⟨Z2198,(R Z6018 u68 68),Z2198,Z2198⟩,⟨Z3359,(R Z7078 u80 80),Z3359,Z3359⟩⟩,⟨⟨Z440,(R Z4594 u107 107),Z440,Z440⟩,⟨Z1375,(R (R Z5457 u38 38) u102 102),Z1375,Z1375⟩,⟨Z2412,(R Z6713 u68 68),Z2412,Z2412⟩,⟨Z3611,Z7267,Z3611,Z3611⟩⟩,⟨⟨Z685,Z4992,Z685,Z685⟩,⟨(R u65 Z1700 65),(R (R Z5603 u38 38) u102 102),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2665,(R Z6798 u68 68),Z2665,Z2665⟩,⟨Z3858,Z7517,Z3858,Z3858⟩⟩,⟨⟨Z897,(R (R (R (R Z5104 u38 38) u84 84) u93 93) u102 102),Z897,Z897⟩,⟨(R u7 Z1986 7),(R (R (R Z5730 u38 38) u102 102) u109 109),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u121 Z2962 121),Z6903,(R u121 Z2962 121),(R u121 Z2962 121)⟩,⟨(R Z4150 u84 84),Z7829,(R Z4150 u84 84),(R Z4150 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4218 u107 107),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z971,(R Z5131 u84 84),Z971,Z971⟩,⟨(R Z2055 u56 56),(R Z5775 u117 117),(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R Z6938 u80 80),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u71 Z319 71),Z4462,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u71 Z1174 71),Z5252,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2253,Z6218,Z2253,Z2253⟩,⟨Z3451,Z7147,Z3451,Z3451⟩⟩,⟨⟨Z531,Z4667,Z531,Z531⟩,⟨(R Z1472 u30 30),Z5501,(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨(R (R Z2504 u80 80) u128 128),(R Z6737 u68 68),(R (R Z2504 u80 80) u128 128),(R (R Z2504 u80 80) u128 128)⟩,⟨Z3710,(R Z7333 u28 28),Z3710,Z3710⟩⟩,⟨⟨(R u7 Z723 7),(R Z5017 u117 117),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1770,(R (R (R Z5654 u38 38) u102 102) u107 107),Z1770,Z1770⟩,⟨(R u62 Z2777 62),(R Z6835 u68 68),(R u62 Z2777 62),(R u62 Z2777 62)⟩,⟨(R Z3939 u107 107),(R Z7592 u28 28),(R Z3939 u107 107),(R Z3939 u107 107)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4332,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R (R Z1073 u93 93) u117 117),(R (R Z5153 u84 84) u117 117),(R (R Z1073 u93 93) u117 117),(R (R Z1073 u93 93) u117 117)⟩,⟨(R u121 Z2117 121),(R Z5821 u109 109),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u126 Z3207 126),(R Z7038 u80 80),(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R u7 Z336 7),(R (R (R Z4520 u38 38) u102 102) u107 107),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u120 Z1228 120),(R Z5279 u107 107),(R u120 Z1228 120),(R u120 Z1228 120)⟩,⟨(R (R Z2291 u76 76) u107 107),Z6406,(R (R Z2291 u76 76) u107 107),(R (R Z2291 u76 76) u107 107)⟩,⟨Z3519,(R Z7195 u80 80),Z3519,Z3519⟩⟩,⟨⟨(R (R u12 Z569 12) u28 28),(R Z4915 u84 84),(R (R u12 Z569 12) u28 28),(R (R u12 Z569 12) u28 28)⟩,⟨(R Z1600 u93 93),(R (R (R (R Z5534 u38 38) u93 93) u102 102) u109 109),(R Z1600 u93 93),(R Z1600 u93 93)⟩,⟨(R (R Z2584 u52 52) u58 58),(R Z6755 u68 68),(R (R Z2584 u52 52) u58 58),(R (R Z2584 u52 52) u58 58)⟩,⟨Z3758,(R Z7427 u80 80),Z3758,Z3758⟩⟩,⟨⟨Z778,Z5045,Z778,Z778⟩,⟨Z1820,(R Z5682 u109 109),Z1820,Z1820⟩,⟨(R u127 Z2869 127),(R Z6862 u68 68),(R u127 Z2869 127),(R u127 Z2869 127)⟩,⟨Z4083,(R Z7691 u28 28),Z4083,Z4083⟩⟩⟩,⟨⟨⟨(R u12 Z156 12),(R Z4375 u93 93),(R u12 Z156 12),(R u12 Z156 12)⟩,⟨Z1108,(R (R Z5179 u84 84) u117 117),Z1108,Z1108⟩,⟨Z2171,(R Z5966 u68 68),Z2171,Z2171⟩,⟨Z3321,Z7060,Z3321,Z3321⟩⟩,⟨⟨(R u1 Z398 1),(R Z4554 u107 107),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1352,(R Z5425 u93 93),Z1352,Z1352⟩,⟨(R u62 Z2354 62),(R Z6554 u28 28),(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3570,Z7227,Z3570,Z3570⟩⟩,⟨⟨Z652,(R (R Z4971 u93 93) u109 109),Z652,Z652⟩,⟨Z1659,(R (R Z5564 u93 93) u109 109),Z1659,Z1659⟩,⟨(R Z2638 u52 52),(R (R (R Z6783 u28 28) u68 68) u80 80),(R Z2638 u52 52),(R Z2638 u52 52)⟩,⟨Z3805,(R Z7479 u80 80),Z3805,Z3805⟩⟩,⟨⟨(R u65 Z856 65),(R (R Z5088 u84 84) u93 93),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u116 Z1856 116),(R (R (R Z5713 u38 38) u102 102) u117 117),(R u116 Z1856 116),(R u116 Z1856 116)⟩,⟨(R u57 Z2944 57),Z6890,(R u57 Z2944 57),(R u57 Z2944 57)⟩,⟨(R Z4122 u84 84),(R Z7755 u28 28),(R Z4122 u84 84),(R Z4122 u84 84)⟩⟩⟩,⟨⟨⟨Z264,(R (R Z4408 u93 93) u117 117),Z264,Z264⟩,⟨(R u7 Z1137 7),(R (R Z5226 u93 93) u107 107),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2209,Z6058,Z2209,Z2209⟩,⟨Z3378,(R Z7085 u28 28),Z3378,Z3378⟩⟩,⟨⟨(R u26 (R u12 Z456 12) 26),(R Z4604 u107 107),(R u26 (R u12 Z456 12) 26),(R u26 (R u12 Z456 12) 26)⟩,⟨Z1388,(R Z5464 u107 107),Z1388,Z1388⟩,⟨(R (R Z2449 u107 107) u109 109),(R Z6717 u68 68),(R (R Z2449 u107 107) u109 109),(R (R Z2449 u107 107) u109 109)⟩,⟨Z3618,Z7273,Z3618,Z3618⟩⟩,⟨⟨Z696,Z4996,Z696,Z696⟩,⟨Z1706,Z5610,Z1706,Z1706⟩,⟨(R u120 (R u116 Z2697 116) 120),(R Z6805 u68 68),(R u120 (R u116 Z2697 116) 120),(R u120 (R u116 Z2697 116) 120)⟩,⟨Z3862,(R Z7527 u28 28),Z3862,Z3862⟩⟩,⟨⟨(R Z913 u84 84),(R (R Z5109 u84 84) u93 93),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R u7 Z1993 7),(R (R Z5736 u38 38) u102 102),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6911,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩,(R (R Z4158 u84 84) u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4224 u109 109),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R (R Z992 u28 28) u52 52),(R Z5136 u84 84),(R (R Z992 u28 28) u52 52),(R (R Z992 u28 28) u52 52)⟩,⟨(R u120 Z2073 120),(R (R Z5789 u107 107) u109 109),(R u120 Z2073 120),(R u120 Z2073 120)⟩,⟨(R u116 Z3117 116),Z6955,(R u116 Z3117 116),(R u116 Z3117 116)⟩⟩,⟨⟨(R u71 Z324 71),Z4476,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1193,(R (R Z5258 u38 38) u102 102),Z1193,Z1193⟩,⟨(R u12 Z2257 12),(R Z6322 u80 80),(R u12 Z2257 12),(R u12 Z2257 12)⟩,⟨Z3458,Z7163,Z3458,Z3458⟩⟩,⟨⟨(R (R Z544 u76 76) u107 107),Z4704,(R (R Z544 u76 76) u107 107),(R (R Z544 u76 76) u107 107)⟩,⟨(R (R Z1547 u90 90) u93 93),(R (R Z5512 u93 93) u107 107),(R (R Z1547 u90 90) u93 93),(R (R Z1547 u90 90) u93 93)⟩,⟨(R u57 Z2509 57),(R Z6741 u68 68),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3716,(R Z7359 u28 28),Z3716,Z3716⟩⟩,⟨⟨(R u71 Z746 71),(R (R Z5025 u107 107) u117 117),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1782,(R (R (R Z5659 u38 38) u102 102) u117 117),Z1782,Z1782⟩,⟨(R u126 (R u120 Z2813 120) 126),(R (R Z6842 u28 28) u68 68),(R u126 (R u120 Z2813 120) 126),(R u126 (R u120 Z2813 120) 126)⟩,⟨(R Z4052 u84 84),Z7605,(R Z4052 u84 84),(R Z4052 u84 84)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4338 u109 109),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1077,(R (R Z5159 u84 84) u107 107),Z1077,Z1077⟩,⟨Z2141,(R (R Z5828 u109 109) u117 117),Z2141,Z2141⟩,⟨(R u127 Z3254 127),Z7042,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u7 Z340 7),(R (R Z4526 u38 38) u102 102),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u57 (R u26 Z1242 26) 57),(R Z5286 u109 109),(R u57 (R u26 Z1242 26) 57),(R u57 (R u26 Z1242 26) 57)⟩,⟨Z2300,Z6434,Z2300,Z2300⟩,⟨Z3530,(R Z7199 u80 80),Z3530,Z3530⟩⟩,⟨⟨Z599,Z4925,Z599,Z599⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R (R Z5538 u38 38) u93 93) u102 102) u117 117),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R u116 Z2590 116),(R Z6760 u68 68),(R u116 Z2590 116),(R u116 Z2590 116)⟩,⟨Z3763,(R (R Z7446 u28 28) u80 80),Z3763,Z3763⟩⟩,⟨⟨(R u1 Z817 1),(R (R Z5059 u84 84) u93 93),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1827,Z5688,Z1827,Z1827⟩,⟨(R u120 Z2914 120),(R Z6868 u68 68),(R u120 Z2914 120),(R u120 Z2914 120)⟩,⟨(R Z4088 u107 107),Z7708,(R Z4088 u107 107),(R Z4088 u107 107)⟩⟩⟩,⟨⟨⟨Z164,(R (R (R Z4380 u38 38) u93 93) u102 102),Z164,Z164⟩,⟨Z1116,(R Z5208 u93 93),Z1116,Z1116⟩,⟨Z2180,(R Z5982 u68 68),Z2180,Z2180⟩,⟨Z3327,(R Z7069 u80 80),Z3327,Z3327⟩⟩,⟨⟨(R u65 Z418 65),(R Z4559 u109 109),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1361,(R Z5445 u107 107),Z1361,Z1361⟩,⟨(R u62 Z2367 62),Z6614,(R u62 Z2367 62),(R u62 Z2367 62)⟩,⟨Z3589,(R Z7248 u28 28),Z3589,Z3589⟩⟩,⟨⟨Z663,Z4979,Z663,Z663⟩,⟨(R u1 Z1672 1),(R (R Z5587 u38 38) u102 102),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u116 Z2644 116),(R (R Z6787 u68 68) u80 80),(R u116 Z2644 116),(R u116 Z2644 116)⟩,⟨Z3824,Z7494,Z3824,Z3824⟩⟩,⟨⟨(R u26 Z873 26),(R Z5092 u84 84),(R u26 Z873 26),(R u26 Z873 26)⟩,⟨(R Z1893 u38 38),(R (R (R Z5719 u38 38) u102 102) u107 107),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R (R u57 Z2948 57) u58 58),Z6894,(R (R u57 Z2948 57) u58 58),(R (R u57 Z2948 57) u58 58)⟩,⟨(R (R Z4136 u84 84) u93 93),Z7800,(R (R Z4136 u84 84) u93 93),(R (R Z4136 u84 84) u93 93)⟩⟩⟩,⟨⟨⟨Z287,Z4422,Z287,Z287⟩,⟨(R u7 Z1145 7),(R Z5233 u93 93),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2214,Z6102,Z2214,Z2214⟩,⟨Z3386,Z7091,Z3386,Z3386⟩⟩,⟨⟨(R (R Z487 u76 76) u90 90),(R Z4623 u109 109),(R (R Z487 u76 76) u90 90),(R (R Z487 u76 76) u90 90)⟩,⟨Z1392,(R (R Z5473 u107 107) u109 109),Z1392,Z1392⟩,⟨Z2463,(R (R Z6721 u28 28) u68 68),Z2463,Z2463⟩,⟨Z3645,Z7287,Z3645,Z3645⟩⟩,⟨⟨(R Z702 u80 80),(R (R Z5002 u38 38) u102 102),(R Z702 u80 80),(R Z702 u80 80)⟩,⟨(R Z1735 u38 38),(R (R Z5617 u107 107) u109 109),(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R u120 (R u116 Z2704 116) 120),(R Z6811 u68 68),(R u120 (R u116 Z2704 116) 120),(R u120 (R u116 Z2704 116) 120)⟩,⟨Z3868,Z7547,Z3868,Z3868⟩⟩,⟨⟨Z926,(R (R (R Z5116 u38 38) u84 84) u102 102),Z926,Z926⟩,⟨(R u71 Z2007 71),(R (R (R Z5743 u38 38) u102 102) u117 117),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u57 Z3021 57),Z6920,(R u57 Z3021 57),(R u57 Z3021 57)⟩,(R Z4168 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4196,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z943,(R Z5121 u84 84),Z943,Z943⟩,⟨(R u71 Z2018 71),(R Z5755 u107 107),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u127 (R u121 Z3045 121) 127),Z6926,(R u127 (R u121 Z3045 121) 127),(R u127 (R u121 Z3045 121) 127)⟩⟩,⟨⟨(R Z297 u102 102),(R Z4438 u109 109),(R Z297 u102 102),(R Z297 u102 102)⟩,⟨(R u71 Z1161 71),Z5241,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u12 Z2246 12),(R Z6174 u80 80),(R u12 Z2246 12),(R u12 Z2246 12)⟩,⟨Z3434,Z7102,Z3434,Z3434⟩⟩,⟨⟨(R (R Z492 u76 76) u90 90),(R Z4642 u109 109),(R (R Z492 u76 76) u90 90),(R (R Z492 u76 76) u90 90)⟩,⟨(R (R Z1443 u76 76) u90 90),(R Z5479 u107 107),(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,⟨(R Z2480 u64 64),(R Z6727 u68 68),(R Z2480 u64 64),(R Z2480 u64 64)⟩,⟨Z3666,(R Z7298 u80 80),Z3666,Z3666⟩⟩,⟨⟨(R u7 Z710 7),(R (R Z5007 u38 38) u102 102),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R Z1760 u102 102),(R Z5627 u109 109),(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨Z2729,(R (R Z6819 u28 28) u68 68),Z2729,Z2729⟩,⟨Z3877,(R Z7578 u28 28),Z3877,Z3877⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4314 u93 93),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1028,(R (R (R Z5142 u38 38) u84 84) u102 102),Z1028,Z1028⟩,⟨Z2083,(R Z5796 u107 107),Z2083,Z2083⟩,⟨(R u62 Z3181 62),Z6978,(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨(R u71 Z329 71),Z4490,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R Z1207 u56 56),(R (R Z5263 u38 38) u102 102),(R Z1207 u56 56),(R Z1207 u56 56)⟩,⟨(R u12 Z2262 12),(R Z6362 u28 28),(R u12 Z2262 12),(R u12 Z2262 12)⟩,⟨Z3500,(R Z7188 u80 80),Z3500,Z3500⟩⟩,⟨⟨(R u12 Z551 12),(R Z4908 u84 84),(R u12 Z551 12),(R u12 Z551 12)⟩,⟨(R Z1577 u63 63),(R (R Z5524 u93 93) u109 109),(R Z1577 u63 63),(R Z1577 u63 63)⟩,⟨(R u121 Z2542 121),(R Z6747 u68 68),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3735,(R Z7404 u80 80),Z3735,Z3735⟩⟩,⟨⟨(R u12 Z765 12),(R (R Z5032 u109 109) u117 117),(R u12 Z765 12),(R u12 Z765 12)⟩,⟨(R Z1813 u107 107),(R Z5673 u107 107),(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨(R Z2848 u56 56),(R Z6849 u68 68),(R Z2848 u56 56),(R Z2848 u56 56)⟩,⟨(R Z4068 u93 93),Z7623,(R Z4068 u93 93),(R Z4068 u93 93)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4350,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z1098 u30 30),(R (R Z5167 u84 84) u109 109),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨(R Z2160 u58 58),(R Z5858 u117 117),(R Z2160 u58 58),(R Z2160 u58 58)⟩,⟨(R (R u127 (R Z3259 u125 125) 127) u128 128),Z7049,(R (R u127 (R Z3259 u125 125) 127) u128 128),(R (R u127 (R Z3259 u125 125) 127) u128 128)⟩⟩,⟨⟨(R u71 Z363 71),(R (R Z4535 u38 38) u102 102),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u121 Z1277 121),Z5298,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2316,Z6514,Z2316,Z2316⟩,⟨Z3548,Z7211,Z3548,Z3548⟩⟩,⟨⟨Z621,Z4931,Z621,Z621⟩,⟨Z1637,(R (R (R Z5551 u93 93) u107 107) u109 109),Z1637,Z1637⟩,⟨Z2613,(R (R Z6769 u28 28) u68 68),Z2613,Z2613⟩,⟨Z3782,(R Z7463 u80 80),Z3782,Z3782⟩⟩,⟨⟨(R u65 Z843 65),(R (R Z5064 u84 84) u107 107),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R Z1842 u52 52),(R Z5698 u117 117),(R Z1842 u52 52),(R Z1842 u52 52)⟩,⟨(R (R u120 Z2928 120) u128 128),(R Z6882 u68 68),(R (R u120 Z2928 120) u128 128),(R (R u120 Z2928 120) u128 128)⟩,⟨Z4095,(R Z7743 u28 28),Z4095,Z4095⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z4388 u93 93) u107 107),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1125,(R Z5213 u107 107),Z1125,Z1125⟩,⟨Z2188,(R Z6002 u68 68),Z2188,Z2188⟩,⟨Z3351,(R Z7074 u80 80),Z3351,Z3351⟩⟩,⟨⟨(R u65 Z428 65),Z4583,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1372,(R (R Z5454 u38 38) u102 102),Z1372,Z1372⟩,⟨Z2402,Z6674,Z2402,Z2402⟩,⟨Z3608,(R Z7254 u28 28),Z3608,Z3608⟩⟩,⟨⟨(R Z678 u30 30),(R Z4987 u117 117),(R Z678 u30 30),(R Z678 u30 30)⟩,⟨(R u65 Z1694 65),(R (R Z5598 u38 38) u102 102),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2651,(R Z6794 u68 68),Z2651,Z2651⟩,⟨Z3840,(R Z7512 u28 28),Z3840,Z3840⟩⟩,⟨⟨(R u26 Z882 26),(R Z5100 u84 84),(R u26 Z882 26),(R u26 Z882 26)⟩,⟨Z1977,(R (R (R Z5726 u38 38) u102 102) u109 109),Z1977,Z1977⟩,⟨(R u121 Z2956 121),Z6900,(R u121 Z2956 121),(R u121 Z2956 121)⟩,⟨(R (R (R Z4146 u38 38) u84 84) u102 102),Z7822,(R (R (R Z4146 u38 38) u84 84) u102 102),(R (R (R Z4146 u38 38) u84 84) u102 102)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4212 u38 38) u102 102),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z967 u84 84),(R Z5128 u84 84),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u71 Z2023 71),(R (R Z5764 u109 109) u117 117),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u121 Z3059 121),(R Z6934 u80 80),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u7 Z310 7),Z4446,(R u7 Z310 7),(R u7 Z310 7)⟩,⟨(R u71 Z1169 71),(R Z5249 u107 107),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2250,(R Z6194 u28 28),Z2250,Z2250⟩,⟨Z3445,(R Z7130 u28 28),Z3445,Z3445⟩⟩,⟨⟨(R u12 Z500 12),Z4654,(R u12 Z500 12),(R u12 Z500 12)⟩,⟨Z1461,Z5489,Z1461,Z1461⟩,⟨Z2491,(R (R Z6733 u68 68) u80 80),Z2491,Z2491⟩,⟨Z3703,Z7320,Z3703,Z3703⟩⟩,⟨⟨(R u7 Z719 7),(R Z5013 u109 109),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R Z1764 u102 102),(R Z5639 u117 117),(R Z1764 u102 102),(R Z1764 u102 102)⟩,⟨Z2741,(R Z6831 u68 68),Z2741,Z2741⟩,⟨Z3899,(R Z7589 u28 28),Z3899,Z3899⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4326 u38 38) u102 102),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1049,(R (R Z5148 u84 84) u107 107),Z1049,Z1049⟩,⟨(R u57 Z2097 57),(R (R Z5807 u107 107) u117 117),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u126 Z3204 126),Z7018,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u71 Z333 71),(R (R Z4515 u38 38) u102 102),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1222,Z5275,Z1222,Z1222⟩,⟨Z2285,Z6382,Z2285,Z2285⟩,⟨Z3509,(R (R Z7192 u28 28) u80 80),Z3509,Z3509⟩⟩,⟨⟨(R u12 Z559 12),(R (R Z4912 u84 84) u107 107),(R u12 Z559 12),(R u12 Z559 12)⟩,⟨(R u127 Z1589 127),(R Z5530 u93 93),(R u127 Z1589 127),(R u127 Z1589 127)⟩,⟨Z2579,(R Z6751 u68 68),Z2579,Z2579⟩,⟨Z3754,(R Z7416 u80 80),Z3754,Z3754⟩⟩,⟨⟨Z774,Z5040,Z774,Z774⟩,⟨(R Z1817 u107 107),(R Z5678 u107 107),(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R u127 (R u120 Z2859 120) 127),(R Z6858 u68 68),(R u127 (R u120 Z2859 120) 127),(R u127 (R u120 Z2859 120) 127)⟩,⟨(R (R Z4079 u38 38) u102 102),(R Z7645 u28 28),(R (R Z4079 u38 38) u102 102),(R (R Z4079 u38 38) u102 102)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4370 u93 93),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1105,(R Z5173 u84 84),Z1105,Z1105⟩,⟨Z2166,(R Z5959 u68 68),Z2166,Z2166⟩,⟨Z3317,Z7056,Z3317,Z3317⟩⟩,⟨⟨Z387,(R (R Z4546 u38 38) u102 102),Z387,Z387⟩,⟨(R (R (R u26 Z1312 26) u28 28) u58 58),(R Z5418 u93 93),(R (R (R u26 Z1312 26) u28 28) u58 58),(R (R (R u26 Z1312 26) u28 28) u58 58)⟩,⟨Z2321,(R Z6542 u28 28),Z2321,Z2321⟩,⟨Z3566,Z7220,Z3566,Z3566⟩⟩,⟨⟨(R Z646 u93 93),Z4964,(R Z646 u93 93),(R Z646 u93 93)⟩,⟨(R (R Z1656 u80 80) u128 128),(R (R Z5557 u93 93) u107 107),(R (R Z1656 u80 80) u128 128),(R (R Z1656 u80 80) u128 128)⟩,⟨(R Z2634 u52 52),(R (R Z6779 u68 68) u80 80),(R Z2634 u52 52),(R Z2634 u52 52)⟩,⟨Z3789,(R Z7469 u80 80),Z3789,Z3789⟩⟩,⟨⟨(R u65 Z851 65),(R Z5068 u84 84),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1849,(R (R Z5710 u38 38) u102 102),Z1849,Z1849⟩,⟨(R u57 Z2941 57),Z6887,(R u57 Z2941 57),(R u57 Z2941 57)⟩,⟨(R Z4108 u117 117),(R Z7750 u28 28),(R Z4108 u117 117),(R Z4108 u117 117)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4402 u93 93),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1129,(R Z5222 u93 93),Z1129,Z1129⟩,⟨Z2200,Z6030,Z2200,Z2200⟩,⟨Z3372,(R Z7079 u80 80),Z3372,Z3372⟩⟩,⟨⟨(R u26 Z446 26),(R Z4595 u107 107),(R u26 Z446 26),(R u26 Z446 26)⟩,⟨Z1376,(R (R Z5458 u38 38) u102 102),Z1376,Z1376⟩,⟨(R Z2425 u63 63),(R Z6714 u68 68),(R Z2425 u63 63),(R Z2425 u63 63)⟩,⟨Z3613,Z7268,Z3613,Z3613⟩⟩,⟨⟨Z686,(R Z4993 u107 107),Z686,Z686⟩,⟨(R u65 Z1701 65),(R (R (R Z5604 u38 38) u102 102) u117 117),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u120 (R u116 Z2693 116) 120),(R Z6799 u68 68),(R u120 (R u116 Z2693 116) 120),(R u120 (R u116 Z2693 116) 120)⟩,⟨Z3859,Z7518,Z3859,Z3859⟩⟩,⟨⟨Z909,(R (R Z5105 u84 84) u93 93),Z909,Z909⟩,⟨(R u7 Z1987 7),(R (R Z5732 u38 38) u102 102),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u121 Z2963 121),Z6905,(R u121 Z2963 121),(R u121 Z2963 121)⟩,⟨(R Z4151 u84 84),Z7837,(R Z4151 u84 84),(R Z4151 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4219 u107 107),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z973,(R Z5132 u84 84),Z973,Z973⟩,⟨Z2061,Z5777,Z2061,Z2061⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),(R Z6939 u80 80),(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u71 Z320 71),(R (R Z4470 u38 38) u102 102),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u71 Z1175 71),Z5253,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2254,Z6231,Z2254,Z2254⟩,⟨Z3452,Z7148,Z3452,Z3452⟩⟩,⟨⟨(R Z540 u76 76),Z4686,(R Z540 u76 76),(R Z540 u76 76)⟩,⟨(R u126 Z1541 126),(R Z5504 u117 117),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R (R Z2505 u80 80) u128 128),(R (R Z6738 u28 28) u68 68),(R (R Z2505 u80 80) u128 128),(R (R Z2505 u80 80) u128 128)⟩,⟨Z3712,Z7336,Z3712,Z3712⟩⟩,⟨⟨(R u7 Z725 7),Z5019,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1771,(R (R (R Z5655 u38 38) u102 102) u109 109),Z1771,Z1771⟩,⟨(R u62 Z2781 62),(R Z6838 u68 68),(R u62 Z2781 62),(R u62 Z2781 62)⟩,⟨(R Z3942 u109 109),(R Z7593 u28 28),(R Z3942 u109 109),(R Z3942 u109 109)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4334 u107 107),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R (R Z1074 u93 93) u117 117),(R Z5155 u84 84),(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,⟨(R u121 Z2119 121),(R Z5823 u109 109),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u126 Z3208 126),Z7039,(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R u7 Z337 7),(R (R (R Z4522 u38 38) u102 102) u109 109),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R Z1229 u84 84),(R Z5280 u107 107),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R (R Z2292 u76 76) u107 107),(R Z6410 u28 28),(R (R Z2292 u76 76) u107 107),(R (R Z2292 u76 76) u107 107)⟩,⟨Z3524,(R Z7196 u80 80),Z3524,Z3524⟩⟩,⟨⟨(R (R u12 Z570 12) u28 28),(R Z4916 u84 84),(R (R u12 Z570 12) u28 28),(R (R u12 Z570 12) u28 28)⟩,⟨Z1606,(R (R (R Z5535 u38 38) u93 93) u102 102),Z1606,Z1606⟩,⟨(R Z2585 u58 58),(R Z6756 u68 68),(R Z2585 u58 58),(R Z2585 u58 58)⟩,⟨Z3759,(R Z7437 u80 80),Z3759,Z3759⟩⟩,⟨⟨Z782,(R Z5047 u117 117),Z782,Z782⟩,⟨Z1822,(R (R Z5683 u109 109) u117 117),Z1822,Z1822⟩,⟨(R u120 (R u116 Z2905 116) 120),(R Z6864 u68 68),(R u120 (R u116 Z2905 116) 120),(R u120 (R u116 Z2905 116) 120)⟩,⟨Z4084,(R Z7693 u28 28),Z4084,Z4084⟩⟩⟩,⟨⟨⟨(R u12 Z158 12),(R Z4376 u93 93),(R u12 Z158 12),(R u12 Z158 12)⟩,⟨Z1112,(R Z5181 u84 84),Z1112,Z1112⟩,⟨Z2173,(R (R Z5970 u68 68) u80 80),Z2173,Z2173⟩,⟨Z3323,Z7061,Z3323,Z3323⟩⟩,⟨⟨(R u1 Z401 1),(R Z4555 u107 107),(R u1 Z401 1),(R u1 Z401 1)⟩,⟨Z1355,(R Z5429 u93 93),Z1355,Z1355⟩,⟨(R u62 Z2358 62),(R Z6566 u28 28),(R u62 Z2358 62),(R u62 Z2358 62)⟩,⟨Z3572,(R Z7228 u28 28),Z3572,Z3572⟩⟩,⟨⟨Z653,(R Z4973 u93 93),Z653,Z653⟩,⟨(R u1 Z1663 1),(R Z5572 u93 93),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u116 Z2640 116),(R (R Z6784 u68 68) u80 80),(R u116 Z2640 116),(R u116 Z2640 116)⟩,⟨Z3806,(R Z7483 u80 80),Z3806,Z3806⟩⟩,⟨⟨Z859,(R Z5089 u84 84),Z859,Z859⟩,⟨(R u116 Z1858 116),(R (R Z5715 u38 38) u102 102),(R u116 Z1858 116),(R u116 Z1858 116)⟩,⟨(R u57 Z2945 57),(R Z6891 u28 28),(R u57 Z2945 57),(R u57 Z2945 57)⟩,⟨(R Z4123 u84 84),(R Z7759 u28 28),(R Z4123 u84 84),(R Z4123 u84 84)⟩⟩⟩,⟨⟨⟨Z268,(R Z4414 u93 93),Z268,Z268⟩,⟨(R u7 Z1139 7),(R Z5229 u93 93),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2210,(R Z6062 u28 28),Z2210,Z2210⟩,⟨Z3382,Z7088,Z3382,Z3382⟩⟩,⟨⟨(R u26 Z459 26),(R Z4614 u107 107),(R u26 Z459 26),(R u26 Z459 26)⟩,⟨Z1389,(R Z5465 u109 109),Z1389,Z1389⟩,⟨Z2454,(R Z6718 u68 68),Z2454,Z2454⟩,⟨Z3619,Z7274,Z3619,Z3619⟩⟩,⟨⟨(R Z699 u80 80),Z4997,(R Z699 u80 80),(R Z699 u80 80)⟩,⟨Z1712,Z5611,Z1712,Z1712⟩,⟨(R u120 (R u116 Z2698 116) 120),(R Z6807 u68 68),(R u120 (R u116 Z2698 116) 120),(R u120 (R u116 Z2698 116) 120)⟩,⟨Z3863,(R Z7528 u28 28),Z3863,Z3863⟩⟩,⟨⟨(R (R Z914 u84 84) u90 90),(R (R Z5110 u84 84) u93 93),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R u7 Z1995 7),(R (R Z5738 u38 38) u102 102),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6913,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩,(R Z4162 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4226,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R (R Z994 u28 28) u52 52),(R (R (R Z5138 u38 38) u84 84) u102 102),(R (R Z994 u28 28) u52 52),(R (R Z994 u28 28) u52 52)⟩,⟨Z2074,(R (R Z5790 u107 107) u109 109),Z2074,Z2074⟩,⟨(R Z3120 u128 128),(R Z6961 u28 28),(R Z3120 u128 128),(R Z3120 u128 128)⟩⟩,⟨⟨(R u71 Z325 71),(R Z4478 u107 107),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1194,(R (R (R Z5259 u38 38) u102 102) u107 107),Z1194,Z1194⟩,⟨(R u12 Z2258 12),(R Z6334 u80 80),(R u12 Z2258 12),(R u12 Z2258 12)⟩,⟨Z3472,(R Z7173 u80 80),Z3472,Z3472⟩⟩,⟨⟨(R Z545 u107 107),(R Z4713 u117 117),(R Z545 u107 107),(R Z545 u107 107)⟩,⟨Z1553,(R (R Z5513 u93 93) u109 109),Z1553,Z1553⟩,⟨(R u57 Z2512 57),(R Z6742 u68 68),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3718,Z7379,Z3718,Z3718⟩⟩,⟨⟨(R u71 Z748 71),(R Z5027 u107 107),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1787,(R (R Z5661 u38 38) u102 102),Z1787,Z1787⟩,⟨(R u126 Z2816 126),(R (R Z6843 u28 28) u68 68),(R u126 Z2816 126),(R u126 Z2816 126)⟩,⟨Z4056,Z7607,Z4056,Z4056⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4340 u109 109),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1079,(R (R (R Z5161 u84 84) u107 107) u117 117),Z1079,Z1079⟩,⟨Z2145,(R (R Z5833 u109 109) u117 117),Z2145,Z2145⟩,⟨(R u127 Z3255 127),(R Z7043 u28 28),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u7 Z341 7),(R (R Z4528 u38 38) u102 102),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u57 (R u26 Z1244 26) 57),(R Z5287 u109 109),(R u57 (R u26 Z1244 26) 57),(R u57 (R u26 Z1244 26) 57)⟩,⟨Z2302,Z6438,Z2302,Z2302⟩,⟨Z3531,Z7202,Z3531,Z3531⟩⟩,⟨⟨Z605,(R (R Z4926 u38 38) u102 102),Z605,Z605⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z5540 u38 38) u93 93) u102 102),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R u116 Z2598 116),(R Z6761 u68 68),(R u116 Z2598 116),(R u116 Z2598 116)⟩,⟨Z3775,(R (R Z7448 u28 28) u80 80),Z3775,Z3775⟩⟩,⟨⟨(R u1 Z823 1),(R Z5060 u84 84),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1829,(R Z5689 u117 117),Z1829,Z1829⟩,⟨(R u120 (R u116 Z2916 116) 120),(R Z6874 u68 68),(R u120 (R u116 Z2916 116) 120),(R u120 (R u116 Z2916 116) 120)⟩,⟨(R Z4090 u109 109),Z7713,(R Z4090 u109 109),(R Z4090 u109 109)⟩⟩⟩,⟨⟨⟨Z194,(R Z4383 u93 93),Z194,Z194⟩,⟨Z1119,Z5209,Z1119,Z1119⟩,⟨Z2183,(R Z5986 u68 68),Z2183,Z2183⟩,⟨Z3328,(R Z7070 u80 80),Z3328,Z3328⟩⟩,⟨⟨(R u65 Z421 65),(R Z4560 u109 109),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R Z1363 u28 28),(R Z5446 u109 109),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u126 Z2386 126),Z6634,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3591,(R Z7249 u28 28),Z3591,Z3591⟩⟩,⟨⟨(R Z673 u30 30),Z4981,(R Z673 u30 30),(R Z673 u30 30)⟩,⟨(R u1 Z1674 1),(R Z5589 u107 107),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R u116 Z2645 116),(R (R Z6788 u68 68) u80 80),(R u116 Z2645 116),(R u116 Z2645 116)⟩,⟨Z3825,Z7497,Z3825,Z3825⟩⟩,⟨⟨(R u26 Z875 26),(R (R Z5093 u84 84) u107 107),(R u26 Z875 26),(R u26 Z875 26)⟩,⟨Z1897,(R (R (R Z5720 u38 38) u102 102) u107 107),Z1897,Z1897⟩,⟨(R u121 Z2949 121),Z6895,(R u121 Z2949 121),(R u121 Z2949 121)⟩,⟨(R Z4137 u84 84),Z7808,(R Z4137 u84 84),(R Z4137 u84 84)⟩⟩⟩,⟨⟨⟨Z290,Z4430,Z290,Z290⟩,⟨(R u7 Z1146 7),Z5235,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2242,(R Z6110 u80 80),Z2242,Z2242⟩,⟨Z3388,Z7092,Z3388,Z3388⟩⟩,⟨⟨(R Z488 u76 76),(R Z4624 u109 109),(R Z488 u76 76),(R Z488 u76 76)⟩,⟨Z1393,(R Z5474 u107 107),Z1393,Z1393⟩,⟨Z2472,(R Z6723 u68 68),Z2472,Z2472⟩,⟨Z3651,(R Z7293 u80 80),Z3651,Z3651⟩⟩,⟨⟨Z703,(R (R (R Z5003 u38 38) u102 102) u107 107),Z703,Z703⟩,⟨Z1746,(R Z5618 u107 107),Z1746,Z1746⟩,⟨(R u116 Z2706 116),(R Z6813 u68 68),(R u116 Z2706 116),(R u116 Z2706 116)⟩,⟨Z3873,Z7548,Z3873,Z3873⟩⟩,⟨⟨Z935,(R Z5117 u84 84),Z935,Z935⟩,⟨(R u71 Z2010 71),(R (R Z5745 u38 38) u102 102),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u57 Z3022 57),(R Z6922 u28 28),(R u57 Z3022 57),(R u57 Z3022 57)⟩,(R Z4170 u84 84)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p24838 ok24838)
