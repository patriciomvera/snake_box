import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1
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
private def s31833 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3539307) (lf 90117) (lf 90117)) (node (lf 7046766631) (lf 1032298) (lf 7046766631) (lf 7046766631)) (node (lf 8707854107422429315212) (lf 1117004865827602490) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 909421) (lf 1103509464806129726) (lf 909421) (lf 909421))) (node (node (lf 1155211) (lf 864776894657298443) (lf 1155211) (lf 1155211)) (node (lf 3959857203) (lf 9150566931048665137180) (lf 3959857203) (lf 3959857203)) (node (lf 9003002018649834406084) (lf 1117004865827799116) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 9445854497302812360920) (lf 7674728314962298044424) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 7748434236364146507923) (lf 119853881704459) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 106115691372719) (lf 1117009263874179112) (lf 106115691372719) (lf 106115691372719)) (node (lf 69825364451407) (lf 1103463281961631756) (lf 69825364451407) (lf 69825364451407)) (node (lf 3162383) (lf 7969741118750436147220) (lf 3162383) (lf 3162383))) (node (node (lf 14966579351) (lf 15033172020) (lf 14966579351) (lf 14966579351)) (node (lf 57730333810761) (lf 1117012562409111604) (lf 57730333810761) (lf 57730333810761)) (node (lf 8121032807) (lf 137999849668640) (lf 8121032807) (lf 8121032807)) (node (lf 3277119) (lf 828755801064947750) (lf 3277119) (lf 3277119)))) (node (node (node (lf 1204363) (lf 3539321) (lf 1204363) (lf 1204363)) (node (lf 95669055742090) (lf 774704904928591900) (lf 95669055742090) (lf 95669055742090)) (node (lf 1827023) (lf 126450951569466) (lf 1827023) (lf 1827023)) (node (lf 1007715) (lf 1103503968455868496) (lf 1007715) (lf 1007715))) (node (node (lf 7526974222789667537028) (lf 112155286634507) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 65425170161703) (lf 94564711235624) (lf 65425170161703) (lf 65425170161703)) (node (lf 53332287332425) (lf 123152416669792) (lf 53332287332425) (lf 53332287332425)) (node (lf 2105589) (lf 7674512144379207122956) (lf 2105589) (lf 2105589))) (node (node (lf 1237015) (lf 126453166358630) (lf 1237015) (lf 1237015)) (node (lf 140750441906360) (lf 136347495776296) (lf 140750441906360) (lf 140750441906360)) (node (lf 1585320401457315872) (lf 1130525561656688652) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 3162395) (lf 972859988789952534) (lf 3162395) (lf 3162395))) (node (node (lf 3422871587) (lf 14227767354) (lf 3422871587) (lf 3422871587)) (node (lf 119311039013061) (lf 954863182198292534) (lf 119311039013061) (lf 119311039013061)) (node (lf 136355080093896) (lf 1130496975964553252) (lf 136355080093896) (lf 136355080093896)) (node (lf 3195211) (lf 1071961177267748926) (lf 3195211) (lf 3195211)))) (node (node (node (lf 4630683653) (lf 3539327) (lf 4630683653) (lf 4630683653)) (node (lf 1062952877763674252) (lf 9150404801462079504412) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 123709085556881) (lf 9150539929242110165056) (lf 123709085556881) (lf 123709085556881)) (node (lf 2056403) (lf 5460866824533992112136) (lf 2056403) (lf 2056403))) (node (node (lf 1433759) (lf 123151745187851) (lf 1433759) (lf 1433759)) (node (lf 9076653869361651826838) (lf 109955995090984) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1117015867454554312) (lf 137999716098084) (lf 1117015867454554312) (lf 1117015867454554312)) (node (lf 14093884496544902529086) (lf 828753600296828940) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 10404369013426366930954) (lf 126454307012636) (lf 10404369013426366930954) (lf 10404369013426366930954)) (node (lf 55530505150531) (lf 94566456524844) (lf 55530505150531) (lf 55530505150531)) (node (lf 6778806339) (lf 1103509461987557396) (lf 6778806339) (lf 6778806339)) (node (lf 3227943) (lf 7969903251635556663322) (lf 3227943) (lf 3227943))) (node (node (lf 29140078370853) (lf 12885934144) (lf 29140078370853) (lf 29140078370853)) (node (lf 99740291233317385855918090) (lf 900819989488533558) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 109412288176133265261412394) (lf 1130507971215212582) (lf 109412288176133265261412394) (lf 109412288176133265261412394)) (node (lf 3178841) (lf 8781695128555888640080) (lf 3178841) (lf 3178841)))) (node (node (node (lf 9740061023700435124228) (lf 14228217940) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 16040452267) (lf 864776897073512476) (lf 16040452267) (lf 16040452267)) (node (lf 1794259) (lf 1116998268758081600) (lf 1794259) (lf 1794259)) (node (lf 8121147447) (lf 828752500516749320) (lf 8121147447) (lf 8121147447))) (node (node (lf 14026940557) (lf 136348770959418) (lf 14026940557) (lf 14026940557)) (node (lf 11585104749883086422042) (lf 1116998268757737512) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 9224371956933029675162) (lf 1103473177297993736) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3416479) (lf 101165002129428) (lf 3416479) (lf 3416479))) (node (node (lf 1279038238836817932) (lf 868392) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 954873085387358340) (lf 918839882200645684) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 108203214782563847118798886) (lf 1130534358420930582) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3391797) (lf 972888576092618784) (lf 3391797) (lf 3391797))) (node (node (lf 56628540137507) (lf 136353669906516) (lf 56628540137507) (lf 56628540137507)) (node (lf 12249124497688531386436) (lf 918839882200645690) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 8523735147) (lf 1130534359763107882) (lf 8523735147) (lf 8523735147)) (lf 3490145)))) (node (node (node (node (lf 155655) (lf 3457393) (lf 155655) (lf 155655)) (node (lf 57727112224777) (lf 864776894657396764) (lf 57727112224777) (lf 57727112224777)) (node (lf 6376005711) (lf 1035944469373550650) (lf 6376005711) (lf 6376005711)) (node (lf 893033) (lf 1103496271069052996) (lf 893033) (lf 893033))) (node (node (lf 1155085) (lf 1008892084880637959) (lf 1155085) (lf 1155085)) (node (lf 3959840803) (lf 1008892085552283676) (lf 3959840803) (lf 3959840803)) (node (lf 9003002018649834291348) (lf 1008922871475208276) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 2056315) (lf 8560226073697495678984) (lf 2056315) (lf 2056315))) (node (node (lf 46732801187861) (lf 123154631262304) (lf 46732801187861) (lf 46732801187861)) (node (lf 105565935550622) (lf 119855223881768) (lf 105565935550622) (lf 105565935550622)) (node (lf 15101321435) (lf 1130488178260787212) (lf 15101321435) (lf 15101321435)) (node (lf 3293455) (lf 882806691967041556) (lf 3293455) (lf 3293455))) (node (node (lf 53328528777233) (lf 16643981364) (lf 53328528777233) (lf 53328528777233)) (node (lf 12101532530700077006856) (lf 123152416636980) (lf 12101532530700077006856) (lf 12101532530700077006856)) (node (lf 57731273269289) (lf 138001460477984) (lf 57731273269289) (lf 57731273269289)) (node (lf 3440961) (lf 936849888703545382) (lf 3440961) (lf 3440961)))) (node (node (node (lf 1597587) (lf 3391869) (lf 1597587) (lf 1597587)) (node (lf 3020251173) (lf 918820090991247388) (lf 3020251173) (lf 3020251173)) (node (lf 5436465225) (lf 8265042170506912530496) (lf 5436465225) (lf 5436465225)) (node (lf 811059) (lf 1130531063778312272) (lf 811059) (lf 811059))) (node (node (lf 385041) (lf 94561892663307) (lf 385041) (lf 385041)) (node (lf 105015777091763) (lf 94566456066088) (lf 105015777091763) (lf 105015777091763)) (node (lf 1549291054346960968) (lf 1117015861346893920) (lf 1549291054346960968) (lf 1549291054346960968)) (node (lf 2007277) (lf 8781316788803793485836) (lf 2007277) (lf 2007277))) (node (node (lf 1252030384766599174) (lf 10469310492) (lf 1252030384766599174) (lf 1252030384766599174)) (node (lf 6644392003) (lf 819749696892747820) (lf 6644392003) (lf 6644392003)) (node (lf 141302345490641) (lf 1130488178797658132) (lf 141302345490641) (lf 141302345490641)) (node (lf 3375389) (lf 1044936278686892054) (lf 3375389) (lf 3375389))) (node (node (lf 11208532131) (lf 15435874362) (lf 11208532131) (lf 11208532131)) (node (lf 128106595131529) (lf 1035927976698921014) (lf 128106595131529) (lf 128106595131529)) (node (lf 136355080093896) (lf 1130514568150859812) (lf 136355080093896) (lf 136355080093896)) (node (lf 3457357) (lf 936859785516154954) (lf 3457357) (lf 3457357)))) (node (node (node (lf 11074084997) (lf 327691) (lf 11074084997) (lf 11074084997)) (node (lf 385067) (lf 954848888547131420) (lf 385067) (lf 385067)) (node (lf 941365585509941392) (lf 8486484164185122619456) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 1728691) (lf 6051198663690790535176) (lf 1728691) (lf 1728691))) (node (node (lf 1187857) (lf 8456142859) (lf 1187857) (lf 1187857)) (node (lf 136352328261814) (lf 6711361576) (lf 136352328261814) (lf 136352328261814)) (node (lf 52232909840411) (lf 138001460928574) (lf 52232909840411) (lf 52232909840411)) (node (lf 17249018049) (lf 909828289194442764) (lf 17249018049) (lf 17249018049))) (node (node (lf 711654513434574986) (lf 11543085096) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 55531042086981) (lf 900819985864507444) (lf 55531042086981) (lf 55531042086981)) (node (lf 126459072495778) (lf 1130488178931875862) (lf 126459072495778) (lf 126459072495778)) (node (lf 3195179) (lf 101166075904032) (lf 3195179) (lf 3195179))) (node (node (lf 55528894275589) (lf 13422592072) (lf 55528894275589) (lf 55528894275589)) (node (lf 8043708269824413548682) (lf 9150539923744552026166) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 7315742821) (lf 1130517866820010022) (lf 7315742821) (lf 7315742821)) (lf 3359067))) (node (node (node (lf 9740205152083120300038) (lf 819211) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 1071961176664260774) (lf 864776898818342940) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 14698569875) (lf 9150566955237920948296) (lf 14698569875) (lf 14698569875)) (node (lf 2040055) (lf 828753600028393480) (lf 2040055) (lf 2040055))) (node (node (lf 1543675923) (lf 105561572507659) (lf 1543675923) (lf 1543675923)) (node (lf 1564735) (lf 109957874253864) (lf 1564735) (lf 1564735)) (node (lf 14832853205) (lf 138001058430984) (lf 14832853205) (lf 14832853205)) (node (lf 3383707) (lf 972858889278324756) (lf 3383707) (lf 3383707))) (node (node (lf 103914386137229) (lf 11543199788) (lf 103914386137229) (lf 103914386137229)) (node (lf 1695945) (lf 1035933474257109044) (lf 1695945) (lf 1695945)) (node (lf 16577798375) (lf 1130496975293464602) (lf 16577798375) (lf 16577798375)) (node (lf 3522869) (lf 1044957166320730144) (lf 3522869) (lf 3522869))) (node (node (lf 88859811120685952419553286) (lf 126458467762266) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 12249124497688531337228) (lf 105559827677242) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 7449927759) (lf 134703329247300) (lf 7449927759) (lf 7449927759)) (lf 3391845)))) (node (node (node (node (lf 286739) (lf 3424627) (lf 286739) (lf 286739)) (node (lf 58827831894059) (lf 85768618180636) (lf 58827831894059) (lf 58827831894059)) (node (lf 7449862223) (lf 119853881704506) (lf 7449862223) (lf 7449862223)) (node (lf 974965) (lf 1130534361507938372) (lf 974965) (lf 974965))) (node (node (lf 81000834017446539126980612) (lf 85770362912779) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 1387172460461703204) (lf 1035913684658733084) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 2023641) (lf 116555346903124) (lf 2023641) (lf 2023641)) (node (lf 1007675) (lf 666609712812425228) (lf 1007675) (lf 1007675))) (node (node (lf 117108525670547) (lf 123153758814219) (lf 117108525670547) (lf 117108525670547)) (node (lf 1581121) (lf 123153758814248) (lf 1581121) (lf 1581121)) (node (lf 14967070879) (lf 1103473177566429196) (lf 14967070879) (lf 14967070879)) (node (lf 3277077) (lf 1071957876316946452) (lf 3277077) (lf 3277077))) (node (node (lf 1297089471455658000) (lf 116560447045686) (lf 1297089471455658000) (lf 1297089471455658000)) (node (lf 15638012101) (lf 136347495727156) (lf 15638012101) (lf 15638012101)) (node (lf 66527500738633) (lf 134704670638112) (lf 66527500738633) (lf 66527500738633)) (node (lf 3178821) (lf 1071957877524906022) (lf 3178821) (lf 3178821)))) (node (node (node (lf 872488965) (lf 3506557) (lf 872488965) (lf 872488965)) (node (lf 11068532857727317475340) (lf 1035913683047710748) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 6510223437) (lf 8265060184905422045248) (lf 6510223437) (lf 6510223437)) (node (lf 2056437) (lf 1103509466550960216) (lf 2056437) (lf 2056437))) (node (node (lf 9961593105863934033926) (lf 94564711235595) (lf 9961593105863934033926) (lf 9961593105863934033926)) (node (lf 105015777091735) (lf 123151745187880) (lf 105015777091735) (lf 105015777091735)) (node (lf 16711885013) (lf 136347898544228) (lf 16711885013) (lf 16711885013)) (node (lf 1941693) (lf 7674539165976971395084) (lf 1941693) (lf 1941693))) (node (node (lf 100066162565266) (lf 10469457948) (lf 100066162565266) (lf 100066162565266)) (node (lf 15235326147) (lf 8043645201829859950636) (lf 15235326147) (lf 15235326147)) (node (lf 1013431976714764496) (lf 1130494775867523092) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 3522845) (lf 936833390257373210) (lf 3522845) (lf 3522845))) (node (node (lf 11476983971) (lf 109964048269376) (lf 11476983971) (lf 11476983971)) (node (lf 128107668906121) (lf 7822284278442500816950) (lf 128107668906121) (lf 128107668906121)) (node (lf 61030211084331) (lf 1130525563267301412) (lf 61030211084331) (lf 61030211084331)) (node (lf 3244369) (lf 1071971072872398928) (lf 3244369) (lf 3244369)))) (node (node (node (lf 13221601413) (lf 425991) (lf 13221601413) (lf 13221601413)) (node (lf 3154468903) (lf 85769020981276) (lf 3154468903) (lf 3154468903)) (node (lf 1728595) (lf 1008911876358930496) (lf 1728595) (lf 1728595)) (node (lf 958565) (lf 7674512142180183867400) (lf 958565) (lf 958565))) (node (node (lf 5435957261) (lf 112155286781963) (lf 5435957261) (lf 5435957261)) (node (lf 16644571321) (lf 900825483422728232) (lf 16644571321) (lf 16644571321)) (node (lf 12765696389844702937114) (lf 1130480481410842632) (lf 12765696389844702937114) (lf 12765696389844702937114)) (node (lf 3187075) (lf 8781623033578455236620) (lf 3187075) (lf 3187075))) (node (node (lf 981871590588432522) (lf 12885426216) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 117111478853827) (lf 100064014286900) (lf 117111478853827) (lf 117111478853827)) (node (lf 107598678076773038304280612) (lf 1130496975025029142) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3440941) (lf 972868784883023904) (lf 3440941) (lf 3440941))) (node (node (lf 11544076450) (lf 123158993305676) (lf 11544076450) (lf 11544076450)) (node (lf 1679437) (lf 1008906380545622070) (lf 1679437) (lf 1679437)) (node (lf 893005) (lf 1130534359494672422) (lf 893005) (lf 893005)) (lf 3490139))) (node (node (node (lf 13422895236) (lf 1032203) (lf 13422895236) (lf 13422895236)) (node (lf 4362444841) (lf 918820094346887196) (lf 4362444841) (lf 4362444841)) (node (lf 12544308436063486623812) (lf 1035937872572366920) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 2023607) (lf 8191102041038283653128) (lf 2023607) (lf 2023607))) (node (node (lf 10403094675) (lf 1035940073810214988) (lf 10403094675) (lf 10403094675)) (node (lf 69823350956087) (lf 954875276826345512) (lf 69823350956087) (lf 69823350956087)) (node (lf 15101305037) (lf 1103496267042521096) (lf 15101305037) (lf 15101305037)) (node (lf 3260681) (lf 828752501322055700) (lf 3260681) (lf 3260681))) (node (node (lf 990895282651873428) (lf 136350985551916) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 126457663258818) (lf 1117002666804314164) (lf 126457663258818) (lf 126457663258818)) (node (lf 16577847527) (lf 1130514567479771162) (lf 16577847527) (lf 16577847527)) (node (lf 3522871) (lf 828755800930730020) (lf 3522871) (lf 3522871))) (node (node (lf 126455515504802) (lf 15033204832) (lf 126455515504802) (lf 126455515504802)) (node (lf 121510062301381) (lf 105561572507706) (lf 121510062301381) (lf 121510062301381)) (node (lf 61030076833871) (lf 134705745166440) (lf 61030076833871) (lf 61030076833871)) (lf 3359079)))) (node (node (node (node (lf 1138821) (lf 3424633) (lf 1138821) (lf 1138821)) (node (lf 90068884532267570048622602) (lf 7084324429206577840156) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 16040730831) (lf 1117015860944044090) (lf 16040730831) (lf 16040730831)) (node (lf 1007735) (lf 1103509465611436106) (lf 1007735) (lf 1007735))) (node (node (lf 95118293049477) (lf 3489988619) (lf 95118293049477) (lf 95118293049477)) (node (lf 1499191) (lf 94561892663336) (lf 1499191) (lf 1499191)) (node (lf 2023647) (lf 119853881786458) (lf 2023647) (lf 2023647)) (node (lf 2105595) (lf 828743704692031500) (lf 2105595) (lf 2105595))) (node (node (lf 116558702747794) (lf 136348770959460) (lf 116558702747794) (lf 116558702747794)) (node (lf 141300197744825) (lf 8456536104) (lf 141300197744825) (lf 141300197744825)) (node (lf 53332690018337) (lf 1130507969470382092) (lf 53332690018337) (lf 53332690018337)) (node (lf 3227927) (lf 7969930269934786052116) (lf 3227927) (lf 3227927))) (node (node (lf 2617548835) (lf 12214845494) (lf 2617548835) (lf 2617548835)) (node (lf 14027399305) (lf 8456585268) (lf 14027399305) (lf 14027399305)) (node (lf 8121032745) (lf 127551604064288) (lf 8121032745) (lf 8121032745)) (node (lf 3342661) (lf 8560226090190170095654) (lf 3342661) (lf 3342661)))) (node (node (node (lf 1409392645) (lf 3408255) (lf 1409392645) (lf 1409392645)) (node (lf 130303739076749) (lf 7527091322972686172188) (lf 130303739076749) (lf 130303739076749)) (node (lf 123709085573325) (lf 8265096213702441074752) (lf 123709085573325) (lf 123709085573325)) (node (lf 2056439) (lf 1130531064717836382) (lf 2056439) (lf 2056439))) (node (node (lf 1695889) (lf 109955995041803) (lf 1695889) (lf 1695889)) (node (lf 7010591510958326464662) (lf 100059450884136) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 123709622493385) (lf 137997837049864) (lf 123709622493385) (lf 123709622493385)) (node (lf 69826975227967) (lf 936825693675978764) (lf 69826975227967) (lf 69826975227967))) (node (node (lf 50031738724379) (lf 116558702215196) (lf 50031738724379) (lf 50031738724379)) (node (lf 14161633475) (lf 864785694911365164) (lf 14161633475) (lf 14161633475)) (node (lf 1153045214430691536) (lf 1103489670777962516) (lf 1153045214430691536) (lf 1153045214430691536)) (node (lf 3277089) (lf 828753601236353050) (lf 3277089) (lf 3277089))) (node (node (lf 15235113123) (lf 12885721152) (lf 15235113123) (lf 15235113123)) (node (lf 58829979639883) (lf 8486367065097252634678) (lf 58829979639883) (lf 58829979639883)) (node (lf 61030076604459) (lf 1103475378334548006) (lf 61030076604459) (lf 61030076604459)) (node (lf 3391829) (lf 8560262135479863541828) (lf 3391829) (lf 3391829)))) (node (node (node (lf 73735) (lf 12885426183) (lf 73735) (lf 73735)) (node (lf 7449468967) (lf 7527136358968959959068) (lf 7449468967) (lf 7449468967)) (node (lf 1745107) (lf 105560230625344) (lf 1745107) (lf 1745107)) (node (lf 2007253) (lf 747672307484590088) (lf 2007253) (lf 2007253))) (node (node (lf 270353) (lf 9328951354) (lf 270353) (lf 270353)) (node (lf 32439015923739) (lf 1008911876090232872) (lf 32439015923739) (lf 32439015923739)) (node (lf 121510733373595) (lf 1130488177992351752) (lf 121510733373595) (lf 121510733373595)) (node (lf 3260675) (lf 828747003763834900) (lf 3260675) (lf 3260675))) (node (node (lf 15944730714125) (lf 14630469672) (lf 15944730714125) (lf 15944730714125)) (node (lf 117111747289221) (lf 6711361588) (lf 117111747289221) (lf 117111747289221)) (node (lf 61029942616103) (lf 1130517865746268182) (lf 61029942616103) (lf 61029942616103)) (node (lf 3244337) (lf 118759604551712) (lf 3244337) (lf 3244337))) (node (node (lf 11544076420) (lf 123159530176596) (lf 11544076420) (lf 11544076420)) (node (lf 59928551710733) (lf 1035927978309894198) (lf 59928551710733) (lf 59928551710733)) (node (lf 7315497005) (lf 1130517867088445482) (lf 7315497005) (lf 7315497005)) (lf 3277151))) (node (node (node (lf 106507) (lf 819740897712504839) (lf 106507) (lf 106507)) (node (lf 532521) (lf 9150539909450900865052) (lf 532521) (lf 532521)) (node (lf 121510599237829) (lf 109959619362888) (lf 121510599237829) (lf 121510599237829)) (node (lf 1693419988264583256) (lf 909828288926007304) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 12013723795) (lf 116556688949259) (lf 12013723795) (lf 12013723795)) (node (lf 11732417495893935570990) (lf 981901273039798312) (lf 11732417495893935570990) (lf 11732417495893935570990)) (node (lf 14832738461) (lf 1130531058946473992) (lf 14832738461) (lf 14832738461)) (node (lf 3195149) (lf 8560027921910960783380) (lf 3195149) (lf 3195149))) (node (node (lf 10671579287) (lf 13422362676) (lf 10671579287) (lf 10671579287)) (node (lf 44535120437257) (lf 1008922871206674484) (lf 44535120437257) (lf 44535120437257)) (node (lf 1908841) (lf 1103509462390210586) (lf 1908841) (lf 1908841)) (node (lf 3473723) (lf 8560199067492894195748) (lf 3473723) (lf 3473723))) (node (node (lf 2751782949) (lf 15435874404) (lf 2751782949) (lf 2751782949)) (node (lf 130306155323533) (lf 109957874253882) (lf 130306155323533) (lf 130306155323533)) (node (lf 131407076245678) (lf 1130514569895690302) (lf 131407076245678) (lf 131407076245678)) (lf 3391851))))) (node (node (node (node (node (lf 155653) (lf 3285391) (lf 155653) (lf 155653)) (node (lf 57727112241161) (lf 16644030584) (lf 57727112241161) (lf 57727112241161)) (node (lf 8707854109071898083468) (lf 112158642372666) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 7449944145) (lf 1130531062570352702) (lf 7449944145) (lf 7449944145))) (node (node (lf 1269899) (lf 918820090991050763) (lf 1269899) (lf 1269899)) (node (lf 3557187619) (lf 981870489130188828) (lf 3557187619) (lf 3557187619)) (node (lf 9003002018649834406036) (lf 112158642569292) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 9445854497302812360888) (lf 7969876220142187741192) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 1220629) (lf 119856096428122) (lf 1220629) (lf 1220629)) (node (lf 106115691372703) (lf 116556688949288) (lf 106115691372703) (lf 106115691372703)) (node (lf 1576312652513886286) (lf 666609718919331852) (lf 1576312652513886286) (lf 1576312652513886286)) (node (lf 3211535) (lf 828755799856988180) (lf 3211535) (lf 3211535))) (node (node (lf 14966841503) (lf 819252) (lf 14966841503) (lf 14966841503)) (node (lf 48933703852041) (lf 119855223881780) (lf 48933703852041) (lf 48933703852041)) (node (lf 7047274569) (lf 138000118136864) (lf 7047274569) (lf 7047274569)) (node (lf 3350935) (lf 855785095410728998) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1335435) (lf 3187075) (lf 1335435) (lf 1335435)) (node (lf 94569476931722) (lf 774704906270769180) (lf 94569476931722) (lf 94569476931722)) (node (lf 1958095) (lf 8456585274) (lf 1958095) (lf 1958095)) (node (lf 1007699) (lf 1130525566220091472) (lf 1007699) (lf 1007699))) (node (node (lf 7527046280383705464964) (lf 136348770959400) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 65425170161687) (lf 1035922479140667432) (lf 65425170161687) (lf 65425170161687)) (node (lf 66526963769429) (lf 1117015860944076896) (lf 66526963769429) (lf 66526963769429)) (node (lf 2105581) (lf 7969660049559096819724) (lf 2105581) (lf 2105581))) (node (node (lf 1252030384766599174) (lf 136348770959466) (lf 1252030384766599174) (lf 1252030384766599174)) (node (lf 1597507) (lf 8456585256) (lf 1597507) (lf 1597507)) (node (lf 1585320401457250336) (lf 1103509461450686476) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3195163) (lf 8560027923010472411158) (lf 3195163) (lf 3195163))) (node (node (lf 6644097059) (lf 14630469690) (lf 6644097059) (lf 6644097059)) (node (lf 128107132035269) (lf 981884780365168694) (lf 128107132035269) (lf 128107132035269)) (node (lf 16644907238) (lf 138001058660388) (lf 16644907238) (lf 16644907238)) (node (lf 3260747) (lf 909834889216999492) (lf 3260747) (lf 3260747)))) (node (node (node (lf 4630814725) (lf 10469212167) (lf 4630814725) (lf 4630814725)) (node (lf 8707709974640019669132) (lf 819740902544556060) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 123709085524113) (lf 954868682575216704) (lf 123709085524113) (lf 123709085524113)) (node (lf 2056371) (lf 7674476113383164837896) (lf 2056371) (lf 2056371))) (node (node (lf 1695903) (lf 6711312395) (lf 1695903) (lf 1695903)) (node (lf 9076653868811560468630) (lf 116553870164008) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1794139) (lf 137999850315814) (lf 1794139) (lf 1794139)) (node (lf 14093884496544902398014) (lf 828755799320117260) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 10404369013426299748362) (lf 10469851164) (lf 10404369013426299748362) (lf 10404369013426299748362)) (node (lf 46734412161093) (lf 94566456573996) (lf 46734412161093) (lf 46734412161093)) (node (lf 7181492323) (lf 1130531059751780372) (lf 7181492323) (lf 7181492323)) (node (lf 3260711) (lf 8560226083593100328986) (lf 3260711) (lf 3260711))) (node (node (lf 55528357437477) (lf 112163608428616) (lf 55528357437477) (lf 55528357437477)) (node (lf 99740291233317385788735498) (lf 918834386253217846) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 109412288167125515646877738) (lf 1103489671985922086) (lf 109412288167125515646877738) (lf 109412288167125515646877738)) (node (lf 3211609) (lf 8560289168072744091736) (lf 3211609) (lf 3211609)))) (node (node (node (lf 9740205138888510980100) (lf 14630469643) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 12819226791) (lf 8486367050803601473564) (lf 12819226791) (lf 12819226791)) (node (lf 1728707) (lf 105561572851776) (lf 1728707) (lf 1728707)) (node (lf 8523800679) (lf 7674584199774221926408) (lf 8523800679) (lf 8523800679))) (node (node (lf 14026940553) (lf 8456192011) (lf 14026940553) (lf 14026940553)) (node (lf 12953559213) (lf 105561572507688) (lf 12953559213) (lf 12953559213)) (node (lf 9224371956933029609626) (lf 1130494775062216712) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3449251) (lf 855765297221861396) (lf 3449251) (lf 3449251))) (node (node (lf 1279039888305586188) (lf 16643981352) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 954875284410613892) (lf 954868679756480564) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 15638257891) (lf 137999044313114) (lf 15638257891) (lf 15638257891)) (node (lf 3424565) (lf 1044949469739221024) (lf 3424565) (lf 3424565))) (node (node (lf 56628540203047) (lf 14228111444) (lf 56628540203047) (lf 56628540203047)) (node (lf 100344827885064449117683724) (lf 954868679756480570) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 7449960527) (lf 104465953628222) (lf 7449960527) (lf 7449960527)) (lf 3514795)))) (node (node (node (node (lf 548871) (lf 3482023) (lf 548871) (lf 548871)) (node (lf 7046766601) (lf 900805692213231644) (lf 7046766601) (lf 7046766601)) (node (lf 7449747535) (lf 1117009263874179130) (lf 7449747535) (lf 7449747535)) (node (lf 893009) (lf 1103500669115629636) (lf 893009) (lf 893009))) (node (node (lf 42334217805837) (lf 1008892084880637963) (lf 42334217805837) (lf 42334217805837)) (node (lf 12282388643) (lf 9150593952646429409308) (lf 12282388643) (lf 12282388643)) (node (lf 1777875) (lf 8486511196778003169364) (lf 1777875) (lf 1777875)) (node (lf 1040507) (lf 8560262102494514708488) (lf 1040507) (lf 1040507))) (node (node (lf 46732801122309) (lf 1035951068926492768) (lf 46732801122309) (lf 46732801122309)) (node (lf 105565935485086) (lf 123152013983784) (lf 105565935485086) (lf 105565935485086)) (node (lf 15101321423) (lf 137998104789004) (lf 15101321423) (lf 15101321423)) (node (lf 3178773) (lf 909828289731313684) (lf 3178773) (lf 3178773))) (node (node (lf 53330676293661) (lf 1032244) (lf 53330676293661) (lf 53330676293661)) (node (lf 99135754527527676485861384) (lf 1117015860944044084) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 8121032805) (lf 138002265882656) (lf 8121032805) (lf 8121032805)) (node (lf 3506497) (lf 972878685722574886) (lf 3506497) (lf 3506497)))) (node (node (node (lf 1597603) (lf 3416479) (lf 1597603) (lf 1597603)) (node (lf 3020251149) (lf 954848888547082268) (lf 3020251149) (lf 3020251149)) (node (lf 6510223439) (lf 900825485301841984) (lf 6510223439) (lf 6510223439)) (node (lf 679987) (lf 1103512764549021776) (lf 679987) (lf 679987))) (node (node (lf 647185) (lf 864785690750451723) (lf 647185) (lf 647185)) (node (lf 101717107957927) (lf 3892740136) (lf 101717107957927) (lf 101717107957927)) (node (lf 1549304248956297288) (lf 1117019159478976612) (lf 1549304248956297288) (lf 1549304248956297288)) (node (lf 2007261) (lf 7969669056758351577100) (lf 2007261) (lf 2007261))) (node (node (lf 100615985488019) (lf 94568469331996) (lf 100615985488019) (lf 100615985488019)) (node (lf 1614019) (lf 864785690750566444) (lf 1614019) (lf 1614019)) (node (lf 123709890961617) (lf 81372115107860) (lf 123709890961617) (lf 123709890961617)) (node (lf 3440925) (lf 8560226081394077073430) (lf 3440925) (lf 3440925))) (node (node (lf 11476967587) (lf 868410) (lf 11476967587) (lf 11476967587)) (node (lf 128107668971721) (lf 100062672142390) (lf 128107668971721) (lf 128107668971721)) (node (lf 16644907208) (lf 1103496268921569316) (lf 16644907208) (lf 16644907208)) (node (lf 3490125) (lf 1044946176573243466) (lf 3490125) (lf 3490125)))) (node (node (node (lf 13221568645) (lf 1138728) (lf 13221568645) (lf 13221568645)) (node (lf 385063) (lf 981870486714007580) (lf 385063) (lf 385063)) (node (lf 1008921229322190992) (lf 981890278997311552) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 9224480056518695862450) (lf 6124985639985762959368) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 1140957193) (lf 864791188308672523) (lf 1140957193) (lf 1140957193)) (node (lf 136352328261814) (lf 126450682773544) (lf 136352328261814) (lf 136352328261814)) (node (lf 50033349713947) (lf 138002266234954) (lf 50033349713947) (lf 50033349713947)) (node (lf 17248821441) (lf 936849886958714892) (lf 17248821441) (lf 17248821441))) (node (node (lf 8043492070650799079562) (lf 426024) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 97926090784102505085681668) (lf 981884780365135924) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 59930430972003) (lf 137998775877654) (lf 59930430972003) (lf 59930430972003)) (node (lf 3244331) (lf 972867685371379744) (lf 3244331) (lf 3244331))) (node (node (lf 88253503491431971867082756) (lf 136352864600136) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 927853687049044106) (lf 954863185017077814) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 7315742797) (lf 1130525563401519142) (lf 7315742797) (lf 7315742797)) (lf 3391835))) (node (node (node (lf 9664798852) (lf 1138788) (lf 9664798852) (lf 9664798852)) (node (lf 4362461229) (lf 7822320292945868685340) (lf 4362461229) (lf 4362461229)) (node (lf 1744981) (lf 981894678385999944) (lf 1744981) (lf 1744981)) (node (lf 16712130743) (lf 7231871349203642138632) (lf 16712130743) (lf 16712130743))) (node (node (lf 1812111379) (lf 954873077803057159) (lf 1812111379) (lf 1812111379)) (node (lf 35738356244535) (lf 1035937872303685672) (lf 35738356244535) (lf 35738356244535)) (node (lf 14832853197) (lf 1130507969201946632) (lf 14832853197) (lf 14832853197)) (node (lf 3178761) (lf 999880487445200916) (lf 3178761) (lf 3178761))) (node (node (lf 121506572181645) (lf 116559775957036) (lf 121506572181645) (lf 121506572181645)) (node (lf 1892553) (lf 1116998268757737524) (lf 1892553) (lf 1892553)) (node (lf 15638257831) (lf 138001058578458) (lf 15638257831) (lf 15638257831)) (node (lf 3359031) (lf 828753601907441700) (lf 3359031) (lf 3359031))) (node (node (lf 88859811120685952352403462) (lf 14630600794) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 114912724082885) (lf 1035933474257109050) (lf 114912724082885) (lf 114912724082885)) (node (lf 8523735119) (lf 138002266783818) (lf 8523735119) (lf 8523735119)) (lf 3424613)))) (node (node (node (node (lf 548883) (lf 3252619) (lf 548883) (lf 548883)) (node (lf 58827831861283) (lf 85769020833820) (lf 58827831861283) (lf 58827831861283)) (node (lf 14027448523) (lf 119855223881786) (lf 14027448523) (lf 14027448523)) (node (lf 958563) (lf 1130517869235929162) (lf 958563) (lf 958563))) (node (node (lf 86321394720901) (lf 94560953106439) (lf 86321394720901) (lf 86321394720901)) (node (lf 1387172460461703188) (lf 1116978477548781596) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 1777815) (lf 116556689080404) (lf 1777815) (lf 1777815)) (node (lf 2056411) (lf 6051198665889813790732) (lf 2056411) (lf 2056411))) (node (node (lf 117108525670533) (lf 7114358795) (lf 117108525670533) (lf 117108525670533)) (node (lf 4362592289) (lf 126450683117608) (lf 4362592289) (lf 4362592289)) (node (lf 1008928926708908190) (lf 1130494775330652172) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3326229) (lf 7969849205141493235732) (lf 3326229) (lf 3326229))) (node (node (lf 10625756967207516209168) (lf 123157516910646) (lf 10625756967207516209168) (lf 10625756967207516209168)) (node (lf 13490495625) (lf 8456536116) (lf 13490495625) (lf 13490495625)) (node (lf 66527500738601) (lf 134705073340448) (lf 66527500738601) (lf 66527500738601)) (node (lf 3195205) (lf 7674728331454972461094) (lf 3195205) (lf 3195205)))) (node (node (node (lf 1409359877) (lf 3539325) (lf 1409359877) (lf 1409359877)) (node (lf 95119232770189) (lf 1116978477548339228) (lf 95119232770189) (lf 95119232770189)) (node (lf 6510223433) (lf 918839883811356736) (lf 6510223433) (lf 6510223433)) (node (lf 2007267) (lf 1103512765085892696) (lf 2007267) (lf 2007267))) (node (node (lf 1187979) (lf 94565113888779) (lf 1187979) (lf 1187979)) (node (lf 101717107859607) (lf 6711312424) (lf 101717107859607) (lf 101717107859607)) (node (lf 15101272265) (lf 1117019159479009382) (lf 15101272265) (lf 15101272265)) (node (lf 1810621) (lf 7969687071156861091852) (lf 1810621) (lf 1810621))) (node (node (lf 1269787) (lf 105563585773596) (lf 1269787) (lf 1269787)) (node (lf 1663171) (lf 864785693166534700) (lf 1663171) (lf 1663171)) (node (lf 1153045214564942040) (lf 1130496974890811412) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3178785) (lf 972862187813208090) (lf 3178785) (lf 3178785))) (node (node (lf 12013854883) (lf 116561118134336) (lf 12013854883) (lf 12013854883)) (node (lf 1663051) (lf 8043645207327418089526) (lf 1663051) (lf 1663051)) (node (lf 59930564976683) (lf 1103509463061299236) (lf 59930564976683) (lf 59930564976683)) (node (lf 3260753) (lf 1071984267011932264) (lf 3260753) (lf 3260753)))) (node (node (node (lf 11074183301) (lf 1138740) (lf 11074183301) (lf 11074183301)) (node (lf 4228243499) (lf 1116978477548388380) (lf 4228243499) (lf 4228243499)) (node (lf 6107603027) (lf 8486511185782886891584) (lf 6107603027) (lf 6107603027)) (node (lf 958549) (lf 8781316786604770230280) (lf 958549) (lf 958549))) (node (node (lf 2214731785) (lf 116553870163979) (lf 2214731785) (lf 2214731785)) (node (lf 34638576115755) (lf 918839882200645672) (lf 34638576115755) (lf 34638576115755)) (node (lf 12765696388194831515674) (lf 666607519896076296) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 3195139) (lf 7969669061156398088212) (lf 3195139) (lf 3195139))) (node (node (lf 1286173) (lf 13422362664) (lf 1286173) (lf 1286173)) (node (lf 117111747289283) (lf 105557411708980) (lf 117111747289283) (lf 117111747289283)) (node (lf 107598678076771388835266596) (lf 138001058545686) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3522861) (lf 972870983906312224) (lf 3522861) (lf 3522861))) (node (node (lf 94569074278532) (lf 13691027532) (lf 94569074278532) (lf 94569074278532)) (node (lf 44535388921925) (lf 1035927976699265078) (lf 44535388921925) (lf 44535388921925)) (node (lf 892973) (lf 138001058709546) (lf 892973) (lf 892973)) (lf 3539291))) (node (node (node (lf 13422952585) (lf 85764591550471) (lf 13422952585) (lf 13422952585)) (node (lf 368681) (lf 8043735265026314502172) (lf 368681) (lf 368681)) (node (lf 12544308436063486623764) (lf 9150620998433449492552) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 2039929) (lf 8560036922513145774088) (lf 2039929) (lf 2039929))) (node (node (lf 12013707411) (lf 112157300195339) (lf 12013707411) (lf 12013707411)) (node (lf 34638576148527) (lf 112156897542184) (lf 34638576148527) (lf 34638576148527)) (node (lf 15101304989) (lf 1130517864806744072) (lf 15101304989) (lf 15101304989)) (node (lf 3293449) (lf 7231862348601457147924) (lf 3293449) (lf 3293449))) (node (node (lf 990895282651873420) (lf 12214255668) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 1646665) (lf 109959619084340) (lf 1646665) (lf 1646665)) (node (lf 16040911015) (lf 1130517866014703642) (lf 16040911015) (lf 16040911015)) (node (lf 3359035) (lf 936849888569327652) (lf 3359035) (lf 3359035))) (node (node (lf 126456052375714) (lf 126458870415456) (lf 126456052375714) (lf 126456052375714)) (node (lf 130306155323589) (lf 954873077803057210) (lf 130306155323589) (lf 130306155323589)) (node (lf 69826438324303) (lf 138004280049768) (lf 69826438324303) (lf 69826438324303)) (lf 3424615)))) (node (node (node (node (lf 1204357) (lf 3449251) (lf 1204357) (lf 1204357)) (node (lf 90068884532267569981440010) (lf 7822194192156302082076) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 1695947) (lf 123153758814266) (lf 1695947) (lf 1695947)) (node (lf 974947) (lf 1130531063375659082) (lf 974947) (lf 974947))) (node (node (lf 112711552835717) (lf 100059182333963) (lf 112711552835717) (lf 112711552835717)) (node (lf 34638307680295) (lf 954857684640038952) (lf 34638307680295) (lf 34638307680295)) (node (lf 1826967) (lf 119855223963738) (lf 1826967) (lf 1826967)) (node (lf 2056429) (lf 7010429357724455305228) (lf 2056429) (lf 2056429))) (node (node (lf 116558232961156) (lf 8456536075) (lf 116558232961156) (lf 116558232961156)) (node (lf 106115624304824) (lf 126450951569448) (lf 106115624304824) (lf 106115624304824)) (node (lf 53332689952801) (lf 1130514566540247052) (lf 53332689952801) (lf 53332689952801)) (node (lf 3277079) (lf 8560226080294565445652) (lf 3277079) (lf 3277079))) (node (node (lf 2885984291) (lf 12885426234) (lf 2885984291) (lf 2885984291)) (node (lf 15638143177) (lf 136347898544180) (lf 15638143177) (lf 15638143177)) (node (lf 7047028777) (lf 138004682096672) (lf 7047028777) (lf 7047028777)) (node (lf 3408201) (lf 1044936280029069354) (lf 3408201) (lf 3408201)))) (node (node (node (lf 2483134469) (lf 3441023) (lf 2483134469) (lf 2483134469)) (node (lf 846771849111306380) (lf 7822239228152575868956) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 123709085573321) (lf 954868680830386240) (lf 123709085573321) (lf 123709085573321)) (node (lf 2023651) (lf 1130534363252768862) (lf 2023651) (lf 2023651))) (node (node (lf 1302667) (lf 112155286732811) (lf 1302667) (lf 1302667)) (node (lf 9076653869361651925158) (lf 100062672109608) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 136904298930389) (lf 137998105485324) (lf 136904298930389) (lf 136904298930389)) (node (lf 69826975096895) (lf 972854491231813644) (lf 69826975096895) (lf 69826975096895))) (node (node (lf 50031738707987) (lf 119857237147676) (lf 50031738707987) (lf 50031738707987)) (node (lf 15235375299) (lf 918828888695078956) (lf 15235375299) (lf 15235375299)) (node (lf 1859683) (lf 1103496267847827476) (lf 1859683) (lf 1859683)) (node (lf 3195173) (lf 7969741122048971030554) (lf 3195173) (lf 3195173))) (node (node (lf 8338730055520019054755) (lf 126456722931776) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 58829979607107) (lf 864791191127326774) (lf 58829979607107) (lf 58829979607107)) (node (lf 58830516477995) (lf 1130496976098770982) (lf 58830516477995) (lf 58830516477995)) (node (lf 3424597) (lf 8560226109981379395658) (lf 3424597) (lf 3424597)))) (node (node (node (lf 188423) (lf 12885426187) (lf 188423) (lf 188423)) (node (lf 7449600047) (lf 7822284264148849655836) (lf 7449600047) (lf 7449600047)) (node (lf 14698586323) (lf 1116998268758032448) (lf 14698586323) (lf 14698586323)) (node (lf 2023543) (lf 101164196823048) (lf 2023543) (lf 2023543))) (node (node (lf 5436088337) (lf 7114014731) (lf 5436088337) (lf 5436088337)) (node (lf 11585104751532957909034) (lf 105559827677224) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 122610245066955) (lf 137997836353544) (lf 122610245066955) (lf 122610245066955)) (node (lf 3285391) (lf 7674539170375017906196) (lf 3285391) (lf 3285391))) (node (node (lf 18143888187405) (lf 15033172008) (lf 18143888187405) (lf 18143888187405)) (node (lf 954875284611965122) (lf 136347495383092) (lf 954875284611965122) (lf 954875284611965122)) (node (lf 61029808365607) (lf 1130525562327777302) (lf 61029808365607) (lf 61029808365607)) (node (lf 3260721) (lf 127555697704992) (lf 3260721) (lf 3260721))) (node (node (lf 1368103) (lf 14227898452) (lf 1368103) (lf 1368103)) (node (lf 59928820162629) (lf 100064014712886) (lf 59928820162629) (lf 59928820162629)) (node (lf 15906480301) (lf 1130525563669954602) (lf 15906480301) (lf 15906480301)) (lf 3318163))) (node (node (node (lf 221195) (lf 819740897712504843) (lf 221195) (lf 221195)) (node (lf 11215908652483279650832) (lf 954848891365916700) (lf 11215908652483279650832) (lf 11215908652483279650832)) (node (lf 121510599237781) (lf 1117002667207360584) (lf 121510599237781) (lf 121510599237781)) (node (lf 1693419988130267224) (lf 936849886690279432) (lf 1693419988130267224) (lf 1693419988130267224))) (node (node (lf 14161207443) (lf 119853479051275) (lf 14161207443) (lf 14161207443)) (node (lf 11732696719620923932718) (lf 1008922871206674472) (lf 11732696719620923932718) (lf 11732696719620923932718)) (node (lf 1826911) (lf 1103512759717183496) (lf 1826911) (lf 1826911)) (node (lf 3244301) (lf 828753600833699860) (lf 3244301) (lf 3244301))) (node (node (lf 12819095707) (lf 13690830900) (lf 12819095707) (lf 12819095707)) (node (lf 57730333745221) (lf 1117009263874179124) (lf 57730333745221) (lf 57730333745221)) (node (lf 7047274597) (lf 1130531060154433562) (lf 7047274597) (lf 7047274597)) (node (lf 3506491) (lf 7969930278730879074340) (lf 3506491) (lf 3506491))) (node (node (lf 22542605918217) (lf 868452) (lf 22542605918217) (lf 22542605918217)) (node (lf 130305886822541) (lf 109959619084346) (lf 130305886822541) (lf 130305886822541)) (node (lf 16040706222) (lf 1130517868430622782) (lf 16040706222) (lf 16040706222)) (lf 3441003))))) (node (node (node (node (node (lf 286725) (lf 3375473) (lf 286725) (lf 286725)) (node (lf 2751766537) (lf 774704900767809564) (lf 2751766537) (lf 2751766537)) (node (lf 1695823) (lf 1008922871206674490) (lf 1695823) (lf 1695823)) (node (lf 909417) (lf 1130534361105285182) (lf 909417) (lf 909417))) (node (node (lf 1400971) (lf 981870486713761799) (lf 1400971) (lf 1400971)) (node (lf 3557187603) (lf 1008892085149630492) (lf 3557187603) (lf 3557187603)) (node (lf 9002984002601856041108) (lf 981901273710936148) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 9445854497302812229816) (lf 8560172030501967134728) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 29139004465171) (lf 1117012562409111563) (lf 29139004465171) (lf 29139004465171)) (node (lf 864796144030826654) (lf 119853881704488) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 1576329145255452750) (lf 1130484879725854732) (lf 1576329145255452750) (lf 1576329145255452750)) (node (lf 3244303) (lf 7969759133148945661972) (lf 3244303) (lf 3244303))) (node (node (lf 999903581552459926) (lf 15435874356) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 57729796874249) (lf 123152013983796) (lf 57729796874249) (lf 57729796874249)) (node (lf 7047274537) (lf 16845832224) (lf 7047274537) (lf 7047274537)) (node (lf 3375425) (lf 882806693175001126) (lf 3375425) (lf 3375425)))) (node (node (node (lf 1597579) (lf 3219847) (lf 1597579) (lf 1597579)) (node (lf 95668988559498) (lf 819740897712701468) (lf 95668988559498) (lf 95668988559498)) (node (lf 16040845519) (lf 136347898544186) (lf 16040845519) (lf 16040845519)) (node (lf 1007667) (lf 1103509466014089296) (lf 1007667) (lf 1007667))) (node (node (lf 7527046286980976582794) (lf 8456044555) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 11437512784544503578662) (lf 94565113888808) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 66526426865737) (lf 123153758847072) (lf 66526426865737) (lf 66526426865737)) (node (lf 2105565) (lf 8191020978444014092300) (lf 2105565) (lf 2105565))) (node (node (lf 152833659912198) (lf 8456585227) (lf 152833659912198) (lf 152833659912198)) (node (lf 5033730115) (lf 136347898544168) (lf 5033730115) (lf 5033730115)) (node (lf 1585320401054597152) (lf 1103512759985618956) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 3244315) (lf 828753600967917590) (lf 3244315) (lf 3244315))) (node (node (lf 3422904355) (lf 15033172026) (lf 3422904355) (lf 3422904355)) (node (lf 114912455598217) (lf 1008906378532044854) (lf 114912455598217) (lf 114912455598217)) (node (lf 15638249672) (lf 1130507971080994852) (lf 15638249672) (lf 15638249672)) (node (lf 3342667) (lf 936856486981271620) (lf 3342667) (lf 3342667)))) (node (node (node (lf 9463472261) (lf 10469212171) (lf 9463472261) (lf 9463472261)) (node (lf 1062952877763625100) (lf 864776894657544220) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 1008921229322191048) (lf 8265123235300205346880) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 1859795) (lf 7969624018563054534664) (lf 1859795) (lf 1859795))) (node (node (lf 1695919) (lf 7113965579) (lf 1695919) (lf 1695919)) (node (lf 136902151184567) (lf 119852807700520) (lf 136902151184567) (lf 136902151184567)) (node (lf 52232909905995) (lf 138000118751274) (lf 52232909905995) (lf 52232909905995)) (node (lf 14093884496544365527102) (lf 855785093665898508) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 120407194837147) (lf 136349911810076) (lf 120407194837147) (lf 120407194837147)) (node (lf 55530505183301) (lf 100059450884148) (lf 55530505183301) (lf 55530505183301)) (node (lf 15504007363) (lf 1103512760522489876) (lf 15504007363) (lf 15504007363)) (node (lf 3309863) (lf 8781623041275036631066) (lf 3309863) (lf 3309863))) (node (node (lf 55528894308389) (lf 116561655005256) (lf 55528894308389) (lf 55528894308389)) (node (lf 120410416455883) (lf 8043735279319965663286) (lf 120410416455883) (lf 120410416455883)) (node (lf 1941613) (lf 1130514568285077542) (lf 1941613) (lf 1941613)) (lf 3277145))) (node (node (node (lf 79791760605864921497911300) (lf 15033171979) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 16040452263) (lf 864776897476165660) (lf 16040452263) (lf 16040452263)) (node (lf 1728659) (lf 1116998269160849472) (lf 1728659) (lf 1728659)) (node (lf 8523800631) (lf 8560027915313891016712) (lf 8523800631) (lf 8523800631))) (node (node (lf 114358941221000) (lf 9329164346) (lf 114358941221000) (lf 114358941221000)) (node (lf 12953559197) (lf 918844280247222312) (lf 12953559197) (lf 12953559197)) (node (lf 9224362949183415074970) (lf 1130496974085505032) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3482023) (lf 909808493555613716) (lf 3482023) (lf 3482023))) (node (node (lf 86322065875085) (lf 1032232) (lf 86322065875085) (lf 86322065875085)) (node (lf 954875284611965060) (lf 1008911876090232884) (lf 954875284611965060) (lf 954875284611965060)) (node (lf 16040927463) (lf 1130493676758532122) (lf 16040927463) (lf 16040927463)) (node (lf 3473717) (lf 1044953867785797664) (lf 3473717) (lf 3473717))) (node (node (lf 88858040197222780681601030) (lf 123159932829786) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 12249124497688531386380) (lf 981890277923356730) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 7449960495) (lf 104465953677374) (lf 7449960495) (lf 7449960495)) (lf 3539297)))) (node (node (node (node (lf 155659) (lf 3359091) (lf 155659) (lf 155659)) (node (lf 1400875) (lf 954848888546983964) (lf 1400875) (lf 1400875)) (node (lf 6375989323) (lf 116556688949306) (lf 6375989323) (lf 6375989323)) (node (lf 860241) (lf 1103509465208782916) (lf 860241) (lf 860241))) (node (node (lf 80999653353768227677749252) (lf 85769020735495) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 12282388627) (lf 1008892086894460956) (lf 12282388627) (lf 12282388627)) (node (lf 1827033) (lf 9150593983432754987092) (lf 1827033) (lf 1827033)) (node (lf 1007723) (lf 5534689831825006821388) (lf 1007723) (lf 1007723))) (node (node (lf 10182981046450943836164) (lf 123152416636939) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 864796144030826654) (lf 123152416636968) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 15101321375) (lf 1103472078054785036) (lf 15101321375) (lf 15101321375)) (node (lf 3195157) (lf 936849887495585812) (lf 3195157) (lf 3195157))) (node (node (lf 53330676293649) (lf 12214288438) (lf 53330676293649) (lf 53330676293649)) (node (lf 14027399365) (lf 123153758814260) (lf 14027399365) (lf 14027399365)) (node (lf 7047258185) (lf 134704133701664) (lf 7047258185) (lf 7047258185)) (node (lf 3522881) (lf 999900283486847014) (lf 3522881) (lf 3522881)))) (node (node (node (lf 873787397950750852) (lf 3441021) (lf 873787397950750852) (lf 873787397950750852)) (node (lf 7315234859) (lf 981870486713958428) (lf 7315234859) (lf 7315234859)) (node (lf 53331750395977) (lf 9150485886046581620800) (lf 53331750395977) (lf 53331750395977)) (node (lf 111830139851395718072385586) (lf 1130534362313244752) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 385035) (lf 981879282806915079) (lf 385035) (lf 385035)) (node (lf 101717107957911) (lf 105557411659816) (lf 101717107957911) (lf 101717107957911)) (node (lf 15101272277) (lf 136347495776356) (lf 15101272277) (lf 15101272277)) (node (lf 2007229) (lf 6272586616372495335436) (lf 2007229) (lf 2007229))) (node (node (lf 12282159251) (lf 10469408796) (lf 12282159251) (lf 12282159251)) (node (lf 13624713411) (lf 981879282807029804) (lf 13624713411) (lf 13624713411)) (node (lf 141302345441489) (lf 137998641659924) (lf 141302345441489) (lf 141302345441489)) (node (lf 3473693) (lf 765696601867157530) (lf 3473693) (lf 3473693))) (node (node (lf 12013838499) (lf 16643981370) (lf 12013838499) (lf 12013838499)) (node (lf 119311039013001) (lf 1116992771199549494) (lf 119311039013001) (lf 119311039013001)) (node (lf 61030211084387) (lf 1130517866685792292) (lf 61030211084387) (lf 61030211084387)) (node (lf 3178833) (lf 999913478834339920) (lf 3178833) (lf 3178833)))) (node (node (node (lf 10000375941) (lf 11543085067) (lf 10000375941) (lf 10000375941)) (node (lf 516143) (lf 1008892084880883740) (lf 516143) (lf 516143)) (node (lf 1008921229322158224) (lf 9150566950839874437184) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 2007157) (lf 828743704423596040) (lf 2007157) (lf 2007157))) (node (node (lf 2214731789) (lf 105557411708935) (lf 2214731789) (lf 2214731789)) (node (lf 16644513974) (lf 7114014760) (lf 16644513974) (lf 16644513974)) (node (lf 12765696389844703002698) (lf 138003608412254) (lf 12765696389844703002698) (lf 12765696389844703002698)) (node (lf 141303889002688) (lf 7969903243938975268876) (lf 141303889002688) (lf 141303889002688))) (node (node (lf 981871590655615114) (lf 12214255656) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 97926681079912863791333380) (lf 1008906378532012084) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 57731139018789) (lf 1130493676490096662) (lf 57731139018789) (lf 57731139018789)) (node (lf 3260715) (lf 1044925280483049504) (lf 3260715) (lf 3260715))) (node (node (lf 88255274378863047984037892) (lf 13422805064) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 981897982156300426) (lf 9150566945342316298294) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 7315742765) (lf 1103509463195516966) (lf 7315742765) (lf 7315742765)) (lf 3440987))) (node (node (node (lf 109960827576452) (lf 15435874315) (lf 109960827576452) (lf 109960827576452)) (node (lf 4362461225) (lf 900805695837372444) (lf 4362461225) (lf 4362461225)) (node (lf 48933972369429) (lf 9150593976835685220424) (lf 48933972369429) (lf 48933972369429)) (node (lf 2023655) (lf 7674593206973476683784) (lf 2023655) (lf 2023655))) (node (node (lf 1812127763) (lf 954875276826345483) (lf 1812127763) (lf 1812127763)) (node (lf 35738356244527) (lf 1117002666804314152) (lf 35738356244527) (lf 35738356244527)) (node (lf 14832853149) (lf 1103489669972656136) (lf 14832853149) (lf 14832853149)) (node (lf 3211529) (lf 1044916484389994516) (lf 3211529) (lf 3211529))) (node (node (lf 846763051944411276) (lf 119858310889516) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 1892547) (lf 105561572507700) (lf 1892547) (lf 1892547)) (node (lf 16040911075) (lf 1130507970409906202) (lf 16040911075) (lf 16040911075)) (node (lf 3408183) (lf 7674593222366639472676) (lf 3408183) (lf 3408183))) (node (node (lf 127005875298467) (lf 136354072559706) (lf 127005875298467) (lf 127005875298467)) (node (lf 114912724082829) (lf 105560230330426) (lf 114912724082829) (lf 114912724082829)) (node (lf 8523735087) (lf 138002669437008) (lf 8523735087) (lf 8523735087)) (lf 3457381)))) (node (node (node (node (lf 548899) (lf 3375481) (lf 548899) (lf 548899)) (node (lf 90067113590792198824411146) (lf 1116978477548240924) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 1712335) (lf 123152013983802) (lf 1712335) (lf 1712335)) (node (lf 958547) (lf 1130522267282505802) (lf 958547) (lf 958547))) (node (node (lf 95118293082253) (lf 94560953106443) (lf 95118293082253) (lf 95118293082253)) (node (lf 11363716796102272647188) (lf 85770363551772) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 1827027) (lf 1117009264277127252) (lf 1827027) (lf 1827027)) (node (lf 1007725) (lf 6124985642184786214924) (lf 1007725) (lf 1007725))) (node (node (lf 85771907383428) (lf 9329000548) (lf 85771907383428) (lf 85771907383428)) (node (lf 175926223028256) (lf 7114358824) (lf 175926223028256) (lf 175926223028256)) (node (lf 1843297) (lf 1130496974353940492) (lf 1843297) (lf 1843297)) (node (lf 3162391) (lf 7674755343157132083220) (lf 3162391) (lf 3162391))) (node (node (lf 1297089473536073744) (lf 12214632502) (lf 1297089473536073744) (lf 1297089473536073744)) (node (lf 14564335817) (lf 1117019159478976564) (lf 14564335817) (lf 14564335817)) (node (lf 57731139051561) (lf 138003608223776) (lf 57731139051561) (lf 57731139051561)) (node (lf 3227973) (lf 7969876236634862157862) (lf 3227973) (lf 3227973)))) (node (node (node (lf 2483101701) (lf 3359103) (lf 2483101701) (lf 2483101701)) (node (lf 103915460059277) (lf 85770363109404) (lf 103915460059277) (lf 103915460059277)) (node (lf 101553310987325458780586000) (lf 918839884214009920) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 2007251) (lf 1130534362850115672) (lf 2007251) (lf 2007251))) (node (node (lf 1302673) (lf 3892740107) (lf 1302673) (lf 1302673)) (node (lf 100617327796375) (lf 136347495333928) (lf 100617327796375) (lf 100617327796375)) (node (lf 16711950553) (lf 1117019159881777254) (lf 16711950553) (lf 16711950553)) (node (lf 9445858999802391134396) (lf 765688905285763084) (lf 9445858999802391134396) (lf 9445858999802391134396))) (node (node (lf 32437539397651) (lf 109961632350236) (lf 32437539397651) (lf 32437539397651)) (node (lf 1728707) (lf 864785693569187884) (lf 1728707) (lf 1728707)) (node (lf 1153045214564942032) (lf 134702523645972) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3211553) (lf 1044919782924877850) (lf 3211553) (lf 3211553))) (node (node (lf 15235080355) (lf 119859653066816) (lf 15235080355) (lf 15235080355)) (node (lf 50032947060803) (lf 8265006136212335362102) (lf 50032947060803) (lf 50032947060803)) (node (lf 61030076801099) (lf 1103512761596231716) (lf 61030076801099) (lf 61030076801099)) (node (lf 3342673) (lf 7969930296323065118788) (lf 3342673) (lf 3342673)))) (node (node (node (lf 13221666949) (lf 475147) (lf 13221666949) (lf 13221666949)) (node (lf 7449468971) (lf 85770363158556) (lf 7449468971) (lf 7449468971)) (node (lf 5704933443) (lf 9150593972437638709312) (lf 5704933443) (lf 5704933443)) (node (lf 958517) (lf 7969687068957837836296) (lf 958517) (lf 958517))) (node (node (lf 139273) (lf 119856096297018) (lf 139273) (lf 139273)) (node (lf 34638576115739) (lf 954868679756480552) (lf 34638576115739) (lf 34638576115739)) (node (lf 104576584825607806998102042) (lf 1130484879457419272) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 3219847) (lf 693635708623208468) (lf 3219847) (lf 3219847))) (node (node (lf 18143888236565) (lf 13690830888) (lf 18143888236565) (lf 18143888236565)) (node (lf 117111747322053) (lf 116553870164020) (lf 117111747322053) (lf 117111747322053)) (node (lf 107598678076773038304034852) (lf 1130507970141470742) (lf 107598678076773038304034852) (lf 107598678076773038304034852)) (node (lf 3178801) (lf 104465953177632) (lf 3178801) (lf 3178801))) (node (node (lf 11074289796) (lf 13691240524) (lf 11074289796) (lf 11074289796)) (node (lf 44535388921869) (lf 1116992771199893558) (lf 44535388921869) (lf 44535388921869)) (node (lf 7315693645) (lf 1130507971483648042) (lf 7315693645) (lf 7315693645)) (lf 3162463))) (node (node (node (lf 109960827576452) (lf 85764591550475) (lf 109960827576452) (lf 109960827576452)) (node (lf 4362444817) (lf 8265096193911231774748) (lf 4362444817) (lf 4362444817)) (node (lf 12544308434414017740820) (lf 1035937873914544200) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 13872496543863466164312) (lf 828755799051681800) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 14161191059) (lf 116555346771979) (lf 14161191059) (lf 14161191059)) (node (lf 69823216705591) (lf 1117004865827602472) (lf 69823216705591) (lf 69823216705591)) (node (lf 14832804045) (lf 1130525561388253192) (lf 14832804045) (lf 14832804045)) (node (lf 3326217) (lf 7674584206371291693076) (lf 3326217) (lf 3326217))) (node (node (lf 8117414155484147122316) (lf 475188) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 48933703852101) (lf 112156897542196) (lf 48933703852101) (lf 48933703852101)) (node (lf 16577781927) (lf 972862189759823898) (lf 16577781927) (lf 16577781927)) (node (lf 3391803) (lf 1044936279626416164) (lf 3391803) (lf 3391803))) (node (node (lf 126456052433063) (lf 136354475212896) (lf 126456052433063) (lf 126456052433063)) (node (lf 114912724033677) (lf 981894675969933370) (lf 114912724033677) (lf 114912724033677)) (node (lf 16040902862) (lf 138004682702958) (lf 16040902862) (lf 16040902862)) (lf 3457383)))) (node (node (node (node (lf 1335429) (lf 3473785) (lf 1335429) (lf 1335429)) (node (lf 783720904639398026) (lf 8043555121041219354652) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 14966972619) (lf 136347495727162) (lf 14966972619) (lf 14966972619)) (node (lf 974931) (lf 1130534361910591562) (lf 974931) (lf 974931))) (node (node (lf 112711552966797) (lf 3892641803) (lf 112711552966797) (lf 112711552966797)) (node (lf 34638307680279) (lf 981879282806915112) (lf 34638307680279) (lf 34638307680279)) (node (lf 1108007568621060246) (lf 119855224012890) (lf 1108007568621060246) (lf 1108007568621060246)) (node (lf 2056413) (lf 7231790286609372577804) (lf 2056413) (lf 2056413))) (node (node (lf 954848892909928580) (lf 9329164388) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 140750441922748) (lf 1117019159478976552) (lf 140750441922748) (lf 140750441922748)) (node (lf 53332287299617) (lf 1103496267310956556) (lf 53332287299617) (lf 53332287299617)) (node (lf 3293463) (lf 8781623037976501747732) (lf 3293463) (lf 3293463))) (node (node (lf 6644080675) (lf 13422362682) (lf 6644080675) (lf 6644080675)) (node (lf 14564270217) (lf 864791188308705334) (lf 14564270217) (lf 14564270217)) (node (lf 66527500509225) (lf 1103473179177041956) (lf 66527500509225) (lf 66527500509225)) (node (lf 3490121) (lf 936853188446388286) (lf 3490121) (lf 3490121)))) (node (node (node (lf 4630618117) (lf 3473791) (lf 4630618117) (lf 4630618117)) (node (lf 1062952877763674276) (lf 8043600157037493141532) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 123709085556937) (lf 8486457142587358347328) (lf 123709085556937) (lf 123709085556937)) (node (lf 2023603) (lf 1103512766159634536) (lf 2023603) (lf 2023603))) (node (node (lf 1433739) (lf 116553870114827) (lf 1433739) (lf 1433739)) (node (lf 9076653869361651925142) (lf 100064014286888) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 136903762026697) (lf 137998776573974) (lf 136903762026697) (lf 136903762026697)) (node (lf 69826438225983) (lf 828752500785184780) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 10404224881745549475850) (lf 123155772080156) (lf 10404224881745549475850) (lf 10404224881745549475850)) (node (lf 1613893) (lf 981879283881033772) (lf 1613893) (lf 1613893)) (node (lf 6913040483) (lf 1130517865612050452) (lf 6913040483) (lf 6913040483)) (node (lf 3162407) (lf 7969759136447480545306) (lf 3162407) (lf 3162407))) (node (node (lf 1351717) (lf 12885770304) (lf 1351717) (lf 1351717)) (node (lf 99739700883462732043010058) (lf 9150449851752004452406) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 109412288176133265261609034) (lf 134702523793446) (lf 109412288176133265261609034) (lf 109412288176133265261609034)) (node (lf 3490133) (lf 8560262142076933308496) (lf 3490133) (lf 3490133)))) (node (node (node (lf 319495) (lf 12886040640) (lf 319495) (lf 319495)) (node (lf 11745452199) (lf 8043645193033766928412) (lf 11745452199) (lf 11745452199)) (node (lf 14295916739) (lf 105561572802624) (lf 14295916739) (lf 14295916739)) (node (lf 8523817079) (lf 972852292208558088) (lf 8523817079) (lf 8523817079))) (node (node (lf 663569) (lf 9329000506) (lf 663569) (lf 663569)) (node (lf 11585104751532957909018) (lf 1035933474257109032) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 122610245001371) (lf 1103472077786349576) (lf 122610245001371) (lf 122610245001371)) (node (lf 3293443) (lf 7969687075554907602964) (lf 3293443) (lf 3293443))) (node (node (lf 1279039888305635348) (lf 819240) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 7822338331541218279556) (lf 8456192052) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 65428391780391) (lf 1103509462121775126) (lf 65428391780391) (lf 65428391780391)) (node (lf 3309873) (lf 972881979022753824) (lf 3309873) (lf 3309873))) (node (node (lf 56628003282983) (lf 126458065109076) (lf 56628003282983) (lf 56628003282983)) (node (lf 44535388872717) (lf 1116992771602710582) (lf 44535388872717) (lf 44535388872717)) (node (lf 1957999) (lf 1103509463463952426) (lf 1957999) (lf 1957999)) (lf 3342687))) (node (node (node (lf 352267) (lf 85765799510027) (lf 352267) (lf 352267)) (node (lf 1466419) (lf 8265123215508996046876) (lf 1466419) (lf 1466419)) (node (lf 119311307415701) (lf 9150593979034708475980) (lf 119311307415701) (lf 119311307415701)) (node (lf 141303956054201) (lf 1044936277747367944) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 12013756563) (lf 119856096378970) (lf 12013756563) (lf 12013756563)) (node (lf 11732696719620923899950) (lf 116554944118824) (lf 11732696719620923899950) (lf 11732696719620923899950)) (node (lf 69825498701915) (lf 1130534357481406472) (lf 69825498701915) (lf 69825498701915)) (node (lf 3260685) (lf 7231871355800711905300) (lf 3260685) (lf 3260685))) (node (node (lf 14966579355) (lf 14227767348) (lf 14966579355) (lf 14966579355)) (node (lf 48933166948361) (lf 116556688949300) (lf 48933166948361) (lf 48933166948361)) (node (lf 66527500755045) (lf 1130534358689366042) (lf 66527500755045) (lf 66527500755045)) (node (lf 3522875) (lf 8560226089090658467876) (lf 3522875) (lf 3522875))) (node (node (lf 57727112241189) (lf 16643981412) (lf 57727112241189) (lf 57727112241189)) (node (lf 8707854109071898132676) (lf 981896874993221690) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 131407076245678) (lf 1130522266477199422) (lf 131407076245678) (lf 131407076245678)) (lf 3457387))))) (node (node (node (node (node (lf 548869) (lf 3408241) (lf 548869) (lf 548869)) (node (lf 7046766629) (lf 85765799608348) (lf 7046766629) (lf 7046766629)) (node (lf 5436465227) (lf 116554944118842) (lf 5436465227) (lf 5436465227)) (node (lf 909393) (lf 1130514570298343492) (lf 909393) (lf 909393))) (node (node (lf 1663115) (lf 981870486713761803) (lf 1663115) (lf 1663115)) (node (lf 3959873587) (lf 8486511165991677591580) (lf 3959873587) (lf 3959873587)) (node (lf 9003002017000365523092) (lf 981901275455766612) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 9187586568371679461560) (lf 7969930263337716285448) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 46732801122323) (lf 119855223881739) (lf 46732801122323) (lf 46732801122323)) (node (lf 105565935550638) (lf 1117012562409111592) (lf 105565935550638) (lf 105565935550638)) (node (lf 1576329145188302926) (lf 1130485979237498892) (lf 1576329145188302926) (lf 1576329145188302926)) (node (lf 3260687) (lf 855785094202769428) (lf 3260687) (lf 3260687))) (node (node (lf 35736342732817) (lf 868404) (lf 35736342732817) (lf 35736342732817)) (node (lf 57730333745161) (lf 1035951066443415604) (lf 57730333745161) (lf 57730333745161)) (node (lf 66527500754985) (lf 104461456883744) (lf 66527500754985) (lf 66527500754985)) (node (lf 3408193) (lf 909828290939273254) (lf 3408193) (lf 3408193)))) (node (node (node (lf 1335443) (lf 3375485) (lf 1335443) (lf 1335443)) (node (lf 1417261) (lf 85765799706652) (lf 1417261) (lf 1417261)) (node (lf 1712209) (lf 7822320312737077985344) (lf 1712209) (lf 1712209)) (node (lf 811091) (lf 1044949471014486096) (lf 811091) (lf 811091))) (node (node (lf 7527046286980775231620) (lf 94561490010123) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 11437512784544503578646) (lf 1116987273641295912) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 66526963769417) (lf 123153758896224) (lf 66526963769417) (lf 66526963769417)) (node (lf 2105533) (lf 8559955859918876213260) (lf 2105533) (lf 2105533))) (node (node (lf 152835740327942) (lf 136347898544139) (lf 152835740327942) (lf 152835740327942)) (node (lf 5570650179) (lf 94566456131628) (lf 5570650179) (lf 5570650179)) (node (lf 123710025212113) (lf 1130534357749841932) (lf 123710025212113) (lf 123710025212113)) (node (lf 3277083) (lf 855785094336987158) (lf 3277083) (lf 3277083))) (node (node (lf 6644129827) (lf 819258) (lf 6644129827) (lf 6644129827)) (node (lf 119310502109321) (lf 100062269489206) (lf 119310502109321) (lf 119310502109321)) (node (lf 136355080093896) (lf 1103489671851704356) (lf 136355080093896) (lf 136355080093896)) (node (lf 3375437) (lf 1044942878038360132) (lf 3375437) (lf 3375437)))) (node (node (node (lf 10000343173) (lf 10470121500) (lf 10000343173) (lf 10000343173)) (node (lf 1433647) (lf 918820090991296540) (lf 1433647) (lf 1433647)) (node (lf 8265082710607389065360) (lf 981890278594658368) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 1859763) (lf 666607513789169672) (lf 1859763) (lf 1859763))) (node (node (lf 927837191354318986) (lf 136347495333899) (lf 927837191354318986) (lf 927837191354318986)) (node (lf 12886417590) (lf 123151745237032) (lf 12886417590) (lf 12886417590)) (node (lf 52232909905947) (lf 16443179131) (lf 52232909905947) (lf 52232909905947)) (node (lf 17249018081) (lf 882806691430170636) (lf 17249018081) (lf 17249018081))) (node (node (lf 120407060603027) (lf 10470015004) (lf 120407060603027) (lf 120407060603027)) (node (lf 55531042054213) (lf 864791188308672564) (lf 55531042054213) (lf 55531042054213)) (node (lf 15504007331) (lf 1130534358286712852) (lf 15504007331) (lf 15504007331)) (node (lf 3162411) (lf 747687700647411744) (lf 3162411) (lf 3162411))) (node (node (lf 55528894341157) (lf 123158724870216) (lf 55528894341157) (lf 55528894341157)) (node (lf 120410282221763) (lf 8265096208204882935862) (lf 120410282221763) (lf 120410282221763)) (node (lf 893035) (lf 1103496269055787046) (lf 893035) (lf 893035)) (lf 3342681))) (node (node (node (lf 9740205152082650513412) (lf 819207) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 16040583343) (lf 9150449837458353291292) (lf 16040583343) (lf 16040583343)) (node (lf 14698569923) (lf 9150503904843137646664) (lf 14698569923) (lf 14698569923)) (node (lf 16712130791) (lf 8781388844198808289288) (lf 16712130791) (lf 16712130791))) (node (node (lf 1204243) (lf 105560230330379) (lf 1204243) (lf 1204243)) (node (lf 12684992669) (lf 954873077803057192) (lf 12684992669) (lf 12684992669)) (node (lf 15101305051) (lf 134702523547656) (lf 15101305051) (lf 15101305051)) (node (lf 3547567) (lf 936830091722489876) (lf 3547567) (lf 3547567))) (node (node (lf 103914386186389) (lf 11543150636) (lf 103914386186389) (lf 103914386186389)) (node (lf 1646787) (lf 105559827677236) (lf 1646787) (lf 1646787)) (node (lf 131407277777063) (lf 1130494776270176282) (lf 131407277777063) (lf 131407277777063)) (node (lf 3506485) (lf 1071975465952673824) (lf 3506485) (lf 3506485))) (node (node (lf 88859811084653856798556166) (lf 14630551642) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 12249124496039062568972) (lf 1008911876090232890) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 8523735143) (lf 138001461477438) (lf 8523735143) (lf 8523735143)) (lf 3375461)))) (node (node (node (node (lf 286731) (lf 3391859) (lf 286731) (lf 286731)) (node (lf 58827831877675) (lf 1008892084880736284) (lf 58827831877675) (lf 58827831877675)) (node (lf 7449731147) (lf 1008926169741606970) (lf 7449731147) (lf 7449731147)) (node (lf 1657385143260479568) (lf 1103512763743715396) (lf 1657385143260479568) (lf 1657385143260479568))) (node (node (lf 81000833945388945089052676) (lf 85769020735499) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 100067571941522) (lf 85770363502620) (lf 100067571941522) (lf 100067571941522)) (node (lf 14967054487) (lf 1008922873220038740) (lf 14967054487) (lf 14967054487)) (node (lf 1007707) (lf 5682263784414951669772) (lf 1007707) (lf 1007707))) (node (node (lf 10182981059645083369476) (lf 1117015860944044043) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 105015575691422) (lf 1117015860944044072) (lf 105015575691422) (lf 105015575691422)) (node (lf 14967070927) (lf 1130493675819008012) (lf 14967070927) (lf 14967070927)) (node (lf 3227925) (lf 999900282278887444) (lf 3227925) (lf 3227925))) (node (node (lf 1297071879269613584) (lf 105565330604086) (lf 1297071879269613584) (lf 1297071879269613584)) (node (lf 14564270277) (lf 7114358836) (lf 14564270277) (lf 14564270277)) (node (lf 7047258153) (lf 138002668584992) (lf 7047258153) (lf 7047258153)) (node (lf 3547567) (lf 1044936279760633894) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1089541) (lf 3473789) (lf 1089541) (lf 1089541)) (node (lf 3020201997) (lf 85768618278940) (lf 3020201997) (lf 3020201997)) (node (lf 5436448841) (lf 7822338327135587500096) (lf 5436448841) (lf 5436448841)) (node (lf 2023669) (lf 1103503968992739416) (lf 2023669) (lf 2023669))) (node (node (lf 647215) (lf 981879286095626284) (lf 647215) (lf 647215)) (node (lf 105015777091751) (lf 116553870114856) (lf 105015777091751) (lf 105015777091751)) (node (lf 14564368585) (lf 8456585316) (lf 14564368585) (lf 14564368585)) (node (lf 1941725) (lf 828747003226963980) (lf 1941725) (lf 1941725))) (node (node (lf 12282224791) (lf 100066027552796) (lf 12282224791) (lf 12282224791)) (node (lf 14161584323) (lf 94565114003500) (lf 14161584323) (lf 14161584323)) (node (lf 9445746397716005191888) (lf 1103472078591655956) (lf 9445746397716005191888) (lf 9445746397716005191888)) (node (lf 3490077) (lf 101165404782618) (lf 3490077) (lf 3490077))) (node (node (lf 15235063971) (lf 1032250) (lf 15235063971) (lf 15235063971)) (node (lf 128107132035209) (lf 100064014319670) (lf 128107132035209) (lf 128107132035209)) (node (lf 61030211084363) (lf 1103500666968145956) (lf 61030211084363) (lf 61030211084363)) (node (lf 3211601) (lf 1044949475108126800) (lf 3211601) (lf 3211601)))) (node (node (node (lf 11074117765) (lf 11543863340) (lf 11074117765) (lf 11074117765)) (node (lf 909359) (lf 85768618328092) (lf 909359) (lf 909359)) (node (lf 1008921229187940496) (lf 981890280339488832) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 991349) (lf 7010429355525432049672) (lf 991349) (lf 991349))) (node (node (lf 139277) (lf 105557411708939) (lf 139277) (lf 139277)) (node (lf 136352328261814) (lf 8456192040) (lf 136352328261814) (lf 136352328261814)) (node (lf 12765696389844703002650) (lf 134705744666728) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 3162371) (lf 8560226075896518934540) (lf 3162371) (lf 3162371))) (node (node (lf 981870491076804746) (lf 475176) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 97926681115943860034904068) (lf 1116992771199516724) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 107598678076773038304280644) (lf 1130494776001740822) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3326251) (lf 101166210138144) (lf 3326251) (lf 3326251))) (node (node (lf 94569074278532) (lf 116561923440716) (lf 94569074278532) (lf 94569074278532)) (node (lf 981897982089117834) (lf 981884782781349942) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 893029) (lf 1103512761730449446) (lf 893029) (lf 893029)) (lf 3473755))) (node (node (node (lf 109960827576452) (lf 16643981323) (lf 109960827576452) (lf 109960827576452)) (node (lf 532527) (lf 9150503880653881835548) (lf 532527) (lf 532527)) (node (lf 48933972254741) (lf 1117002666804543560) (lf 48933972254741) (lf 48933972254741)) (node (lf 16577781943) (lf 7969741112153366380552) (lf 16577781943) (lf 16577781943))) (node (node (lf 10134659219) (lf 112159514984524) (lf 10134659219) (lf 10134659219)) (node (lf 69823350956091) (lf 109959619084328) (lf 69823350956091) (lf 69823350956091)) (node (lf 15101305045) (lf 1130514566271811592) (lf 15101305045) (lf 15101305045)) (node (lf 3227913) (lf 6125057704176870785044) (lf 3227913) (lf 3227913))) (node (node (lf 990878240020267148) (lf 11543543852) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 1892559) (lf 109957874253876) (lf 1892559) (lf 1892559)) (node (lf 15504007335) (lf 1130511268944838682) (lf 15504007335) (lf 15504007335)) (node (lf 3424567) (lf 8560036937906308562980) (lf 3424567) (lf 3424567))) (node (node (lf 100067236438178) (lf 14630764634) (lf 100067236438178) (lf 100067236438178)) (node (lf 112713566560397) (lf 1116998268757737530) (lf 112713566560397) (lf 112713566560397)) (node (lf 69826438324327) (lf 138003608961118) (lf 69826438324327) (lf 69826438324327)) (lf 3539301)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3408249) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 90068884478223274941366282) (lf 85770363011100) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 14966989007) (lf 1035951066443415610) (lf 14966989007) (lf 14966989007)) (node (lf 958515) (lf 1130525565817438282) (lf 958515) (lf 958515))) (node (node (lf 112711552868493) (lf 94567328481320) (lf 112711552868493) (lf 112711552868493)) (node (lf 1387172460461588500) (lf 1116978477951549468) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 1728663) (lf 1008926170010091610) (lf 1728663) (lf 1728663)) (node (lf 208915397509228) (lf 6272559594774731063308) (lf 208915397509228) (lf 208915397509228))) (node (node (lf 954848892909928580) (lf 136347495727115) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 106115691421881) (lf 136347495727144) (lf 106115691421881) (lf 106115691421881)) (node (lf 53332690018385) (lf 134702523580428) (lf 53332690018385) (lf 53332690018385)) (node (lf 3211543) (lf 7969903248337021779988) (lf 3211543) (lf 3211543))) (node (node (lf 1335331) (lf 12214681654) (lf 1335331) (lf 1335331)) (node (lf 15638077641) (lf 136347495776308) (lf 15638077641) (lf 15638077641)) (node (lf 8121032777) (lf 134705744511008) (lf 8121032777) (lf 8121032777)) (node (lf 3260741) (lf 7969930279830390702118) (lf 3260741) (lf 3260741)))) (node (node (node (lf 4630585349) (lf 3383707) (lf 4630585349) (lf 4630585349)) (node (lf 103915460010125) (lf 819740897981153308) (lf 103915460010125) (lf 103915460010125)) (node (lf 114912858317001) (lf 8043735284817523802176) (lf 114912858317001) (lf 114912858317001)) (node (lf 2007219) (lf 1103509466953613406) (lf 2007219) (lf 2007219))) (node (node (lf 1433745) (lf 105557411659787) (lf 1433745) (lf 1433745)) (node (lf 105015642742935) (lf 8456142888) (lf 105015642742935) (lf 105015642742935)) (node (lf 16711885001) (lf 136347898544234) (lf 16711885001) (lf 16711885001)) (node (lf 69826975227999) (lf 101164465258508) (lf 69826975227999) (lf 69826975227999))) (node (node (lf 50029725442067) (lf 112160655638556) (lf 50029725442067) (lf 50029725442067)) (node (lf 1859779) (lf 9150449846254446313516) (lf 1859779) (lf 1859779)) (node (lf 1153045214564909264) (lf 1130507970007253012) (lf 1153045214564909264) (lf 1153045214564909264)) (node (lf 3244321) (lf 7969732114849716273178) (lf 3244321) (lf 3244321))) (node (node (lf 12013887651) (lf 123158187999296) (lf 12013887651) (lf 12013887651)) (node (lf 58829979623499) (lf 864791190724673590) (lf 58829979623499) (lf 58829979623499)) (node (lf 61030076801067) (lf 1130534359360454692) (lf 61030076801067) (lf 61030076801067)) (node (lf 3375445) (lf 8560226106682844512324) (lf 3375445) (lf 3375445)))) (node (node (node (lf 13221798021) (lf 1138746) (lf 13221798021) (lf 13221798021)) (node (lf 4228243495) (lf 7379562406379015110684) (lf 4228243495) (lf 4228243495)) (node (lf 5704933395) (lf 1008911878103760960) (lf 5704933395) (lf 5704933395)) (node (lf 2040053) (lf 738665108095631368) (lf 2040053) (lf 2040053))) (node (node (lf 5435957257) (lf 6711361547) (lf 5435957257) (lf 5435957257)) (node (lf 34638576050203) (lf 981890277923356712) (lf 34638576050203) (lf 34638576050203)) (node (lf 122610379350171) (lf 1130485978969063432) (lf 122610379350171) (lf 122610379350171)) (node (lf 3252619) (lf 6272586620770541846548) (lf 3252619) (lf 3252619))) (node (node (lf 18143888236557) (lf 14227767336) (lf 18143888236557) (lf 18143888236557)) (node (lf 117111478853765) (lf 123151745237044) (lf 117111478853765) (lf 117111478853765)) (node (lf 1892455) (lf 1130514567211335702) (lf 1892455) (lf 1892455)) (node (lf 3211569) (lf 107764488110112) (lf 3211569) (lf 3211569))) (node (node (lf 94569074278532) (lf 119860995244116) (lf 94569074278532) (lf 94569074278532)) (node (lf 42336231399437) (lf 100064014663734) (lf 42336231399437) (lf 42336231399437)) (node (lf 7315693613) (lf 1130514568553513002) (lf 7315693613) (lf 7315693613)) (lf 3211615))) (node (node (node (lf 1138699) (lf 774704900767711243) (lf 1138699) (lf 1138699)) (node (lf 532525) (lf 954848889621086236) (lf 532525) (lf 532525)) (node (lf 12544308436063486509076) (lf 1117002666804592712) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 1693419988264583272) (lf 882806691161735176) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 10403111059) (lf 116557561544788) (lf 10403111059) (lf 10403111059)) (node (lf 69823216705583) (lf 112158642372648) (lf 69823216705583) (lf 69823216705583)) (node (lf 14832803997) (lf 1103509461182251016) (lf 14832803997) (lf 14832803997)) (node (lf 3178765) (lf 7969732111551181389844) (lf 3178765) (lf 3178765))) (node (node (lf 990895282651824268) (lf 12885426228) (lf 990895282651824268) (lf 990895282651824268)) (node (lf 57729796874309) (lf 112158642372660) (lf 57729796874309) (lf 57729796874309)) (node (lf 9076870068535266394278) (lf 1130525562596212762) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3440955) (lf 7674728330355460833316) (lf 3440955) (lf 3440955))) (node (node (lf 1035927981531652258) (lf 15033417824) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 121510062301325) (lf 1008916274136809530) (lf 121510062301325) (lf 121510062301325)) (node (lf 16040902830) (lf 1130511271360757822) (lf 16040902830) (lf 16040902830)) (lf 3359083)))) (node (node (node (node (lf 1597573) (lf 3506553) (lf 1597573) (lf 1597573)) (node (lf 783720904639398026) (lf 774704904525938716) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 16040714443) (lf 8456536122) (lf 16040714443) (lf 16040714443)) (node (lf 974899) (lf 1103500669920936016) (lf 974899) (lf 974899))) (node (node (lf 6346382602072256233604) (lf 105557411561483) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 34638307581975) (lf 1008900880973791272) (lf 34638307581975) (lf 34638307581975)) (node (lf 1777753) (lf 1117012562812010586) (lf 1777753) (lf 1777753)) (node (lf 2056381) (lf 7453151215494289850380) (lf 2056381) (lf 2056381))) (node (node (lf 116558702747780) (lf 126453166194790) (lf 116558702747780) (lf 116558702747780)) (node (lf 140750441922744) (lf 126452293746728) (lf 140750441922744) (lf 140750441922744)) (node (lf 1585320401457315920) (lf 1130517865075179532) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3326231) (lf 7969687076654419230742) (lf 3326231) (lf 3326231))) (node (node (lf 2886000675) (lf 13690830906) (lf 2886000675) (lf 2886000675)) (node (lf 15638012041) (lf 918834384642457654) (lf 15638012041) (lf 15638012041)) (node (lf 136904835915977) (lf 1130494776941264932) (lf 136904835915977) (lf 136904835915977)) (node (lf 3162443) (lf 1044939579503476798) (lf 3162443) (lf 3162443)))) (node (node (node (lf 2483200005) (lf 3506559) (lf 2483200005) (lf 2483200005)) (node (lf 1062944631225090188) (lf 8264961085922410414108) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 114912724066449) (lf 954868681233039424) (lf 114912724066449) (lf 114912724066449)) (node (lf 2056419) (lf 1130534363923857512) (lf 2056419) (lf 2056419))) (node (node (lf 1695883) (lf 119852807651339) (lf 1695883) (lf 1695883)) (node (lf 9076626847213796245654) (lf 105557411708968) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 136904298930377) (lf 16845283360) (lf 136904298930377) (lf 136904298930377)) (node (lf 14093884496544902529118) (lf 8560027917512914272268) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 10404368996933625331722) (lf 10469802012) (lf 10404368996933625331722) (lf 10404368996933625331722)) (node (lf 46734143692867) (lf 94565114347564) (lf 46734143692867) (lf 46734143692867)) (node (lf 7181475939) (lf 1103500665894404116) (lf 7181475939) (lf 7181475939)) (node (lf 3211559) (lf 7969849208440028119066) (lf 3211559) (lf 3211559))) (node (node (lf 55528894275619) (lf 136352327729216) (lf 55528894275619) (lf 55528894275619)) (node (lf 99740291179273090748661770) (lf 864791192469504054) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 109412288176133265261609002) (lf 138001058676774) (lf 109412288176133265261609002) (lf 109412288176133265261609002)) (node (lf 3539285) (lf 8560289163674697580624) (lf 3539285) (lf 3539285)))) (node (node (node (lf 1122313) (lf 14227767307) (lf 1122313) (lf 1122313)) (node (lf 12819226795) (lf 8265006121918684200988) (lf 12819226795) (lf 12819226795)) (node (lf 14295916691) (lf 1035933475868033088) (lf 14295916691) (lf 14295916691)) (node (lf 8121147495) (lf 6125057697579801018376) (lf 8121147495) (lf 8121147495))) (node (node (lf 9731940489) (lf 136347495383051) (lf 9731940489) (lf 9731940489)) (node (lf 11585104751532957843482) (lf 105560230330408) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 9224371956933029675210) (lf 1130493675550572552) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3318163) (lf 765693303332274196) (lf 3318163) (lf 3318163))) (node (node (lf 1279039888305635340) (lf 15435874344) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 918844288368394372) (lf 900825483422728244) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 13208400242012188368994) (lf 1130531059885998102) (lf 13208400242012188368994) (lf 13208400242012188368994)) (node (lf 3375413) (lf 972885277557686304) (lf 3375413) (lf 3375413))) (node (node (lf 56628540153895) (lf 14227947604) (lf 56628540153895) (lf 56628540153895)) (node (lf 59928551661581) (lf 900825483422728250) (lf 59928551661581) (lf 59928551661581)) (node (lf 7449960551) (lf 1130531061228175402) (lf 7449960551) (lf 7449960551)) (lf 3408225))) (node (node (node (lf 614411) (lf 864776894657298439) (lf 614411) (lf 614411)) (node (lf 3691421747) (lf 981870487788011548) (lf 3691421747) (lf 3691421747)) (node (lf 121510330671253) (lf 112157300392012) (lf 121510330671253) (lf 121510330671253)) (node (lf 136904835801273) (lf 1071957875511640072) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 14161240211) (lf 1035947770391609434) (lf 14161240211) (lf 14161240211)) (node (lf 11732696719070832541742) (lf 116555346772008) (lf 11732696719070832541742) (lf 11732696719070832541742)) (node (lf 69825498701903) (lf 666609718516678668) (lf 69825498701903) (lf 69825498701903)) (node (lf 3326221) (lf 7674593213570546450452) (lf 3326221) (lf 3326221))) (node (node (lf 12819095703) (lf 14630469684) (lf 12819095703) (lf 12819095703)) (node (lf 57729259970569) (lf 119853881704500) (lf 57729259970569) (lf 57729259970569)) (node (lf 57731273498665) (lf 137999715434528) (lf 57731273498665) (lf 57731273498665)) (node (lf 3244351) (lf 8781695104366632828964) (lf 3244351) (lf 3244351))) (node (node (lf 2751782921) (lf 1032292) (lf 2751782921) (lf 2751782921)) (node (lf 8707854109071898132620) (lf 112156897542202) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 131407076245678) (lf 1130525565012131902) (lf 131407076245678) (lf 131407076245678)) (lf 3506539))))))
set_option maxRecDepth 524288 in
private def p31833 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x42b41318dd1033e092403e8309060e0c442144309a18608440ff82331bc2067c1248299214a0c22863d0c3009e42e4035502184f640840f250c590461cf2856d0c3042208cc6f0804f21721a7c34c830b064242b485050c3a17e0842860c8250e4542fe34f869b21770904122808504be42ea85cc2110d3e1a6c05980b72172090485ec245217706ac11250b9842202d405b830b062241bc05c80b3044e1a7c34c8693012e038406f83cd1c5a0c8467e8e1d055e016403f8dd1049607fc83f47a381621c8c36dc8250e05002e09f87230e4e1b5436d87030f4602c400583bc842308446fa50b78e66064285ac0d92169419634f869920c942d60c790a381624204399509f8d260536041814ca0f341e40ab80811a4d084683e8de1042208a46db822b1a4e013c040824921461a4c6cd90ab19fa42b40a9809f016a41bc0a6829905620abc6be8d611ba203b40cf909ea15b016406c824900fa42b40c1817f02f638ec6b08d7d20ea42ce07690b181621c14857c6d70e320492856c24900fa0c3c18582af062237440cf8428a157013c854c0df00d5429e0bd9058a147084483e8de100fa02dc05e824704c637440cf8229045636dc693804f013e054c85183070622366c850842983fe036402e818f0e661cdc36886d70e021cf437780b103ce01a40308557085200dc7168fed1c21428e05b907d1bc208441148db70456349c1318dd1033e091c06082990562428c6b050a580ba079439e86d10dd6035484f800300c1428e02781cf004e41646be80ed213e42860358cfca13f01740ff812303ca427638d88030e85426e0918061212b1c5483dc8230dd522be39a8897904a1c32108cdf5112e08440e88db703f2374483d82af061d225e44b88aea0f708441318dd103f207446db48af8d2622bc456907d1bc202d40c1817f02f638ec6b08d7d01da41ec839508d87a20ef283ec085211940161f683cc9533021c80248978d26225a108c693153a084444bc18302f638ec6be8213899241ca108caa51532225c8468de10422084c4b785c90a7e224c44a8693153a2aa4174907d060e0c2c14c80b704c637440f287410dae1c1484a80b1019e0354693909999fa425e022806aa12b1a2483a83b90d8a16f4849c8390ff320ac3fc507d86222a9454c8897211a37841088893112a1a4c54e8d9b20fe03647169083080a41d41dc907d1c7638742898441079942461588130a11f1d1405886df0e1142163499084a11b097c11041d183a200740ec508b874e01c2844c0832109421e0cf81e486130c246b0508581ee0542841c27b01621d54840c8230e0141fe34980dd04f61d5436887010162101c839507d8d26036413d87550eb61b4436d87010e7202c483a8e3b0a2614540c9815320f205346be507b9afa366c83c907500f61a7c34e869309922cf45968211143a04fc0b981710e461c9c02680a30daa1b6c1e887030f460ef4058832501b638441fa8e2ca0f3054c0aa81571a8e349c83bc04d013d41d6349840d20e7409c70e5071a0d236da837c0b520db02dc187506b84c641a60d481eea0cf098c404c1a903e11b963728808a0cb02dc831c3210615418600f802b039d417e0258fe8a0bb037c037505b906a1ba4413c8270d2d41663499057810605427eac65d1fa94156320863920a70dc4210849c86130ac46fa43078612030418347718cb20d5427a84808dcf1b9c3b8505185ba1dcc3ba86e90dc21d7c40a876d052219dc0fe82a4a06f40dc3b9504f8cb212c4342504d836606d4325504b8cae12f42cf8680a09304e40ae50478cba1d8a818d0310ee540ee40b876190561d82291c6970a4640ec41450458cd6195c36482c50d09410e0d7802ca0831994361503f8dd21e1418a503d862a0a9c3c2876b906e1daa81dc82b0fbd1d8e34586c28dc71d8c18a86e30f1140e641a9037906e1d7a81ac29320131a5c80487628cf3193c33c4811902218b23ddc81b0f7540ce3e887e30ef51f2641b87c8a06320dc40a472b8e5640be40d8762900b009c0148548843b097c10e444f8d161afc3078835106e2012222c4450172113a816c49b092a0402815c0f3022940a61998528a04f021c20d8333079d4096077811498032ffc2c58c00a047045401381d4a0431cf44118754a03f02d405c8512a03b19a4343501b85c61ad280cc66d06e1405e401871aa02b106c809c3710ad3158c2b4864aa02302fc016500f8b9e4036328855520171a5c3f59009903620b20d7c1ad035e192a803c66d08360dc2802c41d079d400e3348680a0030eb40364fff884a031a7fec63b0c8a12723eac8230fa93fee07781169ff313c42014ff7875e01ba7fac417089914a6043841b0791149e29485270d693fce20b844d016a144a7f8ccef099233d27f7c49d0cda3fb27f3c087065a3f9a7f6c415071a0cac1b84fe5882a3f927f5c41507320dc27f4c0e3074a01b27f3c3eb08260f227f2c39908993f8e27c82e70d693f8641b88269fbf193c33b8551102e1fa641587e89fbb190431a85db09e21ad27edc68f0a02135420786be9fb31a3c1db84d29faf15cc7e3443b8876110c0634fd58cee1b047e9c8151fa320dc41a4fcf81fe052a7e6c64f0cc219e27e5c45d08be00b22f2c5e30bca02c27e4c691050e0bac16d4fc7836209740fb4fc58ba20f8233ac64f0ce931f6217843318f9) (ReplayFast.packedGroup 6 0x429c184807b19b11b460ff88490da225942f9896095971a4c36bd0271bad1b460ff80d900ba093c05887010e0a1b4436b86eb0e8201844b28961000a17bc0f34abb80ba093c05887050dae1d040cf90d30612155c55d8aca940b01dc09a8693140a43d466d81ff222e446e8138d8aa22f0174127807f081e02c438286d70e82445c6c19119810a097c1108225044e065c184511780ba093c2dc8acb21a54456018808ea227204c3a0511181da430a887c1231aa1443655485e11549442e0fc81ff19bd43ee117822b1b412816502806b01c6181c6c74a058d3e1a7400d80450092011c85390bf1a1605cc6bf8d2d1ac6056411781f9140943c639b909790261bba53fc693204e33ba446c05d03fe43c203bc135049e002c84b807721f605fc1588307061e0c4405e80c504be36ec09888ad1ace3604882869f0d3a1a4c01480ef079e34c40b88dc502aa16e44468a7f016213243808dcb0da2144c3998515032543ee0058077212e43ea842c6071b9101de03b807b00fa359c6dd817b2109425e0649096a1f7002c6a7805b026a441412780b10e0a1b5c38c90fb2213016c09251078b723712882c693081e440e8138dc4a187016c861509781aa033c67190971a2543ee07380ed21f5440606e80b0a1ff0a4481b82dca1fb20dc3b94e298c0e181471450fba14e359a87cc0c3061d43de3499026a1eb036406a8cdaa1e7179c6314d0f8452343a878c03300c11be641286f8a0b70a648434fe18c5a1a5c7f0880c8d87416c36150ef8c9e416c82346e98dd220d43b150ed8936388a875c49b1a4143a62f385df1939439e070804f013d43964128748a18f431c3a050e380ba434a870c70110461bda86fc081008a027a86ec06d21b71a7c34e8045008e05d286cc7050161435e3038dd8a1ab065c11250d3833e079a868c69f0d32190c31c82bf06420c1a842d05904be354e0138224915b020c842400b801642fc83e8135115a374c09a800b115a098c34f869900fa0c84183830b05320adc0c1817b1aa5433e8138d70a143018400181229fef01247fb4ded8c0e37b283dc8250ead2cf6023806a943b021c20980c6915b42fc83e82630d260abc183906f061e07bc18880bb0186060c0bd801d0056065c0d483cf115a016c50e907b167a08a41158d0ea0f7016c6d490a120f5287634f869d02e61a4c68a8da11ad2360c6eb8ddb045e055c2648a1c915b05fc05d907d115a3542865d0c90161418e40987189b0b2b7c2f08ae29aa7093c6a98d851ad6016c07680d90246418c864c719218f204c382400ba192002a861c0b10e0a1d7636b871902511b7e36f875c8e8f01ec03e8d688dc3037406a8cf28017098c34f869900160c2c18782af0641084641187148017002c13180810e8e04d40c1817f02f6084403e82550dc235346b28d7f1b62036420890b980b642ca84cc05b006a034c840c061200b02c484086ea8dc304d413180810e8e002c108819b02f605fc0c180c30d3e1a6c11e82290dc24012831cd531bde016c20880b0a00b020434986071aa637b402d8b3d200a37aa370c2af03dd084613181ef055e374a005c69f0d36098c0408747047a04d4349801d004e00ac85386e120c602d406181830146027c1e783d102a6002c0bf82108017009c8538197003a1a7c34d82630e8e08f403e82552132016c850800a8e4f200c39350a1840a08a459e806b19dd2cf612a807d0d26103c2dc8b3d042e1d2436a8703016203646b184c91b29002e6b28d7f1b6236a407680d90015418e131830f055e418c0358da3040a33a284cc69f0d36098c3a3823d115a0c3c15782b71aa522b601390a700561a4c061818302fe0f3c6a68d491aae356c11485b909922cf2108c2111aa11b8634f869b04c602043a3823d026a1b8415781ed115a426455d8dd2a0c71a7c34c80b520c5426658d8acb8bce2c8a55dc20f159e17bc56548ad954a2aa42f78aa28dc3009c853802b003a1a7c34d826301021d1c11e81db0d260ba4183906f061e0c44051809f0186060c0bf83d102a60f3c3708d511a96356c6a68d491aae093c03e80d90822132411488ad21051b8634f869b047a016c108907b0b721b8455d507b84aa01f46d48d8b1c2e08a406c841121051b8634986890b722a945668b0516460a1c33282a50eda1b843ba82dd099208a46d842119b0635a46ed8dd701b2093c03d80ed00171044264800a826b1a7c34d82112186020409a842904c608f43a3c1b104491b3e1c6835e885304d46db90c32172374421481fb213110a609a8db71ba2066486180810422089c34f869b047a097c1128027214e35f403d8429061203646cd442984be430c04090b9080a41d406381831c750c26125805d0162420c38283110dae0c1c3a0829903c904d686190b90422089c119804f1bc201f41248135030605fc71d8d611b3641d402d80d901621c1436b8741219637448509083210e0c4414c8306826b432c8618211218e33f406a82331bc237440cf805d219e10a40a9909f1afa013c85c80810142092403e822706120c1c188827b20fe1d5471686d107ea0fb436787471c22387410a8037064a04d400b473da0f61cf2867d0c3009e42e48658dd1214307fc85050cd84c60afa214c4291b35432e86190c9809e42b60d481d4885310a48638cfca14b1b4438a81248853430c10882331bc2)) (q (ReplayFast.packedGroup 6 0x426e02c90a10fb61d140f28011000a426a850c0590de61c74850514f882241d2863d0c703d144368bd817b00b244346c480d3229e01828c2c693179e0bbc5d151838bf6366a8bfc0bb00b21a4c091818f01ce45fa8bdd18303fe45ea8c1c1330ee605ec45680590d3e1a646a58d5501a6095c18e81ff06262e5c46782f511d12e5e4568d4b02f63554189817d1ab646040609083044e445c6a8820f172e2fc28c0c693081a409c6ab517b82f6016414f910d1b12034c03086eb10461c0438a824b22f545fe0a9814ea2f705ec02c917b1a6e03a4092517d881a02c28bdc17b1b12034c0be8dff00b2419468c8079016245e620690f71bf145de83187248db7005c05886db0da545ce8b98d7ca2eb0f3c6d4517385ae37823cac8130f2945c60d58240a2df03bc848516d863a0b42870d0e1016145ae0278233039f06ac0e751698e0602c28b3c0d31b01459607580e91ace22b46a75163810a45328b0c05901960234031915fa12e1bea8aec0ed0245456e16b8214a2b301f410a513da27a02c25c4c64f1711455e2b985fea2ab20e43bac82b0ee944be02c80d3031e048c6b5d0630e6d1dce3b989871356258434f86890d320c7410282e912d9277e34f869906411dce4b0820513be261a318c05303a912f63b989610d3e1a6425e8cd903fe35ac6b382af1ada0c7431844bd897a34a4023806b016e038c89791539ae6181c6be50ad80a642b28a7c6eb10461c540934cad90321e2225ec987097a32b44efc689140226ac4de82ef12d912f66568961130e35ac16884bd040a3362318ca0113560bbc4de44bd82061a743188641229e277c2418487097a45460258070a29f1a7c34e817521b642a2656c9870d1226ac8a7896d05d232b28a7c961038a27ea8a6c1b104ba08924efc9df0212250a36ec7db0db92e5e4568b96a29719dc8a4c697102e20ac4145147831e45168578736a283006c0228177029d428e8518192a27b200c383477393561dcc4cb82f51401414605a8b3c995b1a7c34c831c972f030c0be8d5b0d7a2e3e2fd8d608ee726ac3b989969713197433b4b7f804e006c0ea47cb90561f2a3b9d1410cca0a1c4b08689171e2dfc32a82dd0ee61ddc3be883710361e3c3af876f10820a4415381c5024232b4344904109f61a4c31c8641193213f489e8ca096ff45045c78b9716fe1a248a2876c96ff0a1c3328689054e04845bf9041228a20e25bfc69316fe18e432084fb09fa44f45c44b8f8cca2584344864f20a22e3c33b8817228b20ac3ba8df2a2870e5c2244b8f8b262e3a828c64f050e41428a0c287173219544b0868905ba1dcc41b875f17320a440e28caea27f198433b8201054944f625a849ca07f40fc3b948199036206289dcd6d115a35523dcc82b0f7144e632a828105252eee1128dd496870c445dd913918452cd65978b4305de2cd25edcbed17772eec17582f518c52eee5ed82ef177544e61788baaa26f086c3a588130e8244d686991338aae17d2898c281052144b66fc840f1c09445e0419116a24b05ec18751178446088401380c120b122b60bc88aca0cb020c3499064a21b020c34980310066346469b906581e205940a74df3850e0bd416e4ded84ce224e20c85fa906b20dc41a90468e1b1c3441286ec83b3224c09a81d92219368e6b485b91ae10766449800b026a07646df81f903fe08046d18ce91be637b47f8c0b520c937b67fb8dec91270764133912d112636fc0fc81ff1b4633a40249116953b3fc466c4893a0fa449431c864304ce0c3c0ec912d057e22b43a3830906160c443498a9d112617ec202841f0832109484180dd1c46384c2648d72a25b099c2b985f6a25310942fd512584ce0764061817f0bfe15cc868511f8832031a184c249049636ea0ecc30900ee099c88f9125225244b4157912f19c608146cf805303b144be0239116a25b0c2403b8267223a0c3a895c40d220544a61339129055e15cc0fa51298d3e1a740b88d811ace34c40aa892aa24f05fc158830ea24b01dc133817b214e0c3c013801b055e445c67181cf224708146cf512181be437a88fc30900ee447c3498a9d1552099c34e869901861064212830f0a6a0abc54f84fd1b95447e184807721f7099c2fd507781e2429a696c0b5017641da684cd2d21f634140aa8d08a1f7056c0ab8d289a5b34b46b181591a1525b632a90fa86130c247148267222e006c853894903f225b288bc06b017217ea4b6c9690d2625b402490db1aca04e449543099c5241f434f869d21ea445c00d90a70e8e447c18481ff2216336c027805302e6334466a815b125542460bf9090a22f41f488b90a70e8e38a487a911f06120764885511f99ca07fc4a4430984ce067c87f8308a22f38a41339117223b030c2fd5117804e38a413390f5049601741858311039e442c44a908321ff10142fd50fb850243fa837c21720bb02c436d87489c5338a43684d0fa1f6343c68a4e29826a4174035807101c60e7c714505d826a41741cf83991c51417600f800b0c7e18e403980b5016e02e4837830b06e20b142d58576940b103c20590f71a36384c424c3990dab011482e46d1940a04d403b86d10daa103c53f46d5826a01dc50286d101b20174127884919ca01f40588abb0e061b543a4824f04e6067c03e82170b7229fa424c08504be08841128227217e08cc01381972216) (ReplayFast.packedGroup 6 0x8946a8412980b204840c081831aaa1b5c6a48d4b01a601ec32186390586030c060869f0d321d143ed8709063a2f6c2f28b8e824304842f4812917654436349840f22352ece0908bb31b1143ce2dc8dd4a143096402c80d501621c14409874103ce177c8794bb382422ecc6ca85e903fe1b5c6b1807b0186030406a91830822446455d8d829767060c6c44abd86e20dcc032480f9056203c31641298dae04a46b146ef957a0bbc55c4129853e095c076805902521c6c401874303fe42822f4c1211b010bb6349918505d60bc460941858d262ecc62782f517c904860c282ed0bd2048406180c121a217ec03b45e981a601642f4873710261bbc38c910d03fe0182886c059000604922f4c0d300b2063c0a9910d0e2a1c6c41188030dd61d54383874303fe01840178001000a00c406180b5018202ec125827b0162079c11385e9013e17ec693510d81a6063c0a9910d0dae01648388d65024a039c0748d2900a60452886c0d30dae030405d805903f634b437586ef1046204c38a875920e2092c13d8227045208846b4507181da0492696c05903f600d40304185830a232c0c286d705da034c02c8d671b8203b48ae910d225e1c64689815302aa204c698877f1a5a41c46dd825305e70b5c17c418582421b5c321863905860bb406981851ace37048868d1305e6054c0aa8d311a5a41c436b8d671b8236ec16b869f0d320c745ed8bf1228e17846e851478186445606085faa0e3089c02c82331b3e0934102803504f601843add0970eb10bce36b8d6705da034c06080bb00b2063c838873905e60b5c4018dbb0eb6089411081ab044e367c102827aa21b1b5c6b3807b05da034c06080bb00b2055c0c790710e720b5c4018dbb0dfa08841138031011941c6076807b20e1061636b80d300b20a7c6b680ed030a42be0a99146830b1b5c14f8d6d00f6034c05a80bb00b2061488a8dfb22ae00bc01880371a3237dc04f80a1044e0fbc6fc81ff0496101c84142ed81a61b5c05a80bb00b20c441768299060e42bc14f8d6d00f644340c291151bf6455c0178031006e34646fb80a107de37e40ff824b080e401403451578dae35b48a2c0ed01a6429602c90a4a22b061436b8d6d01da034c02c9115214b018c85286eaa22b02d405d802f006200dc68c91451bed2eee06080bb032e067c5dd418582421b5c0c2837322ae37ec88a8df706fa45928abc38322c9445636b8d6d01da01ec06980c3016a0164092871510461bdc39991570322145422383d107ea445468c5157816a02ec0aa81571a6e3464026914587ea0282886c6d705320c1c14f8d6d01da034c02c8153221a45140c8510d8d3e1a7436b817305320c1c14f8d6d01da04840c28059024a1c5441186eb221a455c8b2c48d1bf9455e1b98515018602d428e8dfb06fa111c1fa8df6a21b034c02c81ff00d142be18882ed05320c1c6e082eb05e226ba838c13d215e1c92176c0d30dae016417688cb1ace01ec8ae87150e36208c40186eb0e0e41c4058910d1b3e00d41028060a21b034c05a80bb00b209b4030802f0062344c04f8233061141c68958dcb03060c4c6e042ed85da232e06981ff0496426a176c6d702a6034c09080590d26359c03d80ed22ba1c6c38c880310261c1c392813d027e440c03d86430c7213246e58183058637045a182ed077202c236bc0c3018202ec349817b1196443483886d71b8236048c78dbb222e089411380270056053c1e781531b8a01fc189918d22ce063c897873922ca200c69886fd20ca023468946d7818603048b1917f0dae46248ab46d78d2601f403f86d6a2af458c0bd8059232637546c180d32322458c06180c104b6455c6f0519380be43d41248059232302c4838910d00b21c144098719024d45fe8b19071221a05f40bd80591bfe36546ed80d300fa094c8c880b10e021c1441188130e661c64189917ea32305f43499192a0e34434465817d02f61a4c14c90711b9637fc6ca91631bb601f4129917b1b62464484c9193a32646568138e16a327030c060840f22ae38ea8c8d07102fa0a644658dcb22f636c48b18ddb02661dcc06180c101761a4c10481ef1c7200ac5cb83cf1c7616e470b5071919605ec06180c101760164349907122ce37046c0912b231e36ec88b8225044e00ac0d583cf1b3e371403f8313049a0814841518f919604cc3b980c3018243dc6e285b90bf637428c6c0310066344c8328d30a317016401b837f00c544ae349912aa0e3030c0609071231310442fd9074a30f096c6f0507185320304838918720d21a4c8138da89b43458c8bd8da0a30f41c48b18299221a05ec06180c101761a4c0f781f500560f3c6c58df91bae01f41299099041215ac70d5071a2c60a6488681330ee605ec060807f20e216e46ea8d8304b645ec6d09099041207d42b58ddea2f703048345071853245ec8c391890ae60a640609070a313030c06081f70bfe06a46db518780fe458c886817b018603048ab8e051b3637841299098a2f703040f781f5035215cc6db856b041238fa886c8cb02661dcc4568d4f22c6354487b8d570b72358486ac0c30182455a5cbc0c30182159c2ff48cb915a05ec86a8d5504ae352c069917b0c8618e40ed82c302661dcc02c869f0d320c740ff831311962e5a86ac05f21ea07fc8bd910d04ae426a850c0c10176421c0f290d51b05))) (q (q (ReplayFast.packedGroup 6 0xadc8ae90728eff459c1338d5f22ce1324664807b0d26409c1308265048e031402c8dd71b8a03540ff819f0bea155c0f385f10e821404409874b0efe085413b82faa237446c0585175a26617c28b3c4230bf537be68d82411bd708ac35b4d5b8d3e1a6c0428221044a031c0d5917a999304e409d8deb1992356c13391751bfd356e6ad812122ea37fc187830b05320c448978d94999333246f782671abd37be8b38deea24f08a40ec4def999213246f5813b027204848398df904ce0c3c1858299062244bc6c54deb9bd645d46ff8267224e37ba8bac07b05ae376c042914d04c245d41128dcb1c2e065c0d582571b6207ec8bf88931c4545fe02c80d7080e17c42ab84230bfd37ae6648d5f04ce13246f59167883e17ea6f5cdf904ce449c6f54cc9899201ec16b8cc9010a45341308225032e06ac8ba889322cd45ee0708244a2eb0214130822500561a4c20f83cea2cf01647098dc51b52108c06b840904ae07ec2ff85570be1459620c915784c217ea88dc705212e0192090c0d5024142866b08e0501da0b5c0a150799aaa355c15183c2a0eb1af44f742f985ae1a242dc84c909960a8c611821904360efc66686b905f141ce6ad84c91aad37d66b0840f1aad368e409871917753686565840f1bc1318e36b8c629b0b1a4c8394d5f8d2637fc81384c91bf1332656584c91bb5318e6ea82551c09141e35e8506977701640924bb38ee62af66d18d7c878716e41e147478d261af42648a828daf094c8c34641853207ba1ddd0970f610be60d381a50bb23f82151c25305ae004c00a81430776086a090c0c3018217ec17c812100163624320812122c6002c17c86d70d3e1a646cd8d631b060c7416b82a317d9190617c8d9b00b21b5c09082f90016458c2db8d890c82360c151c5b90d26446a14ec2a3053a3f82320c747097a19046c1475da2223542320c2d70bd61d244128703221a02c22f5c21904e22b3217cc12122c6030c06080bb0d3e1a4c34c869b0bf6002c18e8abd05f20c4c13c8e051baa181470185eb005606a41e7823d1bf216e455245eb8242030417ec56b03e10be609080c3018217ec00586990d3e0c7455e91630b6e1b5c34d864105fa35f46f086b7047a06a409091630dae45cc6be80c100b207bc6fa829905660be46b0877f01da1d7217ec6d70242458c3a380c3018202ec02c86930bd6420c10282fd03de36845ed802b035216e48ba42fd8dae04848b1874700b217ac058870710061e0438088230e661a4c14c82fd05f2178425e8c4b0272063a320c6d70242458c3a380591ada38142f580b10c82420a2f5c5e30bd6318a55ec0c3018217ec13b8273157a36147024abd84e609dc55f827304ee030c06085fb0dae04848b18d8522e5190610287051b4a1904409917b1aaa1c6414c915c8e131c0405846b786260b5c59546419b4a379c159917a8b6f09241268dd48243030c06085fb02410c9e3a38d69033e17c2094c693081a433a090c12102fe04a4109c21304b2096c6e042139ba2095c702412981aa04840bf81290dae030405d8059064e37446be8d9b1c0a38ec83a807b01621c0441186eb0426378411281ab1a5a36da109c6d71afa01ec02c907501621c0c41287490e4602d434982d7033e0854113907904260502193c0d5024205fc09486d70d260c9c6e58dff1aee16dc6ed82d70c82103c8ca46418b6e376c0cf86d71aee01ec02c869301621c0c4128749043616e48ca45b78dae35dc03d80c3018202ec02c8693044a00ac0cb81ab079e36c470b81fb006a103c320432781aa04840bf869f0d261a6418e83270d6e16dc3848d811b82371435e8abc971f0c4c6274709971e07fc3844b8f8d321a7c0bf831d018202ec34981971776089435e8d831bae2af618984c9189d1c26208805900f602c438388030fb21c1440987410d321a7c0bf831d0be2079414c8b8f157a1c246c584c905d92e3e2088df90992179c2834abd86261c2603d841121411ade34c869f024205fc18e84110dae030405d8d671ada358c6b486bd03fe0c4c11288e9032e4282193c6990d3e04840bf831d08221b5c03e83271ace35b46b1819f03fe0c4c8504641816217a62f887010aae208c3758abc8b6f030c06080bb0d260ecc1e7802b044a2b2a193c41101aa016403d80b10e0e200c3c08703104a1e843a4812102fe1a4c813807b08221a4c34485b71b822eec6648df9099216e46088217193a0f041e182d90d6e0c9a2dbc6930d121af416b8c1305fe308c26484c70b6e16c46e28ccb05420a6c7f045e58b723042090c12902421b5c06080bb00b235246a78d5b00f617948c085e91aa2089401581ab1a9a07ec8a38d6104b2190406a85f08c83030c31c86410aae15646af8371073612722f8d08f03cd17a609080c301822e3c0908d4f04a204a46ad91810bca1b5c6a4807b197a0164349868921ee355c26485b9193a304435b82d91a96034c0588703104a1d243d0821707820f0c193c5d9064e0ca47f04129824206046a781ff024206046a781831aaa352c3218639058604a45a182ed0bca1b5c6a4807b04ae034c02c85e90e8a1f6c38480b1077243dc6ab45e984ae079417582f1159d04a609081811a9e17940c18d5504ae190c31c82c300b204a40f385e50dae352403d8d550d3e1a6418e8bdb228e35842f890a08bcb030405d8197033e) (ReplayFast.packedGroup 6 0x37848b982a320e610bc1de4ddf9bbe43ce21190fa9bbf377c86bc4230ab9377e211807b1bbe37048ab824b21a237526efc07b00b209340588703104a1e843a487230e02208c3758423027a1a4c2fa8ddf05ae41cc0a18013002210bc10c83bd2205377e21185f50bf609848638565070a377a868c19f0bb1431e03d8dbb03fe44cc0f050b38c0e0c8a839c13d00f601640a18003002201941398214a0e3435c6f050558d260b5c35e8c128bcb1a4c6ed8e3b204e0b5c2f28e169ad735ac0ca4e39a18e02c270dc251210d37d6349808521e6240a6d8c4151bf5357e0ab8746997b20943d043cd810e0f32368c6930812101c8ca41e180b202c438088230dd6019400285f0827b03540f086d1027a098c894800a827b1b448b18cbd027a1a4c813855d0b6e44b46af46d183c237d46d8849b21a2177402f86d09b6337d42ee813d0d2636c4703d027225937d665e813d064643ec6fa4e05a1f60c8a6fac1e1027a32f434981210a26145403d8dc11b12409c24d9157061237e46aa8dd51abe0ee4076819f17761c5438d882310061ccc3a681910272086a6d8c2131abf078409e807b00b2126c8598d5499931a4c660c087079d32f621081e0827b035409e4b438b722eaa09ec693204e04f255dc40b0aba36120d0c379086904f60f0812100b21a4c09e84050a2614540d0849b1aae03b4092871510461ccc6c585eb862606520d0c1e1034204f43498121080a144c28a82d704a601ec20783b91686157455d87150e36208c4018d9b0e661d342f5819496870ba434f86430c721a6424d82c316860c745f64cbb86262fb23bfd0f1032904f60d0825303c201ec02c80b10e061c1441288130e461d243d087190efe04f424d90711aad1dfe0d0825300f60164058870510261c640f08421157615743bf4abb80b241c40d3477f83c210840d0825300f60164058870510261c640d1819f034a069c2ecc2190be90a6e8768d58843301642ab81ff0be1069e24d8d60834b01ec14d413d85ae094c03d868909960a8c2dc83bf0436237410c8c2307a21764008819b034e069411386b9027a054c0458fe11976330402780a68bd3105c2128e2c83431a4c81381e10ab61dfc0d0840f1b42126c042914d1bea441414f88cb1b1506863bf825b03c201ec02c80b10e0a204c38c81a122c6126c8388d5083431dfc12d807b00b202c438288130e32078415081a30342126c14d8d568343078412d807b00b202c438288130e32068c26581a08347016424d90711a9d0686042825b00b202c438288130e821c04411875505d2190c31c86890936123416181ff0bd2088c113827b1686177c2f881e903420a7c65e81a28bd31c1440987410e02208c37580590056065c0d581e703ca155c14f90551a9a0dcc2f442a184b601ec6dd849b05411dfe0f0855b05d2190c31c8de11c3a02148a68dd10efe0ee424d82c31ac22d0c076829f1b362eac09c912e8eff3784042914d1ba20ba4109807b09360a6c6b0455b884a156c2aec2650bf5156e212824d0936455c6dd8d5105ff07fc17cc29f21350a866a8829b81da0a7c86141e18d26409c0f0829b01a6365214dc77f03c238ec70b840f053637fc150800b1b950a863bf81e11c760a846ed807b15750a8603d812100b202148a6825f1b9608941878259032e06ac14c8db103f6423c0f2429b8efe078471d840f00f6016412d80b10e06209439187490f420a6c8b182f91bb50a6e3bf81e11c76103c03d805904b602c438188250e92372c14d8ddb0b720b5c0cf821a853707846e5877f1c76103c03d805904b602c438388030f02132c666868903fe181c30086051c4638e466480b7018a0e5c22483d10ab6157417f8c2305420a6c665c5b51fc1157620780b10e0620943d085e10bce0efc00a85f08ab7180403d825b05aa068c2ae855b1fc1332609084151ab517a601a806480ef01dc6df41e18d26409c0f04323826a381217dc03101210786264877f229e01ec70e85e903c2375c17d8df904c6357c6d442fb8efe132470e86bd03c2375c16b89ae83c317a4123877f099238748a7807b00b2097c6fc86bd01aa02c438388030f020bec3bf914f00f617a41238059099203540588703104a1b4c38088230dd602f48a68dc503fe387412f8df9018a44dc66584c70d1204ec16a81a30aae15647f68e1b1c0e0e5c01b837100ca0c8c1be80171c2a078424990c320e5068e058870510261d042f881e903460a843008fe08bd31dfc2648e1d0bd2375c12a914f00f6016466480b11abf034c6c54cc98efe132470e85e91bae095409080590e0a204c38c8741199237e4187829922ba357c6e24cc98e0e200c3c08e1d04aa0b5c35e82fb85f60c4c6c545e98efe132470e914f00f6035466485e89b53371455dc1ff157517a602c8085229a08946e2802b032e06ac12c8da9016207ec01a85e8a26f1dfc89b515d80b207fc8435137899238743038e12999302fc3bf84c91c3a453c03d812100b245341128dc5004e065c0d582591b5202c40fd870510261d040f2829902620c3c839829f1bf11dfe34990270efd1d2e84b874a8eff1dfc664807b00b2385c8ae841922ce091c13282611b96376c06a819f03fe45d41dc9136a2eb106402c9174a2cf224c8aec77f1c2e01ec02c8e2301ae101c8b380c5048e09941308dcb1bb607fc0cf91749abf)) (q (ReplayFast.packedGroup 6 0x86621185f508461a4c09085d9010622b406a81510bf60984073824d00b2155c0ff889321a601f40cf874504321f6c38e82a30eab190c31c82c300161dcc34f869907721d52449c2f91aa11766126800b1ae2359c06a81ff0bb2126c17c8d488bb3002c8ab8d69033e01fc06a8d7702521762262c4c51fc10bfe6e282ff1aad1e863498083024205440788d33111a36ea3aec0591ac2351c6f08dd1053e00cc0cf848d053638d438a871b1046200c3858743021a07ac843846f0aae080c7088371072238fa391c693010604840a880e7115a002c3b9805900fe103c2dc8dbb1aa20a7c091871b10061c1c05880d31b05179634980830242054407388ad00b2378471d829b00fa453c38d88030e0e02c40698d9a8ab7002c5d944299aa244bc6c140a7880a002c3b98059014e01f4058870510261c6414d85b91b8a0a8e09e8d56853701646b0813d1ba1029e20280c5017e01640538dbb1aa201fc14f80b12192443a0a0c5b91aa104f614f812280ef002c09086931ada37540418076814f002c09086931ae2375c03bcd5302a1002e06a813d00ee029c14d8135001644140ff81408537029c03b840521f5029e03b813d0d3e1a4c34c80a705360a8c16b8c11182617cc18e8d9b056f0c4c5f242a380ee0a6c3498e06853701dc14d82a184ca43fa14dc29b014e01dc0578059054645e46e08dff03fe126c6aa80ed17761c5438d882310061bac3a1806121a600dc2ab82a0854704f434f86430c721a6415b82a28787126c16142a385461a4c09e80a705ae372c0ff8ac4854701dc89581ff014e0b5c09e869315890a6e0538077080a0a8c09e86930c8618e46fd855d05ae37248138e13081a0a6c876829f05862e8a15bc49b063a0b0c0c2c2ed0309029e03b813d0d3e1a4c32186390d32029c8a781a3081e3684042914d056e0c74886902709360b0c6fc83c18626061215bc6932329068e34f86930d320c8c6f08085229a374418e8d9b03fe0c4c56b40a780ee02946ea8acb081a156c6ed40a5880a455a03bc13d014a029c09a800b00ee05063498b090bc22c12053c0a504ce0a8c090830f014e09240a08893053201ec6e482b7222235620a0c0a7049204840528267061e0a6403d805903fe423c84340a7854602941338ded02420c3c14c830b062201646ec8085229a41f41128dc9044e065c0ff824b20410296151813d00f6016434980a722c616dc0588703104a1c8c3a487a1034610a40a08dfb0646409c6fc8df50b720f0c1e08013002a0f4409f821702a6089c1158d1901c202920a0c5b700f61a4c16b88d5028605043ae801101d603b40a98215044e08ac11490f7157641e482a849b0bc92aee6a38d271b6e014c6ef475d8d26304c60885e11c5910a605391631ba6029c8b18dd50b6e04f434f869908521d56176831d030910a68b1807b05320acc3ae41a3854601ec02c80a722c616dc0588703104a1d2439184290eaa068c6fd475584ca0a8c09e807b0d260b5c46a8143028200440758153042a089c1158229112634f468f8dad0aba014c05c809e8853458c6ec81a388321572053c2a3027a01ec02c86930852084c05887030e0a209440987230f421d0405381a31bf63704191902703fe37e486983c30aae0c94150cfed1bed068e09e82130d260b5c60890f70346441c6e841a380f604f416b814301ce1a4c609812100b207fc84390d30532179c09890a0814f0a8c03d80590852084c058870710061f6438188250f421c0441186eb027a048434980a71bf636c46e08dd5204e356c0ff8df9016e068c7f68df7006e0c9403283bd06e60df41e88dfd088e123428a85031bfd068e0588703104a1e8431f86390aae15dc2f883971b3d029e03d80590852084c058870710061f6438288130e3204f40538dd103462aea053c2a300f601642148213027a1a4c0ff9073054202143aa8557014e179c58440a783fe01ec02c80b10e02208c3758d85014e3fb40328e1106fa44a2150c429027a1a7c34986991bc20a842f286bd063a2e3c6c150738d26376471690e90eab0214058870110461d5471c85f10532065c1768223044e09ea6efc0e1013d2aee2838dca885301ec21184290492377c55d90d11b812aee03d805901621c0c41287490e46108c09e869305ae23540a181410022054c10a8227045608a42ec8aba9bbf0a8c03d84290492108c8688dc88853108c21491571ba910a62148423049a455c5658dbb218e0dcc03d805901621c0c41287a1084604f42fd85f5016e08646cfc449002a423255dcd1321ce367a368c3d1089110a61518dc91bb237ec12b808504c208941108197044e440a151c13d0d26190c31c82a3080a102c20386d11b0a2aec87d9027093637e46e2855b0586355c16b829f17450a8e6ef82a30016181c214407783fe01da151c6071bbe41cc8b18c6300f6016409e90b301621c0c41287a10e921c8c38088230dd604cc15150739bbe42cc3039073010a377c109807b00b202c438088230dd636146e881ff014e01941c191299c6a124c0d28d60814f01ec02c80b10e0620943d08723027a00bc0038003000a00c41de813f2206349c1e88153044e029a839cddf042641ca881c07b00b202c438288130e8204f40ff908303ca0a64176507380f601640588703104a1e843a487230e02208c3758ddf027a04cc30382a39b0a) (q (ReplayFast.packedGroup 6 0x360c68a831302ae297450c8a4514d2299426585cd05aa1ae466540a5801633f46728cdb0b720b5c65d406d80da098488e869b0d3e02141308221044a06ac1228227014a093403d871101be108c06347118016338c66d90f522160174189908280db451c03646d79b0237ac689406d80da375c16b800b19de1a7c34e86930d320c746c583130116037c02284c5084a144c2ad85390d6f0e6403744c58d262f945f8800b19de1a7434c8e1709fa2f9c2ad85328117375c34f869b1bdd01b60458419049a01ec005869f0d261a6418e84c519c636ec6c080e305ae0c4c06c88cd17da2f941db83b909922f840588dcb0e02144c4118515087a1ccc0c9815502ae34c4689804d00d9131634c869f063a022c20c824d0d260c242898515042a131416b81210d6d1aee21e806e8d6f002c3498cdb21ea0c4c5f68be5077219060d2849b19ad1316005812119c9085602e807b0d3e1a7434d824102e6190416b819f098a1adc685822b019e2cbc10a83b920b91ade35d82d7098a1a7434d83130d6e2fb468783b700922f847f484008d77002c66d8deb19a1190603d86931a2a360c0ab80cf062617960c98a6514ba1ce41dc913c8bc71c1c05843098d321a7c18e82b702421a7c34e869b048205cc18482d7098a13246ca8deb1a4113163498be5165a0c4c1158d0a86131a4c68a8d831bb6055c18984c914b90ade005869319ca336c54e82d7056d022e2628dbb05ae0c2434f869d0d261a6418e808b1b02037c022831317ca13242f18dca898b0c24126869f0d3a1a4c34c831d0116037c02284c50bc71094289855d8a72156e259806c898b017403d842905ae067c2ad8703104a1d2410a82270989156e2ad8d8f1c4603648be455b880e4402262c04501be020434e869b21be028c86e839307f910a634c869d0a6a1a4c6c18ddb1bb20c4c264851b1889022e34c869f063a1a7434986430c721a6c1ff81730116109417fc5130a72123c16182fe81171a7c34d82410d3a1a4c34c8535098a0b5c21484c914962ff46078be5165a022c0c58d0a898b1a6434e85351a2a360c6ed8dd907aa0c4c28d8c308613093403d800b19c633cc672805d01ba101c058870710061e0416b800b0d3a1a4c34c8cdb06120c4c212851305e614e414f848f19ad0f3e6af8cd0826b132482a813485ff1a7c34e869b07fe05cc26282d705fe156c14f8dc91b020f3c689455b9a9635641e78d06898b37646c18dbb1a2a35441ea8157053e28e2214cd211b2a388c1e7c15707aa291a184c6990d3a14d40058693153a33d46798cdb0a36303a17fc69317562e8c1db8b9e85db0b5c5a142d385aa1ae47f042a3803a01aa150d0e101210866022806e84270b5426586b90b6a16bc7f041a38d760b4c26241359c761a7434c8535026a38b20a8cabd097904d634982d720aa303c28d8d9a80eb012c03a4121808a42a2053c51b0a0501de4018710801743dc03b800b0242098c18782af13be0c2a005c0d502421a4c05382470016020c0a88027044a0c22005c00b0496359a053c0a700ee002c3b981a30bc604d20d1c0a7080a43ec03b40a7814e01dc0d1825f042601f403f8dd68427002c3b98077014e068c12f8267026a0164058870110461bac3d085b91b51068e3498083024205440738027213e054c456807700b20c2c187822506220a64214807d01621c04382882310261ccc38c818f0246352a053c07705d2002c6b88d67014e10142078e04814f07fc0058d7100fe01dc090805901624464382855b1ad2204c133874120b60c3a03bc00b0242016434980a71ada020c456815101aa009c01480e7042637e41e780c5080a107c2098077044a318c191807d034602c2109c00b014e44ec6b68693010604840a880e7004e03543b9807f042637048b18dd50b6e16e419182650542086214dc4250ab9086602c80b100b21c1440987190c82048a109c0a7001644ec6b68693010604840a880f11a6e035444686eb10461c540738bba8347016438288130e32181c0928d58814f1a4c8138219014e458c2ad8693010604840a880e701aa22b400587730dae016434f8699042636146ab8dd700fa068c05885f3063a443418989c08427086405391630ab61a4c041812102a2039c06a88ad00161dcc36b80590d3e1a6403f82130162103c1dc831d1b360c4c4da421380161dcc8b182a28347368c38240a78432084c38d80d5115a0bfc10c82130e36020c45680d50d2604840a8802701ce029c32186390586002c3b985e5041a0a6c20783b903450a6e88b822700fe1a4c041812102a2039c84f815301aa22b402c80b10e021c1441188130dee1bac38c829b05da46340468d1300c208cc89142ed80fe0164058870510261d0438088230dee089c005877303fe420c2ef82ed0be207a41db800503320a7c0488d4d0466341a2f2c693010604840a880f101ce00a484f8153115a1c8c3ae85e48e37002c6be855b1ae2359c03f840f03fe0354005877300b202c438088230dd61c6c6a4829f0bbe38e238dc1ff01aa002c38d80ef111a34a238dc0850016016469680611aca00bc01b81ab005a0cac6b745d98626063a151c70510261c645dd814182823582053c0c5044a029a10cc4230aba108c2ec8083115a048406a869302a217ec13080e7049a016410c8dbb1a9e371403e81250e36200c38387550161) (ReplayFast.packedGroup 6 0x33ba058c06d115a190c31c82c30d321a7c18e82c6811704f4058869f0d3a01ac85480b5011504f6078905120b104d60748122825300a41b14125801633a2058c04701061a7c34e86932281022e0bb909e80db01b48b1808b21ae0542052c02b06c5022e036916300161a7c34d808b19d637e46ea90d7064616e405280e3016201bc0238049008a436c11e8d0f1a122882058c323001633ac1d78140814b022c03690d70249022e34c869f063a01b48b1800b014a33bc6c58dd701160c4c16b804501be2fc45f684c50536178470e40a58d321a7c18e806d014a02c409a80e3027a0b5c09486b6827b038c34c869f063a458c6f08d8306260e6410c8d83198a1a7c34e86930d1205cc1098d14826b01b434c869f063a02948b180b120e20b5c094813500d61a743498699016a02e42898539096601c209ac429026a0b5c6ca8313042904a634e86930d36011c02290db009634242008a4b14a20edc52340b1a1ae01b2052d163056e0a6c05240a781621c1c40187d90a0501b60368d6700ba35c403f8d6d049a12f434f8699063a358c18980d9014e04a40a88d7d010a103c8a981a52106089c2ef8223032e17c2094cd6d1ace12f4321863902520ee41e183c0825303640948d73034a069a094c4250c1a17d42b28d7a814f01b46b686990d3e0c746b3824d1ac603646bb81290626002c66c80a7034a069c0a88d7d010a04f43028d7a834f017420c85fb0bea09842ab8326834b002c66c80e303f208046b28ff71af5029e6bb8d63001633646b884bd0d3a1a4c34c869b1ae614d428d8c45076e30c409083fe80db01b46fc807b014e44b40d28d8901b2370402e824b01621c0c41287490646002c675812501c60ebc0d3806f1baa006409e41a78496002c675819f0b72085c114822b1b4a42ac68c41a5864605063028e02827b038c34f869b075e3fdc037801d008a091411141258646181c6fd40a79bce3704125800b19d6029c09e80e3073205040c28da5033204920c9c2610bfd0496212805d0bea155c24d81e71aaa1d1407687db0e3a04920c2c04900dd05060058ceb03f201bc0248da4827b109434c869f063a445434e86930c8618e434c85130a7212d424782c3059d029e6c486990d3e0c7403d8dff081a132405391650832036402e824b01621c1440987411baa04f4125805d04f244d209ecdd5001633ac071824b00ba1a7c349869b17ca312c1078b31210608f41008ff71c05029e6c4807b01b201741258dff081a02c438388030fb213240538dfa80db01b4126869f0c8618e434c831d027a05046e28e1d1b16017418980d90326385c0c082c31aae2f6c14f85e1177d050609e80c101761a6434f831d00da190c31c82d303020b0c0a0822105fe08cc0c28d81197e366c6a58d7f053e07e437781a4830b089c321863905860614265824d00f61a2418980d917b60ee40d385b50b5e0b546618d4f053a069216acbdb00ba420c2f081f9177e0a7c6a641a79ba236dc02e81f9210506960c284cb0d12069c5ed41418c8618e416186990d3e0c7412681411b02360c6cd8d4b053e0bb20a0c18500f60c4c06c8bdb0772050402d80b10e0e200c3c082d50b7206946dd42d59ba2378414f82f285a70b5418442158d262f945f684c90b7238ea09ec6990d3e0c74036824d00f6002c34e8693027a33bc6e28e1d1b16017418980d9042a02140c98e1705a6022402280df079e144c2ad85390bd21ce44018707140a02c21e7c4050bc90b4e6c580d900f61a7c34e86931a3605cc17f8157018a29a453285130be614548514193801633bc6c58e1d00f61a7c34e8693229e1af40588c4f17e21c0409c882314d21ccc86d81730326037c28d85191c26400470a42159b160c4c70e86990d3e0c746eb82d717da17845f8413d8d321a7c18e806d042a0b541e7813d0016048466d41a78b6a16bc5ce82d3177d04f6042824d00f6002c34e86930d320c4c06c813d1ba2338c882804501be069c289855b0a7217a439c88030e0e02c402d849b1a9d069e6e88417210904f606c8313010a01ec34e86930d32017409e840f01621c044118733034e011406f85e50a2617a42ae45e580ba021406284170442089c1198607210607e46d641a781b2103c0058640827b017406c8313010a01ec005869d0d261a6467e804501be1794289855b0a7217a439b88130e32069c076813c8bd3145406f80450326054c35d80a08bcb017404280c50bd20884113823320fe07e46db43cf89f6093434f869d0d2605cc17f80c50a2614541e78d811b36443468580cf034a126c6a543cf80f60c4c06c85e51a26055c43f83ce8bcb01ec02e83cf02ae349c20781a521d6341a1e7c6930bc90b5634c869f063a01b416a812100161a4c67e8cdb153a33d418986bd189d0b5634c869f063a1a740b982ff016e0b5434f869d02e60f3c6cd8d950e8e2cf468442d58d261a2418986b905aa3334690821382ae29745228a690426299235cc6931c76349c264815714b90f3e0058cfd19b60f3c67a42ff810a1a7c34d90bd04410b5634984c920e9085634c869f063a01b41348309014a085404080df0842031a10ac06d0d321a7c18e869d0d3609040b982d50dae0c2434c869f063a093434982ff082e144c28a821485ff1a6434e83090d26190c31c842105fd0b5634f869b04821a4c3448de1198a))))) (q (q (q (ReplayFast.packedGroup 6 0x1e9a679c6030d7d33be27e84d099d71eec2394ce98cba19e2672c25f0615338e40c84730c3a19e266fc45b0851336e230848699b312b42994cd78212058266ac6d30b693346413828121fa0b82666d1490ce9332e35c87ce998b0a04170421f8356087a65fc07f00f232fa625c07f00fa312a661d1490cf132fe21883e4997701ec03c8cb98316057a631c8190cf1312e29f85c2988b114c2694c3184be4492608c07f081e1c225fec08102e52fb635886b307f92f6e2758480976701440504bab8072016c0668b9f026a2e8e10886f6973f056c0464b8f806e0354105837f00c92d0e06783d7007a024259cc0cf07ae00f41504b3589e605da598c0450141143e287846108512cbe0bc80f7029114de2ed84008a6314dc3528530965b0a7c0914b2b88c2139c2848428960b034401e83dd012115c61d680728adb15b42b8864a959715243254ac5866e0cd619a864a957b1cf40f34abb853e03a416084e4953b10541b84a7f823613dc0b94a6588b20f02525c39d00dd29161c88370947310243844a2182fe031a50cc02702292816018837907ba277e031896da2be023a456c211216d224e12a90d8911b0314223487f89ea1ad241bc183105d005e0c885fb002d20ce25784590ee105be0bf816e9063064404786f90e6920be1338ffe905b1c3c37d482b877610d2414c03100c1209614082da90470f7404747d186221f4240dc3a900e1204e27a84829023038c03547a180aa1e82406c47d06c1202e108823e900700ac0ea47fd8a3a06423fbc1af03a90fde20a844682d703840b583f701410c6618c82d08feb0c6435a47f3a1fa209a3f8c32b06b91fb6015835e8fd71c2485b47e388de04323f0c2670bf91f768849177027d1f6e23e83648fb302d418747d185320b1a11fc0ed221108ee11f86b104751f1e2e785b68f8b0cac1c883608f7b1eb421a47b5a02e44223d5c31106091e9604687a50df51ea684b80688f4b425c03047a188fa1e7e19583608f3b009c0eb4799a0c644223a5c74b00c90cc62f2871906290cbe198832f0c9508e6027823907f6028a3c9c061212a138a3c7c76b0ebd1e361cf81848f071b742dd42c18e86405c09142b9857218f416042a180f20a822f8c05d0be11e0602e8e388d871a2c361477da00e12723b9c33320291dbe03e915a8343035c0d045078822141a3b4c68b21dd1d7603c91608eab1a2c7ea47538cae400a3a4c65720391d1e029902285f701e417d47458d2225b23a0c6911be51cee34590408e73014c08f406580b20192030c05900c1019e02c806680c70164031406980b201a22e0c68d0b81170e34685c28b7f1a342df45bd8d1a16f226ac68f09a9134634784d0899b1a3c26645538ca2154a0f2c05d03c9024603c8090842f01f410b413f80f604fa0a1c07b0285023603c808c877f01fc1df41eb80ba07aa0f3c05d03cd07a602e81e8824f016c09343bd80fe0ef2047c079011d1cc62188fc4852b195414a42938caa0a4a14bc655052d11de329847688eb194c23a44738ca611ca148c6550521086e03e821a8cef193c33b46bf8d161afa16dc69105b5134e34784d2899f1a3c26742e18d220b8216fc69105bd0b7634882dc8cf7193c33d44718ca611c2360c68b0d811b1634586c48aab19442aa454f8ca2153a2a8c6510aa1084e32b82128e5f206c408472390361fca390c81b0edd1c7640d87ea8b6f20ac2db470f90261c3a384c8230e111c6e411879e8e331e3c3c647158f1e1df2388c78f0ed11c1e3c787528e0b1e3c39847038fc61f82380c7e30fa11bbe3f187bc8dbb1f8c3d546d98fc61e7236bc7e30e5d1b4e40587fc8d77202c3fa46b990161ea234bc80b0fd9157641b855c8d1320dc3fb4687906e1fc2342c7830fb91a0e3c187c68d031e0c3da46418f061e6231cc8030fb118b640187c48bf7200c39c455b904a156a2f9c8250f2517a6412873a8bcb20cc34b45bb90621a5a2dbc8290d2d16d641786968b5f20b434b455d901a18b200bc6d9002d156e369801689cb017470d44e381da048e02d812289c3195489844df8cce412a265c669209d0876042821c898b014c81544bd81c63f921e4c0870791028e04080a28797021c1e54225810a089210fc085043d122632b86808907196424144878d261382242c69309c5120634984e488531a4c26f40a18102028204fc081013d0f3e32c84888787196424243c18cb212021dcc659090d0c9e32b86828647195c343431f8cae1a1218dc0831f9d052e041814a8293020c0a4414f8106053a184c00b14fd0bfe0718ff685e7002c67a42ed8016339216ac00b19c50b4e0058cde856f002c66d429d8016335a14dc00b19a9088e0058cd08443002c66c4219801633e20b7c267223d05b60b786b302d908562ed823c842712dc801420f849a0364189827a834f41ec3a441a5816e17f20d1c51308c213920a8c31f0d4e0c6a058c7830f49022e411872080db01b4058808b0249050603c80cf045e00ec046413d802e1b743a240b180da002c0a0806d001604f405891630b6e1a6434f831d00da022c03f88ad001643d466b8cdb00b60c4c0a88cd501d2068c0be8cf5081a42c20d1c00b115a335c02d90af213d05460058ce519721a7c34986890d3641940788cd1048241641158b35166205f459c8b2b0b6616ec0d18cf48283022c675413d8116) (ReplayFast.packedGroup 6 0x151c016514d864a0f4c1de51478aca42123d2c0cb0f49439e20e90e68bef03dc84845f58bea03142fb51418bce1b0441d87210e460a9431485608d0f14f43f385e70d0d44f62ea854ea03b197c29e901d0ced44ae0ad912aa27713d41dc447188a611c287bc19921ed44de0818d1e9aef35dc292452d89ba052a295c52b0a5a1ad2182c299060944d60ad81551d6544ce06c8d64a26303a4884512d9a4e0d72895c22f011944a62e785e4a24f13ac1ff512581d21e62891c15b019a023a88fc4f71a1144763878724905b00e4066882ca23313d422c83b8a22f0a7c4655115845e0242888c5030d0a1c7a887c19903c9157e2f3855ea21b1c4414b51078cee40ec149510581aa07fc12587091aca1bac0018060a2071b2c29945f1833e17c2880ce150aa9438e12890e2a1ff20d45c447578bd21d5a87bc1f9214143be22c8d4aa1db449c17650eb89ea2992874c61f052539ce0fc8e72a1cf137428950e184ae0be286fc4f51a1120b60ad882ca1bb197435f50db85de411a869c81721a31d841484e239c4619ea416c08f105a0432865c03700c60d361a685f30dd93f162e78e3e8cd719ac1628fc4a1931f9c863ce1505210c7e364831e85830b040f550bd8bce1afa85bc719108135561738d54a16703a46b250b19df2082c72450af89da1ad2855cdf3227142a6035801d03dd428e84a8126a143092c2f8509f81fa03cc0b8508f82360454846c4f70781422e025908aa10f40441b8508588460dc283fc56b101141ee1f79079865a0f2283ac24f019e4362839d04d03dd41c62648142a0cb118c19d864aa0bb03cc82dc01d0229415626e90288a1f059408f43c589d60f1428747dd81da05543ee504f896610ec297504b85ce05cc59a80f120ad41062da86d30b7940f636987cea057260c49f90238212276a810c1f10046031a80ec8170fd2153a80dc4590ce2192a80ac6cb203540260238070a00f18a414a50038a7e153a6fac61d0c3e37d2800c4f30a693fa62308d33085120fe2e384fd107e189c30e85bd21261afa41fc4fd0b8e20fc7f44fff8cba19d2690c5cf094216341a38d209fef16d435c83e89fd313f426647318f061cc27f2c2e70bb602741204129803604a27f0c2f10629381e32a8e069fab3e047c385b91f21246636482129147228c2c789189f9f199c7e2c6c9064d3cb6065803105412af655e80649dbf193c2538cc29d8708bc7614ed7885e183a75ac53d0ca23f82758c4b7063d3ab62198dec9c7f35dc2904e3b896a0c7a71cc43d0a7138d627c83fe9c5b3b8476c81571d31388e40b8761227138761aa844c9c370a4c38888210cf1385e0408deb803202140118dea9c2b1a5c3b2486b8b1621aa709c27f052537e61728081010637e268fc4ef1a3d384632782f50ea933d667a85e49c0f40242704e05902e1d842704dff8c9e37fa701c53f0aa1377e0428ddf1c06055c0ac8ede9c07377c04080851d2e055475a4dffa29237ea6fec4ad0a7137ee2cc86769bf313cc0b94ce38c9e128c2dd85af0dde338a6fbc58f0aa137be229847290c3021c04184e91bdd214e4238853021221826fac473052637ce38887be94ff02040108019010629fc0b64def88b612026f6c5b50dca183a6f5c1d5048537862da86970a9d377e040808501063ab4796815b1dad376e00c802303a9376666a85be9baf1a442db4dd58b9e171c48a4dad8e2236b2373c6e71041374e14090349ba3021c0418dcb88c212026e4c03100c6457c17d478f8cc20a1c149878f054d371635786b102e53706330828705d640f218fc669063d36ee0ad81551d6133ae67585ae9b6f34c42384db18d660c826d6c8210ced36a60ac8eba95fb09740d881f095e342540914ae795fa2bc41a28ae68373108480941b7836e06e43254a45865629126d2c3cb198213ac66d4da380fe10343844da184163e3a6cfc25721b1366e28b85049b2b05ec0a44d8f8cc61b026c5c41508910b6634882d9101d1f9e2e787e6906b20d440a4d8988a6133a2a9c53f0aa5361625586830de9360e3638669096a0b1c18f4d8180620f540474d7f80a6046a0fbc57303ed35f62dc83be9af7457c0464d778e0616ea6b9c0d7080e35923f1c0410fc535c6042825f018d35be23784a88e1b0df4237870d00c535b607480ed1d1d1c36386810c9ad3156c3764d678f0e0c526b2c05b2161358e02b81d49ac3015c0164d5f8a8a19bc32541a7849209ec0d39158842f09240cd8229042d356e06280b903e200740374d33883634ca6acd0cb024d0c160bd825f060920fe380883f0f9e1b4c2f085bd0c361afa6abc4ad09660d723c4d02f0f11355627c809d02ed354e6a88ab50b1e2e426a8c5990b162aca3f3c53d0aa11a1e2b086870fcd353e381883e9a9b1b2435a4d4b89de0f0208fc0f10291046608f801b023135262e788269a8f1b4c67c4d3d88b60f0269bc4bb1a4d34ce199837099eb1c140b043e38b4a12221b2c345085e312c67a83e286b70d6c00f8364814703840514d318dde16ea696c6c71a5314242994d2789d2116c2414d218f721fa42a7862708e1347e22c84ad090533e62e38cf89a37116c1dc4d1985de0b7a2e6c5d1197d17062e688270d12170268ac6710579344e22c83c29a1f09fc17882a69a1716d436985c29a1311642414d078eee33f6817913899f317842e04cf58d12)) (q (ReplayFast.packedGroup 6 0x464c20051f38802038422648af821a22bc0c84fd9904e1f247ec51f1865a0f2a70dc65d1c3520fe1db883ea3df165c33d51ed89ee477622c91dca3d7042488a4c9d8d161a3c64e4d318cc234c28f4c32d0a512cfe2e985cf167d45368a686190c4a386a868cfdf102e18a486851e78c3e431a8f2c04d013d478e27e86c28a43062c29051e1893e349a8efc20d20e9477625883c0a3b740bc80351d98cde151c325514d8c9e45328ebc64f198547562c88ad0999b193c6664a65893e29928e9c593142d4746274845b0782349c19691cf80aa0d7a8a6cd310b5e187c8a64a919a62197c5484553867a040c8e38552a39b19bc8a9509383163f82805c05700a60ee22a1c5432126472a801d00b2005338e0848ce2a39717bc33186bea39307145544a9b838a2a6a8e3ce15052d4716345865d1a6136de3298db6a38703a489951c1852e0a4c315861f08ea153433b51bf831626028d3c65f234d46f62518d30a37709fc148510da21a17922a1c5430bde16f28dcd0930b7946de25191b5821246128d9c18b066146c61788330a35f385414a51ad894646166fa9184a357038405051a98266336a8d3c57d0ced188e3b387110dde17943118474a34b17545024d318caa330a23bcd3108ed468e19991a188360f2a8cfc68d0a7e17248ced00b0aa14106346853f0b9241028cdc66d0c954666209844ca32f44e4149827f174d46560c589f0a32733042098402a32318743b149438316250a631c7770cba318a8c7c2e31a9946363278651172146062e79180a31310fc063503d8cae1b1c35a503b88c600b26e9c66505e21b02685c6910c2b19546e94613a27240ec5c445c18b82184c30a85c3207a134a2e0c8271a161f242e05165a2ca20ea8c3c17901ee052a8c2c6792193205c3b087b92191460e3158472a1a7434c33d512b8d1644aa8c0c58b203543a62db85af102e40bc8748676a2ff14f42bd85cf1bc145f66988474a2f710cc6bb47f98ff245e6403860ea17b198c85e47e78fce07e42b051778212251a8bac4650c9545ce0848932a2cf04b42328100a06f007c0ea4d4d8cae3532788ccc5206e1382305c60b0a4920d641a86789e1f3c1c78886bd1e1d459640c8b8899ab1a2c66a514da05e0a4a8a4c64f0ca62dea6c7c5e71b1d44ae2db88171711356602d8d58a247042449e4d0b8d1a342a7ffc68b0b6e205c7ff4dff8b9e1a2c32e8dfe99ab33e42e38cd4a0eb194483a511583160572873c0f10239433e89c8bee9bef365c71b851b1c49364e6fb85170a3a364a83ac68d0b9241d2864c4730c560a4a668c69119a141d629f8d0aa097194c0848cf4a03b1a2c32e8cc2a037452433d4e3b8cba198432d82c316a137f67e68b509bef364428d8e2e97331a2c3468b989b3f128c4c44d9b831635da65fc57b2191312e279904a821f01040874b9f883e3692343c57b0d0d28162be901c91e70364895455f8cc6157a462c07920e9230602e8d9e917f034c0c848bb8812366a26ac5cf09a9037e04080de917300ec88a483f8bc220fa459c6592035208e0688822914f00e45cf48a181a228123b7c2530edd1d76018875c8eab193c3aa42ab83660aaa44cc407229922560be90e68a5b05f429648698072448a2a9c5c90aa51f9e2bd87e683ef09940fb473b85e21cea09ac05b02690bee06582fa8f9f01ec349807f219d1d46349814f005205340618cc102f601b2383c6c71c7505ae026816a879b0f341e5845b065a0ee22e0c62709a512e62578a6487cf01ec03e8cc486cb1abc35184b884630d942e087070b8a0d94118807900fe0f9c3e7875110bd1f3e03f80790b8a08c41f284270b8232fc48686af0d4637f2383c6b90e0d1e9e345868f120d1d461a488688e0f171446d86dd8caa1a442da44b9897214ba2e0c5c500fe01f436e8c4b0b811b762e2868d0caa3352118c2310caa1714489868d19aa01fc03e85c199f2246a118c5c5046217042ed88f3189614fc3fd871d09aa2282118c5c500fa01e40e382310ea240bc3838655052218942f245c18b8a22cc625853f0ff61c7444a84d5838a37da1b2c7cf09aa22e42e2807f00f2176c46188c506ca22ea26ac4d51176176c3e744d589aa230c2e2807f00f20f943d3868922cd135646185c1117610c426a88c08b83181c328807f00fa176c45388c50d1a170226ac42709aa1abc35186dc8f9f229c13988988dbb1424259852e89ab230c45f85c50d1e19442dd84d5117645d446086af0b8a01fc03c86dd0e0245941f344d5a2ea230445f87cf117a12e435786a30b8a01ec03f8771087a230c46284510a5e312c27d87ff0e0213523e7c5c500f601fc62291730f9d45d645f807b00fe45d43e78cef119145d62e291738da6230c8b3cc4b1189459603d807f067a0d2445e84b90782114422d84d3117d043e237810ea2c30d8486f835e85570aac0f94fb3835207ca7d5d09500c53e6e114820e8327107c0c94da98306144a63fc053023931e67d58fb30b723e6a63ac5c70ba2173c63f4c73a26a36a47994ae58b1a2b922c1c58d0b06165c6554c7198e231d42ef8c7898e3179c2f08c7095d731cc2c0859915d531ce576858518e531be5728c6f0b322ba2572c59b0b2e2c5a417c349068e2b923d2c0310f49037e06f882ea2bb066412b81e49663037c598515b88b6121a8acc17d023d454e325832f229f) (ReplayFast.packedGroup 6 0x4b6e01a8062a5b300941af52d780620232318c1af0c614b561728172a5a7107426e90788eb71d6c13d52d1a4a60452967c20500c14b36378862d09514b2e0188062a3e3104c8f852c9893e475a963c1492583006c96052c5850e0b72961c17d0291069e0cd8229034d4b06014835ea4bb00ac014925c9ad735ac09146ff8c821bfa2b8c0e30ae14afe02481d48ffb036c3fe52bd836209740f752bb808e046a8f3c9c113ee062c4a3481d865a2072868c4110816147a0ebc1d70c36479a0ebd0d10ced029602b80a503ad4a6e02b81d68c8b1b1c94d433b8c8a121c240833b10393f2e20e83c89c23179c2c08e10907b3f2c1e046bb8d7620f2895c64f225516fe29f86970da616fc2a847f98ff216f295cc05724f533ce3ef883919e6147a95bc6c7097e1222819d033099d446e02c911aa56b15ac52252b3806603ac0aa80d3027e4a3403152b181d604fa4efc37d07ae277a957c519117d1c36019870ca55b11bc1a5413590d22e8c09a52ab81c2104c1f680a1003e0f22952d2a50f0d456e274915aa2f310cc2e79178a5531bc403147318ba21cc270dc2811c3540e681c9138a54f0bac95052a58eea4a82951c1091c254a8614082dca4d70a1c1524d6981a6063c87880628c77191c31d82be8fcf35a403245bf8b7e06f4106823c8e4714f441c883b0fd21c8c3f3515d8ae649aa09ec199027a4572343c6630d0d23ce01c88f2a53719a494d4537813a14da91ec5c9247916fe2e485be81bf060c06f48b9819e22e2453c0cd114d406e273901aa53f1a2c6114d3d89d234f28c6c655231944fe327913e9f8b19447e2529d86f200dc03147438e861bc4030800503cd42e603d90b888ef194c23b529b896a122294cc04700dd4a5e08491388e571cac89c47898f1211a294ac09504892ff60418bfca52702040438400a523020c0438480a0a704b4829528f825a0afa661d26f1985235616b84c911a94a3686086ec966b0b9459a528b89f614ca944c2ef1319117e22d845f20ad40468088c64866b19c419a501b8a12336a111c59d203507660ec8222a50f0a049414c238d221a3461152858c3e1d8a8bac66d22e93dc635381769d873b0c7b8527b810e49ea941c2ef05b94a0603690eda1da0b4a93fc2d1057512161758b5085db068c24241d9a0fa076411582ec904700f4411527d82f6415a853c17302ee020c85380f120ee0154036927b865a00b25f9cbf317ee12946024bf389462fca7ffc64f1ffd49e612f8224a1db41f487650a78056009c3499057214e030c407ccc900d91b8e3718290898f1dd440784c705b9452632a9148a4ef098c0f8527588420dc2939c6651a1d404661282eb17b911a61778314828f13b423481472022494640e8480a02313b492884870796051c808527181da44ca0a2c145090d470e03f840f23854966337926f0c952ef692c8bbca4cb499473081ff1ed52fce2538bf29f6302dc05a830a9f5b3ec47d64cc38ce245d25ecc64f17b2330a937c28b051a00b2936c417088d39c6100820b1ce149ae13281f0a4d3271425189c69fa719747e9510580ba4412933c2d102492ef65f782f517793ec67d886bd1f39499610281f91cd1498e73e81ff1f1d49863388465051a192a71ac4f71f9600b4088848299a30a048694c2d813a38d2614c65519a12e862518ba0984f309c6168c4109423152613cc27094a128c61452579ba6495c360525f85d626ba92ec28f065d496e02a811a97632f8c17a8bb0a4b30bc492bc2ef1759495662684fd18a9494e07980f50c9514de27c8536a4a313b4214524f850209fc5d2524d9c0a2e22925c0f102e5363e1778d8ea49302540b952478402082c7345165a2ca4372922c3472005490e3368576a20344041484bc18b222f022e1c20d0b851e9611787a48b870ecc2e1430d816e02d4186524185a20afa91fc58d16e148f629f85bca47713ec39d4e39896638e254dc1c7153548e62798538a46f42dc36052358cce1b1c25f859f091148ce41c86c0a33f15ec2ef919e8873110421c80c6a46313dc241501d8c9e34c480e8bd6a45f09fc698922d893e48642414fd98d1a3f628f3d1e70aa1453e336864b0a8b15148a7522b86a60ee2914c62b099d48960819224a44f19448c048358cba20d2912c33d079d488e2578d08a44317842c7919ea43f1f246c4519f8bae1944413919f0d1208a42df521d9be611d2900d2010ebd486e0819212a433040c81a51c9838e472290bc13302e1485670a84d4a42712c468452118b3e084a3cec0530f3947268e48b26a41f18742675189886235da2a9c4b123ba154c68451838b5e40d43dd9182967f171c59f45bf8a7e16fa801c68d2005431e0e1894a9c07431c7014c998d1e1a3464c51799a4245e23c4c789052510de21b918884eb09d46c4520d867a477265fc1c504fe32fa905c2c71d614826328919ea40f12742108512a40b05c40b9804d02353f4e33c8fd30d81480e327901ca4031f2426742758f9a1eec238417580a205d2135c27504d6178a8ffc5b710721b1240ec41d0795158640e86bb0ac132763468c9ca3fb189414851fb894612944e34ead8bc23ab28a0c665228147e613f86610549309e61c84a7184d3f0e4fa89cb094227827b2cfbd1eca146c7e14bd98cba198432f8bd8a3ef10c430751f58c9e406a6b9c07f1ae540d632a9034a327))) (q (q (ReplayFast.packedGroup 6 0x7ee0fd8e9905663a5298bc32f1ac12a7e3068ea691fb06a47498a9f03620074037839f1d4e0e4c47e8e971d2608ec1149316953f340468281b5036640440d88e97037a02e4071823b04522a7c1cf83931d4e23f498bc20715412a7e0d88e9704523a8c7508e910a3a00ac6828d0106e22ff42b585311d4e081c54f53158c0e3a82989c3af00e54c4606b8064a61f0acc74c530da0d23a4a985c2af1d314c161c980748be301f42f852f18c0a3a9a973c20103f207fc7538e931c82181c17f8ea0a3e30fac8f84ee389ba409a55ec5591dc600040078abc85f30be474652c3840a3a4a934c3131d35497e3038ea8a3f70e448a3409585ce02540bb4fc39f8649a48fd8e2d894e27620e6c1cd1c592f5e5eb8c5d05d6307a5dbcbb9176e0bd45f44bb985e20bbc5d34ba997720bc41778ba8a0231244245864a97fb125424c904c976b263c92f89c0931f263c4cc4bb1977a40425d0cbbd17620bbc5fe82f117412ec65d884a3176a0bd45f352899886315c2518c649a1b36ac6d383dd1a19498e069818ea337128c5b284a30212297a620cc4114ce04245b54fe398e6278a68ad26f1a293f860978f758ce21272495c96b125604244b3414589da051278acf751e2a0f5c7504f7587ba0f4c74f4eeb8a6a13026e4c0cb1b910476026811c9dcb015408e4ee384b2080c0f04ed5838a24a269ac65705a234d275bc94b12ae04244944e7183ae38c2732c2d11a2939861f691a29ca7195c1648df09c9f014497841fd83fa3dd47c781fb1cf907f6727820303fa3982727cf6b041239a26efd24724c5135e0be84d70299263e944898e98e745dc4c54bfd85de0bc45d2492192b625440c5892885db144c17680c691df03f40a448d59cca23bc10588d4923b038c94c48ff979630341758c4291e319a4258848891df081c73248d58402397a451c01d00560d82435c18b2091214e22c919a909f10c4292484b821240d2423cc731d6d045e43581168ea73f8439d4117822e228a176c693017e02ec043808305d9045e48e80250042006401185790ea6421c25b82130d3223c408b883311dd045e05e80bb0af20064012802300421d4c84380bf096e084c364869911e22474430830b0166021c2fe80830d4a068c08b8853108e23548f3884b03e201ac1058e711ca61af47274753909e00642bc8081010605b401088610ea612c408d48618d4a1a9c5fe484f8cce247405d8579109e218425884590912481c3528eae91ab021c0418ee31dd63b5446a8ee4909f0064010811710a6211c01181d50102021411d884f045623fa423cddf108d24762bc86451145242e32890409213176c7f1478985021e2247fc081010a3a5c1148e9291fb3a4c2a68e9c91e302fc05d8087010619a495b84890d4a0bb2477c8f111fa15ec47748fd8af624744848915107e23f2478c90b123e248447f883f11e12f6e0ab819088cf00a42338bdb258610a2739c5931ce548de177923708d14a9617792a508d1457e8af82faa59b0de4982497392e624be4c88109125d485e54781c5142d36b63308dad2375200e02b880306c138e631482909bff195c2d14ccb872e16aa236d2cd00c50fa632b85aa83af49ac0eb8657131219644f0846f13fa258c0e285cf0aaa1fbc38891fd201d075e0eb898b129637fc4c141d7a4d6196490b83e912ae07142e781d687d3129490b926b0c9a0fa498589cc87d3128c90b926b07d2332c4fb43e98212485c93583e91252251c794893087d3127c935846f261a142427d846d242e040c98789ef0d561ab43508e390a7205dc97389d5084e022409985cf07d14c3e93592171997193498543e987d2332c2675217a4d6127c08186ab0d5a196481589db08de11b425284a3139227c44ff8b89102e1f2c98684fb0a12279c90b84cea61b1aac35092fd0a5d4c2e32e868b0b9e452a984c3ed01c24c1e2098448a60b383402b92f0a6070664980c24b03cd388637c88689b1b127c6c98d8d0a32147471052ff87ea2eca97ec38d072e383297dc5cf25f314f46f052f781ae4a7297ac50d0a65400e2e49002a5e7012c3cf52f18cb21e7a827c50b209d4bbe4c481c713f94b7e25189f2a4d749ac96f858b12b94b7e935865712c549ae2c786570b3227f2926c65725b93e7e1b585aa9e53071492644db9f1e3ca414f8f9e86730ce426d8cc09edf456421447ed803a1fb22a0c5411a1139ce0e281d69987330c01646e785ea19842c38e730dce2e22739c1df24d539967b78e731cc93dbe0ff82051edd0a0e14182928cfb1a7c34d823d25010c6633e83188eaf0354124819b006a08a4102827b0eae072a87dc2490bc51d6e96782050eb522be07488ae907b13dc41e502585ae16e44d54eaf88b234241e080552049317e68f84ef095a150602a83c0884b109487d43418ca619544be41cd98be4b7c7574015845e0054003873f0df217a445c81cd0b9e15041a08de0a5db0fb402680a2a5d703c407a8486a5d313dc1dc52e78d5a1aac0b84c5f82b63aba5dccc5f17d60bd45dc434d806e0c941eb834d25cb032c032520f84c2089235fc4fd1fa21f2490786be8b831a342e050b789ea0f3a7f0d0b71fc14b8e32985b6a5c3007c0374eb79d463b740ab8ee89d5f3adc0aa8eaea5bf056479752dda5be4b7458b857b16394b7e2cc858b0b022c4a96ec58f0b0a32aa967c035259d) (ReplayFast.packedGroup 6 0x3a94204843507a2049c8144181953e497c1b9851d03ba109c211839f0aca291472080e51d3a4a7437886f50bf61a040bf8087106e49a40ca417f83ba109c74f8f15080e10d2093c4c30a0502ee0698062815f23f475340ad81c601ca002c0051c8202b41b980ae800b02b41b980051d42077405d8e9501860e0c1bc83851d463a747538a45091a155c2b284931d4a3aa47468af104b207ac85c8e9b02f63a3a056c0051d4202b42048ea5263a02ec74a80051d4202b42048ea503063a6c0c08e8d053e3a440be8d6d03ba14741898d6a815b001475081dd01763a5468181271d2202b40f18e9b02fe05ec0c18e8d1ada3a9428d81931d46359488482590e3e1a043418685086a12ac25488bb0ba24b8c32e92328327064c720839d015d078e0028ea103ba049c0568e9101763a5402e82570bc617ec0f18e8d03023a9428d85ea83c702ec74a80051d42077412b81ea815b001475081dd01763a5403d80ad1d1e05e40bd8e8d03d63a6a0c9c0051d42077405d8e95032601ec000800d1d1e05e40bd8e8d1d363eac5964193800a3a840ee812701763a540c98ea7040607b40f041939d22001475081dd01763a5406181e31d5215945228e9d056a095c1288e9b1d2e060c0c98ea5253a3c5428d882a856b030c0f18ea90aca291474e80051d42077405d8e9500ba0a8e86c90972539078e0028ea103ba02ec74a805d04b2436484b929d00c63a74017800306560e443e2835f21be359415141dd81b63a42093c557000a3a8405d8e95024e390474881dd073e0e4c1ce8ea71d3a3a8c2ac851d1d520e8c0028ea101763a5402e81e3056a178c38486390f5a10d41e89029098614442818ea4856b0ccc05d8e9504ae3a6c0bd8183173d078e0028ea101763a5402e8f15086a1eb4125870883bb030c05a92e106e1049e2ab80c3024e0ad41b8832b21423a72093c0bb1d2a095c0f181dd1d3619bc09342b58aae02ec74a80c31b4a3a8c8508e9d148a3a9c10188c100020ad2850c0051d4202ec74a805d006e4a7415a86eb03be0844384807b001a3a3c09181791d19369605d8e9507360e3c7538e9d0406356c01b8ea922360e8e03e807f1d2e064c74f4005800a39041cc80051c8202be05a8072800b02bc74d817f02f63a346b68005202e2eea002c0051d4e02bc74d81831d4a05fc746817b1ada3a4406983a315e23a3c03d80bb1d2a01746d285e295e310442068ea915e23a7a6d2c0bb04963a521d1c37307463a7401b90a495e30ccc8a340af95e23a3474880d303023a940028ea701763a5406180b503fe0c4c05781950a2a146422683ab1d4502be5788e8d1d22034c0bc8e8f00f6060475280bb1d2a095c02e8733015e1c22578c0bb1d2a07fc05d8e9501aa4382002c00501a63a420f6c2571d3607b4337d09500d10a8e2498e8c800b2bc474f807f01763a54101866f1d4a0a8c6d2918b00c23a740028fed0aae42826d2c0bb1d2a0174375824b1b45230605d8e9504060e1c03486eb212e084446081ed1d352bc605d8e9504060a8c578838d1d3a00dc12582b581763a5402e908100f63a3c0bc817b0569356e101825915792bc619980bb1d2a080c06180c11a0a340469990190aae2bc474e803706fe019437590c521c63a5c8138461172f06dc1124af1818602d43c942a381763a5410180c3016a02ac3378ea5081a3a7c151837306fe3a743c9c3eb08910a8e05582a30dd601a2337c0bb1d2a06040c18e8d21c23a6a15ac2f91d350a8e10880ab01763a541518e9b015e3a940c090e11d190a8e0bf817b1d1a35b45dd40af815602bc05d8e95018613ec2068e9f06660be40bc8da483f7036474841ed82fe05ec3c98e8c82570354967412782fe05ec9988e8c8177049c05d8e41261e07ea05dc0bb024e3a44069817f1d3607b406080610de61b7c09581ef257a06a474b8f9b1d2504ae98781268177049c06080bb1a0a340401a80371d263a740d481f103de19bc15a812b262d049e1519335024d0a8e151932f1d4d23f63028ea890134c2c74d42a3818223f417e41279d1a07b40608e411d22034c1518ea3024e405c378806900c20e1c01a8ea720fe3a4a151c2a321a91e4e6b69108854739040699337266a0a8c0008003049e430a151c1ed266a034c1518061001a2bc2151c05903da034c99a879321023a3c12d817b1d3507ee05a80c1215107b615181ed03f50a8e06081ef005600740fa80b503f601bc6ad857307323a9c9948ea883db0a8c2b581ed1d4e081c95f8e92854702d406082a303e107ee0608e41266620240fa8e9303f63a3474c82af172e3a4299bc411091a3a9299ac299018207d4999d32f1ab315ac7534b97a65e3a9c0608b97053215ac0fa4b97a65e3a9c72080d31d3603046828d01172e3aa412d856b03e22bf474b8bfd00fa3a942088d58a663138c747532f8c0a435686a8ea8a65b4af403e8e96a6570e7c7534feb87324b847f553298c063a82993c3991d410b063068ea083d7016c14f82c121b2430c889801103d50b06006800f05814c9603e819f21ee428474981ff030a3902991cea9016e102c208840f1d423a9474f836b204e14247fa532180de390298fc1311d191eae12482290f561d6a98ec48d1d454c6e00881e6a6330e64071806f009207e47494d5b873e15ac6ad83708e7b054c0a442b3849a1c220f4c73d03d1)) (q (ReplayFast.packedGroup 6 0x1420a80fb034a045c06382611d2e01f486c85f1212e155c5c78fed1d3903ee0f58e9f00fe105409381931d2a092c0c28e4103fe07ec002821b0be2079c07d421b83263a5412581fb03d63a7c03f81851c82016409381ff0aae3fb474e80372101079e09381931d2a092c0c28e4103fe07ec05580050f020a640f341eb9d52049c0c98e950496061472081ff03f607ac6998373072e2af475341eb8aae0dac0c98ea904363a6c0938e950496061472081ff03f607ac74684931d4608b47538387157908b610d8e9b024e07ec0c98e95049607ac7468497066610546828d01202602ac0028131055a3a6210dc415024e064c74a81fb000a35c43028e971d4e0e5c69985572649049e0c98e950496061472081ff03f60014202821b05f23a6c6b88e97045a3a8409382571d523fb42078e9d1d3e00dc6998061072e1bac75390c50ab2438a116c22d1d4a064c74a824b03f6061472081ff04360be474d840b080e3aa474f8087106d095e00281271d52103c74f93231439049e1168ea503263a5412581fb030a39040ff821b05f23a6c0938836845b064c74a824b03f6061472081ff04360be474d8005081210442068ea11d523a7c1338a1c8437061472081931d2a07fc05580051a0a34040988299092e124c24d8ea31d4a1024208840d1d423aa474f81a5024e0ccc50e838704c23a5c27290c50dd606045c7802f1d3a49bc8e68fec81ef03dc75241938326099475493150326086c13281b31d51086e0c982651d524bc40c9825d1d2e09947548d051a0215ac54e8d33066e3a7c2dc821b1f660cd41558e9884373a5c0c28e411d2608ec10282291549064e0c98ea1000a10540638025022e3a9c2b583971539064e54f856b032615ac00284232041079e14f931e83bb11240ee844d0bb640520cfd04d03e1061610d8ea7030a038c1604185845a3aa4211821b1d4e045c7488005018e091c132826104ce3a5474b8e9b0402067c12b855703ce444c3ac8f9b1d261834993818484af086c75382c101c63faa128c1a9257d08b6978821b84363aa41cf9147003e01c210dd31504070ebc05641f78096206a0c9c19305f907ce0ff81fb0f51078e1be8e9d082a29120d2c1a50aca3a9a0d2c1e3083206920f1cea71d32078c75183ab0cfe15942d441e39d4e07cc9898e411d2207ec20c842703c601a437986df03ee10640028127018d07de2ee8cff1a06099c1308e9b1d2e083c1168dec83e7106400281f31d2a07fc98c8e4083e709942b3902083c70df474e85651489078619591fa83bb1124278844c83670e5c978414381ee3a942068e9f1c82050c1ca8af1088a3a9c1f58e9d06fe254a0a1ce911d4614644ad41278156008c00c8025022e3a9c2b28397210d03de7488e41024e3a547488e4101ee3414680857317fa07c2093c0f7000a232c88b8299061e3a6a07bc26504ce3a5488b8e9a8157050c74a80f71d1a049c72080ab0aae06cc07381fb02ff07fc3da8742828702ac2b980af8ad602ba093c0ab06d6006c038410183de07fc74a40fb9d3635c474b40ab81ee3a34073802902860dc407d8ea10732390408080ab2212425409341018052050c1b880fb1d420e6472080d502fd03ee014814301ee03ec72081dd06e20dcc74681b301ce44240bf8d73202e102c74f86f11d52040494e80691d2a3a7410191fb1d4d03ee014814303c23a942468ea306e20dcc07b8e8d01ce0e4c7488e9d0a3a442438f868101f507860ee84270052050c1b8846501ee3a340d980e709f610240bf8e41073e0e747488ea71d4612742988d650a3219a44368581121d05fe014814306e20dcc07b8e8d0366039c8848d65202e0004954414381ee3a340d980e7080a106c20a8e9f1d4201fc0ee8d64824f0e5c1c68ea723163a72080c0f7004e102c2048ea91d4a07dc1468ee30672040207dc12702fd03de0d980e7005203dc747807b028603ec754826704c2099474d8e971d2a07ec16b805d09363a945cf8e9f20e210343d140fb81f603e40138d051a02078474a81ed025a07ca0f0d2e703f6050c06280f71d1e01ec014849b1d4a10440f08e4103c6155c2ac932b06e1078e0fd80b721ee3a4c302932b0309078607b8e8f00f606cc0a180c501f603e40148d051a0207841b990131d4e124c1c38ea283c3078488d8d5b0aae00dc7538a451d39050e00281431d3604b418741438286108c0a180fb01f23414680856d0bfa050a0e9ccc1079613ac2434143804200140a180c903ba031c20a8ea082873aa407b8e8f03c63a5402e807b0366050c12b85e30c7203dc74780290042001424d84931d4a3a8c35e85071176130c2648ea11d3e2a7421b90288287155c75480f71d1e078c74a805d00f606cc07380290036009c1128e97033e0b5c128876f0436089c2dc8e9f04ae178c2f887270286074c2618e931532070c75286bd183d095e07c80f7082240b4752425180f606cc073874d21ca1c9c8b48143081e130c8138e9e83c74c3c0f141ed8ade15d432541e3804e07ba0d9c1b3048e009c0f781b303c63aa412d880883c706cc12380270ae607c20d9ce95048e094474b80270449064e6828d01036606d48088ea31d5206c474b825500fa102c0ee802b003a064c1b892b5073e3a7472080590545064e75480b906d24c841c18c70830307fc03341278d0a0dcc28e81dd0302) (q (ReplayFast.packedGroup 6 0x1d0e2f38dec8e7b13dc25c47238b3e3f3a37fc5d123ed1ba633186db8bce1c8c85e46bb8d961a1617283208cdf13cc29945e9995a11a22a8c10902b910662a88e1505290a1664f8139152d072e2f085e71965041665a85df196d017620c844c802b07e40cc805d045e00ec03c873f002a1be42f4855b028222e40e582850ba2041481a46399886042453445fd8b9e29820a2c511028917c62a382248abf14f485e86bb0abd17ae27a83c08b0701f4837457580aa2032298c4ad0a122cac8f885308adf01543ed429585020a5215ec1c5238e13520cfc2bd057e098c0cf45678ba246220f2c53d03c915663298cea8a0f116468483c10a070154195835e89cb1984270c64f2295125e0e285cf0ca616d42d7900f0d2e40bc237900709a9115e0e2842288ab179c34586530b6e37b441c851721790c5632a868b0b6e1da48e287870a320c52221c65d050213841d186e30ebe14643744437807a0d2c37f808e884719542da85e50d2e1c4471c855088170a0434586b32459101638c846887cb1994178827f0caa1a2c2db85e50d8640d43b687870e2a13f468784690fba4a0a1d5c83317c10e8e7028ce88737129c67441359df23d3475f8f231ef23df41ea813486b3050c2a4880520b50ce61409100866f1724922430fa08e20e4186c7750f9648a416e43058292053c0be8428801f103c00742d785ae0be457942fd811208ac76142f995ce0b5c1a18ae885af20bc57342c1928227740848984834f036418982d7034d0ad620685190a050aae1be82a3a55e43c405d425d81d61c3212cc05903fe092c84041c98b5e18842a740f581ea40ea0dfc4a10caa10cc1a385cf0b1a34848bc900d1b6e35dc3ef90d1037e072422a8457031a09bc36d42579ede372a116c04d2355088e02680a08437086c2588a028437280427a821b13aa13a41db89ee8437086c11184af1399088e2748c9d0446171c27a8c830b22127c8fa422389d2327424f8223045a27ba111c5cb09de193c1118b10845b13a464e849f085a165c2e5864f045a0f9412b861d1999095e2e58d7702ae3f62116c5cb0c9e1e0a10dc4e9193a2a5410d84af14d9086e2588a970c9e13d453885cb093e088c50b4209977a2f720fdc58315d507d60fa820503f239620face5703fe3d1a0f9c04900e107ae34891d683cf174489541e5869244f20f1c359227506ce3108fde8327197430f861b19362e0c0c2cb09038a4854148417f8b9e39ca0a1c029003e0452098c39b0ad634ca093d2df13b9048e21e8ff8820305f482b40fb8bb6112207bc5db185903964c78bb505e20bd44cd40af85ca0c72055c047149502563528f708023036c51c400f864a35f2002c005049a3a6c1248e97049e3aa41258e9526163f5a002c005030a39040ff80111d290016007818501f6039404a8e9f1d22049c7468e41000a3a5405586eb0422431405784430366050c75440af9a66155c98d8bba812b049c7468185081e103404a40ab9d22001474a81271d1a061472080fb01ca0324030819300063a747f6855702fd001605580fb016e4c340c28e41015603ec06480b7000a4b3c37986df015e3a5c7cd87ab1d3502be0558fc71fae02ba008c1851c82004496140ab853202ac74a81271d1a061472088cb1d2102ae14c81271d1a03ec06481851c8202ac74990a3259d02ae07d80b720fe3a9c0d481f10ae623f204ac0f71d51004607d80b7030a3904105907f1d4d003e00780111d2a025498580fb016e061472081f520d63a4c1048d58812b003c0088e95012a049c74680fb0192061472080592102000c01a90c31d260a640f3409581f602ac002807d00fe01ec74b8e9f1d1e06c46ca821d20ae136404a4011802203ec06481851c82016467f8d0302020c4409186eb0de21bcc2fd86df1d2209ec93185d30e1201ec67a4123802203ec06481851c82018400081228203004400781010247049c7468185220a3902080c1271d1a03ec06481851c8201f403d8e971d1e0c1484d4011830a07fc720400f82620614720800f040a07fc0808e9303523a52007c0fb019206147208059024e3a3474d800f21b2444c83181e31d2a0a7c0f280110245078e09881851c82078c01a8e9303cf06a407d80b703dd078e0c28e4100b203ec064800f2101064e0c28e41006e078a007c1311d36049c74680fb016e01f4000800f1d2e064c74981ab0202078c37590c503ca41a474a41e5853e0792080c0fb016e06140808e4083c703ec064818500c239020c9c131024e3a3474d81851c8208140c98e95053e226a0c9d32d02633a6c098807b1d1e003414c81271d1a061472080ab000a3a44189873d225d04c614c80fb0192061472080590e1243643999063024e3a340c28e410156001474884e306263a3c39e9262824f124c75181271d2a092c0c28e4103fe03ec064819307060e1c7508ea70262078c2fd85570e85064e0c28e41024e3a540f987370263126c75284931d4603ec0648e910a32065474c831106263a6c158830c824f02ac002930f026103ee0938e97010a03ec75080050326031c130925e832703ec750842324bd049e07d8ea1024e064c74a824b030a39040ff81fb00b201f42f890d90aae425c0d28e9d0656079c842925e83cf061472081931d2a0dcc0f941a5806e0de498840fb824e064c74a824b030a39040ff81fb00b2) (ReplayFast.packedGroup 6 0x261c35982e7165e3fa429280c108c2127424f8429076604cc171815d0b7e136c2ee923d0ff6200440c87150c2a37f45cd461599d22d3c5ad8bbd2589136e17182e7060e2cbc0ae8aa908c21ab434f82c920e6490c32386152406136a2cac2eb2589136e5a78b71156a165426d461597362dcc5c68e3b1dbd149623086b3085214948d145bf970a2d62297c58b247d1496356869f08c20b9c477864b0292149417182e702ba0b2c23086b308520f4408f8b2f093a2af4260452586d6201219bc7f32541079617782eb14850576173815d0cd2118480d8509096a2bda0aec2e7066e2aa417181e502ba10b65a982791555057617182e715520cdc0f286a70d6616fc498842d181a195417386a70d6616fc554868b0bca1c141718be3180a062c595815d0266468c6e5442d8d4e1acc2df81e5126219542928be117e22f9c34585e50b6a10b438886e517be484410986e90af2179c37f452583ca09e44a741e58d4e1acc2df852f125a1a440f285250c2a4b8c3c3861716ee2dcc2168b8c8c2f46fc23446158d222df45bc82ef031611a419887870f0a184430b87751fa21d8c57892828a4b48442928279155d149634892e30f0e20e423b8b871b1e2e3223bc18b08d21fe20f2cb6116ca2d8c32985b50d2e10b45af921104262d9c5b4857903c910b697187df0ca60d0c21684a108ee14940ad8ff68a5f14bc2dfc46123ba484c47884b1153d14be14086550d2214bc42585be8a5f24e4348877c866f19a455482e705c61a9c19b88f10912191424f929f0a5e1854362877d8502212c3298e070bca40d438c9177126640ac23481c512411b169718787125a26044c5855312ed18564be86550b7f18542f2871912723f8c4d989d90aa7062c234452f934225d43298b2b23050f1632a8e3e866f0b8c1738aa9066e0f1222acf9d0c0e3e8219bc4b108aa15e419b43c784f2256a19bc341066e09e41e34337937226c44d9833713790f1e4ab895312c20cdc4ae43c588aa1acc356869f0d4e11841e383c50efa14442df8dcb076614bc27d85790aa6261c36287a31565206e13c8ab08f471e8c3fcc279156d1e8e2f0890a8d8b2db45af8b6516ce10cc2f0853f0ff116fe47790128aa715e42a98655253e16fc36287a30a7e115c5688a1315b11e8e6288ead18551b1662c845715bd16fe2bc85530caa4a7c2df86c504f22c2c574818b0866148a362c279142116fe2df87a30a7e291452686c50502071440d4a458a7e115c5058a138bc210cc3fc47a39426294454481c505020bbc3d186e28b7f19542df8a450316115c19882ef1599291622b8b0c8b7f14fc2df84570d8b2b1c17785e123721b122dfc65503160cc471f852308ae400c17783751581154e94f8a450aa616fa3bec4610ef916fe13c8b188aa7154c54a8a55242e0a0440d4553a53e16fc5318ca71622323c0e2855294c719540c5852308ae10cc5774a4595c6115c62e46e997d630f494b8a628b7f195408485bb206a1bbc315828108e62fec2508c1a8a87042430a44558cd2118435986a7096e4844109852f148a0ecc22a84fb15ee336a22ad29f042615e490888330dd209e42df854316362c5457f8b0d08aa284a2a1c5e10a86242c5894a45878a29122dfcb230b7e2c7a559c2791565115622a818b1f891ba6109857924222b745b68aad16d21ba45b34add90664a7c10985792422195441385e51fa21c4456e8457205644e45f44add95ba2b8c8e58ade987f08ec57e88d495e7173c5794c2d8b9e27f2522c6b30d6229141cb83fc97fb15c420143278b4a0c9a2f7cc3d0bde30fa5edcc63250d2e46356869f03da0b0a5c2cb91170a28bc5b38b93031617a25ebcc8f031629ea5dbc4110fb917a62f48ce88e571cac2a84b9f94aa30348db8c2496934614595c931021226823bec77d085114be1e38b2b0a1214bc21e877c965b101c8614af7965e1272578c4fb23512bae0f682be95cf0b8c1684abd88d6118486f913b091e0fbc18380e51e0e3d547938ec501d220b2554c5cf0b8e27ea54fc257072247423bec46119b62cbc3be42a985520c1a54ed03921b52a660aa8468906b0bbc41a4a7182f623ba536cb5716ca436c5c64a4f94c2042461d448f891e2cbc66d4a4b976e2f5a51cc6b305ce4bac3da4a1796b2301c60a8a4f236e30724eec64f0b6e205c8fa86770cc22d342538b488c934b1416d823f213a438a31ec6470c7a190c32481b722c6483c2bb485381fa053a2afc57b0abd086e27b821a855700dc15544678cb2214a1e3c3c708cd27562c98f28828f009c0a3498f85ca4a524c2c1ff1b4119be365866e928713d491541d9a17e0762487c0cb259523f601892e49197107c8ab48c182aa4ac245dc4e919bd226e22c8c5e90db05e4844482f81c24bfa263c691098d20ae34591b090371724701480d8d164882311c6530c45051e00d814690131a7c85347e5851647623eed11122610fde1c683f68fb7014c82147c5819a2f6a3dac1150232015469e47ab84564b5a3c9c4130f251ea60bd8d7084c3098410f45df822604442a245bf963219442ef85c70d1a15e43d4919f200641046f685b515520ecc1e9842715ee176c5f685be8f53194419e92fa8d9f0cac36747a3928626f23c1c64f0b6a16dc34b88170cee186c30f854f206a0cf408183c28edf12c42834405880a1f923a6cd4f0a41)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xc5452d42098d161acc2db88270f0e43f424384db0d8613ec66d813304124a845ec84a317c5136e3458bbd17422f62243c68b0b6e1e1c8d98553177a2e842df44558d16452422a848723662ef45d09202890f28cc2ff84a3145511565b5920309462d8a198c2e305ce2aa40ae80fd0cb619b4338815f06622e2c1e2cb8716ae38445a6433181fa19c4171815d05ce2aa432d866d02be1a2c9278331149a212c602433181fa19c492782e302ba0b9c554865b0cda057c345833110962a2c5438a3f0dce283a198c0fd0ce20b8c0ae82e71552196c336815f191a322c5e386e715f5057e0af8b8d151a306c647924f0d22212a0afc2a92292057c3488b9f16b9057e0af8a6916da338c621415f82be28d48de8a7a82bf062c5ec8331094623fa07ec2e305ce2aa40af80fd078a3f8c22a43c596ba2df434886c481fb057c359846101fa121c27d815d05c60b9c55483c509b6127c8f389f70c9e308c71f44db9a4e040c4c584559a1626ba1f0c69105d60cc21e2c4fb152e32a45cd8c65184a062c32a82810d2238fc19bc49f2432349a0afc0fd02ba0b8c554815f066e26fc1e28461135a102c4c443c58d161acc230848709f6057417182e715520f1417783e10c2219543b18b8b0e9a28ca1f0c68b13ea16dc3ef852112890cde34586b308c2121c0ae82e305ce2aa48a485af205e0cdc098c13117dd0cde1738aa902ba13ec19b89ad22921a2c17791ff128a45240c586070a450cde8a4868b0b5e40bc6468b8b18324a5c5454253a05e04c20afc68b0d66118407e848709f62aa4327865d04a616dc19b82e302be0f8412984a313650f860af82e313362aa41f081031a4e127c90143e182be0b8c4bb82810d160e6e5549034866f33cc7ff425385c626dc0afc15f0d66118407e848709f62aa44ba82ef0ed1057e359846101fa121c27d8aa90ed244ac177815f0b322b1a0afc4610d6603f42438aa9238a44ac27d864f02ba1a2c2db85b50d72205c3b4865d1b960ecc1cd91bd093e0bbc230815f134220cc1e0833d180210c41f0415f85de267207ec2e305ce2aa409980fd09f6456419b864f02be1a2c2db87df1072094c2028455238a127c8958d2717e60dac26d84a30b02305a26dc581181111565368a270a42127c2518d2716a9094e55483370c9e0b8c173815f0d1603f427d91590b6e20e422a825314da480c24f84a31a4e2d8a22aca5f2406127c2518d2714b5094e0af833715521a2c32e92c905c62aa40ae82e701fa456419b815f09f6094c327868b0b6e20e486e865d1a4e475c61384a306d617ba129c68b17ce0a04425920323c230e20f2d0db22aa4a1a0afc9af066e193c17380fd0a22052407384dd22b213ec597813302ba0b8c5548691104e43f40af8c5716da30a4950825303ca127c8f38e3e83cb23a462b8a690c9e16ec36b85b70fbe349c62192890c7215446988ed30a3e3c5c0c48b2c82bf2aa419b864f05ce1a442db87df01fa456427d815f171a28d4290849f0946349c5be415f8d220cdc32782e701fa13ec1718aa902be127c8f38e3f13ed057e3488aa905ce0cdc70381bd0c9e209c87e813325420ba4614820d050203f428888ef22b22cbc2308d2702be2a340f28a7b09462e44548415f8c9e16ec36b82e710962f5c0af808904750cde17380fd22b213ec099815d05c62aa419b8a9719522e6c6328c25031619543488e3f0b76127c36b8d270aa2325219bc2e701fa456427d813302ba0b8c5548336880b0bbc34588270d8643f430f9282866f1a2c22a8d27093e0f1419b863d16d50cde19b8b8b146614840c58404866f0bbc3458655066d0f1660c8bef14a62d6c0c583c488ab1a2c8a485b70b5e209c2dd8839205e43f436b845518322fbc5298b5b23d6302a22ac13105de4a149414131988244e45b540fd85ce2cbc099815d05c62aa4230849d01fa12bc09882a90c7a0aa43458b5b0d8a2dea154ca971736309464a86910a8504c623082e7165e127407e84af05c6127c0ae8aa92406479c16881191fc63b8207ec45508c21acc21482e7165e0ccc20d849d15521ab434f80fd0af204c4154912b093e26bc2bc8aa909b50aa617186ad08c21a7c80982e7055204cc0ae8aa90c2a2e2c5198b6b17362d6c0c582ef0d16361c1984615893e195430a863d8caa1a2c41390fd137e4a1c4d64615952e32a46328c2518f6062c348917a89b71a448fa40fd8d660b9c5978fe908aa11840ae82e301fa0b4429240fd88c20b9c359842923461154356869f1fd21f94199929111de03f4937863d016a026c26d84610d6646642144091819a02422ffca33240628d226dc6b30d62136a292c6ad0d3e2baa26dc403257208ea098c33308362cbc098901314e20ae222ac52501820b8c173830708c21acc2148b2f083612740ae84db06d60e542ff82cb01ca115226dc2e708c24a7c597849d0266057455484db0af218548c686e915522772374cb4f17362d6c30bc7f30e81185617182e7253e127c0ae8aa90caa185226dc2e7165e0b8c230929f093a127c099815d1552463426d86158c2a40745ea8c1d1962328c1f28c5a8c2b4a7c24f861513ea480c60d8c5717a24a9c8188fcc8c2b209c2f285af21fa1c6440c8209240619ec6988bc0841318545d682092541185630a8741254e319230acc2517de424c52945bfa40634c45d744dba53e) (ReplayFast.packedGroup 6 0x1754569433f8ba230ca19bc3370b2616746154337a3aa2b6a198c0fd193a0b9c1718a67206a29842c885d514ae20cc52c4315857200ec24f90ef0a760c3c34f86ad0d660b8c17380fd02760cf468f8c9d02060c545f48c590502171c81a43158caa040c2e785b50bca1a5c388854f0b16433a187c2e305ce1a7c35686b30076127c15c813b16d62db4187858b16cd0c3e89585cf16cd04ee8778d1f11361164334813b0c890c2e61d8ad505ef173c22b42b98076127c15c82a885bf04e4084872a857303f417382e309f626d44d989331336114c09c84cf0f9a40bc94b8976854304e4229920122710a7e09c8453053d07ae0f58736853f40cc962429582720c3a0afc0bd24de057a144c10918150a0e5ae8a5502123032133cb51148604245e541eba0c608fa0afc671219a345201fc0cb105100ee28a80fd05ce1acc353822700760a54345803f1136347c87781150206039c07780f103d635d478f805b0a72057c7f3905f105e13ec7a08e551d663ccc03f80d300622eec38b90630df21cdc048819507b210142f2897513461c441da82830ab507ae01f82e7007604c407e822703d509962b1846683d7347c44d811501e603bc073802121de116435986ad0d3e1a9c29985390a1a3f9c82f882f1fda15b436783d10872091c0f58f211ec2397475d805b05123cb20f5c07b02ae3aac7668ed11c8a103c0698d64807f07ac24d803e827b275c084897e807f03f417381eb0a1a053408c813100760b8c35986a7007e0c1c1858ce50532091c1338539108e4aac13281a7027a04e40aa89eb1ea63d9c2dc8f6084cb3ba476e8ed31e3a3c5c03d80ed01b2103c861403f83d61434285813100761acc353803f0a71069e5958974807f03f4173814d0232211c04092ab046a08dc41780e1018e091c01f8265034e3b747898f1d1e2e409478241a7827a05547ae8f611ea640947b3413d9e663c7c7a091c31e8900fe0d3803f1e3e3cfc79e8f371e7607e455d403f80f605540758f211eba3d847a58f5f1ea2016c192803f053e07e409e41a79dd23b747898ef71e0a3c040fc81a6852b00ec35986a70a66262c098803b01fa0b9c35986a7044e14340a68539135e0a0414a89ef02720a8487781191fc63b72150cc9d1fce417c4178f411caa44d44238eb300aa045407380ef1e3e2eec38b86f905f60f6481a4295935e00ec07e82e70a1a05340988f33027227ba144c6ad0d3e103c7b3856d1fd904ee757813a82630b9c171813083d71a9c359803b0a65057e22c8fef1a9504c60988932827712740a18391022a10840799012826309e4494403b8a2a03f417384b5096612b401d813102be07ac144865d0cf2205c49d8939126221144218935062a1dd43dc815d08e2042c14082ef074617a409d833f002f036400b42899502082453c815d14a507ae3458a33144e19748eb82ef0c023f4a0afc131007612d425680fd05ce089c0af897f12ea26241778139061e140432e82ef10a217a415c86791fa6061c40b877525060b7c14482550b62160a0afc15f041204245958bdb0272275a0afc15f13c2386c4d0415fa30a27b44d68def050204e43db90fd250504c625684b50262262c4f18109230a280a098c2e7146a12d417384ad01fa29ec49d81311692294a098c15d026208220aed0ab1bdd04c68bb9184802f0b6c0cd8016807712b425a80fd05ce0b8c01d8933095a2db409891b5188504c625a8c6480770b8c173822712ee26fc499868b229219744da88591366266c09c8453021211cc67587b70f7e3f443e490fd0e0a1c442698fdb2542412466b829505ee0f6401d80cd054103f617382e31552057407e850903d60aa424f86a70d66057c4e0868b229216bc817920302610aa635986a70a6507ae07e81eb093e1a9c359815f203604cc1738aa905520cc415c8fe317b62caa198c2a903d6127c55482ca862b251c4968bdb12610b2e8a682b9a406262a154c2e702ba1a9c35980fd02be07ac259901b0a120b8c554846105520b2c3388fe905a20464597852511de05ec15c857304123c3a165c119060e0b2c5de8f07041327844a28109131107ae35386b31a5203f20afc4ad1a5103f617182e702ba2aa423086b301fa19b4338830702be0824198868b066e07ac1e2831507ca48bc51b43e58816480a18ac64f060e0c548958ba90afa292a1e2c64f2406127c1e0833d078a0c5417882ef16890f165188a05145d07ae19882e305ce2aa40ae80fd0ce2057c104864f0cb607ac9018b53168e127c17a86c31a4e13ec51c41eb8d16118435981eb245e2e7219bc33105c60b9c554815d01fa19c40af82090cb60cdc19882e305ce2aa40ae80fd0ce2082433683c4866f1acc345846103d648bc5d2433185c60b9c554815d01fa19c40af82090cb60cc45c681eb18350cc607e867105c60b9c3598461155205740af8209176a0cc20f5c69105020cdc0f543e1890a2d72198c64f060e0cc451a831516d90cc61f08bf106622efa1f0c64f060e0c5452a8a4306631a449174315a3660b2c6f2420984122a5c6548b9b18ca30945ee818b0caa0f82104c9f5177a1a2c1838209062a26fc34591b307c90c5651991b316d508261658de282bf03f4338866d0cb6057417182e715520cc40af914908aa082424384db0629121e53383e594a60f9452043158d160c542518bd8862b)) (q (ReplayFast.packedGroup 6 0x127c6848fc2820f0b9c08380e5050224fc17389350b223b548694107820e03940c585e9021627fa09bc4331b35042e3489226820f039400b80fd05ce279449e813917b627da072c0fd01ca041c34789a2820f193c8c089a681cb0b9c08186b3093e342400b80e516562d52072c4a3149a04245ab403b8b9e30ea00bc0fd05ce00ec09d833f193a005c07281070206347c8a4810b026e127c17582890d661a9c2db853309f60c3a09bc1031a3e042c09b8c7314f504de64e81031a3e452409b82eb050e08dc084876d102e44fc581413785d6127c35986a703ca04dc51a8b8316fa4a2c14f41378cc20bac24f851505121dd47e492c5026e28ac51684530b6e0b642a58a2e826f198409c8155246e1d4c5db8dc08217040c68f8208820f005c09d80e505d60a1c35386b30076127c09b833f01fa0b9c083810b05261d7c7e8876b21fa3f2496283e7050a19943c492570e7649cc208825524e1042e5cd8b81146604e43a0871510824a2c39d4107802e04ec07280fd0d4e1acc01d849f193a0b9c327810703ca0a0c33082eb050e127c29984fb21b620ec40c8721227e160408542898d661a9c41c928b21b50a0e1758a35170604e496287150c1217920f2c66105d619dc40b88150a661dd47e884fb258a436c51a81391705042e143883910761dd439082a50c920a9a083c66105d60a1c3c78293220e1d7c388876b21fa20848fc913f0b021922072c01701fa1a9c359803b093e04dc64e833f027603940f28661020e042c5ae827f220e40d4141859717f50a0e4198c1f0baa300a085c53309f60bc482390ff10721d842c5919716b1041e09d80170d4e1acc173803b093e0cfc171813701ca079407e91490216046408342678a1614ca0f2cc2516b6384c3af85331fa248ea085c661193a0bc41f088ff1826295413f84531c26441c425875f0aba152c5254107867e03941718137060e0b2478340e5827600ec19f801701fa327417381031a3e0a0c8a482f10cca039408386c10eaa20e430485b6820f0bc415484fb0c0a43fa072cb5b0512294a00bc03b0d4e1acc24f8533027604dc17182e701fa00ec19f8017175a2ebc64e84fb0662041c0728816820f2ebc32e8dfb157103965a286550b6e173c5dc4017993a039417782a909f6041c00b8a9d14822f3409c8337250d005e17781070a2a040c68f8016820f2d2c5128295169d005e00b810904ce2f240aa81e4802f0a048a482ef147a21ec43c8a411476197486d8453020e042c41c883b10821cbc3b087750f961c6414884cd08d20ca400b426782122f1409c92a481cb2f3c5218b5104ce04e414091390ebe43f407282dc84cf040c68f8266846f0a1c3b0877505264b1408181391a3e08da19fc13705c6360a19bc77b0e2a1c044209191099d0c562868fe0861f182487f42a184f2285211bcc8702122e0a11acafd047504de09b813b0076127c07e82e70d661a9c11a8237061e0c5429984fb128e27bc4f182a113150c561738fe2861f0b9c07e803b027604dc11a8237061e082418a84fb05de0cc687f86090ed10c5601d82a9893e0aa2187c13702760b9c07e803b046a127c35986a725160c3a11bc671093e116444d8d1f02060454077849d09f608dc187c30f0caa2a744f68c2d128a04e4202430f85de2624496829512fd08de44d8d1f022a0a34077898b0ce2127c8778d1f0206116435986a722721d7c87e894713de04e495082e90a722e447f642358076127c17386b30d5a1a7c11a889b1a3e08dc0108114846b03f417386a70d6600ec24f853309f604dc11a898b1fc6251c4f782a113c508d617380fd0d4e1acc01d849f0a6613ec3228137027615e411a82b984f2252a11ac691046a24e449f8497125108d61a08691046a279c4ac849713ad08d61408139080a4a0c2e78777205633f209bc0fd0d3e1ab435982e70076127c09b8c9d0c8a215c11b8579046a2d745678c0d092e307a11ac23512e908de3228671046d08d609b864510ae00ec24f867105ce1acc356869f046a08de22c889b1a3e43bc757849d02860e44285926f202508d64a7868b0af2268424b89a6826f04dc47082350b9e236211ac117225623920cdc58b18dd061e2e785d117fd04de573803b093e1acc35392f50ce20b9c356869f026e116444d8d1f0286045493780ef0a4a067a09bc6a70d660b9c01d849f01fa053409d81191262069c76c82b91c9a14e402c807b05ce24c40d381191dc2061c0ab89a1135a268c00284a5026e4aac11a8237105e3c2c7818ef11e120c940cd8043040a1f9a15cc2e7023203f40a681a71db20ae4022800502ae3b8215cc03b093e1acc35388110a7104ee34f82e305720c3c18a83370d4e1ab435982e701fa00ec24f813b1a3e040c44d833105261d7c38890fd10420eac1da833f14cd0ed6149871110421d7c3e48b8914d2313c09c853309f6133c30e910687572fc45c48bee866f09f413f828107550cc618a830f05720b8c34f8331066e09f413f83ab91662e7219bc2e30d3e1ab435982e701fa00ec24f82b902760cc45f78d1f02060c3c64e903517d216442ea83ab17bd0cc617182e701fa00ec24f82b91a3e040c34f86ad0d6604ec187831511360a0489c875f21fa0cc419b833f989a319409c92a1177a498408a43378572347c08182e301fa0c3c1408c9d206a0cdc419833f0b26) (ReplayFast.packedGroup 6 0x318209bc17f01fa039401d89ed135a04e400b89f5031603fe9528a02807705fc336801701fa0b9c17186b30d4e1ac40c3868f027a062407f849f091215e401d813702060424909813b19120bdc57d413b8d660b8c173801702fe061c09e81890d4e03fc35880fd007604dc0819213021204e432a818b02764a942e78c92807719b424f84890af204e4140868f2422063489c875f0ece1f2436b904902c2022401d8ad905ee314201dc49f0d1e146481a8d89099e134422883b300763abc3b7849d1fe60ffa0c6c1030212484c18540ff831204f40bf818705ce0b8c359869f0d4e03fc0c681030212484c4d9418d82ba26cc42e921323ba23c4132814300aa03cc82e802c81ff061c0bf8189027a005c17382e301fe04de89c81390ebe1d9c87e86d7250e479c82440ff82fe04f400b86b30206042490989d90d66040c909813d02fe04240c381890272195434786a7242203f4173818b138a04dc0c680ff1321062609e817f030e005c17382e30d661a9c1138193031206fc0818109242626820dfc9a50caa1a3c908818b037e23c408c8eed133a04de3048136837f48442bc8655037e04dc13c85cf159106fe56082f717f10676757849c83132f9c347921117be10cc46688cf0caa2fa42c685cf05ee16ec6bb8ded0e06062412790d12105064e09e81870d1e19b417186a7093e12242bc819317d20bdc55f41938d4e19b424f84890af204f40c3868f002e064c56382f71829064e353813d02fe061c908818b0caa1a3c13c8ac91582173c219852309fa2b3a09ec2e3085a1a9c908897905c60b9c07e801702fe061c4c181390d1e1acc34f86a7027a064c40d86510b9e375c3c38476832719b424f84890af219445b284a10b9e10cc5b18dd70bca16bc8ee82650f361c5438e833d04fa15541c4875705c104f635381390d1e1acc34f82b916ca064c5b18347027a09d20c9c4b123ba23c4132833d0ad615e4429900f1e7607e455640ff81fe3ccc797867f1e690636175903f0b29061e07e82e3136a005c07e817f12fe27944ac818b13ce268c14081c50dc60bbc4f7417f81fa0b9c49d82e7125a0b9c07289450d4e0b8c1738017127a1acc499868f242209e45038281141621d44398a110b9e06fc81a921b1419042e50485fd08ae2982072c187021605fc140869101ca005c07e91390ebe1f2487e819d031a079430991070c3a064c09c9035198a134c2d98ca683cb165c0c3418da2721c44410818c833b042c072817f030e005c173819d03ca184c546419d821603940bf91390e2220840c3818d894e47ba0c3c10b02fe0a0434880e501fa0b9c0c3818d033a08dc49a8833206a0a0e49b85d5127d08de89c87610f0e1d9c36b82810d22154c43590350b9e326a0cec10b01ca05fc0c691390ece1b5c0c380fd05ce08dc435819c846f0394085818705ce46b40bf82810d2240d42e78a76833b46b489c87610f0e29cc2a98c86831b061c085817f05021a4407282e3206a46b40ce818d007506762e78c2a831b042c072817f05c60a043489035106626e42ea85c91869061e085817f01ca005c07e82e705c6061c6288a85192e04e489c875f21fa4a1c65241878b9e042c0bf80e51a1505fe0c684590216005c0bf80fd181e1a3c0c38bf70b2e067460a42078c9e43a20cec64f2302173c24f8782830f11642578833030e30542c58782831b042c00b817f01fa303c34780e5180a06342e78c14831b193c2db85af102e40bc3dd91c1182905fe0c680e502160b9c00b8207033a128c3398ac302fe285a0cec2e7230a06745244207831a042c07282e3235a2f8a0c6c2e313360b9c498810b01ca06340ced14d0c12062c8a6867b103e1c0c305418d8d66127c253845907820cf44ce8833133e269c8d2836b135105ee0db823a827b13f45b6410b8216005c07e82e301ca25d44bf898112ee04e488a86d70f1611da085c2e71259041e257811881ff053c07f802902f50396085810701fa0b9c0c680e5027a28b20c6c107021625f2072c017020e2604072867305c6367c4bb82371315042e35986730206041c911845907720cf4327810b130e2dbc297900282f719c4429814d230e030c0bd8b9106e1042e22c86b307720cf44c389830c9e1644801401980324b62083c10701ca005c17382e3021611ac8cd8109149e28242c981c519a1042e08382e3031a26e408186b31a12127c08580e4831b0b8c0838c3b0b9e39cc56a410781ca040c327801701fa1acc0839223031a04240ce8207027604e46428e7315f1081e0c68103020e1acc91185cf204506763488c8915f6164c17b418d8206005c17386b3031a127c684819d151a128c53d419d82061acc24f8d0901ca03f417382ef033a128c2218a0d040e13f4539420785de081c87f419d81ca005c1738a0f13aa2a120c6c0e505021a44327801701fa0b9c113818d0506222454682ef0cba17a441a8ce91fa614041d188170eea16dc26382db033a16b412480d90b050a0e17380fd002e03940c68237050619ec8e98a8e85070b9c07280fd002e063411b86910c9e205c40f85b70e06182c173801705c6479a0c6c281110a221c53e8a8305de17a441a8ce909fe2f6c0c6881701d604fc3ba872721f60b6a11bc4fd106907962ce8a0e82771a4470385e5185206f4382820d0476022465c4107820619cc00b86b3020e))) (q (q (ReplayFast.packedGroup 6 0x7fc2b045878b0e058c836844c8b23034c0ca45818b0216441c283771ced164673e83791f4d162657a83b7160d161e06290f88b0749dc15f45819f5e39ec1bf8fa48aff357c2a292588afb4a1c54c9138839319dc40b88190fd207222b6c6ff109e434412790b48487021404082428acf1b5473445318a620f7a2b0ce791cfe16e473a445b88b649448ad45538aa6265c2a983e50cc226f433b88151fa228046e986012255154e1f285530b8e44ac4cc455d9a4e279a272c68d0b9213922a9c3e50d1a171c27241cf80a6073a2a8c1c52375153e36a900902ed152e06d88ae8a8724fc8ca89b889ff032c27f452f85c649220e5c4b50395136e33184da8a4b032c3d541b38c3206ca269c37309a5148e3659238828f00a40a345218d3a202228fc45d1285144634f869b0489143632a8dd68a0b1a346ec41c98ca20722280c0592101096606a825889ff00f44ef44db8b1e1b6a17cc3d105f106ce34a81b28567036415944d3870a4b32267c0d50eb511863488e0687970bc42e1853684af007c04d80552325030e12b83cb0186047c23044cd868e0d144e744638186118a263c3b70e6112fe1aa84028967198432f8bd289030e3c24e44438d221a34610413b8bb604ea1c4c659071110a622c84e908521204221851111dd129e57e823c862f0c5c3fa4487890e04520ecc1d900d9125e09682c2890f19c482944859282062c4f944838ce2116422a4477900a498223ac3511c6911c60db823c88d3139c35a4461a2b6107412b414588c20512093c1270b0e15f44ae446385724b1c8ad425788b613a412b445788b212bc1e144558cb2192c34e848288871964349845b0c9510ee2a0802c885b048420fc017048506fe11e81bf0481102e44d840a8833226c256840b86be43ba1f2c58b07c9101621d853887ff1a2c3468cae87f70c0c06343e58b3225721f0c463229d0f7e25690ee87b313bc66c40fd8a1203f21e2c4f10a710ed6173809d09f205ca09cc1390c2d0eae2e7912a874719446f0438988b2453a1a9c3fb23d90cfe19f835307aa0f4c76343539f460f74764433f9d963ea41eb8fa485e30b9c1784337835e358a19ac935021225e2198c34913850ca60c58566861f163c17b430d841a3f92185c5db231d0bc62ed809d04850bae171832085c3173c61442df8d16273216ec3530bd50b6e0fc8ce085b3077c2c29140859312fc82242b989d2346a154d0c50dd60602153c4c3027d0a96347845685430b9c04e85db04890a7e23e925a852b14f42b0417580aa05d2148c65122fd0a2631182930c4a18ac8be428789ee0f3a09ec13d0c1d0a162e88ed6800b00140ac81571dcd001600281551d7109d67b18ecf17563c6a0cdc19b15ca31bc2c78aec84cb3da428e8fbe84a708a475e423795ea163c6404203866a330a091c5db02450796553827715c1072e2738d2c838711147bd41bf809e07520cec68b0d2230920c9c8c1251a01820c6c06511fa00cc00241878caa0424886416d883e0f2a0b1c0b50186113209ec3db07a616f209dc65910fd04c693a8ffc8217042c7b185171ec9042e28c8f64820b472455b81c3038a2c9a07fc04b06c503f6230849c81cb05b40bb84ed24f9018601980d300c102460e58104807707142c78338802f0394173803b002e0a840854017802e039401d89f501ca00ec4d6803b01ca03f44f68187021604e40c580e501fe00ee085818700760b9c35986a70d62089c09e8091027604c40b189a10d4e0b9c01d818702161acc09e8091027604c411386b102c6062c09c92a513c5058e0c582df0212114c0c5868f0cd219540c687670e221b5c37785e502c637bc23a8089093e128419e83df0912372408c899f1c8e080c201418d82120a5c4a781c5134d04ee07e82e712761a9c35982e7007604f407e89d70122042c07e82e70076061c084818b0d4e1acc09e81191dc2063409d84a11dd219fc77689e90b1225620c6cd2b0d4e084c2bc895905ee279a09dc10903162fd43c48c6a812303f400b82e70076042c0c3822713ca1a9c359813d0122305c5268c0502122b1c60a853d0579024634786690d4e024453a9123031a15e454282f7141d02464ec813908a6042416f92970ebe1d9c3e490fd0dae1bbc62284cf250e335c23a840d07ae00f404885050faa1bda085c1870076039400b82e705c61acc353810b17ce297c62a8c53027a30e4084813b18a10636244849f02b904ee29e813b15b1042e07e82e305ce061c01d80e50d661a9c0858c4d14ba31245f2813d186e04246238ad70a7a04ee0e2857f0b9e1062085c2e301ca26fc35386b305c60b9c01d810b027a26ca085c68f05c60b9c0c386a7031a127c09d8669091215e44cd810b02720b7c94b8519243e1d7a09dc46b01ca005c07e82e705c62fbc53381390276362412987cc831b0b8c1738187133645cc0ae41899be637ba0c3c2e3057225da09ec8f12426477409e8143072249d20bfc6510b9e375a09ec66908b212c40ce41378ca2400a01dc0e5002e03f401d813717162e0409e84fd173504f6072803b026e2d6c0bf80fd170204e41718b6b002e2e2c0c5813d061a359a0b0c17d029904f65ad8b6b05de2e6a09dd25518c904de17180e5007604dc5f7817f01fa313409c801718aa319409d85cf18b504ee1718bef0d22195461485bb104e1c0435f8cef0b72) (ReplayFast.packedGroup 6 0x3e1c05a81408193038c0468f91072a0ccc8a38ddf12a502d67a7808d1f2203240708ec101c639a40538efb0de217ec3758059016a368c137818f02a6055c08f8f38814f1bb437c815b11e6229c2928f6b044e09847c0408d811a3e2c0538141891a3e32059c2731685029e12780e31cd201640708ec1006201e47a780c9082245a438486f90e6614040538efb02b6229c138818e814f3d3c0708ec100f2038c73484110192093c0468f8b014e3e1402c831b016636f46df805309263c942458491226606bc073802d06663e1c59c822720c102360538f85049e038c734805901c23b0401880791e9e03241be80bb0dd602347c684110e11023606480e301c23b047a780a71f0a39a4018837d0176050437686f908723ce40ab8525011a09747c08227039e3bea21cc6eb049e038c734805901c23b0403c80c908721c2224ac4dd10d910e605a80b70166103c7c3905509ba10e480f41418dda1be484b8e6900b23dac47988b902823bec1eb815302ae3e1c79c80f1118a14b42088f8c863701e4734803124ca1402053c24f01c639a40708ec1006201e47a780c9017202cc6de8dbf071a0cac80c80a7091a124c2458f8d1e4a1044280913324ca039c0d78d60814f0e3405c832b2032093c0718e6901c23b0401880791e9e36f46df80a709363c9418d840f1f0e0fac7f3850908890c6e19580c901661404899926501ce12546b040a781c639a47a78f8b049e01640708ec100f2032405a8f8d0a3210443f580a702a6055c261831b1e711d7e3288d488bfb1ccc06a851d04f2065225fcd431a821ad2091c09d0bb613c425f85fd02450cd619a89c48ca732d43458cab0eee2e52186cd55020644e43af90fd061a2092144c6530511199633282f523c51dde1878b1c8edb034c3f5476b89ba3f2a135c6fd081a01fc06688a704d6063a14ac65f052a469a3b4c01d14311d8e03e88928ec3074439d8db2870b079c1c2475ba04e01b224cc4b509311cae27b876e8e331cac56d8273166515f638c87110e2a15f23abc0d300d11d0612581f9221d00560cc801503f24c0232ec74102ed16d602b80510489139e1f2865c879717243288137241216d419e81bd0da60f2a25fc43d097d126628484e72205125624c8495035d1d563f68d628ea7101c1e981a086c3006c1b0474d824209123a1c0b711191d0692592ba8e774bbc4b842bb8d4a36c2128c06b04a23fc415d472f8b464b7410c43279d620c9a395c27904ee2a82002c0051e6200146dd8eda840749bc01682030ea21c0a0cfc67124de067c016427584ea3caa390c69309d60c2a227c4fb089d1b6e33886da8e3b413c0634703851a459a37fca8f1726042464946f782122c02313c68b1b6e189c1d146e9930e071437446498d161922374c987038e2a92373c9550692255a371c6b3129207144b346db851a4a3a367c29105811b1683285288d631a8c358832088eb12bc361847482eb13dc089817525d11b0e089835725d10f0e409835f07851b0634587428d7f11142de81fb0b423efa359c1c7218d16be0e386510b5d19d607184028133026433a4695868e0d14617464fa412261a23ac475107917f604e82e709f2355432781728947128c4f145af8b5e476c2fe464f81e2496a30dcc311fc917de015903682e345bc2fb817089cb162c30d83ab09ca266230dc3ab1401186638d87bc8bdb19443e34225844a0912267c3e50755072632781c90c3618646f0445d8bda133a198c4cd0661081e10386190c4a441a22dc4e908b50b7622e82dc82731a4409c403b8b9e00ea0d3c153034d042e27d810a8cf705dc078927c8cc3129433041e787ca1a5433d81e70b9e39cc4b2469593fe19ee63a912a83cf079c4c54679816e1f6418e41e78ce6354c1d58d5103ce2dd2308c1b30c221382300c2e50c0119de338812d08ca481a0cfc12d033d197632e84e08ceb13dc08981768187030c15c448788b234242a08143090d19860848df5219219d232dc109243a4a8a061c143018519263488ace8c3b457c01f44a3894627da112c23d044602dc11241e58c3a0792200d121080118f6845863c804b0214040823a8047008c0128548878b10e41e2463d8d661ac40908bfc8c730484120431b8636461c24e46238862255230ec2790c39187e0d78aca8c3b09cc59b46178ba22bca30ac3910b5508b611685388c271fb4197854881eb00b407a80ef093916ce2d685b28c23186c2fe460b8ca24be22e1cc7718ce0edc634418b83162512198c9c506622722231c5c30a65100635986b1080610040b180e314390f368f4881d08c60f32300c693215d16f663e85bc8bff17442e78c80831727d40c589be88d31a4c23445fd8ca24672242c485137517be2e985d10b9e2cea205c4ad07be0cac20545978b5617ba2b0c5611fa9164e2cb85928bdf066c10c45c3882e11222c4c48d234622ea1c2c58916410e062e18385070e0dec1c08e8087c345d41f0802c8bd339240fc8e4a8b870e142e1837d06ea3a222e1ce8507063eda1b0c02906c116762ce89608b7f10542264385870a16fc1bb83791d1516fe743837f1f7916f6633843118d916ce4e18431138d16c622285808b5b10cc21789d08b3b256c4aa8959107e25922cbc5971cda0df47c9459787060dd473543859f723ed41c28e828b2b01541b045939cde3e541bc8f968ac3)) (q (ReplayFast.packedGroup 6 0x5b67a780ab1cd200c4065803d1f0a022400084f302a6145401f81330f8a05cc39b87350d4e425c37c890f011e0dcc1e8816d0ade118a0b6c4f30a72123480041279f1239a41c180b2815700f47c28047807e015421f403d82da000401f80471f1602ac01e81530a2a00fc73488a11f123d3c0c887370e6a425c37c918b011e3e3c1e884152285011e01f80470bfa3ce4000851506fa243c37885fb023b1f147a740479e9e00f40a980010a2a011c1e88830808f3d3c01e815300021454023883080df17ec0c8404787ba0f5c7c48f87082a054c01f90551f1a3d3c155877f0891000603783730002049c7c28047067e054c08e83d107da3b0401e816b0efd05b60668f4e82d7243c065896c823b00043bb8047808e05b47c5404783423b040b58047023a00fc0238b3d024e39a47c281531e9e0aac001411d81de04720d0c1a11f1e00fc0b58047167a049c0378e691f0a3e1c192837309fe032c1eb8153219615347b580531ff50686000839700dd019e12380c6808f000403783971f0e049c7c2806f06e63e3c0b68f8b00ce013402380531d8239a47b581fd0a9a0d320b6c001072a01ba033c00100de0e647928f87024e3e14037837302d639a401b816d00ce1bac108823f0f05019e7348ddf00cd05b60938f85006e01bc1b9815309fe3b040b28f4f228a3ce2093c001071a01ba000cf8907ee3e2c3be81271f0a01bc1c98f891e9e00047c681271f0a01541fb8f8b00de0dcc73481a1043e05b4760421f81b600fc04091e504460f441f78f8700fe101c21a87b10f5e425c65e80bb00d24b6c0038f6b077e08cc7ea883704e23e0a0d0ce691f123d3c0008f8d024e3e141fb8f8b00de0dcc0a9821f1d82059479c87fd0e6e418c0d08618843f036c018890f0dda1bc437c85fb011e36043e283d1043d0686000800389363e32000c16b00023c9407781270a11000600081531f120fdc7c581271f0a01bc1b9822b1cd2068410891091e9e000c151422b824e3e141c9806e800300047a741a186e606840f5c3911f1d068606b85170dd61f040348599095505b60b590e702da24f2000cf8901b610241fb8f8b0a2e049c7c2806f06e600fc59e8e6900b2000421a83d117663b0403c8031121e0acc375826f0021000606d87b10f66000484b85fb00d209b42c8412787ee3e2c7c4803f024e3e3428b84091e9e2cf473492f705561bd40a9868108560682093c1271e9d052e5d1823e824f02d47c483f71f16147406d806f06e607ac21581271e7203c40be852d0456052a093cf8900de0f1c73483f71f1614741b9816b047e1c7c341839f06d612ac0938f8e83d73e241fb8f8b02a61ff439a86f910463b040b281eb1e710f1e7c483f71f16147406d806f06e600dc1e382b287ef3e2401f85fd07ee0cfa215c03f07a20f741118ec087ef0fdc7c292f70de217ec7a780db02a6064428d814087ef0e3c037cf4f00de0cfe0b5811880df00fc33992991cd20cfc7c281530f0e3e2403788a11d8101be1fb8153007e01340b28f3900f601bc06d8e6900b200dc97b8d690dd61bc42fd8191085609bc3844787807e16fa3c2c5ab03363e3a339c16b0ce63f0c7c546738f0e19cc7c5833f1f0a00fc7fa8f8906ea1e1473492f70de218b43be84aa8f0f19cc01f8787253239a23c3cf8d1f160cfc7c2803706fa3d3c28c8d8501750f6e2d98f88867f0f6c19f4783a1ce3ce21edc16b06c10cfe92d816b82d63e241ed8f8b067e1e0c4e3816b1f120f6c3be8f8a8f0b00fc94c4783807e0dd41c18f851cd20154037433f8f060f6c0b5833e8c3308fc792433f90660dcc7c4846b007e0e7c1c88e691f0a34f439e803725ee40a411186ed1f0e0cfc2f986188f070f6c1b5874925ba3e3a3bec51d1e9d0f6e25783da8bfb2cf473443db82d63e242fe84b107b517f60b58f8908fa3e141fb846b007e4a64734803725ee1bac37682110be60d2c009849322123c921fbc03f06f202ac73443db88fa3e1424f810307ba0f6c76086d51cd20de44bc914d139505ae2fe844507ee1df47c383731f0a0c9423584b902d63b0401e83d70696190437a890f0eff0e64734477d8bfa1dde01f841308950fde2fe803f07ed17f601f85fd082a3874875461d845e187230cc325069517f601f83950b7d142692d8f848a0312b408c4491807e4c12245ce69087f0e4c037406b807e01aa21bc3dd086d10e601f807286372cbc79242b38a3a1dfc05d427180b20acc2fe4261880e3e1a115cf870986101c30c8898843f3ce49698f86839f146c7a7416d82ae3ce2059c4931f15000602c87b10f5a425c008800100c500fe01f8f890c0e18347c880b31f1d047e3038f90817318347c740a782b622b4898408da2a23e1201fc08d1f22038c73480e11d82029c01f8985016702e405b811e814f02347c880e31cd23d3c0708ec1017202dc059837301923e2c0538efb0f423e141bf8f8f023f15942fc40c986fa0e1c7c281e11f1d02d624d8f2481671bb437c80e31cd23d3c0708ec1016e02cc77d815b11e6229c2928f6b044e087c7c040b3816602d40468f9101c60ccc06491470e92377c7c783e515d90326199808d1f2210fc0b640b38dda1be40708ec11f0e02cc1c68f8507ae2d0c45c822704563dac0e78f8081673e1c37686f9011a3e440718e6901c23b044a9898503c202cc7c240b58192) (q (ReplayFast.packedGroup 6 0x1c4c320834f1ed615347c7839f0871007e0008efb1f1611bc0208375008a013c7348f6b25ee1bb42f98897069e2a6c087401180023bec0088f85083a003479c80031d823e2c047801f008a0f2473484c306fa4acc7a7408f80223e140018ec1007e0284035c15300023bec7c5800d1e7203ac3f1870f00d50046001813f1d8100360068f8d09ba05f40088153029900460528f891f16000c760800d1f1a107426e907b1f0a000477d846f008200447928f4f0a3a152a008c00d092a3e32006c0a51f12000c7608f8b00023bec28b814b1e9e0ccc06d81910e6e418c8988f2502f200347c283ef2341003606d851703221cdc3878733010e0ecc0008efb007e1f8c004800d011e019c008414b80063b041d980a51f12049c7c585170812000477d815316620f441f78f8506ea052c21a87b120c644c418d414b814a3e2406d8f4e824f39a406b806e814b000c7308ec080073e2c0008efb00723d3c066815b014a004c7c680031e7213747f38f8508de125479288af0a2a2252001cf4f00023bec0ad80131f1603ac035870f0fc6000c7c287351fce430415340a5876602940008efb00723e2c01f80cd02b61464418801307a20e6498340a59cd2032c0374075a6120e6406a8e6880df3e2c7c380011df639a4019806f1f120e0c28b80630de218b404780751ade3e12047c41b1f0d01d67c5806f1f12145c73483830812000477d803300c61bd4340843507a241e4693835b1f1218340f5406f9f1639a401f841300de112c0008efb00660f441f683eb1d823e141be816b02b63d3a037ce69007e01bc1c6879280df14547c580011df600cc7c2837d08de11b2009c16d00023bec03a80e91e4a049c0b68e690026000477d807501d63ce47c4803902d60f441ea8f87065a1dac037407580023bec01c8013011e01d40b68e69121e1bb444b810d08d61d74113816b07a202940a5416d8922004a068c32d225a40a2047c08f0026000477d80391f123e2c7c383d501a2124473440d1870605aa047cf8901a2023c734816d1f0e36040d0c6fb20c605620b6c11d0025023e84580139f123e144508e6900260dd404740139f123e144508e6900023bec009808f811e3e2a009c8230df61c3c068846f0fc6004c21b408f81a2000477d8039073a124c792815901d21c5c37c88971046023c0868f8507a211ac02587f082b3000477d84930061052e7348f6b24ca1e9209fc13f07de00fc5d98001223e0fbc196805106c504fe1f78051065a355c09f930907b504fe02883ef065a12bc1b1411d80023bec03a84931e4a44c480b86f1121e422c734406f9f1a3d3c0008efb02b6146c037407586e600fc03a811d02d901d61b9803f1f1a052c03a813e82970dcc196803f029640a426184d902b21e4c7c4415980023bec213840902b23c940e787dc82b30dcc0008493024e3424025835c82970dcc01f83d107d60fbc760814b1e4a01d4093414b80023bec89887170df221a47a7413f9cd204741b980011df600cc79c813f07a20fac1f78f89024e3b040688f2502b2052c047413fa052456c1ad411d86e600fc2468f8b07063e247f383eb09ba406c93640ff9e4a011e0008efb00b6056c066803f2262029c38b9063202e145437c873710d20f441eb8f85074a49b41358f8c8007000477d815501d63e2c00187e3008e39a2055c0011df60f441f688691d8101ae0008efb01d61c9409f84c3204d000e3fe8f8900d64abc001406b80023bec0758f2500d639a4069912504ba1c947c2813f09863f9a035c0011e4a3bec075905f1f0a1f8c405870a80d303642ec40479f0a0cb47f383eb1a4e03fa018d1311e49001e97b83bb0ea50006003803100020f7c08c403d806e02ea003c055007e122c00080071f120e343838784800f001c760806b00aa00f41e883d51f0e49ec0238f910c063e3c1c887ec808f078405c403d807a3e2c1c1890f0dea1a0437885fb019600c40008515086a10242038f8d1f0e14b408e8f38800f00f47c58031007e4794111882f07de0f447c48f87080e011c73480d7070602ac3d887af212e32f496d806300d23dac0038233077e377c0f0856080d700c40008515007e039c0778f2500d63b04111882f1f1205a4884871f0d0202ac0b6c0751cd102ae018882f1f1200fc111803d1f16000428a80d7070602aa0b4c37307260e447348f8f01ae02ac3d89097248e01a2035c0ef1e4a03c479c80e70002145488490630e6e047201ec0010a0200c6000851502a600c4760804d1e9e00f47c281691f12036c0c88737212e4bdc0358e6882d300f47c280311d823d3c0b4800102a6145401f8dbd1b7e05b4734803701a6064439b909700c60dcc1be8f8b082a11241fc852a82db00c4760804d007e1ada01ec0311d8200fc01e816787ea068202fd05f1cd100f601f803d260a39a201ec0311d823d3c000851502a63e2406d81910e6e425c0b484f3007e36fc02f803d0eae4b6c7b58239207a18546ef40ab87a20fbc1308434807b0cac7c48373070615d47c540318002054c28a803d1f0a02ac7348f4f02da3ce407880311f1201bc1c1829f1f1501be065890f00de1bc2018c16d1e72059c7a780ab1cd200f47c280011b7a36fc0188f8b08fa0e8429583f306b500c60a9803f006206861c68d8a806300c40658dbd1b7e0f441f9808f0a4e1bf47c685fb255d) (ReplayFast.packedGroup 6 0x1fac0a981551e72003c7c480db00063e1c004840d00fe000477d8b2f0089001e007800d1d82001c7c28051002200040098f250656124c8b0401380023bec0748009001e3e2428d80db04de06543cc8736800f0044007800d1d8200247c4851b00063e1c0038566802300240078f890a36036c0018f87081a000477d837300223e14020832507a6001c21a8e690f620e743ca92ad1f1500461b9800f001a3b040048f890a36000477d803f072639a400f816902a62eca007c011072a00440078f8500063e1c0008efb00263b041eb81a110d1004e008803100063e1c004840d00fe124c0ac8f25202e016c00985e280730fe407d80a28027034c2b340119f16003c7c280031f0e000477d800900723ce402f807f081a00c40088e690026011c261886c80bf000c7c3807f001e3e14004840d006200443bf4047801e3e140048f8b00023bec2378519008e1f0402f83730951017e7c580031f0e00240078f85081a0c9401f82b50fae32f41de84150da1011e0018f8700121f5415a403981d6055426487e3223a2302018c0311e4a00fc1268249049e3e0c7c08f91010a05ba018c0031f0e000477d9131006239a402388491d8100c680b86f120c61cdc05480011df6003c7c28041007e018c0308373082a113428a826d0329003e0008efb001e00c4792913120c6405c39b86f1007202a40c7905f1cd209b40304039801200c479280011df603a40018f87081a01fc8994031801e417c73480311e72020c0bc80b300b2000c7c38009081a01fc01f8519082a019c3b640319cd2034c0008efb00b2003c0018f870012103403f84c903262304393808b0bc61ccc136818e803f00cc05d90f1117d003e0008efb02a6056c4178ec08013000c7c380011df63e340a08009080e103c7c48f91001e007c734803301761bac108849b0061007e7c6814100063e1c00484071f120e6482f8f850936004e0008efb1f1611bc0018f871e4a03a436a801f1d81003e7c5803f06e60324734905f1f0a0dec7c792e1228d00260a08f8b00123e4400780c91cd2004c006806b1d81004e0048f9102823e2c00780c91cd23e340018f8700d63b0424d80fe801f003c7c180031f0e01fc0008efb002639a401980d3049a01d2009c00f1f06036401c824d002500e67c6805b0169004e0078f8302823e2c0018f8700fe1c243998313032a145428e84bd1f1100260078f8300063e1c03f80011df6096c0048f8500263b0401c80cd001a01bc02f807580b201d2037c0011df6004c76080cd001e3e0c12d8f8d00063e1c03f806f1cd2016486c9125016901be1b980090119004e0048f8502823e2c009806f007e0e0c0b38f888027003c7c1825b00063e1c03f80011df6004c73480590066034c03ad0050175004e0048f8507261b52004c00f1f06096c0a08f8b00063e1c03f80011df60cf423780111cd2004c02d80091e4a007c760806b00ea0f441e98b311f120a1c1cc88ea80eb000c7c3832500023bec020834b0f221e5c38d8077077a0434261815302aa461c79c401f87ae20b2009c0031f0e01fc0a08f8b001e3e0c12d80111cd2000477d801300d63b0406683d71c4245a2009c1411f16003c7c180d900063e1c03f825b002239a419280011df611bc02090d918221e54399834b07a20f5c7608b3102a601a2008c05906fa034c802803c801f05047c58f8d00063e1c0008efb007e060c00884171ae23e0400f8f85008211bc192800f1cd201641be80d3007a1bb484b85f306960f5c0098ec0801f000477d81411f16007c7c2846f1f1a000c7c3803f001e3e4406f88371d82020c1eb882d01d63ce2007c01f1f1a060c01f8011082e35c40018f871f0216e47c2803f00ea0ebc17f8f6b042e1d3c05886d1001d01d63028f8e803f004402f8f8d030600fc00884171ae23e040a08f8b00063e1c03f80011df6034c00f80c91f22126c12a8045a1663c9200fc0011df600cc7c68183007e004420b8d711f0202ec37686f9003e3b040ad8524803f425c0698059030600fc20b8d711f02004e04088370ec63e42008c00d1d823e247c6803f010220dc08f400d80023bec0ad801280073d3c0068ec100023bec0ad801308260334001803f072a124c0ac8f250e2e029c37c85150156111a006c01f07da3e247a780451f1a146c20480db07a200347c280110dd61eb497b843500df39a4035c3730da901162468002803f000c2468f4f003e3e2406d800d1f0a3e3428d80450322054c5988e6925ee0044375404580221cca00fc003072a4c22008c00304220562006c003027e047476040038002000c760801f008a00347c283ef07260342006c06b00063b0400f804500223e340068f391f16000477d803f01420fb41f78f891f0a0dd428b846f0952000477d80eb0f86225c05287e2803f00447c680031d820ecc037812700ea3e22008c0011df6003479c80eb00063b047c5801107da0fbc7c48f85003e39a406b80a50e19007e00880031d82007c04e80011df63e2c1f78f8508de01041f68f8906ea42dc1e8800d1e7203ac0478f6b01721f8c5358713073e19047c7854d069d02e60008efb014b05547a7408f8022000c76083ed1f1200fc3c680b8803f074400080031d8200441f790b71f0a00fc77d800d1e7203ac1e883ed1f12007c04f81531f161f8c03b86f125ee39a4020837508de))))) (q (q (q (ReplayFast.packedGroup 6 0xe44109409f813e028400b8214815f1da402a80f480cf3bfc78083751df900e6822806100ce00e406680af0c360ed2057c2e50cae19a43648489242213e42a780e503a243b46a680af02660ba4007874501ad039627c846516fe427c15090ed0ad1033601c811f167e00ea057c4f9240a0d4c6e2403b819a035a01cc6c901f200ec057801b004e0b9453f86690cae1b24244856308ca12740a39027242201c45bf872b06b649e433e83e124a6427c01c81230d5e06fa01dc6c92422039463a872b0075039609c86c90cd21224908872b06b60b940e289c901ca13cc337849902024812072c445027a1b5480480e4827b15ac0fc859282731b2405740f98d920b9418f8657027202bc0b890910d3a03e209cc6c90cd2158c244406b9cce181c731403b81ae01ac198803a81f303e48ba412383a2111406c85ad001e398c7bb837d1ef5019e0338122826f00ec06b412382460182093c1210cb9048e3648669091215e44fc844305ed019e033855701271b2433483e28073142c17284f30a4640f459a8449012600e2033c0670d920e7c1094067923215e40308067197e27fc16c82f501ad047e364865712121c843ad406780ce41144ca406780ce41144cc40678a7a13543f48807038a173c82286630bce136c03386870c1e264c28b851b03fe397208ecef31dee0dd477a410f87e61112086c2910ca5042e2f4820503fe3bba082c8d5011103fe86f87551a25037e0fb90091a25036e06a80dd019e390a06bc9af00c21a2c044830f134d00c64d780db006248d44d480df0592263404481df134e035c34340df933601de13c80888063269c03b84f100c203644d7868b01be036c01881c70bae16bc8068103067a0d1c4d084bb079d00c601880da80ef03644cf8077135e1a2c06f89ab0b9617842178dec81bf037c4d340db934e173c4d680db00c1037e2c78088806300c406f40fb858a0492018c65709e21b1c2ed8669096a1c1c00b80311fba11a42ed8089015207141698b7f204e01b4848849d084a38a206fc0d9167e163437180fb067a0d1c06f40fb867225a206fc3df12d5036e739808881b302244e4806105be0c3a06bc1c500c1034e2e384e681a313348154095a4ca02264ae80d712aa1754044896312ca162c895408992ba022406b80d10dce0412044c0d712ba0344373895712aa1754030828901a23adc081895d01ae25542ea865101b2127c2bc89650d161b9c33480d30912256c3118ff701120252068c0d9093e035c4aa895d01b6042c068895f0cce03ec2bc80d301be122207dc0d701f613bc274859c81f72574082920d0215036e06c849f12ba035c4aa85d500c213dc06d89630b16081c91281c881b7257406b80ff12a903664ae80d90b1a15ec07d895281b3042c4b2895d01ae2554328868b0cd2036c4a880d90206043468f921312b613dc194892881b7042c364895d01b6043c2bc858d091212dc4a9410f92ba1acc08586c90622035c4aa85d50ca2259434585b7100e16ec36c810d01a2257c26f8953068a10bc142845d071504364b2895d01ae25542ea89570dce189a06dc95d01ae25542ea80da8217035c0f3896281d7484c35284ca81b3257406b895501b2258c07580ff81fe254c1a2858d020b04dc4b040ff92ba035c4aa80d101f70dac4af40eb92ba035c4aa85d500c2255c373828881bf256c49486c901bd03664ae80d712aa175416540d781ae2544030895d0ca2259434580d9129e0bbc18689290afa44a206cc06112ba252400785d701b1037e4b2868b12a2257432885cf23660bbc4a740d792ca257406b8949001e175c06dc0d900c1035e34580db12c6035c494806112ba1944390895912c217242f2871101be2534822894f227212c475b40df92ba194409c894e81b725741f283ab12c9035e030895d12c2172406b800f01b311844a740d792ba258429f868d01ae256c09189530b1a0f2a06bc95d12c214fc34683cb12ba25842e486510af20f944b1866b0e4225344b289590cca253a069c5790b1a4adc4a940d18af6175432884b108b2259434586c10c1610c419e8d4b12b50336007846081970624709403f840a00fa04cc2e7013100f61be803c81930ccc20d8cc90ee502ee3658404817329947e140b5806a0aa43a040b387ca2e22058c661002102ae22c847481531b5403991510ce9029e2e7858f038a46bc2aa40a58c420c3a051cf0d0cfe3c62047cc1516ae306c345830f158d023616885828117032c6bd818c80ef195403040759b5a0182037d25d239d01ae23089a680cf148c3378427089d01864c1894b0b1e262c4c385e100ce01844b34067931620344a54063899e262a030c987241206f409b833d173219442e385b7100e1d7c344853f1bda1414485813d084e08341d9897b17da085202fca9315020edc537405b820a2c645a081c11725003e371800e808f0b7421d40459862090201cc0e10071010636a865c807f035410b80350e9500c6278903c80232de40088c88803f1a2c187401195f60044187401383e61d32008c68b191d00360088719001a07942e7861080231c640f2800d0b9e44ac082400f92de260c0e0895c801b0f940f240098846193a003c10b04ca3d92001c2831452118452340019e9e003c0068ec10022000402c8566800300240078f890a36036c0018f87081a01fc0008efb000e) (ReplayFast.packedGroup 6 0x244197802508e238d2048c0ad0229017e00284b1000619c400b84590cb21abc352869d091222cc19785690033152430f8470800b12c4001867123ba47b468986a50d3a1224459856306b1000e0028003051a0a2c02f8019095e115c39e80a70229017e0028003051a0a2c22c84b1014e423c6894019800a006400b8a7f05160a3422c800325d2044c016810307be13dc05c836d0b4e07ec02384450b7a02442fa8fc0808f018471180d6800b000c146828b000900660f380190516075402781f30e8e000c1ef8299044e036402382ad0b56066c22285bd04e9006614680030186053c1ef845903ce00641dc81150286013429485ab033611142de8f631f763d0c767815700bd006600180c303ce0a2c00b86af044a006468940478b5616c200cc6a50d5e000c1ef828b0c8619c400b84590cb206fc5cb9279241e03040628743063a086c28982d10b7a3eb2002c4f50bb64a4c04d9119005a0454199853680070a3414580cd000602040024003819a0a3422c8003095a0c5468f853118960452001c0cd05160a340018005865600b2001c28b051a000c00280cd002e006453f8115013e488a002c01708b213d42ed8deb008d000e145828d019a49ec3238671002e116425784b108fa11e40bb8429060a02ec001851f1bb649ba001c28b051a033493d86470ce2005c23e847902ee10a425784b108b20c1405d81bd067a11148c681e70b7a00140018c9d016d02ee64e833d048a176c08781e7231a02ea066c33d051a0a2c3238671002e116444d809b00aa0d5c02885b5014e1abc258810f02ee46341e681e708520c140ce80bb8b7a001453780b79516017c398409b802e11642ed809b03c6014c12240a7802e11642a086af09ee16d468984c50449027e35781d50485025e0a886cc811b1b54122402986a2115a010c02d14fe045200dc28d002e2dfc00d809307be115c25c836b02061abc34e84a7048a22cc090853b004224842a182bd00c100860fa808880370a34014801b0042009c22c86590ce2025c04691dd09621a9434e83c301ea06e4244408d803601c432c808d05a2029a04bc12d0052006c0108027002e116432c80ad012e080c1e184b105a202340af85f0812f009c96085db037d024e1c7809706d6024c32b808c812704b423280ad0e0619c4240817d0126347c05d4093815a0e4404b833d0042006c381875108ca00a41b58027033e024c32282d081270dac044809300c2027c09b8542813f366477686cf2055025e1c780cd015a1c0c3388465025a12040be836b06d20e341c9839102c2135c07e84dd013e0c0417680b7004e04a494d85db012e449a05bc301004e07c4082409f815a1c0c3388465025a12041b5816109ba0e441c9838d051a006c0138299058607c457e80b701122dfc049809f187e003c09a40cd815a1c0c3388465025a12040be8d1f095e02ee6938676815b1194096828d0042009c33880ad019a0dac1c880d1062a191406f86cb02320d5423f822d16fe02ec0f383010586457411a873b25ba02447bf40df815a0e44068864506d60236096828d004e19c40468e6481a30344056812d0ce203341c9846506d6120427d833d023219641aa80df0a86479c2af848481bf079c005872f0016498429d819d25ba17fc1d189fc81a302b41c9836b0232196415b8476819b041c056cb7f0052006c01080270ce201c42ca92c10aea03d421080ad0d361a7c4078cc924f206fc94040ad851a196423284f5090e07b42b4801b00e20412053c465051a1b6c09281ec814b176c12281bf012e35c2050c00b0599024e2c2858f13f101ae2fa8268807313e4804806700721dc2033c127023100e6090905108be05ca005c08900c2024c36486670912167c01c90450caa002c4e480a100d64544039900900e207cc05680b7003a04740f781f900cd01ae32a80a10d92199c24490450cae158c052806b019a265413f80a713cd033634992530f69029e347839a814b1954050811905361b2433384890ac6167c822865713b6265449f8e130ece1bbc1b7856b021607445bf80a508a2192c0d7828e814b0a6c4e4865b08e60df41ba8343094239444e989f108820772050c103205601ae86f8d131a4e347c19e8c9913a627c44f384c713f5002e04986670d9212242cf85790072195c005806b01420cd4139892b014a03441a387210b9e0a944eb40a58072024c05086c90cce12242cf90450cae002c035857912e609fc0e285cf2201028601c86570126199c36484890b3e002c0358119038a02848a881f3015a047406c40a18072024c32b86670d9212242cf800b00d60464669830e80d7071406f80a50e8e15942b5856305a6397c92981150142226c222806a814b11641b690df1a26347c1e1844500ae398c2b286071ccd028622c90df09ea1d1c2a0856322164b42005c6670d9212242cf857900160b7c17b400b8016071436486670912167c32b80a108b202942b481030e8e09f407980a7022a0cf41be8379113617ac0e140a5838a0db486f841901fe11142d9856b03fe3db2050c6c90cce122482285cf038a15e405085550fde1c4414b91bb125d02861a389910aa21d9434b80a509a9024e04980d700c20a04348839b00c1024e01c90450206024c68982c112e640ac65f904512e6033405081a6819b289c050cfe305ea0b62049c0930d92)) (q (ReplayFast.packedGroup 6 0x44c0028d3306563fb407b835e8037000c166401988b24ba41958d5508b24ba4002809906bd005600b813b0ede00161b58004802745c412240058006005427280150026001419e819d0219005600984af1066000c4fe806113a612cc2e892dd040e1384081868f0ab9004e00284af0006002c003c66907220b1c191400588ae001439e8746800b005c25c86af0e7a20cc352800306d612bc11e82451f8e2cc404a800500160b3404a4005a4160b3a001c4590ce2000c0028007002620cc257801506a2006431f869308aa14a4036836b0d2619c4833801b09020afc21081830e8e3fb4289852305a1006e02b8671025a027c15882508033001c32c8003002600543388459066d005625c84570e7a1a74459836b06b1004e32c84590ce2000c0038013000a00540fd85a703e6086200ac5f70c3d004e00380030ce2005c22c80150026015c029900b009e344c357849321760b0a009c4590cb2004c33887f7000d005622c86710026000c32c80a51165004e34e8693000e0a6422c836d06de203c00983df07720f046d4907709261f3c0f9829d061204941798221055e103407682d5049643d486140138d36005c70b8459000e1a74805835f101e1a4c8138299002636a400a87a1092607cc14e83090536049417980e900fe0abc20681d905aa0fd412586e12185005622c863f000619c400b8455093a02bc0968039013d004e22c80070d3a402c34c84ad062a347c1e2809104be3f92003c0030ce2116432c8015000e020401185110c95001e00a8013004a1cf41a884590d860064088801b000a19c432c802d000e2bf482682d10d3610b4092400788b2004c01286c30e7a0d4400c8111005a005400d84af106600140018671002e1964023848107220da41c68393234600a40db82d124fe07f43f0823d06ca4b740038c791619011e00d8005000619c424d92408053027c0368fb1167900960098019095e116401283c10a820242012c013003220cc338801708b21964357869d016d006625780030ce2005c22c8659244600a422b848324621abc34e83570126090c1c480188037004c0018671002e116432c8015003622cc012922300521abc00c4025802a000c00d88b30046004c419867108b219641ac84f7015606dc01281450676143c11d402588b21964338801b002a000c459802300260d6405581b50e7a13dc23b84af10661b1401282c31eea3fb4181927d06d2148c0d140258cb2006c33880130006116400a88b300460d6405581b7036a13dc097886d0a5e0da4063830100d5006e00984af1066000c338801708b21a6c34c863f0d261a741218455078215048f4809100da04444c7830306021c749038b3d013d00561b58013800a000c22c8659008e347c02f8025002a44641dc82b90d5e1a7433886c503ce005c00981ed088a066c2de8fbb11aa0e1200ac05f000a000c22c865922a200542cb81ec802b017c012801b22a2155c00280170006011c8c68d1f0ce2116432c836d002a13d42ed81e30486012c09286db22a5012e00b85db048619c42cb8317092e454a00ac1e706be0144222819b0b7a389c7cc8f7d002a3b3a00dc025000a011c68f845900361abc2ed83b9021e0b440cd85b31f5d006e0128005008e347c22c801b25d244640f3818b13fa0b447ab8f5b0a9a3d2200dc02500be000c0238d1f000a116432c801b0d3a13d427b84791abe079c8b0818b00960b447ac89cb1eb60e1c72d401b802e090c02f8003000a19c422c8659048a1b54028808d0d32357c8a9835f0542006a046d2670d69017e00285a7008e000c338801708b2196402f85db0a3e023445984710a91023600281fb0119017e00281fb00be023600b869b011a086202fc047000619c400b84590cb222cc30983b90d5e2b1400c40478cb21164338800300be1a6c45980a5000a176c20586af158a473c05c83c10b12123408180a70daa011c2b48104808f1b542ed85a103f623540238b07161e2c9427e86be814b2b1405240a788b219c4001805f0d36176c3578659158a473c1e08493058605ec93c823a80bf005c02f804d0489017e001867108b2196405688b30176017c052d04d03da152202fc0bb000602b4459805f002e023405386710c760b0c0608003116615241b784590cb215a400b8243005a03c41ef8005014a030c4e480cd03ce08f422d8c770b86477a066c45909ea17ac1fe848d03a5029622281630149030e1ef8005002e19641c0847b0d6a0c5c36640c180be19c400182c3015a22cc31d80bb002e19642a3813108f60c6435a40bb800602b43388659158902b600b808d000a165a053c0170486000c22c847d1eea0cac210927506be029c34c8693101e08f412f8da903060f12053c4590cb222cc2bf85df0159017e00b8243000619c422c8659025a017c02a808d013e0cbc1af802d036e0bc4048409f8d26409c04f405f88b2017c34e84930781017e053812d0ce2005c22c8659016e13d42f5848f00be045205bc4710449029e22c84932119027e092909100d9026e0db841e80bf13d412b40258b56001602f9213096211642a080050ce2024401286990912026c04e852081370e4428340258006116432c8671000a12c402f8541242602441978631004a38d40db82f1239e026c35183910911026e00b805f0cb2116433892130c62001425885410006) (ReplayFast.packedGroup 6 0xd6c1fa83d10c3a348a01ec6570b5633da006c00d072a0fa46f886ad0d42195c8b6400d801a00f432b8cca807b33dc718836b006f1aac35686a10d52036405380ad00aa00c60eb84be801b00340188dff19ee380471b8037087a036401e8e311fda029a01ec43d19ee004c6d98205049a365c69984931c3235742068050806f1a846ff8e010d5a00dc18e8d97062619640408fed072a383406c83430d2a30ca01bc00d0d4200c435585328063004c35686a90062091407085bf001a17d4009865706e6168c67b8db31c0238dc71e80d5040a00d4126841100dd00c600680130cae17d42d18db31c0238f402d8e36801b37fc67b80131b66081406a8e011fda383400a86ad0d42195c6cb831d00621bcc36f820f044e0032018c065007a12340524015813e33b40218cdc8027004c935804f06e606f435586ad0d42195c32c86a9072e4bf467b803701aa01ac25f90ad1b9a07fc12581810dd61bcc10886df1afe00c407780f1044e35746bc827b09c601d400a406b809e0e5c1ca8e7080bf06fc0e8404f813a0fa406c86ad0d5210540578cf700b2029c06a80a503a217dc11383710aae12342498e371aba01ac2b98dcd03fe013c2068e192612232c120404f8496017c3e8804e80d7035402c86ab0c6618bc35686a10d5238f42bb824f082242b403584bf202e44c2057c6570335027604e80131bd102b632c838d0f3d004e02b86ad0cb21aa40e885f703aa0d8c1fa8012813b06f432b81d119ce02746658df0815707fc12581e90301027666382270cae19641058b8f1aa61bb430486f907ca2c5c5808349030e2bd417d8a15013a345a053c38706fa3832052ce0b06fe38c204fc037006a369a04dc657046d025e32b8760810f1aac32b8659010a021c05e80bf022e37446678ddd1c3217e46ea8e3d0b72247c49188f7130e237448189150cbe0a0404b40998e7634ba02dc6bd00b5025e2298eb48127033c117827a812301840588a84811f1294716408d9d860bf4129408385ca19ec96a408198861a2c61d8ad5061e2d8a025c4d51c2a012a03fd0350c561562034c24d00d217ec035407d87ca2e2403dc965155227fc7398060800b00142b64079800a0962037c005223501b6002855a80d700142f1405f800a1e02028c0052131013e002908280970c3c0e291fc808f132c258800b058d00e664d8b8316120c3c3108625030900c63ce8d7e80530f94104402582420b8c0f986b10489008637b8ab4803727f4501868b00c20c3c4b1401584f2258a002c01b000a005405988c900f601f445288e3038a3c4200dc005002a02cc48d4015902e00542e78775003605fc45a401b800a0f9c739889c802b205c3ba88c307ce235a002c01b10b609dc4268025000a01ec03f80790062241c448801511f231143e9870500950056437802900622444363800500420052018c02910ca21bc36380250f4e01ec03f807d00621ffc3808039008e171c2e04047804a01fc03e907511f500c643786c7004a01fc03e803119f200e603d807f1202311426888f509f60f62018c07f00fa1f2467c875f12250056277801480530014422803910e1009601288e3004a0014448802510de00c402389111a6e040c0144047804a01ec03c88f9008e1dec36b804b99ae2322023c025009500c6012803119761ca487e804a8063006c4744025800a01fc03e80310072223c0128046807301ec03f807d007232ec39687290da643f467c8d1911b500e600d807b00fa233c47385c7007100c6018804e808f001400d807b00fa21f468c8880806301fc03e8cf910021c54018801b008d00c603f807d19f2200438a807b1a3200c4047404f90de072c486400590de006c002804f04ee2132027c0051156233c03d807d116e3c440e0889e800b0014027402980522322027c341009e014403d807d1226236c170898680a301fc03e8cd4809f01fc03e891b20ea2492025c3e71191011e46783e7116d00e661488b680431d443e7401b80360084011c4b50015006e00d8039124e006c4328039118e241403d807f19de1f4c38a80228073002c43180390962217a022c4b7001500e6030807f00f631143e9871507ce2152014cd0707cd006e010800b0d92195c00d88e30d1600a401c84b111a500e645a807b00f2412c118860110f900a62e985d111521c84468401b8d92195c01482310c02018403d807900fa0f9c3bc877b0d721b5c66b888b0b9a30a42e9801a8053002c01484b1002100a6005802907ce1de435c85cd09620f9c87e869100f601f44768c290ebe1c842e988b08053002c25888bc804b351c3bc40218042231a011c3e711bd008603d807d11be30a42e789168037220c3908876803334ec3038d44802f0c041fd4005800a000c22c86590962002c00b86990c860c1c47880c900d9005e8f684f72426000c22c86690656044400b801902ea001432c801510c200843ed81b705e201ba00cc4f708b219640418019022604440b2801b0cd247b4290832b002a00b43ed86a30135006e00b80030032059400d8023004a154c18380291762379a014c0830032044c08885450cda059400184590cb2119c14781ad02f500960a886b10089008e00c80052012008c0148005004a0362014c3df0036006408880050006005c0b1844520b23f9409d8c31012d009600280230b52006c2c040238032))) (q (q (ReplayFast.packedGroup 6 0x5c00c4023863a0b8c139892a8033008c00c401380323adc0058125006a004a00bc103003612d417286cb063a2cd429180e10d9613cc1338df9002e028435d403986f2036201bc43301b100d62cd80d8801b13b4006403389d20032018c045241500be2e78626805b19a419340198032082200dc01b003301ec016801913f500b600c83ff01a50066031807d102e00b40e28018805b01f440b83e5036617b2015c02b0d3a1a4c34c82e5063a0484041402b824a1a4c3ad90f31c51004634680108003000418b4029800218c2013c0011211008600086b4803b000432540198c9217b200ac4eb0019004e33f8218801b00e43458061001a0222008c5c700fd003618789e680030004006839f001a00041cc80110cae004c1b5800c80274b7400a400d8cae0fa40cd80010026247400686ab0d5a1a84354803080270364006865700260fa40cd8e0d06ea3892006c657001a16ac006839f00010036008800d00320072006c00d0926195c014400d8cae003401080270053066c718402787d20086008800d1c66000401083af0c0e387a010c00d0022007671986051c6100362468001003a15c4006401d801a1aac35086570cb23bac00cc39d0001004600086a90d5a00440e8804903aa06ac31c4011803a004400086ab0d5a195c3548019075a0e9c1d88121048a100c04b873b1a1a026a00cc01903ae004400086ad0cae1aa46d7874d0e75006600086ab0d5a196403386a90d5a006412280110cae026200ec01100021aac35686570cb21aa40f986d500820914104802b0131004632c85dd002213ec01083e522ca00747f140218042000435586a90152079a010c01109f619642ee80010d561ab435086a9004200740158d3f07ca12fc8b283af0a72128a010c0010cb20eb41d88021003a0462010c6a10d521aac35680268023004400ec65900021aac3568126803304840004011800200641cc802b0032007400086ab0d5a1a84354802107620044013cd3b0c1a12fa008c6570cb200a46fb801122460182010c02b0032007432c85dd0042009c0168d911c5e387c06e84091b260044030810911122a340348fd2805b19642378d8d0021009e01580010d561ab435086a907ca0e7c25f40218042009c0eb8d388057196408c402787260002010c0011c3e382c1d4860d1c61006600e8659000203640478019004e00849798e0a804f195c32c84c0804319640478e1f1b260ddc00883470121006600c8000803b000435586a10a6a15c4299401981c60172009c0010cb24bca006c62f0c6a1272000c657005a008401385570026003435686a9005607445bf8227037e00740cb802f01aa00046e3824b2602444c86287590dd609ec188803506e62b942d58e248003035435486ad03a206fc0cb801d044e2dfc2ab86ab0d421964306803700020c4401e80650066046c25f8565003100f637586f3218a1b7c980827b049236e2000c0370cae1aa435681d1037e065c00e8b7f0aae00d437590c526020b4400040378cae0dcc2d584d2806b19640328033023634d2017c027001a00d2016c027002600340168657041607fc7cf8dcc8043008401581ab03aa015c0e8822722d6004c006802f03fe371c6888dc307ba0de46e4402f801a00840138013005b33c4670820100590086354802b22d61aac00681ab03aa015c2018053005e074411380270026185c06d80350d521aac20185570cae196432680371b8e34747048d3b04960b5c1b980650156022c379829902a6056c01086df09ca09ec41586fe806f183430380371c1a15947074037834a1bb437c8b051a461594692402b804e0034015803599e21834016c60719ee159467d402b804e004c006802b1b8e18343038dcd0aca373a015c0270cae004c016802b006a155c00693030e7e431437c86eb03020dcc57285ab1c4a010c0d28e4f1c1900ae0068dab0c1a181c0158db2805b00b466e81ff1b3900b610282da805715946da4027801a195c96e85a31c4a181c2fa8e3c8027003435686570d52076c00985a325ba2bf467b8e25004e00ac6d9823d040a1cec5518aa10c0e0a52015c6ad0d5206a402f4027844e07446d982291bb9004e009800d0ad615cc00ace250c0e38f2009c00d0c0a18342b98e2a801b00341b58012801b02bc0064013a49a00360158395082a00ac00683971c610036013803700560dcc0068013072e0e346d98015040a035403286eb0dda084486286f92606373401e8ddd007e435c0168e3d0b72386201ec2630d5a1aa40d8803d01c2091410e403d810a28843d48d5d047e35e2016c397234639841e888b91a45009e015837300260e3400a8037072e36cc10280d500ca1bcc36f86ed0df24bf42ab8059001a1aac31986370d5a1a84354808706ce075c25f8043009a00f40138e191b9a0c9412580b5033201b414c80e71ca600b418881bb04f6089c83e40439b661ab432b86a9048a348c39d81e707a222e201ec0d5040a009c6e6824b016a0a64729831104f6024c11392ed1a45009e31a9277004e423a01bc65719ee168c1b5802b8cae00ac2d58cf7006e38c2015c00d0026195c32c803d00b216ac6d9820501aa00d40218e0d05f200ac09585570dd61bb486286f9260622e46e68d230ae64c2471e8e19049e3042015c415091a0dc46998e370056386493b840d00f23732021c2050cb2) (ReplayFast.packedGroup 4 0x1bfc00c86210095008e00e80610d160c3c010c00320550066001801d00c20c3c37f400980361c1c004858702a1002600d844500120fc41fa81630cd6006407d830b02a2007400183611146052410e801b0af20cf400e800b093e000c1b088a31dca4a6c0e6808d143e286c0178a228033417c004c01b088a0074364800901c61134062832105c61002004c00900361b2417581d100323f3a004c4151a660aec3588008803b006c36486848027006c364802b004d003e02280348003006c00680030d9200040448023003600340018119231e02240e8800f2161003600d804500361a7c33580130056000c08c800c8027006c364867900e50036009829a801347cc222400785ca00340104003803600240038003003a140a001c00323ba1a94023401d8962000c33480070016116427a8541058e01c409287490052169400cc56b0129001e258800b000600c4352800709710026258800b00060b1c075400380060064352803309ea006c4788579003a17bc007868f0011006600c801d803612c400580030e31006622c801b23ba12c400c8055007a14ec00e803f00c100763388579022e122434c801d065649ba01fc03d0c520064081801b00060a4c3b286970a7e477419e8b3f0dd2155201ec0610032040c15e80888033484c00d4017a26e)) (q (ReplayFast.packedGroup 3 0x1c2f780151a9a18f400040198036173c2e885c50016002433f800d00c2127c8c78019019600544e940198036002416280610016127c00c801502ba2e9a00cc01b00120b145e140118036002c24f807f00c1002600d80090d9200b2004c0890032006c0088723001200740018021004607445bf880318fe3c2401c80251c99008e00e800302323bc2010c01b1f9e0074005849f00063dcc39c80a28023006c391800900c207141ff80210046009c01b870700360184005849f00223282013c01b1f9e0074005849f00060464051402380c2000c6038281206a171c648402180c2071400e80208033000c00e80610046) (q (ReplayFast.packedGroup 2 0x22400b81090016127c188800913e2219c4e980d70dba143437287df001e0012004c0610112071400640078002001c004803b00c1003623080d68013000403080890006004c187902a800f000c2e78b3f002640aa000c01b00120b1400885d30b9e0064594801b0b8a002c004867f001a018424f86c90196) (ReplayFast.packedGroup 1 0x6100ee0224001801f000226e2001c9c10003000400189db011200040018061003e278a000d29f0036001c030800118ea)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31833 : (runProg 6 (evenMask 217) (s31833,get4 s31833 0) p31833).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1.H2 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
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
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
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
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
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
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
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
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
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
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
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
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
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
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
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
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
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
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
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
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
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
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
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
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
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
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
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
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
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
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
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
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2561 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2631 := (m.upC 50 0 [54, 58, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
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
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2720 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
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
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2882 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2891 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2894 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2937 := (m.upC 56 0 [57, 24] (by decide))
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
  have Z2950 := (m.upC 56 1 [57, 60] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
  have Z2954 := (m.upC 56 1 [58, 60] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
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
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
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
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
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
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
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
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3973 := (m.poolC true [11, 13] [2] 0 0 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3979 := (m.poolC true [11, 19] [4] 0 0 (by decide))
  have Z3980 := (m.poolC true [11, 19] [4] 0 1 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3985 := (m.poolC true [11, 25] [2] 0 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3997 := (m.poolC true [11, 31] [2] 0 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4000 := (m.poolC true [11, 31] [4] 0 1 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4025 := (m.poolC true [11, 49] [2] 0 0 (by decide))
  have Z4027 := (m.poolC true [11, 49] [4] 0 0 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4047 := (m.poolC true [11, 62] [4] 0 0 (by decide))
  have Z4049 := (m.poolC true [13, 19] [2] 0 0 (by decide))
  have Z4051 := (m.poolC true [13, 19] [4] 0 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4061 := (m.poolC true [13, 26] [2] 0 0 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4069 := (m.poolC true [13, 31] [2] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4089 := (m.poolC true [13, 44] [2] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4093 := (m.poolC true [13, 47] [2] 0 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4105 := (m.poolC true [13, 52] [2] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4121 := (m.poolC true [19, 21] [2] 0 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4135 := (m.poolC true [19, 28] [4] 0 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4147 := (m.poolC true [19, 37] [4] 0 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4369 := (m.poolC true [28, 31] [2] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4473 := (m.poolC true [35, 41] [2] 0 0 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4536 := (m.poolC true [37, 50] [4] 0 1 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [4] 0 1 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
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
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [57, 60] 0 1 (by decide))
  have Z5878 := (m.poolC false [5] [57, 60] 0 1 (by decide))
  have Z5886 := (m.poolC false [10] [57, 60] 0 1 (by decide))
  have Z5894 := (m.poolC false [15] [57, 60] 0 1 (by decide))
  have Z5898 := (m.poolC false [17] [57, 60] 0 1 (by decide))
  have Z5902 := (m.poolC false [18] [57, 60] 0 1 (by decide))
  have Z5906 := (m.poolC false [20] [57, 60] 0 1 (by decide))
  have Z5915 := (m.poolC false [27] [57, 60] 1 0 (by decide))
  have Z5918 := (m.poolC false [30] [57, 60] 0 1 (by decide))
  have Z5930 := (m.poolC false [36] [57, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [46] [57, 60] 0 1 (by decide))
  have Z5947 := (m.poolC false [51] [57, 60] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5959 := (m.poolC false [3, 9] [60] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6111 := (m.poolC false [9, 15] [60] 0 0 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6277 := (m.poolC false [12, 43] [57] 0 0 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6313 := (m.poolC false [15, 30] [57] 0 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6343 := (m.poolC false [15, 51] [60] 0 0 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 20] [57] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6533 := (m.poolC false [27, 30] [57] 0 0 (by decide))
  have Z6535 := (m.poolC false [27, 30] [60] 0 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6678 := (m.poolC false [39, 46] [57] 1 0 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6683 := (m.poolC false [39, 51] [60] 0 0 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 20, 43] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  intro h12 h15 h24 h28 h30 h46 h56 h64 h76 h80 h84 h90 h93 h99 h107 h114 h117 h120 h127
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := posOk (f:=f) (i:=99) ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mpr h99)
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u88 := (R u24 Z1182 24)
  have u35 := (R u99 Z1765 99)
  have u43 := (R u107 Z2189 107)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u67 := (R u99 (R u71 (R u65 Z127 65) 71) 99)
  have good : Claims4 f s31833 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3809,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u24 Z977 24),(R (R (R (R Z4900 u12 12) u76 76) u117 117) u127 127),(R u24 Z977 24),(R u24 Z977 24)⟩,⟨Z1975,(R Z5540 u93 93),Z1975,Z1975⟩,⟨(R u56 (R u24 Z2882 24) 56),Z6594,(R u56 (R u24 Z2882 24) 56),(R u56 (R u24 Z2882 24) 56)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z4071,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u57 Z1242 57),Z5034,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2183,(R Z5741 u114 114),Z2183,Z2183⟩,⟨Z3118,Z6858,Z3118,Z3118⟩⟩,⟨⟨Z436,(R Z4635 u117 117),Z436,Z436⟩,⟨Z1584,(R Z5155 u84 84),Z1584,Z1584⟩,⟨Z2415,Z6030,Z2415,Z2415⟩,⟨Z3382,Z7103,Z3382,Z3382⟩⟩,⟨⟨(R u71 Z749 71),(R (R (R Z4792 u12 12) u76 76) u90 90),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1835,(R Z5395 u90 90),Z1835,Z1835⟩,⟨(R u56 Z2671 56),(R Z6300 u80 80),(R u56 Z2671 56),(R u56 Z2671 56)⟩,⟨Z3610,(R Z7568 u28 28),Z3610,Z3610⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3864,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R (R Z1073 u93 93) u117 117),(R Z4933 u117 117),(R (R Z1073 u93 93) u117 117),(R (R Z1073 u93 93) u117 117)⟩,⟨(R u99 (R u71 Z2021 71) 99),(R (R Z5577 u93 93) u117 117),(R u99 (R u71 Z2021 71) 99),(R u99 (R u71 Z2021 71) 99)⟩,⟨(R u57 Z2942 57),Z6678,(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨Z295,(R Z4147 u84 84),Z295,Z295⟩,⟨Z1359,(R (R Z5067 u84 84) u114 114),Z1359,Z1359⟩,⟨Z2253,(R (R Z5839 u114 114) u117 117),Z2253,Z2253⟩,⟨(R u126 Z3200 126),Z6896,(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨Z493,(R Z4708 u127 127),Z493,Z493⟩,⟨(R (R Z1658 u80 80) u88 88),(R (R Z5188 u84 84) u117 117),(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,⟨(R (R Z2477 u46 46) u64 64),Z6092,(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,⟨Z3441,(R Z7198 u80 80),Z3441,Z3441⟩⟩,⟨⟨(R u1 Z825 1),(R (R (R Z4816 u12 12) u76 76) u93 93),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1855,(R Z5421 u93 93),Z1855,Z1855⟩,⟨(R (R Z2713 u114 114) u120 120),Z6356,(R (R Z2713 u114 114) u120 120),(R (R Z2713 u114 114) u120 120)⟩,⟨Z3663,(R Z7740 u28 28),Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3886,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z1126 u88 88),Z4964,(R Z1126 u88 88),(R Z1126 u88 88)⟩,⟨Z2071,Z5615,Z2071,Z2071⟩,⟨(R u121 Z2959 121),Z6713,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u71 Z330 71),(R Z4287 u90 90),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1392,(R (R Z5103 u84 84) u93 93),Z1392,Z1392⟩,⟨(R Z2294 u76 76),Z5898,(R Z2294 u76 76),(R Z2294 u76 76)⟩,⟨(R Z3233 u64 64),(R Z6961 u28 28),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R Z623 u15 15),(R (R Z4746 u12 12) u76 76),(R Z623 u15 15),(R Z623 u15 15)⟩,⟨Z1718,(R (R Z5302 u114 114) u127 127),Z1718,Z1718⟩,⟨(R u57 Z2515 57),Z6162,(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3501,Z7384,Z3501,Z3501⟩⟩,⟨⟨Z875,(R (R (R Z4837 u12 12) u76 76) u127 127),Z875,Z875⟩,⟨Z1895,(R Z5453 u127 127),Z1895,Z1895⟩,⟨Z2743,Z6416,Z2743,Z2743⟩,⟨Z3725,Z7848,Z3725,Z3725⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),(R (R Z4012 u12 12) u76 76),(R Z162 u12 12),(R Z162 u12 12)⟩,⟨(R u71 Z1171 71),(R Z4985 u114 114),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u121 (R u107 Z2121 107) 121),(R Z5648 u117 117),(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,⟨(R u57 Z3022 57),(R Z6796 u28 28),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u71 Z364 71),(R Z4416 u93 93),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R Z1472 u30 30),(R Z5125 u84 84),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨Z2344,Z5978,Z2344,Z2344⟩,⟨Z3331,(R (R Z7072 u28 28) u80 80),Z3331,Z3331⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R (R (R (R Z4764 u12 12) u76 76) u84 84) u117 117),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R Z1762 u114 114),(R Z5341 u90 90),(R Z1762 u114 114),(R Z1762 u114 114)⟩,⟨Z2635,Z6232,Z2635,Z2635⟩,⟨Z3564,(R Z7475 u80 80),Z3564,Z3564⟩⟩,⟨⟨Z932,(R (R Z4866 u12 12) u76 76),Z932,Z932⟩,⟨(R Z1945 u46 46),(R Z5510 u93 93),(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R u56 Z2827 56),Z6492,(R u56 Z2827 56),(R u56 Z2827 56)⟩,Z3762⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3829,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z986,(R Z4908 u84 84),Z986,Z986⟩,⟨(R u7 Z1986 7),(R Z5546 u93 93),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u56 (R u24 Z2891 24) 56),Z6610,(R u56 (R u24 Z2891 24) 56),(R u56 (R u24 Z2891 24) 56)⟩⟩,⟨⟨Z247,Z4093,Z247,Z247⟩,⟨(R u57 Z1253 57),(R Z5038 u117 117),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z2188,(R Z5768 u114 114),Z2188,Z2188⟩,⟨Z3124,Z6876,Z3124,Z3124⟩⟩,⟨⟨Z459,(R Z4652 u114 114),Z459,Z459⟩,⟨(R (R Z1602 u93 93) u127 127),(R (R Z5171 u84 84) u127 127),(R (R Z1602 u93 93) u127 127),(R (R Z1602 u93 93) u127 127)⟩,⟨(R u107 Z2428 107),Z6040,(R u107 Z2428 107),(R u107 Z2428 107)⟩,⟨Z3388,(R Z7129 u28 28),Z3388,Z3388⟩⟩,⟨⟨Z773,(R (R (R Z4797 u12 12) u76 76) u90 90),Z773,Z773⟩,⟨(R Z1841 u35 35),(R (R Z5399 u90 90) u117 117),(R Z1841 u35 35),(R Z1841 u35 35)⟩,⟨Z2676,(R Z6316 u80 80),Z2676,Z2676⟩,⟨Z3616,(R Z7592 u28 28),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3874,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u24 Z1077 24),(R Z4941 u90 90),(R u24 Z1077 24),(R u24 Z1077 24)⟩,⟨(R u56 Z2036 56),Z5591,(R u56 Z2036 56),(R u56 Z2036 56)⟩,⟨(R u57 Z2946 57),Z6684,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u7 Z305 7),(R Z4199 u93 93),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1368,(R (R Z5072 u84 84) u127 127),Z1368,Z1368⟩,⟨(R (R Z2264 u12 12) u43 43),(R Z5852 u127 127),(R (R Z2264 u12 12) u43 43),(R (R Z2264 u12 12) u43 43)⟩,⟨(R u126 Z3204 126),Z6900,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R (R Z519 u15 15) u43 43),(R (R (R Z4733 u12 12) u76 76) u84 84),(R (R Z519 u15 15) u43 43),(R (R Z519 u15 15) u43 43)⟩,⟨(R u1 Z1678 1),(R Z5216 u114 114),(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨Z2488,Z6108,Z2488,Z2488⟩,⟨Z3451,(R Z7255 u28 28),Z3451,Z3451⟩⟩,⟨⟨(R u65 Z840 65),(R (R (R Z4821 u12 12) u76 76) u93 93),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1860,(R Z5426 u93 93),Z1860,Z1860⟩,⟨(R (R Z2717 u84 84) u120 120),Z6380,(R (R Z2717 u84 84) u120 120),(R (R Z2717 u84 84) u120 120)⟩,⟨Z3675,(R Z7754 u28 28),Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R (R Z3979 u12 12) u76 76) u84 84),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u24 (R u7 Z1132 7) 24),(R Z4969 u93 93),(R u24 (R u7 Z1132 7) 24),(R u24 (R u7 Z1132 7) 24)⟩,⟨(R Z2079 u120 120),Z5627,(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨(R u121 Z2963 121),Z6734,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z334,(R (R Z4311 u90 90) u127 127),Z334,Z334⟩,⟨(R (R Z1442 u84 84) u90 90),(R (R (R Z5109 u84 84) u93 93) u114 114),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨Z2310,Z5918,Z2310,Z2310⟩,⟨(R u126 Z3303 126),(R Z6995 u28 28),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R Z646 u93 93),(R (R (R Z4751 u12 12) u76 76) u84 84),(R Z646 u93 93),(R Z646 u93 93)⟩,⟨Z1729,(R Z5315 u90 90),Z1729,Z1729⟩,⟨(R (R Z2556 u114 114) u117 117),Z6172,(R (R Z2556 u114 114) u117 117),(R (R Z2556 u114 114) u117 117)⟩,⟨Z3519,(R (R Z7401 u28 28) u80 80),Z3519,Z3519⟩⟩,⟨⟨Z884,(R (R (R Z4843 u12 12) u76 76) u114 114),Z884,Z884⟩,⟨Z1919,Z5471,Z1919,Z1919⟩,⟨(R u62 Z2777 62),Z6432,(R u62 Z2777 62),(R u62 Z2777 62)⟩,Z3733⟩⟩,⟨⟨⟨(R Z166 u12 12),(R (R (R Z4027 u12 12) u76 76) u114 114),(R Z166 u12 12),(R Z166 u12 12)⟩,⟨(R Z1177 u88 88),(R Z4990 u127 127),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨(R u121 Z2128 121),Z5685,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u121 (R u107 Z3047 107) 121),(R Z6808 u28 28),(R u121 (R u107 Z3047 107) 121),(R u121 (R u107 Z3047 107) 121)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4467 u127 127),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1553,(R (R Z5132 u84 84) u114 114),Z1553,Z1553⟩,⟨(R u126 Z2380 126),(R Z5992 u28 28),(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3341,(R Z7078 u80 80),Z3341,Z3341⟩⟩,⟨⟨Z695,(R (R (R Z4770 u12 12) u76 76) u93 93),Z695,Z695⟩,⟨(R u107 (R u99 Z1796 99) 107),(R Z5347 u90 90),(R u107 (R u99 Z1796 99) 107),(R u107 (R u99 Z1796 99) 107)⟩,⟨(R u99 Z2647 99),Z6248,(R u99 Z2647 99),(R u99 Z2647 99)⟩,⟨Z3570,(R Z7486 u80 80),Z3570,Z3570⟩⟩,⟨⟨Z942,(R (R Z4878 u12 12) u76 76),Z942,Z942⟩,⟨(R Z1950 u46 46),(R (R Z5515 u93 93) u114 114),(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨(R u56 Z2831 56),(R Z6538 u28 28),(R u56 Z2831 56),(R u56 Z2831 56)⟩,Z3776⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3837,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1038,(R (R Z4915 u84 84) u114 114),Z1038,Z1038⟩,⟨(R u7 Z1997 7),(R (R Z5562 u93 93) u117 117),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u57 Z2933 57),Z6628,(R u57 Z2933 57),(R u57 Z2933 57)⟩⟩,⟨⟨Z270,(R Z4119 u127 127),Z270,Z270⟩,⟨(R (R Z1310 u28 28) u30 30),(R Z5050 u127 127),(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨(R u107 (R u99 Z2223 99) 107),(R (R Z5775 u114 114) u117 117),(R u107 (R u99 Z2223 99) 107),(R u107 (R u99 Z2223 99) 107)⟩,⟨(R u62 (R u57 Z3131 57) 62),(R Z6886 u80 80),(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨Z473,(R Z4671 u127 127),Z473,Z473⟩,⟨Z1606,(R (R Z5177 u84 84) u127 127),Z1606,Z1606⟩,⟨(R u107 Z2440 107),Z6050,(R u107 Z2440 107),(R u107 Z2440 107)⟩,⟨Z3417,(R Z7136 u28 28),Z3417,Z3417⟩⟩,⟨⟨(R (R Z780 u12 12) u15 15),(R (R Z4803 u12 12) u76 76),(R (R Z780 u12 12) u15 15),(R (R Z780 u12 12) u15 15)⟩,⟨(R u99 Z1847 99),(R (R Z5406 u90 90) u114 114),(R u99 Z1847 99),(R u99 Z1847 99)⟩,⟨Z2680,(R Z6334 u80 80),Z2680,Z2680⟩,⟨Z3632,(R Z7596 u28 28),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3878,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z1101 u30 30),(R Z4947 u90 90),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R u56 Z2044 56),Z5601,(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨(R u121 Z2950 121),Z6694,(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨(R (R u7 Z317 7) u15 15),(R Z4231 u114 114),(R (R u7 Z317 7) u15 15),(R (R u7 Z317 7) u15 15)⟩,⟨Z1373,(R (R Z5081 u84 84) u90 90),Z1373,Z1373⟩,⟨(R u107 Z2271 107),(R (R Z5862 u114 114) u127 127),(R u107 Z2271 107),(R u107 Z2271 107)⟩,⟨(R u126 Z3208 126),Z6927,(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R (R Z540 u67 67) u76 76),(R (R (R Z4737 u12 12) u76 76) u93 93),(R (R Z540 u67 67) u76 76),(R (R Z540 u67 67) u76 76)⟩,⟨(R u65 Z1695 65),Z5239,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R Z2502 u80 80),Z6120,(R Z2502 u80 80),(R Z2502 u80 80)⟩,⟨Z3458,(R Z7302 u80 80),Z3458,Z3458⟩⟩,⟨⟨(R u65 Z849 65),(R (R Z4826 u12 12) u76 76),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1864,Z5433,Z1864,Z1864⟩,⟨Z2723,Z6392,Z2723,Z2723⟩,⟨Z3691,(R Z7762 u28 28),Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R (R Z3985 u12 12) u76 76) u90 90),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u7 Z1141 7),(R (R Z4975 u93 93) u117 117),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2083,(R Z5632 u114 114),Z2083,Z2083⟩,⟨(R u62 (R u57 Z2970 57) 62),Z6743,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R u7 Z338 7),(R Z4379 u93 93),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),(R Z5115 u84 84),(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨(R Z2319 u46 46),Z5956,(R Z2319 u46 46),(R Z2319 u46 46)⟩,⟨Z3318,Z7033,Z3318,Z3318⟩⟩,⟨⟨(R Z651 u93 93),(R (R (R Z4755 u12 12) u76 76) u84 84),(R Z651 u93 93),(R Z651 u93 93)⟩,⟨Z1740,(R (R Z5326 u90 90) u127 127),Z1740,Z1740⟩,⟨Z2582,Z6188,Z2582,Z2582⟩,⟨Z3530,(R Z7419 u80 80),Z3530,Z3530⟩⟩,⟨⟨(R (R (R Z912 u84 84) u90 90) u114 114),(R (R Z4852 u12 12) u76 76),(R (R (R Z912 u84 84) u90 90) u114 114),(R (R (R Z912 u84 84) u90 90) u114 114)⟩,⟨Z1924,(R Z5493 u127 127),Z1924,Z1924⟩,⟨(R u62 (R u56 Z2786 56) 62),Z6448,(R u62 (R u56 Z2786 56) 62),(R u62 (R u56 Z2786 56) 62)⟩,Z3739⟩⟩,⟨⟨⟨(R (R (R Z191 u67 67) u76 76) u84 84),(R (R (R Z4047 u12 12) u76 76) u127 127),(R (R (R Z191 u67 67) u76 76) u84 84),(R (R (R Z191 u67 67) u76 76) u84 84)⟩,⟨(R u24 Z1193 24),(R Z5011 u127 127),(R u24 Z1193 24),(R u24 Z1193 24)⟩,⟨(R Z2157 u46 46),(R Z5698 u117 117),(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨(R u121 (R u107 Z3060 107) 121),Z6815,(R u121 (R u107 Z3060 107) 121),(R u121 (R u107 Z3060 107) 121)⟩⟩,⟨⟨(R u65 Z418 65),Z4536,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1560,(R Z5138 u84 84),Z1560,Z1560⟩,⟨(R u126 Z2388 126),Z6010,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3355,(R Z7085 u28 28),Z3355,Z3355⟩⟩,⟨⟨(R Z701 u80 80),(R (R Z4782 u12 12) u76 76),(R Z701 u80 80),(R Z701 u80 80)⟩,⟨(R u99 (R Z1814 u67 67) 99),(R Z5361 u90 90),(R u99 (R Z1814 u67 67) 99),(R u99 (R Z1814 u67 67) 99)⟩,⟨(R u99 Z2656 99),Z6272,(R u99 Z2656 99),(R u99 Z2656 99)⟩,⟨Z3579,(R Z7502 u28 28),Z3579,Z3579⟩⟩,⟨⟨(R (R Z966 u67 67) u84 84),(R (R (R Z4883 u12 12) u76 76) u114 114),(R (R Z966 u67 67) u84 84),(R (R Z966 u67 67) u84 84)⟩,⟨Z1961,(R (R Z5520 u93 93) u127 127),Z1961,Z1961⟩,⟨Z2837,(R Z6562 u28 28),Z2837,Z2837⟩,Z3784⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3860,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1047,Z4924,Z1047,Z1047⟩,⟨(R u71 Z2013 71),(R Z5570 u93 93),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u57 Z2938 57),Z6666,(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨Z290,(R (R Z4127 u84 84) u90 90),Z290,Z290⟩,⟨Z1341,(R (R Z5059 u84 84) u93 93),Z1341,Z1341⟩,⟨(R u107 (R u99 Z2232 99) 107),(R (R Z5824 u114 114) u117 117),(R u107 (R u99 Z2232 99) 107),(R u107 (R u99 Z2232 99) 107)⟩,⟨(R u126 Z3195 126),(R Z6891 u28 28),(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨(R (R Z489 u76 76) u90 90),(R Z4688 u114 114),(R (R Z489 u76 76) u90 90),(R (R Z489 u76 76) u90 90)⟩,⟨Z1639,(R (R (R Z5182 u84 84) u114 114) u127 127),Z1639,Z1639⟩,⟨Z2461,Z6068,Z2461,Z2461⟩,⟨Z3425,Z7163,Z3425,Z3425⟩⟩,⟨⟨(R u1 Z814 1),(R (R (R Z4812 u12 12) u76 76) u127 127),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u99 Z1851 99),(R (R (R Z5414 u90 90) u117 117) u127 127),(R u99 Z1851 99),(R u99 Z1851 99)⟩,⟨(R u56 Z2684 56),(R Z6343 u80 80),(R u56 Z2684 56),(R u56 Z2684 56)⟩,⟨Z3641,Z7625,Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3882,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1121,Z4955,Z1121,Z1121⟩,⟨Z2058,Z5610,Z2058,Z2058⟩,⟨(R u121 Z2954 121),Z6704,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R u71 Z322 71),(R Z4267 u90 90),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1388,(R (R Z5088 u84 84) u93 93),Z1388,Z1388⟩,⟨Z2279,Z5874,Z2279,Z2279⟩,⟨Z3229,(R Z6941 u80 80),Z3229,Z3229⟩⟩,⟨⟨Z609,(R (R Z4741 u12 12) u76 76),Z609,Z609⟩,⟨(R u65 Z1703 65),(R Z5246 u127 127),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R Z2506 u80 80),Z6138,(R Z2506 u80 80),(R Z2506 u80 80)⟩,⟨Z3472,(R Z7322 u28 28),Z3472,Z3472⟩⟩,⟨⟨(R u65 Z856 65),(R (R (R Z4832 u12 12) u76 76) u114 114),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1885,Z5438,Z1885,Z1885⟩,⟨Z2735,Z6402,Z2735,Z2735⟩,⟨Z3708,Z7813,Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z3997 u12 12) u76 76),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u7 Z1148 7),Z4980,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u121 (R u107 Z2112 107) 121),(R (R Z5639 u114 114) u117 117),(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z6780 u80 80),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u24 (R u7 Z342 7) 24),(R (R Z4400 u93 93) u114 114),(R u24 (R u7 Z342 7) 24),(R u24 (R u7 Z342 7) 24)⟩,⟨Z1464,(R Z5120 u84 84),Z1464,Z1464⟩,⟨Z2330,Z5968,Z2330,Z2330⟩,⟨Z3323,(R Z7058 u28 28),Z3323,Z3323⟩⟩,⟨⟨Z657,(R (R (R Z4760 u12 12) u76 76) u84 84),Z657,Z657⟩,⟨Z1756,(R (R (R Z5334 u90 90) u93 93) u114 114),Z1756,Z1756⟩,⟨Z2620,Z6216,Z2620,Z2620⟩,⟨Z3547,(R (R Z7449 u28 28) u80 80),Z3547,Z3547⟩⟩,⟨⟨(R (R (R Z916 u84 84) u90 90) u114 114),(R (R Z4861 u12 12) u76 76),(R (R (R Z916 u84 84) u90 90) u114 114),(R (R (R Z916 u84 84) u90 90) u114 114)⟩,⟨Z1934,(R Z5502 u127 127),Z1934,Z1934⟩,⟨(R u62 Z2792 62),Z6476,(R u62 Z2792 62),(R u62 Z2792 62)⟩,Z3754⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4061,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u56 (R u24 Z1200 24) 56),Z5019,(R u56 (R u24 Z1200 24) 56),(R u56 (R u24 Z1200 24) 56)⟩,⟨Z2173,(R (R Z5704 u117 117) u127 127),Z2173,Z2173⟩,⟨(R (R Z3094 u28 28) u64 64),(R Z6842 u28 28),(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4587 u127 127),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R Z1574 u15 15),(R Z5149 u84 84),(R Z1574 u15 15),(R Z1574 u15 15)⟩,⟨(R u126 Z2394 126),Z6024,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3373,Z7093,Z3373,Z3373⟩⟩,⟨⟨(R u71 Z742 71),(R (R (R Z4787 u12 12) u76 76) u90 90),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1831,(R Z5375 u90 90),Z1831,Z1831⟩,⟨Z2666,Z6286,Z2666,Z2666⟩,⟨Z3594,Z7555,Z3594,Z3594⟩⟩,⟨⟨(R u24 Z971 24),(R (R (R Z4889 u12 12) u76 76) u114 114),(R u24 Z971 24),(R u24 Z971 24)⟩,⟨Z1966,(R (R Z5526 u93 93) u114 114),Z1966,Z1966⟩,⟨(R (R Z2874 u117 117) u120 120),Z6580,(R (R Z2874 u117 117) u120 120),(R (R Z2874 u117 117) u120 120)⟩,Z3803⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3823,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z980,(R (R (R Z4903 u12 12) u76 76) u127 127),Z980,Z980⟩,⟨Z1976,(R (R Z5541 u93 93) u127 127),Z1976,Z1976⟩,⟨(R u56 Z2884 56),Z6596,(R u56 Z2884 56),(R u56 Z2884 56)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4079,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u57 Z1244 57),(R Z5035 u127 127),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2185,(R (R Z5742 u114 114) u127 127),Z2185,Z2185⟩,⟨Z3119,Z6859,Z3119,Z3119⟩⟩,⟨⟨Z440,(R Z4636 u117 117),Z440,Z440⟩,⟨Z1585,(R (R Z5156 u84 84) u127 127),Z1585,Z1585⟩,⟨(R (R Z2423 u15 15) u43 43),Z6031,(R (R Z2423 u15 15) u43 43),(R (R Z2423 u15 15) u43 43)⟩,⟨Z3384,(R Z7108 u28 28),Z3384,Z3384⟩⟩,⟨⟨(R u71 Z751 71),(R (R (R (R Z4793 u12 12) u76 76) u90 90) u114 114),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1836,(R (R Z5396 u90 90) u127 127),Z1836,Z1836⟩,⟨(R u56 Z2672 56),(R Z6304 u80 80),(R u56 Z2672 56),(R u56 Z2672 56)⟩,⟨Z3613,(R Z7588 u28 28),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3866,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R (R Z1074 u93 93) u117 117),(R Z4936 u127 127),(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,⟨(R u99 (R u71 Z2022 71) 99),(R (R (R Z5583 u93 93) u117 117) u127 127),(R u99 (R u71 Z2022 71) 99),(R u99 (R u71 Z2022 71) 99)⟩,⟨(R u57 Z2943 57),Z6680,(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨Z296,(R Z4184 u84 84),Z296,Z296⟩,⟨Z1360,(R Z5068 u84 84),Z1360,Z1360⟩,⟨Z2254,(R Z5841 u114 114),Z2254,Z2254⟩,⟨(R u126 Z3201 126),Z6897,(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R (R Z514 u12 12) u15 15),(R Z4716 u117 117),(R (R Z514 u12 12) u15 15),(R (R Z514 u12 12) u15 15)⟩,⟨Z1659,(R (R (R Z5189 u84 84) u117 117) u127 127),Z1659,Z1659⟩,⟨(R (R Z2478 u46 46) u64 64),Z6094,(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,⟨Z3443,Z7213,Z3443,Z3443⟩⟩,⟨⟨(R u1 Z827 1),(R (R (R Z4818 u12 12) u76 76) u93 93),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1856,(R Z5423 u93 93),Z1856,Z1856⟩,⟨(R (R (R Z2714 u84 84) u114 114) u120 120),(R Z6364 u28 28),(R (R (R Z2714 u84 84) u114 114) u120 120),(R (R (R Z2714 u84 84) u114 114) u120 120)⟩,⟨Z3666,(R Z7742 u28 28),Z3666,Z3666⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z3973 u12 12) u76 76),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1127,(R Z4965 u127 127),Z1127,Z1127⟩,⟨Z2074,(R Z5616 u127 127),Z2074,Z2074⟩,⟨(R u121 Z2960 121),Z6726,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u71 Z331 71),(R (R Z4291 u90 90) u114 114),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1393,(R (R Z5105 u84 84) u93 93),Z1393,Z1393⟩,⟨Z2295,Z5902,Z2295,Z2295⟩,⟨(R Z3234 u64 64),(R Z6972 u28 28),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R Z625 u15 15),(R (R (R Z4747 u12 12) u76 76) u117 117),(R Z625 u15 15),(R Z625 u15 15)⟩,⟨Z1723,(R (R Z5309 u117 117) u127 127),Z1723,Z1723⟩,⟨(R u57 Z2518 57),Z6164,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3503,Z7390,Z3503,Z3503⟩⟩,⟨⟨Z877,(R (R Z4838 u12 12) u76 76),Z877,Z877⟩,⟨Z1897,(R Z5458 u114 114),Z1897,Z1897⟩,⟨Z2744,Z6418,Z2744,Z2744⟩,⟨Z3726,Z7849,Z3726,Z3726⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),(R (R Z4019 u12 12) u76 76),(R Z163 u12 12),(R Z163 u12 12)⟩,⟨(R u71 Z1172 71),Z4986,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u121 (R u107 Z2123 107) 121),(R (R Z5649 u117 117) u127 127),(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨(R u57 Z3029 57),Z6801,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u71 Z367 71),(R (R Z4419 u93 93) u127 127),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u126 Z1541 126),(R (R Z5126 u84 84) u127 127),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2345,Z5980,Z2345,Z2345⟩,⟨Z3333,(R Z7073 u80 80),Z3333,Z3333⟩⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R (R (R Z4766 u12 12) u76 76) u84 84),(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨(R Z1763 u114 114),(R Z5342 u90 90),(R Z1763 u114 114),(R Z1763 u114 114)⟩,⟨(R u99 Z2642 99),(R Z6236 u80 80),(R u99 Z2642 99),(R u99 Z2642 99)⟩,⟨Z3566,(R Z7481 u80 80),Z3566,Z3566⟩⟩,⟨⟨Z935,(R (R (R Z4867 u12 12) u76 76) u127 127),Z935,Z935⟩,⟨Z1947,(R Z5511 u93 93),Z1947,Z1947⟩,⟨(R u56 Z2828 56),(R Z6533 u28 28),(R u56 Z2828 56),(R u56 Z2828 56)⟩,Z3763⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3830,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u24 Z989 24),(R Z4909 u84 84),(R u24 Z989 24),(R u24 Z989 24)⟩,⟨(R u7 Z1987 7),(R Z5549 u93 93),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u56 (R u24 Z2894 24) 56),Z6614,(R u56 (R u24 Z2894 24) 56),(R u56 (R u24 Z2894 24) 56)⟩⟩,⟨⟨Z267,Z4095,Z267,Z267⟩,⟨(R u121 Z1276 121),Z5040,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u107 (R u99 Z2217 99) 107),Z5769,(R u107 (R u99 Z2217 99) 107),(R u107 (R u99 Z2217 99) 107)⟩,⟨(R u62 (R u57 Z3125 57) 62),Z6879,(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩⟩,⟨⟨Z460,Z4656,Z460,Z460⟩,⟨(R (R Z1603 u93 93) u127 127),(R (R Z5172 u84 84) u114 114),(R (R Z1603 u93 93) u127 127),(R (R Z1603 u93 93) u127 127)⟩,⟨(R u107 Z2432 107),(R Z6044 u80 80),(R u107 Z2432 107),(R u107 Z2432 107)⟩,⟨Z3412,(R Z7131 u28 28),Z3412,Z3412⟩⟩,⟨⟨Z774,(R (R (R (R Z4798 u12 12) u76 76) u90 90) u127 127),Z774,Z774⟩,⟨Z1844,(R Z5401 u90 90),Z1844,Z1844⟩,⟨(R u56 Z2677 56),(R Z6328 u80 80),(R u56 Z2677 56),(R u56 Z2677 56)⟩,⟨Z3618,(R Z7593 u28 28),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3875,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u24 Z1079 24),(R Z4942 u90 90),(R u24 Z1079 24),(R u24 Z1079 24)⟩,⟨(R u56 Z2038 56),(R Z5592 u114 114),(R u56 Z2038 56),(R u56 Z2038 56)⟩,⟨(R u57 Z2947 57),Z6686,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u7 Z306 7),Z4203,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1369,(R (R (R Z5074 u84 84) u90 90) u93 93),Z1369,Z1369⟩,⟨(R (R Z2267 u12 12) u43 43),(R Z5855 u114 114),(R (R Z2267 u12 12) u43 43),(R (R Z2267 u12 12) u43 43)⟩,⟨(R u126 Z3205 126),Z6913,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨Z531,(R (R Z4734 u12 12) u76 76),Z531,Z531⟩,⟨(R u99 (R u65 Z1689 65) 99),(R Z5222 u93 93),(R u99 (R u65 Z1689 65) 99),(R u99 (R u65 Z1689 65) 99)⟩,⟨Z2491,(R Z6111 u80 80),Z2491,Z2491⟩,⟨Z3454,Z7285,Z3454,Z3454⟩⟩,⟨⟨(R u65 Z843 65),(R (R (R (R Z4822 u12 12) u76 76) u93 93) u117 117),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1861,(R (R Z5427 u93 93) u117 117),Z1861,Z1861⟩,⟨(R (R (R Z2718 u84 84) u114 114) u120 120),Z6382,(R (R (R Z2718 u84 84) u114 114) u120 120),(R (R (R Z2718 u84 84) u114 114) u120 120)⟩,⟨Z3677,(R Z7757 u28 28),Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R (R Z3980 u12 12) u76 76) u84 84),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u24 (R u7 Z1135 7) 24),(R Z4971 u93 93),(R u24 (R u7 Z1135 7) 24),(R u24 (R u7 Z1135 7) 24)⟩,⟨(R Z2080 u120 120),(R Z5628 u117 117),(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨(R u121 Z2964 121),Z6735,(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨(R u7 Z335 7),Z4319,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R (R Z1443 u76 76) u90 90),(R (R Z5110 u84 84) u93 93),(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,⟨Z2313,Z5930,Z2313,Z2313⟩,⟨(R u126 Z3306 126),(R Z6996 u28 28),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨Z647,(R (R (R (R Z4752 u12 12) u76 76) u84 84) u90 90),Z647,Z647⟩,⟨Z1734,(R Z5319 u90 90),Z1734,Z1734⟩,⟨Z2561,(R Z6176 u80 80),Z2561,Z2561⟩,⟨Z3521,(R Z7407 u80 80),Z3521,Z3521⟩⟩,⟨⟨Z885,(R (R Z4847 u12 12) u76 76),Z885,Z885⟩,⟨(R Z1920 u117 117),(R Z5472 u127 127),(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R u62 Z2780 62),Z6440,(R u62 Z2780 62),(R u62 Z2780 62)⟩,Z3735⟩⟩,⟨⟨⟨(R (R (R Z188 u67 67) u76 76) u84 84),(R (R (R Z4028 u12 12) u76 76) u114 114),(R (R (R Z188 u67 67) u76 76) u84 84),(R (R (R Z188 u67 67) u76 76) u84 84)⟩,⟨(R u24 Z1184 24),Z4992,(R u24 Z1184 24),(R u24 Z1184 24)⟩,⟨Z2136,(R Z5686 u127 127),Z2136,Z2136⟩,⟨(R u121 Z3048 121),Z6810,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u1 Z392 1),Z4473,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1554,(R Z5133 u84 84),Z1554,Z1554⟩,⟨(R u126 Z2382 126),Z5996,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3351,(R Z7079 u80 80),Z3351,Z3351⟩⟩,⟨⟨Z696,(R (R Z4774 u12 12) u76 76),Z696,Z696⟩,⟨(R u107 (R u99 Z1799 99) 107),(R Z5350 u90 90),(R u107 (R u99 Z1799 99) 107),(R u107 (R u99 Z1799 99) 107)⟩,⟨(R u99 Z2649 99),(R Z6256 u28 28),(R u99 Z2649 99),(R u99 Z2649 99)⟩,⟨Z3572,(R Z7491 u28 28),Z3572,Z3572⟩⟩,⟨⟨Z943,(R (R (R Z4879 u12 12) u76 76) u117 117),Z943,Z943⟩,⟨Z1951,(R Z5516 u93 93),Z1951,Z1951⟩,⟨(R u56 Z2833 56),(R Z6548 u28 28),(R u56 Z2833 56),(R u56 Z2833 56)⟩,Z3778⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3854,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1041,(R (R Z4917 u84 84) u117 117),Z1041,Z1041⟩,⟨(R u71 Z2007 71),(R (R Z5565 u93 93) u127 127),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u57 Z2935 57),Z6656,(R u57 Z2935 57),(R u57 Z2935 57)⟩⟩,⟨⟨Z284,(R Z4121 u84 84),Z284,Z284⟩,⟨(R (R Z1311 u28 28) u30 30),(R Z5052 u117 117),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨(R u107 (R u99 Z2224 99) 107),(R (R Z5778 u114 114) u127 127),(R u107 (R u99 Z2224 99) 107),(R u107 (R u99 Z2224 99) 107)⟩,⟨(R u126 (R u121 Z3156 121) 126),Z6887,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨Z484,(R (R Z4679 u114 114) u117 117),Z484,Z484⟩,⟨(R u24 Z1614 24),(R (R Z5178 u84 84) u114 114),(R u24 Z1614 24),(R u24 Z1614 24)⟩,⟨(R Z2451 u127 127),Z6052,(R Z2451 u127 127),(R Z2451 u127 127)⟩,⟨Z3420,Z7141,Z3420,Z3420⟩⟩,⟨⟨(R Z782 u15 15),(R (R Z4806 u12 12) u76 76),(R Z782 u15 15),(R Z782 u15 15)⟩,⟨(R u99 Z1848 99),(R (R (R Z5407 u90 90) u114 114) u127 127),(R u99 Z1848 99),(R u99 Z1848 99)⟩,⟨Z2681,(R Z6338 u80 80),Z2681,Z2681⟩,⟨Z3633,Z7607,Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3879,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1108,(R Z4950 u90 90),Z1108,Z1108⟩,⟨(R u56 Z2047 56),(R Z5602 u114 114),(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨(R u121 Z2951 121),Z6698,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u71 Z318 71),(R Z4239 u117 117),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1375,(R (R (R Z5082 u84 84) u90 90) u114 114),Z1375,Z1375⟩,⟨(R u107 Z2273 107),(R Z5864 u117 117),(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨(R u126 Z3209 126),Z6928,(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨Z599,(R (R Z4738 u12 12) u76 76),Z599,Z599⟩,⟨(R u99 (R u65 Z1698 65) 99),(R Z5241 u114 114),(R u99 (R u65 Z1698 65) 99),(R u99 (R u65 Z1698 65) 99)⟩,⟨(R Z2503 u80 80),Z6124,(R Z2503 u80 80),(R Z2503 u80 80)⟩,⟨Z3469,(R Z7303 u80 80),Z3469,Z3469⟩⟩,⟨⟨(R u65 Z851 65),(R (R Z4828 u12 12) u76 76),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1871,Z5435,Z1871,Z1871⟩,⟨Z2729,Z6394,Z2729,Z2729⟩,⟨Z3692,(R Z7768 u28 28),Z3692,Z3692⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R (R Z3988 u12 12) u76 76) u90 90),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u7 Z1143 7),(R Z4977 u93 93),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u57 Z2089 57),Z5633,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u62 (R u57 Z2971 57) 62),Z6747,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R u7 Z339 7),(R Z4383 u93 93),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1458,(R Z5116 u84 84),Z1458,Z1458⟩,⟨(R Z2320 u46 46),Z5959,(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨Z3319,Z7049,Z3319,Z3319⟩⟩,⟨⟨Z652,(R (R (R Z4756 u12 12) u76 76) u84 84),Z652,Z652⟩,⟨Z1743,(R (R Z5327 u90 90) u93 93),Z1743,Z1743⟩,⟨Z2585,(R Z6196 u28 28),Z2585,Z2585⟩,⟨Z3534,(R Z7430 u80 80),Z3534,Z3534⟩⟩,⟨⟨(R (R Z913 u84 84) u114 114),(R (R (R Z4853 u12 12) u76 76) u114 114),(R (R Z913 u84 84) u114 114),(R (R Z913 u84 84) u114 114)⟩,⟨Z1925,(R Z5494 u114 114),Z1925,Z1925⟩,⟨(R u62 (R u56 Z2787 56) 62),(R Z6456 u28 28),(R u62 (R u56 Z2787 56) 62),(R u62 (R u56 Z2787 56) 62)⟩,Z3741⟩⟩,⟨⟨⟨(R (R (R Z192 u67 67) u76 76) u84 84),(R Z4049 u84 84),(R (R (R Z192 u67 67) u76 76) u84 84),(R (R (R Z192 u67 67) u76 76) u84 84)⟩,⟨(R u56 (R u24 Z1195 24) 56),Z5013,(R u56 (R u24 Z1195 24) 56),(R u56 (R u24 Z1195 24) 56)⟩,⟨(R Z2159 u46 46),Z5700,(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨Z3071,Z6816,Z3071,Z3071⟩⟩,⟨⟨(R u65 Z421 65),(R Z4539 u117 117),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1564,(R (R Z5142 u84 84) u114 114),Z1564,Z1564⟩,⟨(R u126 Z2390 126),Z6012,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3357,Z7087,Z3357,Z3357⟩⟩,⟨⟨(R Z702 u80 80),(R (R (R Z4784 u12 12) u76 76) u90 90),(R Z702 u80 80),(R Z702 u80 80)⟩,⟨Z1818,(R (R Z5362 u90 90) u127 127),Z1818,Z1818⟩,⟨(R u99 Z2658 99),Z6276,(R u99 Z2658 99),(R u99 Z2658 99)⟩,⟨Z3589,(R Z7526 u28 28),Z3589,Z3589⟩⟩,⟨⟨(R (R Z967 u67 67) u84 84),(R (R Z4884 u12 12) u76 76),(R (R Z967 u67 67) u84 84),(R (R Z967 u67 67) u84 84)⟩,⟨Z1962,(R Z5522 u93 93),Z1962,Z1962⟩,⟨Z2839,(R Z6564 u28 28),Z2839,Z2839⟩,Z3787⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3861,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1049,Z4927,Z1049,Z1049⟩,⟨(R u99 (R u71 Z2016 71) 99),(R (R Z5571 u93 93) u127 127),(R u99 (R u71 Z2016 71) 99),(R u99 (R u71 Z2016 71) 99)⟩,⟨(R u57 Z2939 57),Z6668,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z292,(R Z4131 u84 84),Z292,Z292⟩,⟨Z1352,(R Z5063 u84 84),Z1352,Z1352⟩,⟨(R u107 (R u99 Z2233 99) 107),(R (R Z5827 u114 114) u127 127),(R u107 (R u99 Z2233 99) 107),(R u107 (R u99 Z2233 99) 107)⟩,⟨(R u126 Z3197 126),Z6892,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R (R Z490 u76 76) u90 90),(R (R Z4691 u114 114) u127 127),(R (R Z490 u76 76) u90 90),(R (R Z490 u76 76) u90 90)⟩,⟨(R (R Z1653 u80 80) u88 88),(R (R Z5183 u84 84) u117 117),(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨Z2463,Z6080,Z2463,Z2463⟩,⟨Z3427,Z7165,Z3427,Z3427⟩⟩,⟨⟨(R u1 Z817 1),(R (R (R Z4813 u12 12) u76 76) u93 93),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u99 Z1852 99),(R (R Z5417 u90 90) u127 127),(R u99 Z1852 99),(R u99 Z1852 99)⟩,⟨(R u56 Z2685 56),(R Z6348 u80 80),(R u56 Z2685 56),(R u56 Z2685 56)⟩,⟨Z3653,(R Z7650 u28 28),Z3653,Z3653⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3883,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z1123 u88 88),Z4956,(R Z1123 u88 88),(R Z1123 u88 88)⟩,⟨Z2061,(R Z5611 u114 114),Z2061,Z2061⟩,⟨(R u121 Z2955 121),Z6708,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u71 Z324 71),(R Z4271 u90 90),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1389,(R (R Z5098 u84 84) u117 117),Z1389,Z1389⟩,⟨Z2280,Z5878,Z2280,Z2280⟩,⟨Z3230,(R Z6942 u80 80),Z3230,Z3230⟩⟩,⟨⟨Z618,(R (R Z4743 u12 12) u76 76),Z618,Z618⟩,⟨(R u65 Z1704 65),(R Z5262 u114 114),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2507,Z6150,Z2507,Z2507⟩,⟨Z3489,Z7328,Z3489,Z3489⟩⟩,⟨⟨Z859,(R (R Z4833 u12 12) u76 76),Z859,Z859⟩,⟨Z1888,(R Z5439 u117 117),Z1888,Z1888⟩,⟨Z2738,Z6404,Z2738,Z2738⟩,⟨Z3710,Z7835,Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z3999 u12 12) u76 76),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u7 Z1149 7),Z4981,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u121 Z2115 121),(R Z5641 u114 114),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3018,(R (R Z6783 u28 28) u80 80),Z3018,Z3018⟩⟩,⟨⟨(R u7 Z343 7),(R (R Z4407 u93 93) u117 117),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R Z1469 u30 30),(R (R Z5121 u84 84) u114 114),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨Z2332,(R Z5972 u80 80),Z2332,Z2332⟩,⟨Z3324,Z7063,Z3324,Z3324⟩⟩,⟨⟨Z663,(R (R (R Z4761 u12 12) u76 76) u84 84),Z663,Z663⟩,⟨(R Z1759 u114 114),(R (R Z5338 u90 90) u93 93),(R Z1759 u114 114),(R Z1759 u114 114)⟩,⟨Z2626,Z6224,Z2626,Z2626⟩,⟨Z3548,(R (R Z7451 u28 28) u80 80),Z3548,Z3548⟩⟩,⟨⟨Z917,(R (R (R Z4862 u12 12) u76 76) u114 114),Z917,Z917⟩,⟨Z1936,(R (R Z5505 u117 117) u127 127),Z1936,Z1936⟩,⟨(R u126 Z2818 126),Z6484,(R u126 Z2818 126),(R u126 Z2818 126)⟩,Z3756⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4063,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u24 Z1203 24),(R Z5020 u127 127),(R u24 Z1203 24),(R u24 Z1203 24)⟩,⟨Z2175,(R Z5707 u127 127),Z2175,Z2175⟩,⟨(R (R Z3097 u28 28) u64 64),(R Z6843 u28 28),(R (R Z3097 u28 28) u64 64),(R (R Z3097 u28 28) u64 64)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4627 u114 114),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R Z1577 u15 15),(R Z5150 u84 84),(R Z1577 u15 15),(R Z1577 u15 15)⟩,⟨Z2401,Z6026,Z2401,Z2401⟩,⟨Z3375,(R Z7097 u28 28),Z3375,Z3375⟩⟩,⟨⟨(R u71 Z745 71),(R (R (R Z4788 u12 12) u76 76) u90 90),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1832,(R Z5380 u90 90),Z1832,Z1832⟩,⟨(R u56 Z2667 56),Z6288,(R u56 Z2667 56),(R u56 Z2667 56)⟩,⟨Z3595,Z7557,Z3595,Z3595⟩⟩,⟨⟨Z973,(R (R (R (R Z4890 u12 12) u76 76) u114 114) u117 117),Z973,Z973⟩,⟨Z1969,(R (R Z5531 u93 93) u127 127),Z1969,Z1969⟩,⟨(R (R (R Z2875 u117 117) u120 120) u127 127),Z6584,(R (R (R Z2875 u117 117) u120 120) u127 127),(R (R (R Z2875 u117 117) u120 120) u127 127)⟩,Z3805⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3826,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u24 Z982 24),(R Z4904 u84 84),(R u24 Z982 24),(R u24 Z982 24)⟩,⟨Z1977,(R Z5544 u93 93),Z1977,Z1977⟩,⟨(R u56 (R u24 Z2885 24) 56),Z6600,(R u56 (R u24 Z2885 24) 56),(R u56 (R u24 Z2885 24) 56)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4089,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u57 Z1245 57),(R Z5036 u114 114),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2186,(R Z5762 u114 114),Z2186,Z2186⟩,⟨Z3120,Z6861,Z3120,Z3120⟩⟩,⟨⟨Z446,Z4643,Z446,Z446⟩,⟨(R Z1600 u93 93),(R (R Z5168 u84 84) u117 117),(R Z1600 u93 93),(R Z1600 u93 93)⟩,⟨(R (R Z2426 u15 15) u43 43),Z6032,(R (R Z2426 u15 15) u43 43),(R (R Z2426 u15 15) u43 43)⟩,⟨Z3385,Z7114,Z3385,Z3385⟩⟩,⟨⟨(R Z754 u80 80),(R (R (R Z4794 u12 12) u76 76) u90 90),(R Z754 u80 80),(R Z754 u80 80)⟩,⟨Z1837,(R (R Z5397 u90 90) u114 114),Z1837,Z1837⟩,⟨(R u56 Z2673 56),(R (R Z6312 u28 28) u80 80),(R u56 Z2673 56),(R u56 Z2673 56)⟩,⟨Z3614,(R Z7589 u28 28),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3868,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R (R Z1075 u93 93) u117 117),(R Z4937 u90 90),(R (R Z1075 u93 93) u117 117),(R (R Z1075 u93 93) u117 117)⟩,⟨(R u71 Z2023 71),(R (R Z5586 u93 93) u127 127),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u57 Z2944 57),Z6682,(R u57 Z2944 57),(R u57 Z2944 57)⟩⟩,⟨⟨Z297,(R (R Z4187 u84 84) u127 127),Z297,Z297⟩,⟨(R Z1363 u28 28),(R (R Z5069 u84 84) u117 117),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2256,(R (R Z5842 u114 114) u127 127),Z2256,Z2256⟩,⟨(R u126 Z3202 126),Z6898,(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨(R (R (R Z515 u12 12) u15 15) u43 43),(R (R Z4719 u117 117) u127 127),(R (R (R Z515 u12 12) u15 15) u43 43),(R (R (R Z515 u12 12) u15 15) u43 43)⟩,⟨(R u1 Z1666 1),(R (R Z5192 u84 84) u127 127),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R (R Z2480 u46 46) u64 64),Z6098,(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,⟨Z3445,(R Z7217 u28 28),Z3445,Z3445⟩⟩,⟨⟨(R u1 Z828 1),(R (R (R Z4819 u12 12) u76 76) u93 93),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨Z1857,(R Z5424 u93 93),Z1857,Z1857⟩,⟨(R (R (R Z2715 u84 84) u114 114) u120 120),Z6368,(R (R (R Z2715 u84 84) u114 114) u120 120),(R (R (R Z2715 u84 84) u114 114) u120 120)⟩,⟨Z3670,(R Z7743 u28 28),Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z3975 u12 12) u76 76),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z1128 u88 88),(R Z4966 u93 93),(R Z1128 u88 88),(R Z1128 u88 88)⟩,⟨(R Z2077 u120 120),Z5625,(R Z2077 u120 120),(R Z2077 u120 120)⟩,⟨(R u121 Z2961 121),Z6727,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u71 Z332 71),(R (R Z4299 u90 90) u117 117),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1427,(R (R Z5107 u84 84) u93 93),Z1427,Z1427⟩,⟨Z2306,Z5906,Z2306,Z2306⟩,⟨(R Z3235 u64 64),(R Z6992 u28 28),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨Z629,(R (R Z4749 u12 12) u76 76),Z629,Z629⟩,⟨Z1724,(R (R Z5313 u90 90) u93 93),Z1724,Z1724⟩,⟨(R u121 Z2547 121),Z6166,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3505,Z7394,Z3505,Z3505⟩⟩,⟨⟨Z879,(R (R Z4839 u12 12) u76 76),Z879,Z879⟩,⟨Z1899,Z5465,Z1899,Z1899⟩,⟨Z2772,Z6428,Z2772,Z2772⟩,Z3729⟩⟩,⟨⟨⟨Z164,(R (R Z4023 u12 12) u76 76),Z164,Z164⟩,⟨(R u71 Z1174 71),(R Z4987 u117 117),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u121 (R u107 Z2125 107) 121),(R Z5652 u127 127),(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨(R u57 Z3031 57),Z6804,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R (R Z386 u80 80) u88 88),(R (R Z4420 u93 93) u127 127),(R (R Z386 u80 80) u88 88),(R (R Z386 u80 80) u88 88)⟩,⟨(R u126 Z1542 126),(R Z5127 u84 84),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨Z2346,Z5984,Z2346,Z2346⟩,⟨Z3335,(R Z7076 u80 80),Z3335,Z3335⟩⟩,⟨⟨Z683,(R (R (R (R Z4767 u12 12) u76 76) u84 84) u127 127),Z683,Z683⟩,⟨(R Z1764 u114 114),(R Z5345 u90 90),(R Z1764 u114 114),(R Z1764 u114 114)⟩,⟨(R u99 Z2645 99),Z6240,(R u99 Z2645 99),(R u99 Z2645 99)⟩,⟨Z3568,(R Z7484 u80 80),Z3568,Z3568⟩⟩,⟨⟨Z938,(R (R Z4876 u12 12) u76 76),Z938,Z938⟩,⟨(R Z1948 u46 46),(R Z5513 u93 93),(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R u56 Z2829 56),(R Z6535 u28 28),(R u56 Z2829 56),(R u56 Z2829 56)⟩,Z3764⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3833,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1023,(R Z4911 u84 84),Z1023,Z1023⟩,⟨(R u7 Z1992 7),(R (R Z5550 u93 93) u127 127),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u56 (R u24 Z2897 24) 56),Z6622,(R u56 (R u24 Z2897 24) 56),(R u56 (R u24 Z2897 24) 56)⟩⟩,⟨⟨Z268,(R Z4105 u117 117),Z268,Z268⟩,⟨(R u121 Z1277 121),(R Z5041 u127 127),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u107 (R u99 Z2220 99) 107),Z5772,(R u107 (R u99 Z2220 99) 107),(R u107 (R u99 Z2220 99) 107)⟩,⟨(R u62 (R u57 Z3129 57) 62),Z6884,(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨(R Z462 u12 12),(R Z4659 u117 117),(R Z462 u12 12),(R Z462 u12 12)⟩,⟨(R Z1604 u127 127),(R (R Z5174 u84 84) u117 117),(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R u107 Z2434 107),Z6046,(R u107 Z2434 107),(R u107 Z2434 107)⟩,⟨Z3413,(R Z7132 u28 28),Z3413,Z3413⟩⟩,⟨⟨Z778,(R (R (R Z4799 u12 12) u76 76) u93 93),Z778,Z778⟩,⟨(R u99 Z1845 99),(R (R Z5402 u90 90) u127 127),(R u99 Z1845 99),(R u99 Z1845 99)⟩,⟨(R u56 Z2678 56),(R Z6330 u80 80),(R u56 Z2678 56),(R u56 Z2678 56)⟩,⟨Z3619,(R Z7594 u28 28),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u67 67),Z3876,(R (R u65 Z34 65) u67 67),(R (R u65 Z34 65) u67 67)⟩,⟨(R u24 Z1080 24),(R Z4944 u90 90),(R u24 Z1080 24),(R u24 Z1080 24)⟩,⟨Z2041,Z5596,Z2041,Z2041⟩,⟨(R u57 Z2948 57),Z6688,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u7 Z309 7),Z4221,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1370,(R (R Z5075 u84 84) u90 90),Z1370,Z1370⟩,⟨(R u107 Z2269 107),(R (R Z5858 u114 114) u117 117),(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨(R u126 Z3206 126),Z6920,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R u107 Z535 107),(R (R (R Z4735 u12 12) u76 76) u90 90),(R u107 Z535 107),(R u107 Z535 107)⟩,⟨(R u65 Z1692 65),(R Z5227 u93 93),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2497,(R Z6112 u80 80),Z2497,Z2497⟩,⟨Z3455,(R Z7295 u80 80),Z3455,Z3455⟩⟩,⟨⟨(R u65 Z845 65),(R (R (R Z4824 u12 12) u76 76) u93 93),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1862,(R Z5429 u93 93),Z1862,Z1862⟩,⟨Z2720,Z6384,Z2720,Z2720⟩,⟨Z3689,(R Z7760 u28 28),Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z3983 u12 12) u76 76),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u24 (R u7 Z1137 7) 24),(R Z4972 u93 93),(R u24 (R u7 Z1137 7) 24),(R u24 (R u7 Z1137 7) 24)⟩,⟨(R Z2081 u120 120),Z5630,(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨Z2965,(R Z6738 u28 28),Z2965,Z2965⟩⟩,⟨⟨(R u7 Z336 7),(R Z4369 u93 93),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R (R Z5111 u84 84) u93 93) u117 117),(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R (R Z1444 u76 76) u84 84) u90 90)⟩,⟨(R Z2316 u46 46),Z5942,(R Z2316 u46 46),(R Z2316 u46 46)⟩,⟨(R (R Z3315 u120 120) u127 127),Z7023,(R (R Z3315 u120 120) u127 127),(R (R Z3315 u120 120) u127 127)⟩⟩,⟨⟨(R Z649 u93 93),(R (R (R Z4753 u12 12) u76 76) u84 84),(R Z649 u93 93),(R Z649 u93 93)⟩,⟨Z1735,(R Z5320 u90 90),Z1735,Z1735⟩,⟨Z2576,Z6180,Z2576,Z2576⟩,⟨Z3522,(R Z7409 u80 80),Z3522,Z3522⟩⟩,⟨⟨Z887,(R (R (R Z4848 u12 12) u76 76) u127 127),Z887,Z887⟩,⟨(R Z1921 u117 117),Z5486,(R Z1921 u117 117),(R Z1921 u117 117)⟩,⟨(R u62 Z2781 62),Z6442,(R u62 Z2781 62),(R u62 Z2781 62)⟩,Z3737⟩⟩,⟨⟨⟨(R (R Z189 u67 67) u76 76),(R (R Z4031 u12 12) u76 76),(R (R Z189 u67 67) u76 76),(R (R Z189 u67 67) u76 76)⟩,⟨(R u24 Z1187 24),(R Z5001 u127 127),(R u24 Z1187 24),(R u24 Z1187 24)⟩,⟨Z2140,Z5691,Z2140,Z2140⟩,⟨(R u121 (R u107 Z3058 107) 121),Z6813,(R u121 (R u107 Z3058 107) 121),(R u121 (R u107 Z3058 107) 121)⟩⟩,⟨⟨(R u1 Z398 1),Z4515,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1555,(R Z5136 u84 84),Z1555,Z1555⟩,⟨(R u126 Z2384 126),Z5998,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3352,(R Z7080 u80 80),Z3352,Z3352⟩⟩,⟨⟨(R Z699 u80 80),(R (R Z4776 u12 12) u76 76),(R Z699 u80 80),(R Z699 u80 80)⟩,⟨(R u107 (R u99 Z1805 99) 107),(R (R Z5351 u90 90) u127 127),(R u107 (R u99 Z1805 99) 107),(R u107 (R u99 Z1805 99) 107)⟩,⟨(R u99 Z2651 99),Z6260,(R u99 Z2651 99),(R u99 Z2651 99)⟩,⟨Z3574,Z7496,Z3574,Z3574⟩⟩,⟨⟨Z958,(R (R Z4881 u12 12) u76 76),Z958,Z958⟩,⟨Z1954,(R (R Z5517 u93 93) u117 117),Z1954,Z1954⟩,⟨(R u56 Z2834 56),(R Z6552 u28 28),(R u56 Z2834 56),(R u56 Z2834 56)⟩,Z3780⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3858,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1044,(R Z4919 u84 84),Z1044,Z1044⟩,⟨(R u99 (R u71 Z2010 71) 99),(R (R Z5566 u93 93) u114 114),(R u99 (R u71 Z2010 71) 99),(R u99 (R u71 Z2010 71) 99)⟩,⟨(R u57 Z2936 57),Z6660,(R u57 Z2936 57),(R u57 Z2936 57)⟩⟩,⟨⟨Z287,(R Z4123 u84 84),Z287,Z287⟩,⟨(R Z1312 u28 28),(R (R Z5053 u117 117) u127 127),(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨(R u107 (R u99 Z2226 99) 107),(R Z5788 u127 127),(R u107 (R u99 Z2226 99) 107),(R u107 (R u99 Z2226 99) 107)⟩,⟨(R u62 Z3181 62),Z6888,(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨(R (R Z487 u76 76) u90 90),(R (R Z4680 u114 114) u117 117),(R (R Z487 u76 76) u90 90),(R (R Z487 u76 76) u90 90)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z5179 u84 84) u114 114) u117 117),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2454,Z6056,Z2454,Z2454⟩,⟨Z3422,Z7158,Z3422,Z3422⟩⟩,⟨⟨(R (R Z783 u12 12) u15 15),(R (R (R Z4807 u12 12) u76 76) u114 114),(R (R Z783 u12 12) u15 15),(R (R Z783 u12 12) u15 15)⟩,⟨(R u99 Z1849 99),(R Z5410 u90 90),(R u99 Z1849 99),(R u99 Z1849 99)⟩,⟨Z2682,(R Z6340 u80 80),Z2682,Z2682⟩,⟨Z3635,Z7608,Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3880,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1110,(R (R Z4951 u90 90) u127 127),Z1110,Z1110⟩,⟨Z2052,(R Z5604 u117 117),Z2052,Z2052⟩,⟨(R u121 Z2952 121),Z6700,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u71 Z320 71),(R (R Z4259 u90 90) u93 93),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1381,(R (R Z5086 u84 84) u90 90),Z1381,Z1381⟩,⟨(R u107 Z2274 107),(R Z5868 u127 127),(R u107 Z2274 107),(R u107 Z2274 107)⟩,⟨(R u126 Z3210 126),(R Z6934 u80 80),(R u126 Z3210 126),(R u126 Z3210 126)⟩⟩,⟨⟨Z605,(R (R Z4739 u12 12) u76 76),Z605,Z605⟩,⟨(R u99 (R u65 Z1700 65) 99),(R Z5243 u117 117),(R u99 (R u65 Z1700 65) 99),(R u99 (R u65 Z1700 65) 99)⟩,⟨(R Z2504 u80 80),(R Z6130 u28 28),(R Z2504 u80 80),(R Z2504 u80 80)⟩,⟨Z3470,(R Z7305 u80 80),Z3470,Z3470⟩⟩,⟨⟨(R u65 Z853 65),(R (R Z4830 u12 12) u76 76),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1876,Z5436,Z1876,Z1876⟩,⟨Z2731,Z6398,Z2731,Z2731⟩,⟨Z3696,Z7808,Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R (R Z3995 u12 12) u76 76) u93 93),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u7 Z1145 7),(R (R Z4978 u93 93) u127 127),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u57 Z2091 57),Z5636,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u62 (R u57 Z2972 57) 62),Z6775,(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨(R u24 (R u7 Z340 7) 24),(R Z4392 u93 93),(R u24 (R u7 Z340 7) 24),(R u24 (R u7 Z340 7) 24)⟩,⟨Z1459,(R Z5117 u84 84),Z1459,Z1459⟩,⟨Z2321,Z5960,Z2321,Z2321⟩,⟨Z3320,(R Z7053 u80 80),Z3320,Z3320⟩⟩,⟨⟨Z653,(R (R (R Z4757 u12 12) u76 76) u84 84),Z653,Z653⟩,⟨Z1749,(R (R Z5330 u90 90) u93 93),Z1749,Z1749⟩,⟨Z2586,Z6200,Z2586,Z2586⟩,⟨Z3545,(R (R Z7444 u28 28) u80 80),Z3545,Z3545⟩⟩,⟨⟨(R (R (R Z914 u84 84) u90 90) u114 114),(R (R (R Z4858 u12 12) u76 76) u127 127),(R (R (R Z914 u84 84) u90 90) u114 114),(R (R (R Z914 u84 84) u90 90) u114 114)⟩,⟨Z1928,(R Z5497 u114 114),Z1928,Z1928⟩,⟨(R u62 Z2789 62),Z6460,(R u62 Z2789 62),(R u62 Z2789 62)⟩,Z3750⟩⟩,⟨⟨⟨(R (R Z193 u76 76) u84 84),(R Z4051 u84 84),(R (R Z193 u76 76) u84 84),(R (R Z193 u76 76) u84 84)⟩,⟨(R u24 Z1196 24),Z5014,(R u24 Z1196 24),(R u24 Z1196 24)⟩,⟨(R Z2161 u46 46),(R Z5701 u127 127),(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨(R Z3092 u64 64),(R Z6819 u28 28),(R Z3092 u64 64),(R Z3092 u64 64)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4575 u117 117),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1566,(R Z5146 u84 84),Z1566,Z1566⟩,⟨(R u126 Z2391 126),Z6020,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3359,Z7090,Z3359,Z3359⟩⟩,⟨⟨Z703,(R (R (R (R Z4785 u12 12) u76 76) u90 90) u93 93),Z703,Z703⟩,⟨Z1829,(R (R Z5367 u90 90) u114 114),Z1829,Z1829⟩,⟨(R u99 Z2659 99),Z6277,(R u99 Z2659 99),(R u99 Z2659 99)⟩,⟨Z3591,(R Z7529 u28 28),Z3591,Z3591⟩⟩,⟨⟨(R (R Z968 u67 67) u84 84),(R (R Z4887 u12 12) u76 76),(R (R Z968 u67 67) u84 84),(R (R Z968 u67 67) u84 84)⟩,⟨Z1963,(R Z5524 u93 93),Z1963,Z1963⟩,⟨(R (R (R Z2872 u117 117) u120 120) u127 127),(R Z6568 u28 28),(R (R (R Z2872 u117 117) u120 120) u127 127),(R (R (R Z2872 u117 117) u120 120) u127 127)⟩,Z3789⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3862,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z1070 u93 93),Z4929,(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨(R u71 Z2018 71),(R (R Z5575 u93 93) u114 114),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u57 Z2940 57),Z6672,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z293,(R (R Z4135 u84 84) u93 93),Z293,Z293⟩,⟨Z1353,(R Z5065 u84 84),Z1353,Z1353⟩,⟨(R u107 Z2238 107),(R (R Z5834 u117 117) u127 127),(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R u126 Z3198 126),Z6893,(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R Z491 u90 90),(R (R Z4692 u114 114) u127 127),(R Z491 u90 90),(R Z491 u90 90)⟩,⟨(R (R Z1656 u80 80) u88 88),(R Z5185 u84 84),(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,⟨Z2472,Z6082,Z2472,Z2472⟩,⟨Z3428,Z7169,Z3428,Z3428⟩⟩,⟨⟨(R u1 Z821 1),(R (R (R Z4814 u12 12) u76 76) u93 93),(R u1 Z821 1),(R u1 Z821 1)⟩,⟨(R u99 Z1853 99),(R Z5418 u93 93),(R u99 Z1853 99),(R u99 Z1853 99)⟩,⟨Z2686,Z6350,Z2686,Z2686⟩,⟨Z3658,(R Z7736 u28 28),Z3658,Z3658⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3884,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z1124 u88 88),Z4958,(R Z1124 u88 88),(R Z1124 u88 88)⟩,⟨Z2067,Z5612,Z2067,Z2067⟩,⟨(R u121 Z2957 121),Z6710,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u71 Z325 71),(R Z4275 u90 90),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1390,(R (R Z5101 u84 84) u127 127),Z1390,Z1390⟩,⟨Z2282,Z5886,Z2282,Z2282⟩,⟨Z3231,(R Z6949 u28 28),Z3231,Z3231⟩⟩,⟨⟨(R Z620 u15 15),(R (R Z4744 u12 12) u76 76),(R Z620 u15 15),(R Z620 u15 15)⟩,⟨Z1712,(R Z5288 u117 117),Z1712,Z1712⟩,⟨(R u57 Z2509 57),Z6152,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3498,Z7339,Z3498,Z3498⟩⟩,⟨⟨Z864,(R (R (R Z4834 u12 12) u76 76) u117 117),Z864,Z864⟩,⟨Z1893,Z5441,Z1893,Z1893⟩,⟨Z2740,(R Z6410 u28 28),Z2740,Z2740⟩,⟨Z3713,Z7844,Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z4000 u12 12) u76 76),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u71 Z1167 71),Z4983,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u121 Z2117 121),(R (R Z5642 u114 114) u127 127),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u57 Z3019 57),(R Z6789 u80 80),(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u24 (R u7 Z344 7) 24),(R (R Z4408 u93 93) u117 117),(R u24 (R u7 Z344 7) 24),(R u24 (R u7 Z344 7) 24)⟩,⟨(R Z1470 u30 30),(R Z5122 u84 84),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2336,Z5974,Z2336,Z2336⟩,⟨Z3325,Z7064,Z3325,Z3325⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R (R (R (R Z4762 u12 12) u76 76) u84 84) u114 114),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨Z1760,(R (R (R Z5339 u90 90) u93 93) u127 127),Z1760,Z1760⟩,⟨Z2631,Z6226,Z2631,Z2631⟩,⟨Z3550,(R Z7457 u80 80),Z3550,Z3550⟩⟩,⟨⟨Z924,(R (R Z4863 u12 12) u76 76),Z924,Z924⟩,⟨Z1937,(R Z5508 u127 127),Z1937,Z1937⟩,⟨Z2825,Z6486,Z2825,Z2825⟩,Z3757⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4067 u93 93),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1235,Z5029,Z1235,Z1235⟩,⟨Z2177,Z5736,Z2177,Z2177⟩,⟨Z3116,(R Z6846 u28 28),Z3116,Z3116⟩⟩,⟨⟨(R u65 Z430 65),(R Z4628 u114 114),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R Z1578 u15 15),(R (R Z5151 u84 84) u114 114),(R Z1578 u15 15),(R Z1578 u15 15)⟩,⟨Z2404,Z6028,Z2404,Z2404⟩,⟨Z3376,Z7099,Z3376,Z3376⟩⟩,⟨⟨(R u71 Z746 71),(R (R (R Z4789 u12 12) u76 76) u90 90),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1833,(R (R Z5381 u90 90) u127 127),Z1833,Z1833⟩,⟨Z2668,Z6292,Z2668,Z2668⟩,⟨Z3596,Z7559,Z3596,Z3596⟩⟩,⟨⟨Z974,(R (R (R Z4892 u12 12) u76 76) u114 114),Z974,Z974⟩,⟨Z1971,(R Z5534 u93 93),Z1971,Z1971⟩,⟨(R (R Z2876 u120 120) u127 127),Z6588,(R (R Z2876 u120 120) u127 127),(R (R Z2876 u120 120) u127 127)⟩,Z3806⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3827,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u24 Z983 24),(R (R Z4907 u84 84) u93 93),(R u24 Z983 24),(R u24 Z983 24)⟩,⟨(R u7 Z1981 7),(R (R Z5545 u93 93) u114 114),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u56 (R u24 Z2888 24) 56),Z6608,(R u56 (R u24 Z2888 24) 56),(R u56 (R u24 Z2888 24) 56)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4091,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u57 Z1248 57),Z5037,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2187,(R Z5767 u127 127),Z2187,Z2187⟩,⟨Z3121,Z6874,Z3121,Z3121⟩⟩,⟨⟨Z450,(R Z4647 u127 127),Z450,Z450⟩,⟨(R (R Z1601 u93 93) u127 127),(R Z5170 u84 84),(R (R Z1601 u93 93) u127 127),(R (R Z1601 u93 93) u127 127)⟩,⟨(R (R Z2427 u15 15) u43 43),Z6036,(R (R Z2427 u15 15) u43 43),(R (R Z2427 u15 15) u43 43)⟩,⟨Z3386,(R Z7128 u28 28),Z3386,Z3386⟩⟩,⟨⟨Z772,(R (R (R (R Z4795 u12 12) u76 76) u90 90) u117 117),Z772,Z772⟩,⟨Z1838,(R Z5398 u90 90),Z1838,Z1838⟩,⟨Z2675,(R Z6313 u80 80),Z2675,Z2675⟩,⟨Z3615,(R Z7591 u28 28),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3873,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1076,(R (R Z4938 u90 90) u93 93),Z1076,Z1076⟩,⟨Z2030,Z5588,Z2030,Z2030⟩,⟨(R u57 Z2945 57),Z6683,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z298,(R Z4191 u90 90),Z298,Z298⟩,⟨(R Z1364 u28 28),(R Z5071 u84 84),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2259,(R (R Z5849 u117 117) u127 127),Z2259,Z2259⟩,⟨(R u126 Z3203 126),Z6899,(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R (R (R Z518 u12 12) u15 15) u43 43),(R Z4731 u127 127),(R (R (R Z518 u12 12) u15 15) u43 43),(R (R (R Z518 u12 12) u15 15) u43 43)⟩,⟨(R u1 Z1677 1),(R (R Z5207 u90 90) u127 127),(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨Z2482,Z6100,Z2482,Z2482⟩,⟨Z3446,(R Z7248 u28 28),Z3446,Z3446⟩⟩,⟨⟨(R u1 Z830 1),(R (R (R (R Z4820 u12 12) u76 76) u93 93) u114 114),(R u1 Z830 1),(R u1 Z830 1)⟩,⟨Z1859,(R (R Z5425 u93 93) u114 114),Z1859,Z1859⟩,⟨(R (R Z2716 u84 84) u114 114),Z6370,(R (R Z2716 u84 84) u114 114),(R (R Z2716 u84 84) u114 114)⟩,⟨Z3671,(R Z7746 u28 28),Z3671,Z3671⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z3976 u12 12) u76 76),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1129,(R Z4968 u93 93),Z1129,Z1129⟩,⟨Z2078,(R Z5626 u114 114),Z2078,Z2078⟩,⟨(R u121 Z2962 121),(R Z6733 u80 80),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u71 (R Z333 u67 67) 71),(R Z4307 u90 90),(R u71 (R Z333 u67 67) 71),(R u71 (R Z333 u67 67) 71)⟩,⟨(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R Z5108 u84 84) u93 93),(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R (R Z1441 u76 76) u84 84) u90 90)⟩,⟨Z2308,(R Z5915 u28 28),Z2308,Z2308⟩,⟨(R u126 Z3302 126),(R Z6993 u28 28),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨Z632,(R (R (R Z4750 u12 12) u76 76) u127 127),Z632,Z632⟩,⟨Z1726,(R Z5314 u90 90),Z1726,Z1726⟩,⟨(R u121 Z2548 121),Z6168,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3517,(R Z7398 u80 80),Z3517,Z3517⟩⟩,⟨⟨Z882,(R (R Z4842 u12 12) u76 76),Z882,Z882⟩,⟨Z1902,Z5466,Z1902,Z1902⟩,⟨(R u62 (R u56 Z2774 56) 62),Z6430,(R u62 (R u56 Z2774 56) 62),(R u62 (R u56 Z2774 56) 62)⟩,Z3732⟩⟩,⟨⟨⟨(R Z165 u12 12),(R (R (R Z4025 u12 12) u76 76) u114 114),(R Z165 u12 12),(R Z165 u12 12)⟩,⟨(R u71 Z1175 71),Z4989,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u121 Z2126 121),Z5661,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u121 Z3046 121),Z6805,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z387,(R Z4455 u117 117),Z387,Z387⟩,⟨(R u126 Z1546 126),(R Z5128 u84 84),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R u126 Z2377 126),(R Z5990 u28 28),(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3339,(R Z7077 u80 80),Z3339,Z3339⟩⟩,⟨⟨Z684,(R (R (R Z4768 u12 12) u76 76) u90 90),Z684,Z684⟩,⟨(R u107 (R u99 Z1793 99) 107),(R (R Z5346 u90 90) u114 114),(R u107 (R u99 Z1793 99) 107),(R u107 (R u99 Z1793 99) 107)⟩,⟨Z2646,Z6244,Z2646,Z2646⟩,⟨Z3569,(R Z7485 u80 80),Z3569,Z3569⟩⟩,⟨⟨Z940,(R (R (R Z4877 u12 12) u76 76) u114 114),Z940,Z940⟩,⟨(R Z1949 u46 46),(R Z5514 u93 93),(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R u56 Z2830 56),(R Z6536 u28 28),(R u56 Z2830 56),(R u56 Z2830 56)⟩,Z3775⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3835,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z1032,(R Z4914 u84 84),Z1032,Z1032⟩,⟨(R u7 Z1993 7),(R Z5559 u93 93),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R (R u56 Z2899 56) u64 64),Z6626,(R (R u56 Z2899 56) u64 64),(R (R u56 Z2899 56) u64 64)⟩⟩,⟨⟨Z269,(R Z4107 u117 117),Z269,Z269⟩,⟨(R (R Z1282 u90 90) u93 93),(R (R Z5046 u114 114) u127 127),(R (R Z1282 u90 90) u93 93),(R (R Z1282 u90 90) u93 93)⟩,⟨(R u107 Z2222 107),(R Z5773 u127 127),(R u107 Z2222 107),(R u107 Z2222 107)⟩,⟨(R u62 (R u57 Z3130 57) 62),Z6885,(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨(R Z464 u12 12),Z4667,(R Z464 u12 12),(R Z464 u12 12)⟩,⟨(R (R Z1605 u93 93) u127 127),(R Z5176 u84 84),(R (R Z1605 u93 93) u127 127),(R (R Z1605 u93 93) u127 127)⟩,⟨(R u107 Z2438 107),Z6048,(R u107 Z2438 107),(R u107 Z2438 107)⟩,⟨Z3415,(R Z7134 u28 28),Z3415,Z3415⟩⟩,⟨⟨(R (R Z779 u12 12) u15 15),(R (R Z4800 u12 12) u76 76),(R (R Z779 u12 12) u15 15),(R (R Z779 u12 12) u15 15)⟩,⟨(R u99 Z1846 99),(R (R (R Z5404 u90 90) u114 114) u117 117),(R u99 Z1846 99),(R u99 Z1846 99)⟩,⟨(R u56 Z2679 56),(R Z6332 u80 80),(R u56 Z2679 56),(R u56 Z2679 56)⟩,⟨Z3620,(R Z7595 u28 28),Z3620,Z3620⟩⟩⟩,⟨⟨⟨Z35,Z3877,Z35,Z35⟩,⟨(R u24 Z1088 24),(R (R Z4946 u90 90) u114 114),(R u24 Z1088 24),(R u24 Z1088 24)⟩,⟨(R u56 Z2042 56),Z5598,(R u56 Z2042 56),(R u56 Z2042 56)⟩,⟨(R u121 Z2949 121),Z6690,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u7 Z316 7),Z4224,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1372,(R (R Z5078 u84 84) u90 90),Z1372,Z1372⟩,⟨(R u107 Z2270 107),(R (R (R Z5859 u114 114) u117 117) u127 127),(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨(R u126 Z3207 126),(R Z6922 u28 28),(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R u107 Z538 107),(R (R Z4736 u12 12) u76 76),(R u107 Z538 107),(R u107 Z538 107)⟩,⟨(R u65 Z1694 65),(R (R Z5231 u93 93) u117 117),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2501,Z6114,Z2501,Z2501⟩,⟨Z3456,(R (R Z7297 u28 28) u80 80),Z3456,Z3456⟩⟩,⟨⟨(R u65 Z847 65),(R (R (R (R Z4825 u12 12) u76 76) u93 93) u127 127),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1863,(R (R Z5430 u93 93) u127 127),Z1863,Z1863⟩,⟨Z2722,Z6386,Z2722,Z2722⟩,⟨Z3690,(R Z7761 u28 28),Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z3984 u12 12) u76 76),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u24 (R u7 Z1139 7) 24),(R (R Z4973 u93 93) u114 114),(R u24 (R u7 Z1139 7) 24),(R u24 (R u7 Z1139 7) 24)⟩,⟨(R Z2082 u120 120),(R Z5631 u127 127),(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨(R u62 (R u57 Z2966 57) 62),Z6739,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R u24 (R u7 Z337 7) 24),(R Z4371 u93 93),(R u24 (R u7 Z337 7) 24),(R u24 (R u7 Z337 7) 24)⟩,⟨(R (R Z1445 u76 76) u84 84),(R (R (R Z5114 u84 84) u93 93) u127 127),(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨(R Z2318 u46 46),Z5947,(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨Z3317,Z7029,Z3317,Z3317⟩⟩,⟨⟨(R Z650 u93 93),(R (R (R (R Z4754 u12 12) u76 76) u84 84) u93 93),(R Z650 u93 93),(R Z650 u93 93)⟩,⟨Z1738,(R Z5325 u90 90),Z1738,Z1738⟩,⟨Z2581,Z6184,Z2581,Z2581⟩,⟨Z3525,(R (R Z7413 u28 28) u80 80),Z3525,Z3525⟩⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R (R Z4849 u12 12) u76 76),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R Z1923 u117 117),(R Z5487 u127 127),(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨(R u62 (R u56 Z2783 56) 62),Z6446,(R u62 (R u56 Z2783 56) 62),(R u62 (R u56 Z2783 56) 62)⟩,Z3738⟩⟩,⟨⟨⟨(R (R Z190 u67 67) u84 84),(R (R Z4043 u12 12) u76 76),(R (R Z190 u67 67) u84 84),(R (R Z190 u67 67) u84 84)⟩,⟨(R u56 (R u24 Z1191 24) 56),Z5010,(R u56 (R u24 Z1191 24) 56),(R u56 (R u24 Z1191 24) 56)⟩,⟨Z2151,(R Z5696 u114 114),Z2151,Z2151⟩,⟨(R u121 Z3059 121),Z6814,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4532 u114 114),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1557,(R (R Z5137 u84 84) u127 127),Z1557,Z1557⟩,⟨(R u126 Z2386 126),Z6008,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3353,Z7082,Z3353,Z3353⟩⟩,⟨⟨(R Z700 u80 80),(R (R (R Z4778 u12 12) u76 76) u114 114),(R Z700 u80 80),(R Z700 u80 80)⟩,⟨(R u107 (R u99 Z1808 99) 107),(R (R Z5357 u90 90) u114 114),(R u107 (R u99 Z1808 99) 107),(R u107 (R u99 Z1808 99) 107)⟩,⟨(R u99 Z2655 99),Z6264,(R u99 Z2655 99),(R u99 Z2655 99)⟩,⟨Z3575,Z7499,Z3575,Z3575⟩⟩,⟨⟨(R (R Z964 u67 67) u84 84),(R (R (R Z4882 u12 12) u76 76) u127 127),(R (R Z964 u67 67) u84 84),(R (R Z964 u67 67) u84 84)⟩,⟨Z1957,(R Z5519 u93 93),Z1957,Z1957⟩,⟨Z2836,(R Z6560 u28 28),Z2836,Z2836⟩,Z3783⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3859,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1046,(R (R Z4920 u84 84) u127 127),Z1046,Z1046⟩,⟨(R u71 Z2012 71),(R Z5567 u93 93),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u57 Z2937 57),Z6664,(R u57 Z2937 57),(R u57 Z2937 57)⟩⟩,⟨⟨Z289,(R Z4124 u84 84),Z289,Z289⟩,⟨(R (R Z1314 u28 28) u30 30),(R Z5056 u127 127),(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨(R u107 (R u99 Z2230 99) 107),(R Z5817 u114 114),(R u107 (R u99 Z2230 99) 107),(R u107 (R u99 Z2230 99) 107)⟩,⟨(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64),Z6889,(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64),(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64)⟩⟩,⟨⟨(R Z488 u76 76),(R Z4687 u114 114),(R Z488 u76 76),(R Z488 u76 76)⟩,⟨Z1633,(R (R Z5181 u84 84) u114 114),Z1633,Z1633⟩,⟨Z2459,(R Z6062 u28 28),Z2459,Z2459⟩,⟨Z3424,Z7159,Z3424,Z3424⟩⟩,⟨⟨Z811,(R (R (R Z4809 u12 12) u76 76) u117 117),Z811,Z811⟩,⟨(R u99 Z1850 99),(R (R Z5413 u90 90) u117 117),(R u99 Z1850 99),(R u99 Z1850 99)⟩,⟨(R u56 Z2683 56),(R Z6342 u80 80),(R u56 Z2683 56),(R u56 Z2683 56)⟩,⟨Z3637,Z7623,Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3881,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1119,(R Z4952 u93 93),Z1119,Z1119⟩,⟨Z2057,Z5609,Z2057,Z2057⟩,⟨(R u121 Z2953 121),Z6702,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u71 Z321 71),(R Z4263 u90 90),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1384,(R (R (R Z5087 u84 84) u90 90) u127 127),Z1384,Z1384⟩,⟨(R u107 Z2276 107),(R (R Z5871 u117 117) u127 127),(R u107 Z2276 107),(R u107 Z2276 107)⟩,⟨Z3228,(R (R Z6936 u28 28) u80 80),Z3228,Z3228⟩⟩,⟨⟨Z606,(R (R Z4740 u12 12) u76 76),Z606,Z606⟩,⟨(R u99 (R u65 Z1701 65) 99),Z5245,(R u99 (R u65 Z1701 65) 99),(R u99 (R u65 Z1701 65) 99)⟩,⟨(R Z2505 u80 80),Z6136,(R Z2505 u80 80),(R Z2505 u80 80)⟩,⟨Z3471,Z7316,Z3471,Z3471⟩⟩,⟨⟨(R u65 Z854 65),(R (R Z4831 u12 12) u76 76),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1879,(R Z5437 u114 114),Z1879,Z1879⟩,⟨Z2732,Z6400,Z2732,Z2732⟩,⟨Z3707,Z7810,Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R (R Z3996 u12 12) u76 76) u93 93),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u7 Z1146 7),Z4979,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u57 Z2093 57),(R Z5637 u127 127),(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z6779 u80 80),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u7 Z341 7),(R (R Z4399 u93 93) u114 114),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1461,(R Z5119 u84 84),Z1461,Z1461⟩,⟨Z2325,Z5964,Z2325,Z2325⟩,⟨Z3322,Z7056,Z3322,Z3322⟩⟩,⟨⟨Z654,(R (R (R Z4758 u12 12) u76 76) u84 84),Z654,Z654⟩,⟨Z1753,(R (R Z5333 u90 90) u93 93),Z1753,Z1753⟩,⟨Z2613,Z6212,Z2613,Z2613⟩,⟨Z3546,(R (R Z7445 u28 28) u80 80),Z3546,Z3546⟩⟩,⟨⟨(R (R Z915 u90 90) u114 114),(R (R Z4860 u12 12) u76 76),(R (R Z915 u90 90) u114 114),(R (R Z915 u90 90) u114 114)⟩,⟨Z1931,(R (R Z5498 u114 114) u127 127),Z1931,Z1931⟩,⟨(R u62 Z2790 62),Z6472,(R u62 Z2790 62),(R u62 Z2790 62)⟩,Z3752⟩⟩,⟨⟨⟨Z194,Z4055,Z194,Z194⟩,⟨(R u56 (R u24 Z1197 24) 56),(R Z5015 u114 114),(R u56 (R u24 Z1197 24) 56),(R u56 (R u24 Z1197 24) 56)⟩,⟨(R Z2162 u46 46),(R Z5703 u117 117),(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨(R (R Z3093 u28 28) u64 64),(R Z6840 u28 28),(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4576 u117 117),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1568,(R (R Z5147 u84 84) u127 127),Z1568,Z1568⟩,⟨(R u126 Z2393 126),Z6022,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3372,Z7091,Z3372,Z3372⟩⟩,⟨⟨(R Z704 u80 80),(R (R (R Z4786 u12 12) u76 76) u90 90),(R Z704 u80 80),(R Z704 u80 80)⟩,⟨Z1830,(R (R Z5372 u90 90) u127 127),Z1830,Z1830⟩,⟨Z2661,Z6284,Z2661,Z2661⟩,⟨Z3593,Z7541,Z3593,Z3593⟩⟩,⟨⟨(R Z969 u67 67),(R (R (R Z4888 u12 12) u76 76) u127 127),(R Z969 u67 67),(R Z969 u67 67)⟩,⟨Z1965,(R Z5525 u93 93),Z1965,Z1965⟩,⟨(R (R (R Z2873 u117 117) u120 120) u127 127),Z6572,(R (R (R Z2873 u117 117) u120 120) u127 127),(R (R (R Z2873 u117 117) u120 120) u127 127)⟩,Z3801⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3863,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z1072 u117 117),(R Z4931 u114 114),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R u71 Z2019 71),(R (R (R Z5576 u93 93) u114 114) u127 127),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u57 Z2941 57),Z6674,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z294,(R Z4139 u84 84),Z294,Z294⟩,⟨Z1358,(R Z5066 u84 84),Z1358,Z1358⟩,⟨Z2242,(R Z5837 u127 127),Z2242,Z2242⟩,⟨(R u126 Z3199 126),Z6895,(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨(R (R Z492 u76 76) u90 90),(R Z4696 u117 117),(R (R Z492 u76 76) u90 90),(R (R Z492 u76 76) u90 90)⟩,⟨(R (R Z1657 u80 80) u88 88),(R (R Z5186 u84 84) u127 127),(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,⟨(R (R Z2475 u46 46) u64 64),Z6084,(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,⟨Z3430,Z7184,Z3430,Z3430⟩⟩,⟨⟨(R u1 Z823 1),(R (R (R Z4815 u12 12) u76 76) u93 93),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u99 Z1854 99),(R Z5420 u93 93),(R u99 Z1854 99),(R u99 Z1854 99)⟩,⟨Z2700,Z6352,Z2700,Z2700⟩,⟨Z3661,(R Z7739 u28 28),Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3885,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z1125 u88 88),Z4959,(R Z1125 u88 88),(R Z1125 u88 88)⟩,⟨Z2069,(R Z5613 u117 117),Z2069,Z2069⟩,⟨(R u121 Z2958 121),Z6712,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u71 Z326 71),(R Z4283 u90 90),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1391,(R (R Z5102 u84 84) u93 93),Z1391,Z1391⟩,⟨Z2285,(R Z5894 u80 80),Z2285,Z2285⟩,⟨(R Z3232 u64 64),Z6957,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R Z621 u15 15),(R (R (R Z4745 u12 12) u76 76) u114 114),(R Z621 u15 15),(R Z621 u15 15)⟩,⟨Z1714,(R (R Z5299 u114 114) u117 117),Z1714,Z1714⟩,⟨(R u57 Z2512 57),Z6154,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3500,Z7366,Z3500,Z3500⟩⟩,⟨⟨Z873,(R (R Z4836 u12 12) u76 76),Z873,Z873⟩,⟨Z1894,(R Z5442 u127 127),Z1894,Z1894⟩,⟨Z2741,(R Z6412 u28 28),Z2741,Z2741⟩,⟨Z3715,Z7846,Z3715,Z3715⟩⟩⟩,⟨⟨⟨Z141,(R (R Z4011 u12 12) u76 76),Z141,Z141⟩,⟨(R u71 Z1169 71),Z4984,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u121 Z2119 121),(R Z5646 u127 127),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u57 Z3020 57),Z6793,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u71 Z361 71),(R Z4415 u93 93),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R Z1471 u30 30),(R (R Z5123 u84 84) u117 117),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨Z2342,Z5976,Z2342,Z2342⟩,⟨Z3326,(R Z7070 u80 80),Z3326,Z3326⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R (R (R Z4763 u12 12) u76 76) u84 84),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨(R Z1761 u114 114),(R Z5340 u90 90),(R Z1761 u114 114),(R Z1761 u114 114)⟩,⟨(R Z2634 u35 35),Z6228,(R Z2634 u35 35),(R Z2634 u35 35)⟩,⟨Z3563,(R Z7464 u80 80),Z3563,Z3563⟩⟩,⟨⟨Z926,(R (R (R Z4864 u12 12) u76 76) u117 117),Z926,Z926⟩,⟨Z1943,(R Z5509 u93 93),Z1943,Z1943⟩,⟨(R u56 Z2826 56),Z6488,(R u56 Z2826 56),(R u56 Z2826 56)⟩,Z3759⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4069,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u57 Z1239 57),(R Z5032 u117 117),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2180,(R (R Z5739 u114 114) u117 117),Z2180,Z2180⟩,⟨Z3117,(R Z6847 u28 28),Z3117,Z3117⟩⟩,⟨⟨(R u65 Z431 65),Z4632,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R Z1579 u15 15),(R (R Z5153 u84 84) u117 117),(R Z1579 u15 15),(R Z1579 u15 15)⟩,⟨Z2409,Z6029,Z2409,Z2409⟩,⟨Z3380,Z7102,Z3380,Z3380⟩⟩,⟨⟨(R u71 Z748 71),(R (R (R Z4791 u12 12) u76 76) u90 90),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1834,(R (R Z5393 u90 90) u117 117),Z1834,Z1834⟩,⟨Z2670,(R Z6296 u80 80),Z2670,Z2670⟩,⟨Z3609,Z7566,Z3609,Z3609⟩⟩,⟨⟨(R u24 Z976 24),(R (R (R (R Z4893 u12 12) u76 76) u114 114) u127 127),(R u24 Z976 24),(R u24 Z976 24)⟩,⟨Z1974,(R (R Z5536 u93 93) u114 114),Z1974,Z1974⟩,⟨(R (R Z2877 u117 117) u127 127),Z6592,(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩,Z3808⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31833 ok31833)
